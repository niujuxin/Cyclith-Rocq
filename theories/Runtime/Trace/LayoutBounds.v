From Stdlib Require Import Lia.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.Address.
Require Import Cyclith.Activation.Spec.Operators.
Require Import Cyclith.Activation.Spec.Address.
Require Import Cyclith.Activation.Exec.Operands.
Import ListNotations.

Section LayoutBounds.
Context (d : TypedDesign).
Context (types_unique : UniqueKeys (type_table d)).
Context (fields_unique : UniqueKeys (field_table d)).

Lemma fields_map (P Q : TypeId -> Layout -> Prop) owner index ids total :
  (forall i l, P i l -> Q i l) ->
  Fields d P owner index ids total -> Fields d Q owner index ids total.
Proof.
  intros F. revert index total. induction ids as [|i ids IH]; intros index total H; simpl in *; auto.
  destruct H as [f [p [w [s [A [B [C [D [E [G H]]]]]]]]]].
  exists f,p,w,s. repeat split; eauto.
Qed.

Lemma layout_step h k i l :
  (forall j el, HasLayout d h j el -> HasLayout d k j el) ->
  HasLayout d (S h) i l -> HasLayout d (S k) i l.
Proof.
  intros F [e [E H]]. exists e. split; [exact E|].
  destruct (type_desc e); cbn -[Fields items shape width] in *.
  - exact H.
  - destruct H as [q [A [B C]]]. exists q; auto.
  - destruct H as [el [A B]]. exists el; auto.
  - destruct H as [A [B C]]. split; [exact A|]. split; [|exact C].
    eapply fields_map; eauto.
  - intuition auto.
  - intuition auto.
Qed.

Lemma layout_mono h k i l :
  (h <= k)%nat -> HasLayout d h i l -> HasLayout d k i l.
Proof.
  revert k i l. induction h as [|h IH]; intros k i l B H; [contradiction|].
  destruct k; [lia|]. eapply layout_step; [|exact H]. intros; eapply IH; eauto; lia.
Qed.

Lemma fields_complete h owner index ids total :
  (forall i l, HasLayout d h i l -> layoutOf d h i = Some l) ->
  Fields d (HasLayout d h) owner index ids total ->
  fieldsOf d (layoutOf d h) owner index ids = Some total.
Proof.
  intros F. revert index total. induction ids as [|i ids IH]; intros index total H; simpl in *.
  - now subst total.
  - destruct H as [f [p [w [s [A [B [C [D [E [G H]]]]]]]]]].
    apply (lookup_spec field_id_eq_dec _ _ _ fields_unique) in A.
    rewrite A, B, C, (F _ _ E), (IH _ _ G), D.
    destruct (type_id_eq_dec owner owner); [|contradiction].
    destruct (N.eq_dec index index); [|contradiction].
    destruct (N.eq_dec w w); congruence.
Qed.

Lemma layout_complete h i l : HasLayout d h i l -> layoutOf d h i = Some l.
Proof.
  revert i l. induction h as [|h IH]; intros i l H; [contradiction|].
  destruct H as [e [E H]]. cbn [layoutOf].
  rewrite (proj2 (lookup_spec type_id_eq_dec _ _ _ types_unique) E).
  destruct (type_desc e) as [a|r j p|r j|def fs p|def j p ms|def j]; cbn -[Fields items shape width] in H.
  - destruct H as [H ->]. destruct (shape_dec _ _); congruence.
  - destruct H as [q [C [W ->]]]. rewrite (IH _ _ C). destruct (shape_dec _ _); congruence.
  - destruct H as [el [C ->]]. now rewrite (IH _ _ C).
  - destruct H as [D [F ->]]. unfold resolvesb.
    destruct D as [v D].
    assert (V : table_lookup definition_id_eq_dec def (definition_table d) <> None).
    { intro V. (* definition uniqueness is not needed for mere resolution *)
      clear -D V. induction (definition_table d) as [|[x y] xs IH]; simpl in *; [contradiction|].
      destruct (definition_id_eq_dec def x); [discriminate|]. destruct D; [inversion H; subst; contradiction|auto]. }
    destruct (table_lookup definition_id_eq_dec def (definition_table d)); [|contradiction].
    rewrite (fields_complete _ _ _ _ _ IH F). destruct (shape_dec _ _); congruence.
  - destruct H as [D [C [M ->]]].
    assert (V : resolvesb definition_id_eq_dec (definition_table d) def = true).
    { unfold resolvesb. destruct D as [v D].
      induction (definition_table d) as [|[x y] xs IH']; simpl in *; [contradiction|].
      destruct (definition_id_eq_dec def x); auto. destruct D; [inversion H; subst; contradiction|auto]. }
    rewrite V, (IH _ _ C). destruct (packed_dec p p); [|contradiction].
    assert (B : forallb (fun m => (N.of_nat (length (enum_bits m)) =? width p)%N &&
      resolvesb symbol_id_eq_dec (symbol_table d) (enum_symbol m)) (items ms) = true).
    { apply forallb_forall. rewrite Forall_forall in M. intros m H. specialize (M m H).
      destruct M as [W [v R]]. apply andb_true_iff. split; [now apply N.eqb_eq|].
      unfold resolvesb. induction (symbol_table d) as [|[x y] xs IH']; simpl in *; [contradiction|].
      destruct (symbol_id_eq_dec (enum_symbol m) x); auto. destruct R; [inversion H0; subst; contradiction|auto]. }
    now rewrite B.
  - destruct H as [D C].
    assert (V : resolvesb definition_id_eq_dec (definition_table d) def = true).
    { unfold resolvesb. destruct D as [v D].
      induction (definition_table d) as [|[x y] xs IH']; simpl in *; [contradiction|].
      destruct (definition_id_eq_dec def x); auto. destruct D; [inversion H; subst; contradiction|auto]. }
    now rewrite V, (IH _ _ C).
Qed.

Lemma layout_unique h k i l q : HasLayout d h i l -> HasLayout d k i q -> l = q.
Proof.
  intros H K. pose proof (layout_mono h (h+k) i l ltac:(lia) H) as A.
  pose proof (layout_mono k (h+k) i q ltac:(lia) K) as B.
  apply layout_complete in A, B. congruence.
Qed.

Lemma layout_least h i l : HasLayout d h i l ->
  exists k, (k <= h)%nat /\ HasLayout d k i l /\
    forall j q, (j < k)%nat -> ~ HasLayout d j i q.
Proof.
  induction h as [|h IH]; intro H; [contradiction|].
  destruct (layoutOf d h i) as [q|] eqn:E.
  - apply layoutOf_sound in E. pose proof (layout_unique _ _ _ _ _ H E); subst q.
    destruct (IH E) as [k [B [K M]]]. exists k; repeat split; auto; lia.
  - exists (S h). repeat split; auto.
    intros j q B K. apply (layout_mono j h) in K; [|lia].
    apply layout_complete in K. congruence.
Qed.

(* Every strict sublayout has a smaller least height. Thus removing the
   current ID from the allowed rows is valid simultaneously for all children. *)
Lemma layout_finite n : forall (allowed : list TypeId), length allowed = n ->
  forall h i l,
  (forall k j q, (k <= h)%nat -> HasLayout d k j q -> In j allowed) ->
  HasLayout d h i l -> HasLayout d n i l.
Proof.
  induction n as [|n IH]; intros allowed Len h i l Allowed H.
  - specialize (Allowed _ _ _ (Nat.le_refl _) H). destruct allowed; simpl in *; [contradiction|discriminate].
  - destruct (layout_least _ _ _ H) as [k [B [K Min]]].
    assert (Mem : In i allowed) by (eapply Allowed; eauto).
    destruct (in_split _ _ Mem) as [before [after E]]. subst allowed.
    destruct k as [|k]; [contradiction|].
    assert (Next : forall j q, HasLayout d k j q -> HasLayout d n j q).
    { intros j q C. eapply IH with (allowed := before ++ after) (h := k); [rewrite !length_app in *; simpl in Len; lia| |exact C].
      intros a x y A X. assert (M : In x (before ++ i :: after)).
      { apply (Allowed a x y); [lia|exact X]. }
      assert (NE : x <> i) by (intro E; subst x; eapply (Min a y); eauto; lia).
      apply in_app_iff. apply in_app_iff in M. simpl in M. intuition congruence. }
    now apply (layout_step k n i l Next).
Qed.

Lemma layout_table_bound h i l : HasLayout d h i l ->
  HasLayout d (length (type_table d)) i l.
Proof.
  intro H. eapply layout_finite with (allowed := map fst (type_table d)); [now rewrite length_map| |exact H].
  intros k j q B K. destruct k; [contradiction|]. destruct K as [e [E _]].
  exact (in_map fst _ (j,e) E).
Qed.
End LayoutBounds.

Theorem shape_complete d t l : WF d -> AtLayout d t l -> shapeOf d t = Some l.
Proof.
  intros [[TU [FU _]] _] [h H]. unfold shapeOf.
  apply (layout_complete d TU FU). eapply (layout_table_bound d TU FU); exact H.
Qed.

Lemma layout_row d : UniqueKeys (type_table d) -> forall h i l e,
  HasLayout d h i l -> In (i,e) (type_table d) ->
  exists k, HasLayout d (S k) i l /\
    match type_desc e with
    | TyIntegral a => l = Packed (atomic_packed a)
    | TyPackedArray r j p => exists q, HasLayout d k j (Packed q) /\
        shape p = (extent r * width q, declared_state q)%N /\ l = Packed p
    | TyUnpackedArray r j => exists el, HasLayout d k j el /\ l = Unpacked r el
    | TyPackedStruct def fs p => Fields d (HasLayout d k) i 0 (items fs) (shape p) /\ l = Packed p
    | TyEnum def j p ms => HasLayout d k j (Packed p) /\ l = Packed p
    | TyAlias def j => HasLayout d k j l
    end.
Proof.
  intros U [|h] i l e H E; [contradiction|]. exists h. split; [exact H|].
  destruct H as [e' [E' H]].
  apply (lookup_spec type_id_eq_dec _ _ _ U) in E, E'.
  assert (e'=e) by congruence. subst e'. destruct (type_desc e); intuition eauto.
Qed.

Lemma underlying_layout d : UniqueKeys (type_table d) -> forall i k ty,
  Underlying d i k ty -> forall h l, HasLayout d h i l ->
  exists a e, HasLayout d a k l /\ In (k,e) (type_table d) /\ type_desc e = ty.
Proof.
  intros U i k ty H. induction H; intros h l L.
  - exists h,e; auto.
  - destruct (layout_row d U _ _ _ _ L H) as [a [_ C]]. rewrite H0 in C.
    now apply (IHUnderlying a l C).
Qed.

Lemma implicit_extent p :
  extent (Build_DeclRange (Z.pos (packed_width p)-1) 0) = width p.
Proof.
  unfold extent, width; cbn [range_left range_right].
  pose proof (Pos2Z.is_pos (packed_width p)).
  rewrite Z.sub_0_r, Zabs2N.abs_N_nonneg by lia.
  apply N2Z.inj. rewrite N2Z.inj_succ, Z2N.id by lia.
  change (Z.succ (Z.pos (packed_width p) - 1) = Z.pos (packed_width p))%Z. lia.
Qed.

Theorem dimension_bound d t p r stride : WF d -> AtLayout d t (Packed p) ->
  dimension d (List.length (type_table d)) t = Some (r,stride) ->
  (extent r * N.pos stride = width p)%N.
Proof.
  intros W [h H]. destruct W as [[TU [FU _]] _].
  generalize (length (type_table d)) as fuel. intro fuel. revert t p h H r stride.
  induction fuel as [|fuel IH]; intros t p h H r stride D; [discriminate|].
  cbn [dimension] in D. destruct (resolve d t) as [[k ty]|] eqn:R; [|discriminate].
  apply underlying_sound in R.
  destruct (underlying_layout d TU _ _ _ R _ _ H) as [a [e [L [E T]]]].
  destruct (layout_row d TU _ _ _ _ L E) as [b [_ C]]. rewrite T in C.
  destruct ty as [atom|ar j q|ar j|def fs q|def j q ms|def j]; try discriminate.
  - inversion D; subst. simpl in C. inversion C; subst p.
    change (extent (Build_DeclRange (Z.pos (packed_width (atomic_packed atom))-1) 0) * 1 = width (atomic_packed atom))%N.
    rewrite implicit_extent. apply N.mul_1_r.
  - destruct C as [v [V [S Eq]]]. inversion Eq; subst q.
    destruct (packedAtb d j) as [u|] eqn:U; [|discriminate]. inversion D; subst ar stride.
    apply packedAtb_sound in U. destruct U as [c U].
    assert (v=u) by (pose proof (layout_unique d TU FU _ _ _ _ _ V U); congruence).
    subst u. unfold shape in S. inversion S. symmetry. exact H1.
  - destruct C as [_ Eq]. inversion Eq; subst q. inversion D; subst.
    change (extent (Build_DeclRange (Z.pos (packed_width p)-1) 0) * 1 = width p)%N.
    rewrite implicit_extent. apply N.mul_1_r.
  - destruct C as [V Eq]. inversion Eq; subst q. eapply IH; eauto.
Qed.

Lemma fields_member_bound d (TU : UniqueKeys (type_table d))
    (FU : UniqueKeys (field_table d)) h owner ids index total fi f p a :
  Fields d (HasLayout d h) owner index ids total -> In fi ids ->
  In (fi,f) (field_table d) -> HasLayout d a (field_type f) (Packed p) ->
  (packed_lsb_offset f + width p <= fst total)%N.
Proof.
  revert index total. induction ids as [|i ids IH]; intros index total F M Row L; [contradiction|].
  cbn [Fields] in F. destruct F as [g [q [w [s [G [O [I [Off [Q [Rest Eq]]]]]]]]]].
  subst total. cbn [fst]. destruct M as [Eq|M].
  - subst i. apply (lookup_spec field_id_eq_dec _ _ _ FU) in Row, G.
    assert (f=g) by congruence. subst g.
    assert (p=q) by (pose proof (layout_unique d TU FU _ _ _ _ _ L Q); congruence).
    subst q. rewrite Off. lia.
  - specialize (IH _ _ Rest M Row L). cbn in IH. lia.
Qed.

Theorem member_bound d t q fi p off n :
  WF d -> AtLayout d t (Packed q) -> MemberOK d t fi p ->
  locateField d fi = Done (Lanes off n) ->
  n = packed_width p /\ (0 <= off /\ off + Z.pos n <= Z.pos (packed_width q))%Z.
Proof.
  intros [[TU [FU _]] _] [h H] [k [def [fs [u [U [M [f [F [O [a P]]]]]]]]]] D.
  destruct (underlying_layout d TU _ _ _ U _ _ H) as [b [e [L [E T]]]].
  destruct (layout_row d TU _ _ _ _ L E) as [c [_ C]]. rewrite T in C.
  destruct C as [Fields Eq]. inversion Eq; subst u.
  pose proof (fields_member_bound d TU FU _ _ _ _ _ _ _ _ _ Fields M F P) as Bound.
  unfold locateField in D. rewrite (proj2 (lookup_spec field_id_eq_dec _ _ _ FU) F) in D.
  cbn [require next] in D.
  destruct (packedAtb d (field_type f)) as [v|] eqn:V; [|discriminate].
  cbn [require next] in D. inversion D; subst off n.
  apply packedAtb_sound in V. destruct V as [vheight V].
  assert (v=p) by (pose proof (layout_unique d TU FU _ _ _ _ _ V P); congruence).
  subst v. split; [reflexivity|]. split; [apply N2Z.is_nonneg|].
  apply N2Z.inj_le in Bound. rewrite N2Z.inj_add in Bound. exact Bound.
Qed.
