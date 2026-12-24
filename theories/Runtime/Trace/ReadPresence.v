From Stdlib Require Import List Lia.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Check.Access.
Require Import Cyclith.Check.Drivers.
From Cyclith.Activation.Exec Require Import HMap Value Operands Address Eval Statement.
From Cyclith.Activation.Spec Require Import Storage Address.
Require Import Cyclith.Activation.Spec.Rules.
Require Import Cyclith.Activation.Proofs.Eval.
Require Import Cyclith.Activation.Proofs.Operands.
Require Import Cyclith.Runtime.Trace.DriverRegions.
Require Import Cyclith.Runtime.Trace.LayoutBounds.
Require Import Cyclith.Runtime.Trace.SelectBounds.
Require Import Cyclith.Runtime.Trace.TraceSites.
Import ListNotations.

(* These properties concern the static probe only, not constancy of a
   selector during execution. An unsuccessful probe freezes its old span. *)
Definition ReadSpan d s := exists decl l,
  table_lookup symbol_id_eq_dec (storage s) (symbol_table d) = Some decl /\
  shapeOf d (symbol_type decl) = Some l /\
  (low s < high s <= sizeOf l)%N.

Definition ReadFocus d a l :=
  Forall (ReadSpan d) (operands a) /\
  match baseSpan a with
  | None => True
  | Some s => ReadSpan d s /\
      (frozen a = false -> (low s + sizeOf l <= high s)%N)
  end.

Lemma sizeOf_positive l : (0 < sizeOf l)%N.
Proof.
  induction l as [p|r el IH].
  - change (0 < N.pos (packed_width p))%N. lia.
  - change (0 < extent r * sizeOf el)%N. unfold extent. nia.
Qed.

Lemma read_focus_values d a l : ReadFocus d a l -> Forall (ReadSpan d) (values a).
Proof.
  destruct a as [[s|] f args]; cbn [ReadFocus values baseSpan operands];
    intros [A B]; [constructor; [exact (proj1 B)|exact A]|exact A].
Qed.

Lemma read_plain d xs l : Forall (ReadSpan d) xs -> ReadFocus d (plain xs) l.
Proof. intro H. split; [exact H|exact I]. Qed.

Lemma narrow_read_focus d a base out more probe :
  ReadFocus d a base -> Forall (ReadSpan d) more ->
  (forall u, probe tt = Done u ->
    match u,base,out with
    | Lanes i n,Packed q,Packed p =>
        (0 <= i /\ i + Z.pos n <= Z.pos (packed_width q) /\
         Z.pos (packed_width p) <= Z.pos n)%Z
    | ElementAt j,Unpacked r el,_ => (N.of_nat j < extent r)%N /\ out = el
    | ArrayPart j n,Unpacked r el,Unpacked r' el' =>
        (N.of_nat j + N.of_nat n <= extent r)%N /\
        extent r' = N.of_nat n /\ el' = el
    | _,_,_ => False end) ->
  ReadFocus d (narrow a (Some base) more probe) out.
Proof.
  destruct a as [[s|] f args]; intros [A B] M P;
    cbn [ReadFocus narrow baseSpan operands frozen] in *;
    try solve [split; [now apply Forall_app|exact I]].
  destruct B as [S C]. destruct f.
  - split; [now apply Forall_app|]. split; [exact S|discriminate].
  - specialize (C eq_refl).
    destruct (probe tt) as [u| | | |] eqn:U;
      try solve [split; [now apply Forall_app|]; split; [exact S|discriminate]].
    specialize (P u eq_refl).
    destruct S as [decl [root [D [L B]]]].
    destruct base as [q|r el], u as [i n|j|j n]; try contradiction.
    + destruct out as [p|]; [|contradiction]. destruct P as [I [J K]].
      assert (O : (Z.to_N i + N.pos n <= sizeOf (Packed q))%N).
      { apply N2Z.inj_le. rewrite N2Z.inj_add, Z2N.id by lia. exact J. }
      assert (W : (sizeOf (Packed p) <= N.pos n)%N) by (apply N2Z.inj_le; exact K).
      split; [now apply Forall_app|]. split.
      * exists decl,root. split; [exact D|]. split; [exact L|]. cbn [low high storage]. lia.
      * cbn [low high]. intros _. lia.
    + destruct P as [J ->].
      pose proof (sizeOf_positive el) as Pos.
      change (low s + extent r * sizeOf el <= high s)%N in C.
      split; [now apply Forall_app|]. split.
      * exists decl,root. split; [exact D|]. split; [exact L|]. cbn [low high storage]. nia.
      * cbn [low high]. intros _. lia.
    + destruct out as [|r' el']; [contradiction|]. destruct P as [J [E ->]].
      pose proof (sizeOf_positive el) as Pos.
      pose proof (sizeOf_positive (Unpacked r' el)) as Out.
      change (0 < extent r' * sizeOf el)%N in Out. rewrite E in Out.
      change (low s + extent r * sizeOf el <= high s)%N in C.
      split; [now apply Forall_app|]. split.
      * exists decl,root. split; [exact D|]. split; [exact L|]. cbn [low high storage]. nia.
      * cbn [low high sizeOf]. rewrite E. intros _. lia.
Qed.

Lemma select_read_focus d a t base out s more :
  WF d -> AtLayout d t base ->
  (match base,out with
   | Packed q,Packed p => SelectionOK d t q s p
   | Unpacked _ el,_ => ArrayResult el s out
   | _,_ => False end) ->
  ReadFocus d a base -> Forall (ReadSpan d) more ->
  ReadFocus d (selectAccess d a t s more) out.
Proof.
  intros W L S A M. unfold selectAccess.
  rewrite (shape_complete d t base W L).
  apply (narrow_read_focus d a base out more); auto.
  intros u H. apply next_done in H. destruct H as [layout [E H]].
  inversion E; subst layout. apply next_done in H. destruct H as [win [R H]].
  exact (select_bounds dimension_bound d t base s out _ _ _ win u W L S R H).
Qed.

Lemma member_read_focus d a t q fi p :
  WF d -> AtLayout d t (Packed q) -> MemberOK d t fi p ->
  ReadFocus d a (Packed q) ->
  ReadFocus d (narrow a None [] (fun _ => locateField d fi)) (Packed p).
Proof.
  intros W L M A.
  assert (Shape : forall u, locateField d fi = Done u -> exists off n, u = Lanes off n).
  { intros u H. unfold locateField in H.
    apply next_done in H. destruct H as [f [_ H]].
    apply next_done in H. destruct H as [v [_ H]]. inversion H; eauto. }
  assert (Eq : narrow a None [] (fun _ => locateField d fi) =
      narrow a (Some (Packed q)) [] (fun _ => locateField d fi)).
  { destruct a as [[s|] f args]; cbn [narrow]; auto. }
  rewrite Eq. apply (narrow_read_focus d a (Packed q) (Packed p)); [exact A|constructor|].
    intros u H. destruct (Shape u H) as [off [n ->]].
    destruct (member_bound d t q fi p off n W L M H) as [-> [B C]].
    repeat split; try assumption; lia.
Qed.

Lemma whole_read_focus d ann i l :
  WF d -> WFExpr d (ERead ann i) l ->
  ReadFocus d (access d (ERead ann i)) l.
Proof.
  intros W [T [decl [D L]]].
  apply (lookup_spec symbol_id_eq_dec _ _ _ (proj1 (proj2 (proj2 (proj1 W)))) ) in D.
  cbn [access ReadFocus operands baseSpan frozen]. split; [constructor|].
  unfold whole, bitsIn. change (exprType (ERead ann i)) with (result_type ann) in T.
  rewrite (shape_complete d _ _ W T).
  split.
  - exists decl,l. split; [exact D|]. split; [now apply shape_complete|].
    cbn [low high]. pose proof (sizeOf_positive l). lia.
  - cbn [low high]. lia.
Qed.

Theorem access_read_focus d (W : WF d) e l :
  WFExpr d e l -> ReadFocus d (access d e) l.
Proof.
  revert l. induction e as [a c|a i|a cv x IH|a op x IH|a op x X y Y|a c C x X y Y|
    a xs IH|a n x IH|a x IH sel IS|a x IH fi|a fn xs IX|a op x IH|a form pl xs IX|
    |x X xs XS|x X|r|x X n|x X n] using Expr_mut with
    (P0 := fun xs => (WFArgs d xs -> Forall (ReadSpan d) (argumentReads d xs)) /\
      (forall w, SeqWidth d xs w -> Forall (ReadSpan d) (argumentReads d xs)))
    (P1 := fun s => IndexOK d s -> Forall (ReadSpan d) (selectionReads d s)).
  14: { cbn [argumentReads]. split; intros; constructor. }
  14: { cbn [WFArgs SeqWidth argumentReads]. split.
    - intros [[l L] R]. apply Forall_app. split; [eapply read_focus_values; eauto|now apply XS].
    - intros w [q [n [L [R E]]]]. apply Forall_app. split;
        [eapply read_focus_values; eauto|eapply (proj2 XS); eauto]. }
  15: { cbn [IndexOK selectionReads]. intros; constructor. }
  14-16: cbn [IndexOK selectionReads]; intros [q Q]; eapply read_focus_values; eauto.
  all: intros l H.
  - apply read_plain. constructor.
  - now apply whole_read_focus.
  - destruct l as [p|]; cbn [WFExpr] in H; destruct H as [T H]; [|contradiction].
    destruct H as [_ [_ [_ [q Q]]]]. apply read_plain. eapply read_focus_values; eauto.
  - destruct l as [p|]; cbn [WFExpr] in H; destruct H as [T H]; [|contradiction].
    destruct H as [q [Q _]]. apply read_plain. eapply read_focus_values; eauto.
  - destruct l as [p|]; cbn [WFExpr] in H; destruct H as [T H]; [|contradiction].
    destruct H as [q [r [Q [R _]]]]. apply read_plain. apply Forall_app. split;
      eapply read_focus_values; eauto.
  - destruct l as [p|]; cbn [WFExpr] in H; destruct H as [T H]; [|contradiction].
    destruct H as [b [q [r [B [Q [R _]]]]]]. apply read_plain.
    apply Forall_app. split.
    + eapply read_focus_values; eauto.
    + apply Forall_app. split; eapply read_focus_values; eauto.
  - destruct l as [p|]; cbn [WFExpr] in H; destruct H as [T H]; [|contradiction].
    destruct H as [w [S _]]. apply read_plain. eapply (proj2 IH); eauto.
  - destruct l as [p|]; cbn [WFExpr] in H; destruct H as [T H]; [|contradiction].
    destruct H as [q [Q _]]. apply read_plain. eapply read_focus_values; eauto.
  - cbn [WFExpr] in H. destruct H as [T [I [base [B S]]]].
    assert (BL : AtLayout d (exprType x) base) by (destruct x; exact (proj1 B)).
    cbn [access]. eapply select_read_focus; [exact W|exact BL|exact S|now apply IH|now apply IS].
  - destruct l as [p|]; cbn [WFExpr] in H; destruct H as [T H]; [|contradiction].
    destruct H as [[q Q] M].
    assert (QL : AtLayout d (exprType x) (Packed q)) by (destruct x; exact (proj1 Q)).
    cbn [access]. eapply member_read_focus;
      [exact W|exact QL|exact M|now apply IH].
  - destruct H as [_ [_ A]]. apply read_plain. now apply IX.
  - destruct l as [p|]; cbn [WFExpr] in H; destruct H as [T H]; [|contradiction].
    destruct H as [q [Q _]]. apply read_plain. eapply read_focus_values; eauto.
  - destruct H as [_ [_ A]]. apply read_plain. now apply IX.
Qed.

Corollary reads_read_span d e l : WF d -> WFExpr d e l ->
  Forall (ReadSpan d) (reads d e).
Proof. intros W E. eapply read_focus_values. exact (access_read_focus d W e l E). Qed.

(* Every linear coordinate has a declaration-order path and a packed bit.
   This is independent of whether a value is currently bound to the slot. *)
Lemma laneOffset_complete l n : (0 <= n < Z.of_N (sizeOf l))%Z ->
  exists path bit, laneOffset l path bit = Some n.
Proof.
  revert n. induction l as [p|r el IH]; intros n B.
  - exists [],n. cbn [laneOffset].
    assert (A : (0 <=? n)%Z && (n <? Z.pos (packed_width p))%Z = true).
    { apply andb_true_iff. rewrite Z.leb_le, Z.ltb_lt. exact B. }
    now rewrite A.
  - pose proof (sizeOf_positive el) as P.
    set (w := Z.of_N (sizeOf el)).
    assert (WP : (0 < w)%Z) by (unfold w; lia).
    destruct (IH (n mod w)%Z (Z.mod_pos_bound n w WP)) as [path [bit C]].
    exists (Z.to_nat (n / w) :: path),bit.
    cbn [laneOffset].
    assert (J : (N.of_nat (Z.to_nat (n / w)) < extent r)%N).
    { apply N2Z.inj_lt.
      replace (Z.of_N (N.of_nat (Z.to_nat (n / w)))) with (n / w)%Z by
        (pose proof (Z.div_pos n w ltac:(lia) ltac:(lia)); lia).
      apply Z.div_lt_upper_bound; [exact WP|].
      change (0 <= n < Z.of_N (extent r * sizeOf el))%Z in B.
      rewrite N2Z.inj_mul in B. unfold w. lia. }
    apply N.ltb_lt in J. rewrite J,C. cbn.
    rewrite Z2Nat.id by (apply Z.div_pos; lia).
    f_equal. unfold w in *. pose proof (Z.div_mod n (Z.of_N (sizeOf el)) ltac:(lia)). nia.
Qed.

Theorem read_span_lane d s : ReadSpan d s -> exists a bit, SpanLane d s a bit.
Proof.
  intros [decl [l [D [L [B H]]]]].
  destruct (laneOffset_complete l (Z.of_N (low s))) as [path [bit C]]; [split; lia|].
  exists {| slot := InstanceSlot (storage s); positions := path |},bit.
  split; [reflexivity|]. exists (Z.of_N (low s)). split.
  - unfold laneCoordinate. cbn [slot positions]. now rewrite D,L.
  - split; lia.
Qed.

Lemma narrow_operands a l more probe : operands (narrow a l more probe) = operands a ++ more.
Proof.
  destruct a as [[s|] f args]; unfold narrow; cbn [operands baseSpan frozen]; auto.
  destruct f; auto. destruct (probe tt) as [u| | | |]; auto.
  destruct u; destruct l as [[pk|rg el]|]; reflexivity.
Qed.

Lemma indices_read_span d (W : WF d) target l : WFExpr d (targetView target) l ->
  Forall (ReadSpan d) (indices d target).
Proof.
  unfold indices. revert l.
  induction target as [a i|a x IH s|a x IH fi|a xs IX| |x X xs XS]
    using LValue_mut with (P0 := fun xs => forall w, SeqWidth d (targetViews xs) w ->
      Forall (ReadSpan d) (flat_map operands (targetList d xs))).
  - intros l H. cbn [targets flat_map operands]. constructor.
  - intros l H. cbn [targetView WFExpr] in H.
    destruct H as [_ [I [base [B S]]]].
    cbn [targets].
    rewrite Forall_forall. intros t T. apply in_flat_map in T.
    destruct T as [result [F T]]. apply in_map_iff in F.
    destruct F as [focus [<- F]]. unfold selectAccess in T.
    rewrite narrow_operands in T. apply in_app_or in T. destruct T as [T|T].
    + pose proof (IH base B) as G. rewrite Forall_forall in G. apply G.
      apply in_flat_map. eauto.
    + destruct s; cbn [IndexOK selectionReads] in *; [|contradiction| |];
        destruct I as [p P];
        pose proof (reads_read_span d _ _ W P) as G;
        rewrite Forall_forall in G; exact (G t T).
  - intros l H. destruct l as [p|]; cbn [targetView WFExpr] in H;
      destruct H as [_ H]; [|contradiction]. destruct H as [[q Q] M].
    cbn [targets].
    rewrite Forall_forall. intros t T. apply in_flat_map in T.
    destruct T as [result [F T]]. apply in_map_iff in F.
    destruct F as [focus [<- F]]. rewrite narrow_operands, app_nil_r in T.
    pose proof (IH (Packed q) Q) as G. rewrite Forall_forall in G.
    apply G. apply in_flat_map. eauto.
  - intros l H. destruct l as [p|]; cbn [targetView WFExpr] in H;
      destruct H as [_ H]; [|contradiction]. destruct H as [w [S _]]. now apply (IX w).
  - intros w H. constructor.
  - intros w H. cbn [targetViews SeqWidth] in H.
    destruct H as [q [n [Q [R E]]]]. cbn [targetList]. rewrite flat_map_app.
    apply Forall_app. split; [exact (X _ Q)|exact (XS _ R)].
Qed.

(* The Observe premise is deliberately separate: it can be discharged by
   the statement-site typing theorem without strengthening WFStmt. Store
   index expressions are handled here from the existing store-site theorem. *)
Theorem body_reads_read_span d owner scope p :
  WF d -> WFStmt d (InstanceOwner owner) scope (process_body p) ->
  (forall x, In (Observe x) (sites (process_body p)) -> exists l, WFExpr d x l) ->
  Forall (ReadSpan d) (bodyReads d p).
Proof.
  intros W S O. unfold bodyReads. rewrite Forall_forall.
  intros t T. apply in_flat_map in T. destruct T as [[x|kind target] [I T]].
  - destruct (O x I) as [l L]. pose proof (reads_read_span d x l W L) as G.
    rewrite Forall_forall in G. exact (G t T).
  - destruct (wf_store_site d (InstanceOwner owner) scope (process_body p) S kind target I)
      as [l [_ L]]. pose proof (indices_read_span d W target l L) as G.
    rewrite Forall_forall in G. exact (G t T).
Qed.

Theorem body_read_span_lane d owner scope p t :
  WF d -> WFStmt d (InstanceOwner owner) scope (process_body p) ->
  (forall x, In (Observe x) (sites (process_body p)) -> exists l, WFExpr d x l) ->
  In t (bodyReads d p) -> exists a bit, SpanLane d t a bit.
Proof.
  intros W S O T. apply read_span_lane.
  pose proof (body_reads_read_span d owner scope p W S O) as G.
  rewrite Forall_forall in G. exact (G t T).
Qed.

Definition LookupPresenceAgree (e f : Env) k :=
  (lookup e k = None <-> lookup f k = None).

(* A difference of root presence affects the entire slot. It is enough
   that X covers its valid lanes: a nonempty observed span supplies one
   such lane and hence contradicts static disjointness. Values of present
   bindings need not agree for this presence-only result. *)
Theorem observed_slot_presence_agree d owner scope p X e f t i :
  WF d -> WFStmt d (InstanceOwner owner) scope (process_body p) ->
  (forall x, In (Observe x) (sites (process_body p)) -> exists l, WFExpr d x l) ->
  In t (bodyReads d p) -> storage t = i ->
  Disjoint X (bodyReads d p) ->
  (~ LookupPresenceAgree e f (InstanceSlot i) ->
    forall a bit n, slot a = InstanceSlot i -> laneCoordinate d a bit = Some n ->
      exists s, In s X /\ SpanLane d s a bit) ->
  LookupPresenceAgree e f (InstanceSlot i).
Proof.
  intros W S O T E D Cover.
  assert (Impossible : ~ ~ LookupPresenceAgree e f (InstanceSlot i)).
  { intro N.
    destruct (body_read_span_lane d owner scope p t W S O T)
      as [a [bit Lane]].
    destruct Lane as [K [n [C B]]].
    destruct (Cover N a bit n ltac:(congruence) C) as [s [I A]].
    apply (D s t I T). eapply span_lane_overlap; [exact A|].
    split; [exact K|]. exists n. auto. }
  unfold LookupPresenceAgree in *.
  destruct (lookup e (InstanceSlot i)), (lookup f (InstanceSlot i));
    try (split; congruence); exfalso; apply Impossible; intro H;
    destruct H as [H J]; first [specialize (H eq_refl); discriminate|specialize (J eq_refl); discriminate].
Qed.
