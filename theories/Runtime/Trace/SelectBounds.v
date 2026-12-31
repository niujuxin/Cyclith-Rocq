From Stdlib Require Import Lia.
Require Import Cyclith.Check.Core.CoreWF.
From Cyclith.Check.Core Require Import Packed Aggregate.
From Cyclith.Activation.Exec Require Import Operands Region Invoke.
From Cyclith.Activation.Spec Require Import Address Operators.
From Cyclith.Activation.Masked Require Import Storage Eval.
Require Import Cyclith.Activation.Proofs.RegionLaws.
Require Import Cyclith.Activation.Proofs.Operands.

(* Both static PackedTarget and runtime dimension strip TyAlias and TyEnum
   before inspecting the underlying packed shape. *)
Lemma select_packedTarget_underlying d viaEnum i k ty :
  UniqueKeys (type_table d) -> PackedTarget d viaEnum i k ty ->
  forall fuel k' ty', underlying d fuel i = Some (k',ty') ->
  (k = k' /\ ty = ty') \/
  (exists def j p ms via', ty' = TyEnum def j p ms /\ PackedTarget d via' j k ty).
Proof.
  intros U H. induction H as [i e E NA NE|v i e def j k ty E T H IH|v i e def j p ms k ty E T H IH];
    intros [|fuel] k' ty' A; [discriminate| |discriminate| |discriminate|].
  - cbn [underlying] in A.
    apply (lookup_spec type_id_eq_dec _ _ _ U) in E. rewrite E in A.
    destruct (type_desc e) eqn:TD; try (injection A; intros; subst; left; auto).
    exfalso. eapply NA; reflexivity.
  - cbn [underlying] in A.
    apply (lookup_spec type_id_eq_dec _ _ _ U) in E. rewrite E,T in A.
    eauto.
  - cbn [underlying] in A.
    apply (lookup_spec type_id_eq_dec _ _ _ U) in E. rewrite E,T in A.
    injection A as <- <-. right. exists def, j, p, ms, v. split; [reflexivity|exact H].
Qed.

Lemma packedTarget_not_alias_enum d viaEnum i k ty :
  PackedTarget d viaEnum i k ty ->
  (forall def j, ty <> TyAlias def j) /\ (forall def j p ms, ty <> TyEnum def j p ms).
Proof. induction 1; auto. Qed.

Lemma select_packedTarget_dimension d fuel viaEnum t k ty r stride :
  UniqueKeys (type_table d) -> PackedTarget d viaEnum t k ty ->
  dimension d fuel t = Some (r,stride) ->
  match ty with
  | TyIntegral _ | TyPackedStruct _ _ _ => stride = 1%positive
  | TyPackedArray _ j _ => exists p'', packedAtb d j = Some p'' /\ stride = packed_width p''
  | _ => False end.
Proof.
  intros U. revert viaEnum t. induction fuel as [|n IH]; intros viaEnum t H D; [discriminate|].
  cbn [dimension] in D. unfold resolve in D.
  destruct (underlying d (List.length (type_table d)) t) as [[k' ty']|] eqn:R; [|discriminate].
  destruct (select_packedTarget_underlying d viaEnum t k ty U H _ _ _ R)
    as [[<- <-]|[def [j [p [ms [via' [-> H']]]]]]].
  - destruct (packedTarget_not_alias_enum _ _ _ _ _ H) as [NA NE].
    destruct ty as [a|rg j p|rg j|def fs p|def j p ms|def j]; try discriminate.
    + injection D as _ <-. reflexivity.
    + destruct (packedAtb d j) as [p''|] eqn:P; [|discriminate].
      cbn in D. injection D as _ <-. exists p''. auto.
    + injection D as _ <-. reflexivity.
    + exfalso. eapply NE; reflexivity.
  - exact (IH via' j H' D).
Qed.

Lemma select_window_shape d owner run env s w :
  runWindow d owner run env s = Done w ->
  match s,w with
  | ElementIndex _, Single _ => True
  | FixedPart r, Fixed f => f = r
  | IndexedPartUp _ n, Interval a b
  | IndexedPartDown _ n, Interval a b => (b-a = Z.pos n-1)%Z
  | _,_ => False end.
Proof.
  destruct s; cbn [runWindow]; intro H.
  - apply next_done in H. destruct H as [pa [_ H]].
    apply next_done in H. destruct H as [v [_ H]].
    apply next_done in H. destruct H as [z [_ H]]. inversion H; auto.
  - inversion H; reflexivity.
  - apply next_done in H. destruct H as [pa [_ H]].
    apply next_done in H. destruct H as [v [_ H]].
    apply next_done in H. destruct H as [z [_ H]]. unfold upward in H. inversion H; subst.
    change (z + Z.pos width - 1 - z = Z.pos width - 1)%Z. lia.
  - apply next_done in H. destruct H as [pa [_ H]].
    apply next_done in H. destruct H as [v [_ H]].
    apply next_done in H. destruct H as [z [_ H]]. unfold downward in H. inversion H; subst.
    change (z - (z - Z.pos width + 1) = Z.pos width - 1)%Z. lia.
Qed.

Lemma select_element_stride d t q el r stride :
  UniqueKeys (type_table d) -> Element d t q el ->
  dimension d (List.length (type_table d)) t = Some (r,stride) ->
  (width el <= N.pos stride)%N.
Proof.
  intros U [viaEnum [k [ty [H E]]]] D.
  pose proof (select_packedTarget_dimension d _ viaEnum t k ty r stride U H D) as S.
  destruct ty as [a|rg j p|rg j|def fs p|def j p ms|def j];
    cbn [selectable] in E; try contradiction; try (destruct E as [E _]; discriminate).
  - destruct E as [_ ->]. subst stride. cbn [bitInfo width]. reflexivity.
  - destruct E as [p' [[h L] ->]].
    destruct S as [p'' [P ->]].
    apply packedAtb_sound in P. destruct P as [h' L'].
    pose proof (unique_layout d h h' j (Packed p') (Packed p'') U L L') as Q.
    injection Q as <-. unfold adjusted.
    destruct viaEnum; [reflexivity|].
    destruct (type_id_eq_dec t k);
      [destruct (packed_sign q); [|destruct (stripsElementSign d j)]|]; reflexivity.
  - destruct E as [_ ->]. subst stride. cbn [bitInfo width]. reflexivity.
Qed.

Lemma select_bounds_count r w i j : Bounds r w i j ->
  match w with
  | Single _ => i = j
  | Fixed f => extent f = N.succ (j-i)
  | Interval a b => (Z.abs (b-a) + 1 = Z.of_N (N.succ (j-i)))%Z
  end.
Proof.
  unfold Bounds, endpoints, indexAt, extent.
  destruct w; destruct (Z.leb (range_left r) (range_right r)) eqn:R;
    cbn; intros [[IJ J] [A B]];
    try rewrite Z.leb_le in R; try rewrite Z.leb_gt in R;
    rewrite ?N2Z.inj_succ, ?N2Z.inj_sub by assumption;
    try lia.
  all: apply N2Z.inj; rewrite N2Z.inj_succ, N2Z.inj_sub by assumption;
    rewrite Zabs2N.id; cbn in A,B; subst; rewrite Z.abs_eq || rewrite Z.abs_neq; lia.
Qed.

Section SelectBounds.
Context (dimension_width : forall d t p r stride,
  WF d -> AtLayout d t (Packed p) ->
  dimension d (List.length (type_table d)) t = Some (r,stride) ->
  (extent r * N.pos stride = width p)%N).

Theorem select_bounds d t base s out owner run (env : PartialEnv) w u :
  WF d -> AtLayout d t base ->
  (match base,out with
   | Unpacked _ el,_ => ArrayResult el s out
   | Packed q,Packed p => SelectionOK d t q s p
   | _,_ => False end) ->
  runWindow d owner run env s = Done w ->
  locate d t base w = Done u ->
  match u,base,out with
  | Lanes i n,Packed q,Packed p =>
      (0 <= i /\ i + Z.pos n <= Z.pos (packed_width q) /\
       Z.pos (packed_width p) <= Z.pos n)%Z
  | ElementAt j,Unpacked r el,_ => (N.of_nat j < extent r)%N /\ out=el
  | ArrayPart j n,Unpacked r el,Unpacked r' el' =>
      (N.of_nat j + N.of_nat n <= extent r)%N /\
      extent r'=N.of_nat n /\ el'=el
  | _,_,_ => False end.
Proof.
  intros WF L S W A.
  pose proof (select_window_shape d owner run env s w W) as WS.
  apply region_exact in A.
  destruct base as [q|r el].
  - destruct out as [p|]; [|contradiction].
    destruct A as [r [stride [i [j [D [B ->]]]]]].
    pose proof (dimension_width d t q r stride WF L D) as DW.
    destruct S as [el [E [SN _]]].
    pose proof (select_element_stride d t q el r stride (proj1 (proj1 WF)) E D) as EW.
    pose proof (select_bounds_count r w i j B) as C.
    assert (PW : (width p <= N.succ (j-i) * N.pos stride)%N).
    { destruct s; destruct w; lazy beta iota zeta in WS; try contradiction;
        cbn [numeric selectionNumeric] in SN; injection SN as SN SG.
      - subst j. unfold width in *. rewrite SN, N.sub_diag. nia.
      - subst d0. rewrite <- C. nia.
      - rewrite N2Z.inj_succ, N2Z.inj_sub in C by (unfold Bounds in B; destruct (endpoints r (Interval z z0)); tauto).
        rewrite Z.abs_eq in C by lia.
        unfold Layout.width in *. rewrite SN.
        change (N.pos width * N.pos (packed_width el) <= N.succ (j-i) * N.pos stride)%N.
        assert (N.pos width = N.succ (j-i)) by
          (apply N2Z.inj; rewrite N2Z.inj_succ, N2Z.inj_sub by
            (unfold Bounds in B; destruct (endpoints r (Interval z z0)); tauto); cbn; lia).
        nia.
      - rewrite N2Z.inj_succ, N2Z.inj_sub in C by (unfold Bounds in B; destruct (endpoints r (Interval z z0)); tauto).
        rewrite Z.abs_eq in C by lia.
        unfold Layout.width in *. rewrite SN.
        change (N.pos width * N.pos (packed_width el) <= N.succ (j-i) * N.pos stride)%N.
        assert (N.pos width = N.succ (j-i)) by
          (apply N2Z.inj; rewrite N2Z.inj_succ, N2Z.inj_sub by
            (unfold Bounds in B; destruct (endpoints r (Interval z z0)); tauto); cbn; lia).
        nia. }
    unfold Bounds in B. destruct (endpoints r w) as [a b].
    destruct B as [[IJ J] _].
    cbn. rewrite Pos2Z.inj_mul.
    replace (Z.pos (N.succ_pos (j-i))) with (Z.of_N (N.succ (j-i))) by
      (rewrite <- N.succ_pos_spec; reflexivity).
    rewrite N2Z.inj_succ.
    rewrite (N2Z.inj_sub j i IJ).
    rewrite (N2Z.inj_sub (extent r - 1) j) by lia.
    rewrite (N2Z.inj_sub (extent r) 1) by lia.
    unfold width in DW,PW,EW.
    apply (f_equal Z.of_N) in DW.
    rewrite N2Z.inj_mul in DW. cbn in DW.
    apply N2Z.inj_le in PW.
    rewrite N2Z.inj_mul, N2Z.inj_succ, N2Z.inj_sub in PW by assumption.
    cbn in PW. repeat split; nia.
  - destruct A as [i [j [B ->]]].
    pose proof (select_bounds_count r w i j B) as C.
    assert (IJ : (i <= j < extent r)%N).
    { unfold Bounds in B. destruct (endpoints r w); tauto. }
    destruct s; destruct w; lazy beta iota zeta in WS; try contradiction;
      cbn [ArrayResult sliceCount] in S; try subst.
    + cbn. rewrite N2Nat.id. split; [lia|reflexivity].
    + destruct S as [r' [-> E]]. lazy beta iota zeta.
      rewrite Nat2N.inj_succ, !N2Nat.id. repeat split; nia.
    + destruct S as [r' [-> E]]. lazy beta iota zeta.
      rewrite Nat2N.inj_succ, !N2Nat.id.
      rewrite N2Z.inj_succ, N2Z.inj_sub in C by lia.
      rewrite Z.abs_eq in C by lia. repeat split; nia.
    + destruct S as [r' [-> E]]. lazy beta iota zeta.
      rewrite Nat2N.inj_succ, !N2Nat.id.
      rewrite N2Z.inj_succ, N2Z.inj_sub in C by lia.
      rewrite Z.abs_eq in C by lia. repeat split; nia.
Qed.
End SelectBounds.
