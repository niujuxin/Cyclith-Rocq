From Stdlib Require Import Lia.
Require Import Cyclith.Check.Core.CoreWF.
From Cyclith.Check.Core Require Import Packed Aggregate.
From Cyclith.Activation.Exec Require Import Operands Region Invoke.
From Cyclith.Activation.Spec Require Import Address Operators.
From Cyclith.Activation.Masked Require Import Storage Eval.
Require Import Cyclith.Activation.Proofs.RegionLaws.
Require Import Cyclith.Activation.Proofs.Operands.

(* The static indexed element can be narrower than the runtime stride:
   an enum whose base is a packed array still selects a single bit statically. *)
Lemma select_underlying_agrees d i k ty :
  UniqueKeys (type_table d) -> Underlying d i k ty ->
  (forall def j, ty <> TyAlias def j) ->
  forall fuel k' ty', underlying d fuel i = Some (k',ty') ->
  k = k' /\ ty = ty'.
Proof.
  intros U H. induction H as [i e E|i e def j k ty E T H IH]; intro NA;
    intros [|fuel] k' ty' A; [discriminate| |discriminate|].
  - cbn [underlying] in A.
    apply (lookup_spec type_id_eq_dec _ _ _ U) in E. rewrite E in A.
    destruct (type_desc e); try (injection A; intros; subst; auto).
    exfalso. eapply NA; reflexivity.
  - cbn [underlying] in A.
    apply (lookup_spec type_id_eq_dec _ _ _ U) in E. rewrite E,T in A.
    eauto.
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
  intros U [k [ty [H E]]] D.
  assert (NA : forall def j, ty <> TyAlias def j).
  { intros def j T. subst ty. destruct E as [E _]. discriminate. }
  destruct (List.length (type_table d)) as [|fuel] eqn:F; [discriminate|].
  cbn [dimension] in D.
  unfold resolve in D.
  destruct (underlying d (List.length (type_table d)) t) as [[k' ty']|] eqn:R;
    [|discriminate].
  destruct (select_underlying_agrees d t k ty U H NA _ _ _ R) as [<- <-].
  destruct ty as [a|rg j p|rg j|def fs p|def j p ms|def j];
    cbn [selectable] in E; try (destruct E as [E _]; discriminate).
  - destruct E as [_ ->]. cbn [bitInfo width].
    injection D as _ <-. reflexivity.
  - destruct E as [p' [[h L] ->]].
    destruct (packedAtb d j) as [p''|] eqn:P; [|discriminate].
    cbn in D. injection D as <- <-.
    apply packedAtb_sound in P. destruct P as [h' L'].
    pose proof (unique_layout d h h' j (Packed p') (Packed p'') U L L') as Q.
    injection Q as <-. unfold adjusted.
    destruct (type_id_eq_dec t k); [destruct (packed_sign q)|]; reflexivity.
  - destruct E as [_ ->]. cbn [bitInfo width]. injection D as _ <-. reflexivity.
  - destruct E as [_ ->]. change (1 <= N.pos stride)%N. lia.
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
