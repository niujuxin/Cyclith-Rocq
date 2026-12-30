From Stdlib Require Import List Lia.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Runtime.Trace.DriverRegions.
Require Import Cyclith.Activation.Proofs.RegionLaws.
Require Import Cyclith.Activation.Spec.Address.
Require Import Cyclith.Activation.Spec.Deposit.
Require Import Cyclith.Activation.Spec.Storage.
Require Import Cyclith.Activation.Exec.Region.
Require Import Cyclith.Activation.Exec.Prepare.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Exec.Value.
Require Import Cyclith.Activation.Exec.SzBits.
Require Import Cyclith.Activation.Exec.Operands.
Import ListNotations.
Local Open Scope Z_scope.

(* The predicate P is fixed throughout the tree.  Each implication lifts
   only the particular child's conclusion, not its trace assumptions.
   In particular a Within address imposes no obligation on its parent. *)
Definition TraceCover (key : LeafAddr) (i : Z)
    (P : Address -> LeafAddr -> Z -> Prop) (a : Address) :=
  forall path lo width segment,
    Traces a path lo width segment -> Covers segment key i ->
    (exists off, laneOffset (addressLayout a) path
      (i - startBit segment + lo) = Some off) -> P a key i.

Fixpoint GoodAddress key i P (a : Address) : Prop :=
  TraceCover key i P a /\
  match a with
  | Joined _ aa => GoodAddresses key i P (P a key i) aa
  | _ => True
  end
with GoodAddresses key i P (conclusion : Prop) (aa : Addresses) : Prop :=
  match aa with
  | NoMore => True
  | More a tail => (GoodAddress key i P a /\ (P a key i -> conclusion)) /\
      GoodAddresses key i P conclusion tail
  end.

Lemma splitAt_region x ss top pieces p :
  SplitAt x ss top pieces -> In p pieces -> In (region p) ss.
Proof.
  revert top pieces. induction ss as [|s tail IH]; intros top pieces S M.
  - destruct S as [_ ->]. contradiction.
  - destruct S as [lo [y [rest [_ [_ [S ->]]]]]].
    destruct M as [<-|M]; [now left|right; eauto].
Qed.

Scheme cover_address_ind := Induction for Address Sort Prop
with cover_addresses_ind := Induction for Addresses Sort Prop.
Combined Scheme cover_mutind from cover_address_ind, cover_addresses_ind.

Lemma traces_width a path lo width s :
  Traces a path lo width s -> spanWidth s = width.
Proof.
  revert path lo. induction a as [l k|l a IH r|l aa];
    intros path lo T; cbn [Traces] in T.
  - subst s. reflexivity.
  - destruct r; eauto. destruct T as [j [rest [_ [_ T]]]]. eauto.
  - contradiction.
Qed.

Lemma segments_cover key i P :
  (forall a ss, GoodAddress key i P a -> Segments a ss ->
    forall s, In s ss -> Covers s key i -> P a key i) /\
  (forall aa conclusion ss, GoodAddresses key i P conclusion aa ->
    SegmentsAll aa ss -> forall s, In s ss -> Covers s key i -> conclusion).
Proof.
  apply (cover_mutind
    (fun a => forall ss, GoodAddress key i P a -> Segments a ss ->
      forall s, In s ss -> Covers s key i -> P a key i)
    (fun aa => forall conclusion ss, GoodAddresses key i P conclusion aa ->
      SegmentsAll aa ss -> forall s, In s ss -> Covers s key i -> conclusion)).
  - intros l k ss [G _] [packed [s [L [T ->]]]] t [<-|[]] C.
    apply (G [] 0 (packed_width packed) s T C).
    rewrite L. cbn [laneOffset].
    pose proof (traces_width _ _ _ _ _ T) as Width.
    destruct C as [_ B]. unfold bitLimit in B.
    rewrite Width in B.
    exists (i - startBit s + 0).
    assert (Low : (0 <=? i - startBit s + 0) = true) by (apply Z.leb_le; lia).
    assert (High : (i - startBit s + 0 <? Z.pos (packed_width packed)) = true)
      by (apply Z.ltb_lt; lia).
    now rewrite Low, High.
  - intros l a IH r ss [G _] [packed [s [L [T ->]]]] t [<-|[]] C.
    apply (G [] 0 (packed_width packed) s T C).
    rewrite L. cbn [laneOffset].
    pose proof (traces_width _ _ _ _ _ T) as Width.
    destruct C as [_ B]. unfold bitLimit in B.
    rewrite Width in B.
    exists (i - startBit s + 0).
    assert (Low : (0 <=? i - startBit s + 0) = true) by (apply Z.leb_le; lia).
    assert (High : (i - startBit s + 0 <? Z.pos (packed_width packed)) = true)
      by (apply Z.ltb_lt; lia).
    now rewrite Low, High.
  - intros l aa IH ss [_ G] S s M C. exact (IH _ ss G S s M C).
  - intros conclusion ss _ -> s [] .
  - intros a IH tail IT conclusion ss [[G Lift] GT]
      [hs [H [ts [T ->]]]] s M C.
    apply in_app_or in M. destruct M as [M|M].
    + apply Lift. exact (IH hs G H s M C).
    + exact (IT conclusion ts GT T s M C).
Qed.

(* Valid leaves of a fitted array carry coordinates in its own layout.
   The prefix is kept explicit because leaves appends declaration positions. *)
Lemma leaves_coordinate l v : ValueFits l v ->
  forall prefix path x, In (path,x) (leaves l prefix v) ->
  exists suffix, path = prefix ++ suffix /\
    forall j, 0 <= j < Z.pos (szWidth x) ->
      exists off, laneOffset l suffix j = Some off.
Proof.
  revert v. induction l as [packed|r el IH]; intros [x|vs] F prefix path y M;
    cbn [ValueFits] in F; try contradiction; cbn [leaves] in M.
  - destruct M as [E|[]]. inversion E; subst.
    exists []. rewrite app_nil_r. split; [reflexivity|].
    intros j B. exists j. cbn [laneOffset]. rewrite <- F.
    rewrite (proj2 (Z.leb_le _ _) (proj1 B)),
      (proj2 (Z.ltb_lt _ _) (proj2 B)). reflexivity.
  - destruct F as [Length Fits]. apply in_flat_map in M.
    destruct M as [n [N M]]. apply in_seq in N.
    destruct (nth_error vs n) as [v|] eqn:V; [|contradiction].
    assert (Fit : ValueFits el v).
    { rewrite Forall_forall in Fits. apply Fits. now apply nth_error_In in V. }
    destruct (IH v Fit (prefix ++ [n]) path y M) as [suffix [Path C]].
    exists (n :: suffix). split.
    + rewrite Path, <- app_assoc. reflexivity.
    + intros j B. destruct (C j B) as [off O].
      assert (Bound : (N.of_nat n <? extent r)%N = true)
        by (apply N.ltb_lt; lia).
      cbn [laneOffset]. rewrite Bound, O.
      eexists. reflexivity.
Qed.

Lemma arrayPiece_member a entries pieces p :
  Forall2 (ArrayPiece a) entries pieces -> In p pieces ->
  exists entry, In entry entries /\ ArrayPiece a entry p.
Proof.
  intros F. induction F as [|entry w entries ws A Rest IH]; intro M.
  - contradiction.
  - destruct M as [<-|M].
    + exists entry. split; [now left|exact A].
    + destruct (IH M) as [e [E R]]. exists e. split; [now right|exact R].
Qed.

Lemma goodAddress_trace key i P a :
  GoodAddress key i P a -> TraceCover key i P a.
Proof. destruct a; exact (@proj1 _ _). Qed.

Theorem placement_cover key i P a v pieces p :
  GoodAddress key i P a -> Placement a v pieces ->
  In p pieces -> Covers (region p) key i -> P a key i.
Proof.
  intros G [Fits [Place _]] M C. destruct v as [x|vs].
  - destruct Place as [ss [S Split]].
    eapply (proj1 (segments_cover key i P)); eauto using splitAt_region.
  - assert (Entry : exists entry,
        In entry (leaves (addressLayout a) [] (VArray vs)) /\ ArrayPiece a entry p).
    { eapply arrayPiece_member; eauto. }
    destruct Entry as [[path x] [E [T Payload]]]. cbn [fst snd] in *.
    destruct (leaves_coordinate _ _ Fits [] path x E) as [suffix [Path Coord]].
    cbn in Path. subst suffix.
    apply (goodAddress_trace key i P a G path 0 (szWidth x) (region p) T C).
    apply Coord. destruct C as [_ B]. unfold bitLimit in B.
    pose proof (traces_width _ _ _ _ _ T) as Width.
    rewrite Width in B. lia.
Qed.

(* This reduction is stronger than the nonroot form: prepare itself also
   handles roots, so no unused nonroot assumption is needed. *)
Theorem prepare_cover key i P a v pieces p :
  GoodAddress key i P a -> prepare a v = Done pieces ->
  In p pieces -> Covers (region p) key i -> P a key i.
Proof.
  intros G Prepare. apply placement_exact in Prepare.
  exact (placement_cover key i P a v pieces p G Prepare).
Qed.
