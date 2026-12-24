From Stdlib Require Import List ZArith NArith NArith.Nnat Bool.
Require Import Cyclith.Runtime.Comb.EffectTypes.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.Layout.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Exec.Value.
Require Import Cyclith.Activation.Exec.SzBits.
Require Import Cyclith.Activation.Spec.Address.
Import ListNotations.

(* A self-delimiting binary pairing. Unlike Cantor pairing, this does not
   perform arithmetic on unary naturals or construct exponentially wide
   numbers. The second argument is a shared suffix. *)
Fixpoint combPair (a b : positive) : positive :=
  match a with
  | xH => xO b
  | xO a => xI (xO (combPair a b))
  | xI a => xI (xI (combPair a b))
  end.

Lemma combPair_inj a b c d : combPair a b = combPair c d -> a = c /\ b = d.
Proof.
  revert c; induction a; destruct c; cbn; intros H; try discriminate;
    inversion H; subst; auto;
    match goal with H : combPair _ _ = combPair _ _ |- _ =>
      apply IHa in H as [-> ->]; auto end.
Qed.

Definition combZ (z : Z) : positive :=
  match z with Z0 => xH | Zpos p => xO p | Zneg p => xI p end.
Lemma combZ_inj a b : combZ a = combZ b -> a = b.
Proof. destruct a,b; cbn; congruence. Qed.

Definition combN n := combZ (Z.of_N n).
Lemma combN_inj a b : combN a = combN b -> a = b.
Proof. unfold combN; intro H; apply combZ_inj in H; now apply N2Z.inj. Qed.
Definition combNat n := combN (N.of_nat n).
Lemma combNat_inj a b : combNat a = combNat b -> a = b.
Proof. unfold combNat; intro H; apply combN_inj in H; now apply Nat2N.inj. Qed.

Fixpoint combList {A} (f : A -> positive) (xs : list A) : positive :=
  match xs with [] => xH | x :: rest => xO (combPair (f x) (combList f rest)) end.
Lemma combList_inj {A} (f : A -> positive)
    (I : forall a b, f a = f b -> a = b) xs ys :
  combList f xs = combList f ys -> xs = ys.
Proof.
  revert ys; induction xs; destruct ys; cbn; intro H; try discriminate; auto.
  inversion H. apply combPair_inj in H1 as [E F].
  apply I in E; apply IHxs in F; now subst.
Qed.

Definition combInstance (i : InstanceId) := let '(InstId n) := i in combN n.
Definition combSymbol (i : SymbolId) := let '(SymId n) := i in combN n.
Lemma combInstance_inj a b : combInstance a = combInstance b -> a = b.
Proof. destruct a,b; cbn; intro H; apply combN_inj in H; now subst. Qed.
Lemma combSymbol_inj a b : combSymbol a = combSymbol b -> a = b.
Proof. destruct a,b; cbn; intro H; apply combN_inj in H; now subst. Qed.

Definition combSlot s := match s with
  | InstanceSlot i => xO (combSymbol i) | LocalSlot i => xI (combSymbol i) end.
Lemma combSlot_inj a b : combSlot a = combSlot b -> a = b.
Proof.
  destruct a,b; cbn; intro H; try discriminate; inversion H;
    match goal with H : combSymbol _ = combSymbol _ |- _ =>
      apply combSymbol_inj in H; now subst end.
Qed.

Definition combRange r := combPair (combZ (range_left r)) (combZ (range_right r)).
Definition combSign s := match s with Signed => xH | Unsigned => xO xH end.
Definition combState s := match s with DeclaredTwoState => xH | DeclaredFourState => xO xH end.
Definition combPacked p := combPair (packed_width p)
  (combPair (combSign (packed_sign p)) (combState (declared_state p))).

Lemma combRange_inj a b : combRange a = combRange b -> a = b.
Proof.
  destruct a,b; unfold combRange; cbn; intro H.
  apply combPair_inj in H as [L R]. apply combZ_inj in L,R; now subst.
Qed.
Lemma combPacked_inj a b : combPacked a = combPacked b -> a = b.
Proof.
  destruct a as [w s t], b as [w' s' t']; unfold combPacked; cbn.
  intro H; apply combPair_inj in H as [W H].
  apply combPair_inj in H as [S T].
  destruct s,s',t,t'; cbn in *; congruence.
Qed.

Fixpoint combLayout l := match l with
  | Packed p => xO (combPacked p)
  | Unpacked r l => xI (combPair (combRange r) (combLayout l)) end.
Lemma combLayout_inj a b : combLayout a = combLayout b -> a = b.
Proof.
  revert b; induction a; destruct b; cbn; intro H; try discriminate; inversion H.
  - apply combPacked_inj in H1; now subst.
  - apply combPair_inj in H1 as [R L].
    apply combRange_inj in R; apply IHa in L; now subst.
Qed.

Definition combRegion r := match r with
  | Lanes z p => xO (combPair (combZ z) p)
  | ElementAt n => xI (xO (combNat n))
  | ArrayPart i n => xI (xI (combPair (combNat i) (combNat n))) end.
Lemma combRegion_inj a b : combRegion a = combRegion b -> a = b.
Proof.
  destruct a,b; cbn; intro H; try discriminate; inversion H;
    repeat match goal with
    | H : combPair _ _ = combPair _ _ |- _ => apply combPair_inj in H as [? ?]
    | H : combZ _ = combZ _ |- _ => apply combZ_inj in H
    | H : combNat _ = combNat _ |- _ => apply combNat_inj in H
    end; congruence.
Qed.

Fixpoint combAddress a := match a with
  | RootAt l s => xO (combPair (combLayout l) (combSlot s))
  | Within l a r => xI (xO (combPair (combLayout l) (combPair (combAddress a) (combRegion r))))
  | Joined l aa => xI (xI (combPair (combLayout l) (combAddresses aa))) end
with combAddresses aa := match aa with
  | NoMore => xH
  | More a aa => xO (combPair (combAddress a) (combAddresses aa)) end.

Scheme combAddress_ind := Induction for Address Sort Prop
with combAddresses_ind := Induction for Addresses Sort Prop.
Combined Scheme combAddress_mutind from combAddress_ind, combAddresses_ind.

Lemma combAddress_inj :
  (forall a b, combAddress a = combAddress b -> a = b) /\
  (forall a b, combAddresses a = combAddresses b -> a = b).
Proof.
  apply combAddress_mutind;
    intros; destruct b; cbn in *; try discriminate;
    repeat match goal with
    | H : xO _ = xO _ |- _ => injection H; clear H; intro
    | H : xI _ = xI _ |- _ => injection H; clear H; intro
    | H : combPair _ _ = combPair _ _ |- _ => apply combPair_inj in H as [? ?]
    | H : combLayout _ = combLayout _ |- _ => apply combLayout_inj in H
    | H : combSlot _ = combSlot _ |- _ => apply combSlot_inj in H
    | H : combRegion _ = combRegion _ |- _ => apply combRegion_inj in H
    | I : forall b, ?f ?a = ?f b -> ?a = b, H : ?f ?a = ?f ?b |- _ =>
        apply I in H
    end; congruence.
Qed.

Definition combBits x := combPair (szWidth x) (combZ (Zmod.unsigned (szValue x))).
Lemma combBits_inj a b : combBits a = combBits b -> a = b.
Proof.
  destruct a as [w v], b as [w' v']; unfold combBits; cbn.
  intro H; apply combPair_inj in H as [W V]; subst w'.
  apply combZ_inj in V. apply Zmod.unsigned_inj in V. now subst.
Qed.

Fixpoint combValue v := match v with
  | VBits x => xO (combBits x)
  | VArray xs => xI (combList combValue xs) end.
Lemma combValue_inj a : forall b, combValue a = combValue b -> a = b.
Proof.
  induction a as [x | xs IH] using Value_ind; destruct b; cbn; intro H; try discriminate.
  - injection H as H. apply combBits_inj in H; now subst.
  - injection H as H. f_equal.
    revert l H. induction xs as [|x xs IHL]; destruct l; cbn; intro H; try discriminate; auto.
    injection H as H. apply combPair_inj in H as [E F].
    inversion IH; subst.
    f_equal.
    + auto.
    + apply IHL; assumption.
Qed.

Definition combWrite w := combPair (combList combInstance (write_path w))
  (combPair (combAddress (write_address w)) (combValue (write_value w))).
Lemma combWrite_inj a b : combWrite a = combWrite b -> a = b.
Proof.
  destruct a,b; unfold combWrite; cbn; intro H.
  apply combPair_inj in H as [P H]. apply combPair_inj in H as [A V].
  apply (combList_inj _ combInstance_inj) in P.
  apply (proj1 combAddress_inj) in A. apply combValue_inj in V. now subst.
Qed.

Definition combEffectKey : CombEffect -> positive := combList combWrite.
Theorem combEffectKey_inj a b : combEffectKey a = combEffectKey b -> a = b.
Proof. apply combList_inj, combWrite_inj. Qed.
