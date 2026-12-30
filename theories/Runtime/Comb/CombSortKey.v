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

(* Direct zero-allocation lexicographic comparator for canonicalEffects.
   Avoids combPair bit-doubling allocations and short-circuits on path/address
   before inspecting Value payloads. *)
Definition cmpThen (c1 c2 : comparison) : comparison :=
  match c1 with Eq => c2 | _ => c1 end.

Lemma cmpThen_eq c1 c2 : cmpThen c1 c2 = Eq <-> c1 = Eq /\ c2 = Eq.
Proof. destruct c1, c2; cbn; intuition discriminate. Qed.

Lemma cmpThen_antisym c1 c2 d1 d2 :
  c1 = CompOpp d1 -> c2 = CompOpp d2 -> cmpThen c1 c2 = CompOpp (cmpThen d1 d2).
Proof. intros -> ->. destruct d1, d2; reflexivity. Qed.

Definition cmpBool (a b : bool) : comparison :=
  match a, b with
  | false, true => Lt
  | true, false => Gt
  | _, _ => Eq
  end.

Definition cmpList {A} (cmp : A -> A -> comparison) :=
  fix go (xs ys : list A) : comparison :=
    match xs, ys with
    | [], [] => Eq
    | [], _ :: _ => Lt
    | _ :: _, [] => Gt
    | x :: xr, y :: yr => cmpThen (cmp x y) (go xr yr)
    end.

Lemma cmpList_eq {A} (cmp : A -> A -> comparison)
    (Heq : forall x y, cmp x y = Eq <-> x = y) xs ys :
  cmpList cmp xs ys = Eq <-> xs = ys.
Proof.
  revert ys. induction xs as [|x xr IH]; intros [|y yr]; cbn;
    try (split; [discriminate | discriminate]); [tauto|].
  rewrite cmpThen_eq, Heq, IH. split; [intros [-> ->]; reflexivity | injection 1; auto].
Qed.

Lemma cmpList_antisym {A} (cmp : A -> A -> comparison)
    (Hopp : forall x y, cmp x y = CompOpp (cmp y x)) xs ys :
  cmpList cmp xs ys = CompOpp (cmpList cmp ys xs).
Proof.
  revert ys. induction xs as [|x xr IH]; intros [|y yr]; cbn; try reflexivity.
  apply cmpThen_antisym; [apply Hopp | apply IH].
Qed.

Lemma cmpList_trans {A} (cmp : A -> A -> comparison)
    (Heq : forall x y, cmp x y = Eq <-> x = y)
    (Htr : forall x y z, cmp x y = Lt -> cmp y z = Lt -> cmp x z = Lt)
    xs ys zs :
  cmpList cmp xs ys = Lt -> cmpList cmp ys zs = Lt -> cmpList cmp xs zs = Lt.
Proof.
  revert ys zs. induction xs as [|x xr IH]; intros [|y yr] [|z zr]; cbn;
    try discriminate; try reflexivity.
  destruct (cmp x y) eqn:XY; cbn; try discriminate;
    destruct (cmp y z) eqn:YZ; cbn; try discriminate.
  - apply Heq in XY, YZ. subst y z.
    destruct (cmp x x) eqn:XX; [|reflexivity |].
    + exact (IH yr zr).
    + exfalso. pose proof (proj2 (Heq x x) eq_refl). congruence.
  - apply Heq in XY. subst y. now rewrite YZ.
  - apply Heq in YZ. subst z. now rewrite XY.
  - now rewrite (Htr x y z XY YZ).
Qed.

Definition cmpN (a b : N) : comparison := N.compare a b.
Lemma cmpN_eq a b : cmpN a b = Eq <-> a = b. Proof. apply N.compare_eq_iff. Qed.
Lemma cmpN_antisym a b : cmpN a b = CompOpp (cmpN b a). Proof. apply N.compare_antisym. Qed.
Lemma cmpN_trans a b c : cmpN a b = Lt -> cmpN b c = Lt -> cmpN a c = Lt.
Proof. unfold cmpN. rewrite !N.compare_lt_iff. apply N.lt_trans. Qed.

Definition cmpZ (a b : Z) : comparison := Z.compare a b.
Lemma cmpZ_eq a b : cmpZ a b = Eq <-> a = b. Proof. apply Z.compare_eq_iff. Qed.
Lemma cmpZ_antisym a b : cmpZ a b = CompOpp (cmpZ b a). Proof. apply Z.compare_antisym. Qed.
Lemma cmpZ_trans a b c : cmpZ a b = Lt -> cmpZ b c = Lt -> cmpZ a c = Lt.
Proof. unfold cmpZ. rewrite !Z.compare_lt_iff. apply Z.lt_trans. Qed.

Definition cmpPos (a b : positive) : comparison := Pos.compare a b.
Lemma cmpPos_eq a b : cmpPos a b = Eq <-> a = b. Proof. apply Pos.compare_eq_iff. Qed.
Lemma cmpPos_antisym a b : cmpPos a b = CompOpp (cmpPos b a). Proof. apply Pos.compare_antisym. Qed.
Lemma cmpPos_trans a b c : cmpPos a b = Lt -> cmpPos b c = Lt -> cmpPos a c = Lt.
Proof. unfold cmpPos. rewrite !Pos.compare_lt_iff. apply Pos.lt_trans. Qed.

Definition cmpNat (a b : nat) : comparison := Nat.compare a b.
Lemma cmpNat_eq a b : cmpNat a b = Eq <-> a = b. Proof. apply Nat.compare_eq_iff. Qed.
Lemma cmpNat_antisym a b : cmpNat a b = CompOpp (cmpNat b a). Proof. apply Nat.compare_antisym. Qed.
Lemma cmpNat_trans a b c : cmpNat a b = Lt -> cmpNat b c = Lt -> cmpNat a c = Lt.
Proof. unfold cmpNat. rewrite !Nat.compare_lt_iff. apply Nat.lt_trans. Qed.

Definition cmpInstance (a b : InstanceId) : comparison :=
  let '(InstId x) := a in let '(InstId y) := b in cmpN x y.
Lemma cmpInstance_eq a b : cmpInstance a b = Eq <-> a = b.
Proof. destruct a, b; cbn; rewrite cmpN_eq; split; congruence. Qed.
Lemma cmpInstance_antisym a b : cmpInstance a b = CompOpp (cmpInstance b a).
Proof. destruct a, b; apply cmpN_antisym. Qed.
Lemma cmpInstance_trans a b c : cmpInstance a b = Lt -> cmpInstance b c = Lt -> cmpInstance a c = Lt.
Proof. destruct a, b, c; apply cmpN_trans. Qed.

Definition cmpSymbol (a b : SymbolId) : comparison :=
  let '(SymId x) := a in let '(SymId y) := b in cmpN x y.
Lemma cmpSymbol_eq a b : cmpSymbol a b = Eq <-> a = b.
Proof. destruct a, b; cbn; rewrite cmpN_eq; split; congruence. Qed.
Lemma cmpSymbol_antisym a b : cmpSymbol a b = CompOpp (cmpSymbol b a).
Proof. destruct a, b; apply cmpN_antisym. Qed.
Lemma cmpSymbol_trans a b c : cmpSymbol a b = Lt -> cmpSymbol b c = Lt -> cmpSymbol a c = Lt.
Proof. destruct a, b, c; apply cmpN_trans. Qed.

Definition cmpSlot (a b : Slot) : comparison :=
  match a, b with
  | InstanceSlot x, InstanceSlot y => cmpSymbol x y
  | LocalSlot x, LocalSlot y => cmpSymbol x y
  | InstanceSlot _, LocalSlot _ => Lt
  | LocalSlot _, InstanceSlot _ => Gt
  end.
Lemma cmpSlot_eq a b : cmpSlot a b = Eq <-> a = b.
Proof. destruct a, b; cbn; try (rewrite cmpSymbol_eq; split; congruence); split; discriminate. Qed.
Lemma cmpSlot_antisym a b : cmpSlot a b = CompOpp (cmpSlot b a).
Proof. destruct a, b; cbn; try reflexivity; apply cmpSymbol_antisym. Qed.
Lemma cmpSlot_trans a b c : cmpSlot a b = Lt -> cmpSlot b c = Lt -> cmpSlot a c = Lt.
Proof. destruct a, b, c; cbn; try discriminate; try reflexivity; apply cmpSymbol_trans. Qed.

Definition cmpRange (a b : DeclRange) : comparison :=
  cmpThen (cmpZ (range_left a) (range_left b)) (cmpZ (range_right a) (range_right b)).
Lemma cmpRange_eq a b : cmpRange a b = Eq <-> a = b.
Proof.
  destruct a, b; unfold cmpRange; cbn; rewrite cmpThen_eq, !cmpZ_eq;
    split; [intros [-> ->]; reflexivity | injection 1; auto].
Qed.
Lemma cmpRange_antisym a b : cmpRange a b = CompOpp (cmpRange b a).
Proof. destruct a, b; apply cmpThen_antisym; apply cmpZ_antisym. Qed.
Lemma cmpRange_trans a b c : cmpRange a b = Lt -> cmpRange b c = Lt -> cmpRange a c = Lt.
Proof.
  destruct a as [l1 r1], b as [l2 r2], c as [l3 r3]; unfold cmpRange; cbn [range_left range_right].
  intros H1 H2.
  destruct (cmpZ l1 l2) eqn:E1; cbn [cmpThen] in H1; try discriminate;
    destruct (cmpZ l2 l3) eqn:E2; cbn [cmpThen] in H2; try discriminate.
  - apply cmpZ_eq in E1, E2; subst; rewrite (proj2 (cmpZ_eq _ _) eq_refl); exact (cmpZ_trans _ _ _ H1 H2).
  - apply cmpZ_eq in E1; subst; now rewrite E2.
  - apply cmpZ_eq in E2; subst; now rewrite E1.
  - now rewrite (cmpZ_trans _ _ _ E1 E2).
Qed.

Definition cmpSign (a b : Signedness) : comparison :=
  match a, b with
  | Signed, Signed | Unsigned, Unsigned => Eq
  | Signed, Unsigned => Lt
  | Unsigned, Signed => Gt
  end.
Definition cmpState (a b : StateDomain) : comparison :=
  match a, b with
  | DeclaredTwoState, DeclaredTwoState | DeclaredFourState, DeclaredFourState => Eq
  | DeclaredTwoState, DeclaredFourState => Lt
  | DeclaredFourState, DeclaredTwoState => Gt
  end.
Definition cmpPacked (a b : PackedInfo) : comparison :=
  cmpThen (cmpPos (packed_width a) (packed_width b))
    (cmpThen (cmpSign (packed_sign a) (packed_sign b))
             (cmpState (declared_state a) (declared_state b))).

Lemma cmpPacked_eq a b : cmpPacked a b = Eq <-> a = b.
Proof.
  destruct a as [w1 s1 t1], b as [w2 s2 t2]; unfold cmpPacked; cbn.
  rewrite !cmpThen_eq, cmpPos_eq.
  destruct s1, s2, t1, t2; cbn; intuition congruence.
Qed.
Lemma cmpPacked_antisym a b : cmpPacked a b = CompOpp (cmpPacked b a).
Proof.
  destruct a as [w1 s1 t1], b as [w2 s2 t2]; apply cmpThen_antisym; [apply cmpPos_antisym|].
  apply cmpThen_antisym; [destruct s1, s2; reflexivity | destruct t1, t2; reflexivity].
Qed.
Lemma cmpPacked_trans a b c : cmpPacked a b = Lt -> cmpPacked b c = Lt -> cmpPacked a c = Lt.
Proof.
  destruct a as [w1 s1 t1], b as [w2 s2 t2], c as [w3 s3 t3];
    unfold cmpPacked; cbn [packed_width packed_sign declared_state].
  intros H1 H2.
  destruct (cmpPos w1 w2) eqn:W1; cbn [cmpThen] in H1; try discriminate;
    destruct (cmpPos w2 w3) eqn:W2; cbn [cmpThen] in H2; try discriminate.
  - apply cmpPos_eq in W1, W2; subst; rewrite (proj2 (cmpPos_eq _ _) eq_refl); cbn [cmpThen].
    destruct s1, s2, s3; destruct t1, t2, t3;
      cbn in *; discriminate || reflexivity.
  - apply cmpPos_eq in W1; subst; now rewrite W2.
  - apply cmpPos_eq in W2; subst; now rewrite W1.
  - now rewrite (cmpPos_trans _ _ _ W1 W2).
Qed.

Fixpoint cmpLayout (a b : Layout) : comparison :=
  match a, b with
  | Packed x, Packed y => cmpPacked x y
  | Packed _, Unpacked _ _ => Lt
  | Unpacked _ _, Packed _ => Gt
  | Unpacked r1 l1, Unpacked r2 l2 => cmpThen (cmpRange r1 r2) (cmpLayout l1 l2)
  end.
Lemma cmpLayout_eq a b : cmpLayout a b = Eq <-> a = b.
Proof.
  revert b. induction a as [p|r l IH]; destruct b as [p'|r' l']; cbn;
    try (split; discriminate).
  - rewrite cmpPacked_eq. split; congruence.
  - rewrite cmpThen_eq, cmpRange_eq, IH.
    split; [intros [-> ->]; reflexivity | injection 1; auto].
Qed.
Lemma cmpLayout_antisym a b : cmpLayout a b = CompOpp (cmpLayout b a).
Proof.
  revert b. induction a as [p|r l IH]; destruct b as [p'|r' l']; cbn; try reflexivity.
  - apply cmpPacked_antisym.
  - apply cmpThen_antisym; [apply cmpRange_antisym | apply IH].
Qed.
Lemma cmpLayout_trans a b c : cmpLayout a b = Lt -> cmpLayout b c = Lt -> cmpLayout a c = Lt.
Proof.
  revert b c. induction a as [p|r l IH]; destruct b as [p'|r' l']; destruct c as [p''|r'' l''];
    cbn [cmpLayout]; intros H1 H2; try discriminate; try reflexivity.
  - exact (cmpPacked_trans _ _ _ H1 H2).
  - destruct (cmpRange r r') eqn:R1; cbn [cmpThen] in H1; try discriminate;
      destruct (cmpRange r' r'') eqn:R2; cbn [cmpThen] in H2; try discriminate.
    + apply cmpRange_eq in R1, R2; subst; rewrite (proj2 (cmpRange_eq _ _) eq_refl); exact (IH _ _ H1 H2).
    + apply cmpRange_eq in R1; subst; now rewrite R2.
    + apply cmpRange_eq in R2; subst; now rewrite R1.
    + now rewrite (cmpRange_trans _ _ _ R1 R2).
Qed.

Definition cmpRegion (a b : Region) : comparison :=
  match a, b with
  | Lanes z1 p1, Lanes z2 p2 => cmpThen (cmpZ z1 z2) (cmpPos p1 p2)
  | Lanes _ _, _ => Lt
  | _, Lanes _ _ => Gt
  | ElementAt n1, ElementAt n2 => cmpNat n1 n2
  | ElementAt _, ArrayPart _ _ => Lt
  | ArrayPart _ _, ElementAt _ => Gt
  | ArrayPart i1 n1, ArrayPart i2 n2 => cmpThen (cmpNat i1 i2) (cmpNat n1 n2)
  end.
Lemma cmpRegion_eq a b : cmpRegion a b = Eq <-> a = b.
Proof.
  destruct a, b; cbn; try (split; discriminate);
    rewrite ?cmpThen_eq, ?cmpZ_eq, ?cmpPos_eq, ?cmpNat_eq;
    split; intuition congruence.
Qed.
Lemma cmpRegion_antisym a b : cmpRegion a b = CompOpp (cmpRegion b a).
Proof.
  destruct a, b; cbn; try reflexivity;
    try apply cmpNat_antisym;
    apply cmpThen_antisym; apply cmpZ_antisym || apply cmpPos_antisym || apply cmpNat_antisym.
Qed.
Lemma cmpRegion_trans a b c : cmpRegion a b = Lt -> cmpRegion b c = Lt -> cmpRegion a c = Lt.
Proof.
  destruct a, b, c; cbn [cmpRegion]; intros H1 H2; try discriminate; try reflexivity;
    try exact (cmpNat_trans _ _ _ H1 H2).
  - destruct (cmpZ z z0) eqn:E1; cbn [cmpThen] in H1; try discriminate;
      destruct (cmpZ z0 z1) eqn:E2; cbn [cmpThen] in H2; try discriminate.
    + apply cmpZ_eq in E1, E2; subst; rewrite (proj2 (cmpZ_eq _ _) eq_refl); exact (cmpPos_trans _ _ _ H1 H2).
    + apply cmpZ_eq in E1; subst; now rewrite E2.
    + apply cmpZ_eq in E2; subst; now rewrite E1.
    + now rewrite (cmpZ_trans _ _ _ E1 E2).
  - destruct (cmpNat n n1) eqn:E1; cbn [cmpThen] in H1; try discriminate;
      destruct (cmpNat n1 n3) eqn:E2; cbn [cmpThen] in H2; try discriminate.
    + apply cmpNat_eq in E1, E2; subst; rewrite (proj2 (cmpNat_eq _ _) eq_refl); exact (cmpNat_trans _ _ _ H1 H2).
    + apply cmpNat_eq in E1; subst; now rewrite E2.
    + apply cmpNat_eq in E2; subst; now rewrite E1.
    + now rewrite (cmpNat_trans _ _ _ E1 E2).
Qed.

Fixpoint cmpAddress (a b : Address) : comparison :=
  match a, b with
  | RootAt l1 s1, RootAt l2 s2 => cmpThen (cmpSlot s1 s2) (cmpLayout l1 l2)
  | RootAt _ _, _ => Lt
  | _, RootAt _ _ => Gt
  | Within l1 a1 r1, Within l2 a2 r2 =>
      cmpThen (cmpAddress a1 a2) (cmpThen (cmpRegion r1 r2) (cmpLayout l1 l2))
  | Within _ _ _, Joined _ _ => Lt
  | Joined _ _, Within _ _ _ => Gt
  | Joined l1 aa1, Joined l2 aa2 => cmpThen (cmpAddresses aa1 aa2) (cmpLayout l1 l2)
  end
with cmpAddresses (a b : Addresses) : comparison :=
  match a, b with
  | NoMore, NoMore => Eq
  | NoMore, More _ _ => Lt
  | More _ _, NoMore => Gt
  | More a1 r1, More a2 r2 => cmpThen (cmpAddress a1 a2) (cmpAddresses r1 r2)
  end.

Lemma cmpAddress_eq_mut :
  (forall a b, cmpAddress a b = Eq <-> a = b) /\
  (forall a b, cmpAddresses a b = Eq <-> a = b).
Proof.
  apply combAddress_mutind; intros; destruct b; cbn [cmpAddress cmpAddresses];
    try (split; discriminate);
    rewrite ?cmpThen_eq, ?cmpSlot_eq, ?cmpLayout_eq, ?cmpRegion_eq.
  - split; [intros [-> ->]; reflexivity | injection 1; auto].
  - rewrite H. split; [intros [-> [-> ->]]; reflexivity | injection 1; auto].
  - rewrite H. split; [intros [-> ->]; reflexivity | injection 1; auto].
  - tauto.
  - rewrite H, H0. split; [intros [-> ->]; reflexivity | injection 1; auto].
Qed.

Lemma cmpAddress_antisym_mut :
  (forall a b, cmpAddress a b = CompOpp (cmpAddress b a)) /\
  (forall a b, cmpAddresses a b = CompOpp (cmpAddresses b a)).
Proof.
  apply combAddress_mutind; intros; destruct b; cbn [cmpAddress cmpAddresses]; try reflexivity.
  - apply cmpThen_antisym; [apply cmpSlot_antisym | apply cmpLayout_antisym].
  - apply cmpThen_antisym; [apply H |].
    apply cmpThen_antisym; [apply cmpRegion_antisym | apply cmpLayout_antisym].
  - apply cmpThen_antisym; [apply H | apply cmpLayout_antisym].
  - apply cmpThen_antisym; [apply H | apply H0].
Qed.

Lemma cmpAddress_trans_mut :
  (forall a b c, cmpAddress a b = Lt -> cmpAddress b c = Lt -> cmpAddress a c = Lt) /\
  (forall a b c, cmpAddresses a b = Lt -> cmpAddresses b c = Lt -> cmpAddresses a c = Lt).
Proof.
  apply combAddress_mutind; intros; destruct b, c; cbn [cmpAddress cmpAddresses] in *;
    try discriminate; try reflexivity.
  - match goal with H1 : cmpThen (cmpSlot s ?x) _ = Lt, H2 : cmpThen (cmpSlot ?x ?y) _ = Lt |- _ =>
      destruct (cmpSlot s x) eqn:S1; cbn [cmpThen] in H1; try discriminate;
      destruct (cmpSlot x y) eqn:S2; cbn [cmpThen] in H2; try discriminate;
      [apply cmpSlot_eq in S1, S2; subst; rewrite (proj2 (cmpSlot_eq _ _) eq_refl);
        exact (cmpLayout_trans _ _ _ H1 H2)
      |apply cmpSlot_eq in S1; subst; now rewrite S2
      |apply cmpSlot_eq in S2; subst; now rewrite S1
      |now rewrite (cmpSlot_trans _ _ _ S1 S2)]
    end.
  - match goal with H1 : cmpThen (cmpAddress a ?x) _ = Lt, H2 : cmpThen (cmpAddress ?x ?y) _ = Lt |- _ =>
      destruct (cmpAddress a x) eqn:A1; cbn [cmpThen] in H1; try discriminate;
      destruct (cmpAddress x y) eqn:A2; cbn [cmpThen] in H2; try discriminate
    end.
    + apply (proj1 cmpAddress_eq_mut) in A1, A2; subst.
      rewrite (proj2 (proj1 cmpAddress_eq_mut _ _) eq_refl); cbn [cmpThen].
      match goal with H1 : cmpThen (cmpRegion r ?x) _ = Lt, H2 : cmpThen (cmpRegion ?x ?y) _ = Lt |- _ =>
        destruct (cmpRegion r x) eqn:R1; cbn [cmpThen] in H1; try discriminate;
        destruct (cmpRegion x y) eqn:R2; cbn [cmpThen] in H2; try discriminate
      end.
      * apply cmpRegion_eq in R1, R2; subst; rewrite (proj2 (cmpRegion_eq _ _) eq_refl);
          exact (cmpLayout_trans _ _ _ H0 H1).
      * apply cmpRegion_eq in R1; subst; now rewrite R2.
      * apply cmpRegion_eq in R2; subst; now rewrite R1.
      * now rewrite (cmpRegion_trans _ _ _ R1 R2).
    + apply (proj1 cmpAddress_eq_mut) in A1; subst; now rewrite A2.
    + apply (proj1 cmpAddress_eq_mut) in A2; subst; now rewrite A1.
    + rewrite (H _ _ A1 A2). reflexivity.
  - match goal with H1 : cmpThen (cmpAddresses a ?x) _ = Lt, H2 : cmpThen (cmpAddresses ?x ?y) _ = Lt |- _ =>
      destruct (cmpAddresses a x) eqn:A1; cbn [cmpThen] in H1; try discriminate;
      destruct (cmpAddresses x y) eqn:A2; cbn [cmpThen] in H2; try discriminate
    end.
    + apply (proj2 cmpAddress_eq_mut) in A1, A2; subst.
      rewrite (proj2 (proj2 cmpAddress_eq_mut _ _) eq_refl); exact (cmpLayout_trans _ _ _ H0 H1).
    + apply (proj2 cmpAddress_eq_mut) in A1; subst; now rewrite A2.
    + apply (proj2 cmpAddress_eq_mut) in A2; subst; now rewrite A1.
    + rewrite (H _ _ A1 A2). reflexivity.
  - match goal with H1 : cmpThen (cmpAddress a ?x) _ = Lt, H2 : cmpThen (cmpAddress ?x ?y) _ = Lt |- _ =>
      destruct (cmpAddress a x) eqn:A1; cbn [cmpThen] in H1; try discriminate;
      destruct (cmpAddress x y) eqn:A2; cbn [cmpThen] in H2; try discriminate
    end.
    + apply (proj1 cmpAddress_eq_mut) in A1, A2; subst.
      rewrite (proj2 (proj1 cmpAddress_eq_mut _ _) eq_refl).
      exact (H0 _ _ H1 H2).
    + apply (proj1 cmpAddress_eq_mut) in A1; subst; now rewrite A2.
    + apply (proj1 cmpAddress_eq_mut) in A2; subst; now rewrite A1.
    + rewrite (H _ _ A1 A2). reflexivity.
Qed.

Definition cmpBits (a b : SzBits) : comparison :=
  cmpThen (cmpPos (szWidth a) (szWidth b))
          (cmpZ (Zmod.unsigned (szValue a)) (Zmod.unsigned (szValue b))).
Lemma cmpBits_eq a b : cmpBits a b = Eq <-> a = b.
Proof.
  destruct a as [w1 v1], b as [w2 v2]; unfold cmpBits; cbn.
  rewrite cmpThen_eq, cmpPos_eq, cmpZ_eq. split.
  - intros [W V]. cbn in W, V. subst w2. apply Zmod.unsigned_inj in V. now subst.
  - intro E. split; [exact (f_equal szWidth E) | exact (f_equal (fun x => Zmod.unsigned (szValue x)) E)].
Qed.
Lemma cmpBits_antisym a b : cmpBits a b = CompOpp (cmpBits b a).
Proof. destruct a, b; apply cmpThen_antisym; [apply cmpPos_antisym | apply cmpZ_antisym]. Qed.
Lemma cmpBits_trans a b c : cmpBits a b = Lt -> cmpBits b c = Lt -> cmpBits a c = Lt.
Proof.
  destruct a as [w1 v1], b as [w2 v2], c as [w3 v3]; unfold cmpBits; cbn [szWidth szValue].
  intros H1 H2.
  destruct (cmpPos w1 w2) eqn:W1; cbn [cmpThen] in H1; try discriminate;
    destruct (cmpPos w2 w3) eqn:W2; cbn [cmpThen] in H2; try discriminate.
  - apply cmpPos_eq in W1, W2; subst; rewrite (proj2 (cmpPos_eq _ _) eq_refl); exact (cmpZ_trans _ _ _ H1 H2).
  - apply cmpPos_eq in W1; subst; now rewrite W2.
  - apply cmpPos_eq in W2; subst; now rewrite W1.
  - now rewrite (cmpPos_trans _ _ _ W1 W2).
Qed.

Fixpoint cmpValue (a b : Value) : comparison :=
  match a, b with
  | VBits x, VBits y => cmpBits x y
  | VBits _, VArray _ => Lt
  | VArray _, VBits _ => Gt
  | VArray xs, VArray ys =>
      (fix go xs ys :=
        match xs, ys with
        | [], [] => Eq
        | [], _ :: _ => Lt
        | _ :: _, [] => Gt
        | x :: xr, y :: yr => cmpThen (cmpValue x y) (go xr yr)
        end) xs ys
  end.

Lemma cmpValue_eq a b : cmpValue a b = Eq <-> a = b.
Proof.
  revert a b. fix IH 1. intros [x|xs] [y|ys]; cbn [cmpValue];
    try (split; discriminate).
  - rewrite cmpBits_eq. split; congruence.
  - revert ys. induction xs as [|x xr IHL]; intros [|y yr]; cbn;
      try (split; discriminate); [tauto|].
    rewrite cmpThen_eq, (IH x y). split.
    + intros [-> R]. apply (proj1 (IHL yr)) in R. injection R as ->. reflexivity.
    + injection 1 as -> E. split; [reflexivity | apply (proj2 (IHL yr)); now f_equal].
Qed.

Lemma cmpValue_antisym a b : cmpValue a b = CompOpp (cmpValue b a).
Proof.
  revert a b. fix IH 1. intros [x|xs] [y|ys]; cbn [cmpValue]; try reflexivity.
  - apply cmpBits_antisym.
  - revert ys. induction xs as [|x xr IHL]; intros [|y yr]; cbn; try reflexivity.
    apply cmpThen_antisym; [apply (IH x y) | apply IHL].
Qed.

Lemma cmpValue_trans a b c : cmpValue a b = Lt -> cmpValue b c = Lt -> cmpValue a c = Lt.
Proof.
  revert a b c. fix IH 1. intros [x|xs] [y|ys] [z|zs] H1 H2;
    cbn [cmpValue] in H1, H2 |- *; try discriminate; try reflexivity.
  - exact (cmpBits_trans _ _ _ H1 H2).
  - revert ys zs H1 H2. induction xs as [|x xr IHL]; intros [|y yr] [|z zr] H1 H2;
      cbn in H1, H2 |- *; try discriminate; try reflexivity.
    destruct (cmpValue x y) eqn:XY; cbn [cmpThen] in H1; try discriminate;
      destruct (cmpValue y z) eqn:YZ; cbn [cmpThen] in H2; try discriminate.
    + apply cmpValue_eq in XY, YZ; subst.
      rewrite (proj2 (cmpValue_eq _ _) eq_refl). exact (IHL yr zr H1 H2).
    + apply cmpValue_eq in XY; subst; now rewrite YZ.
    + apply cmpValue_eq in YZ; subst; now rewrite XY.
    + rewrite (IH x y z XY YZ). reflexivity.
Qed.

Definition cmpWrite (a b : ScopedWrite) : comparison :=
  cmpThen (cmpList cmpInstance (write_path a) (write_path b))
    (cmpThen (cmpAddress (write_address a) (write_address b))
             (cmpValue (write_value a) (write_value b))).

Lemma cmpWrite_eq a b : cmpWrite a b = Eq <-> a = b.
Proof.
  destruct a, b; unfold cmpWrite; cbn.
  rewrite !cmpThen_eq, (cmpList_eq _ cmpInstance_eq),
    (proj1 cmpAddress_eq_mut), cmpValue_eq.
  split; [intros [-> [-> ->]]; reflexivity | injection 1; auto].
Qed.
Lemma cmpWrite_antisym a b : cmpWrite a b = CompOpp (cmpWrite b a).
Proof.
  destruct a, b; apply cmpThen_antisym; [apply cmpList_antisym, cmpInstance_antisym|].
  apply cmpThen_antisym; [apply (proj1 cmpAddress_antisym_mut) | apply cmpValue_antisym].
Qed.
Lemma cmpWrite_trans a b c : cmpWrite a b = Lt -> cmpWrite b c = Lt -> cmpWrite a c = Lt.
Proof.
  destruct a as [p1 a1 v1], b as [p2 a2 v2], c as [p3 a3 v3]; unfold cmpWrite; cbn.
  intros H1 H2.
  destruct (cmpList cmpInstance p1 p2) eqn:P1; cbn in H1; try discriminate;
    destruct (cmpList cmpInstance p2 p3) eqn:P2; cbn in H2; try discriminate.
  - apply (cmpList_eq _ cmpInstance_eq) in P1, P2; subst.
    rewrite (proj2 (cmpList_eq _ cmpInstance_eq _ _) eq_refl); cbn.
    destruct (cmpAddress a1 a2) eqn:A1; cbn in H1; try discriminate;
      destruct (cmpAddress a2 a3) eqn:A2; cbn in H2; try discriminate.
    + apply (proj1 cmpAddress_eq_mut) in A1, A2; subst.
      rewrite (proj2 (proj1 cmpAddress_eq_mut _ _) eq_refl); exact (cmpValue_trans _ _ _ H1 H2).
    + apply (proj1 cmpAddress_eq_mut) in A1; subst; now rewrite A2.
    + apply (proj1 cmpAddress_eq_mut) in A2; subst; now rewrite A1.
    + rewrite ((proj1 cmpAddress_trans_mut) _ _ _ A1 A2). reflexivity.
  - apply (cmpList_eq _ cmpInstance_eq) in P1; subst; now rewrite P2.
  - apply (cmpList_eq _ cmpInstance_eq) in P2; subst; now rewrite P1.
  - rewrite (cmpList_trans _ cmpInstance_eq cmpInstance_trans _ _ _ P1 P2). reflexivity.
Qed.

Definition combEffectCmp (a b : CombEffect) : comparison := cmpList cmpWrite a b.
Definition combEffectLeb (a b : CombEffect) : bool :=
  match combEffectCmp a b with Gt => false | _ => true end.

Lemma combEffectCmp_eq a b : combEffectCmp a b = Eq <-> a = b.
Proof. apply cmpList_eq, cmpWrite_eq. Qed.
Lemma combEffectCmp_antisym a b : combEffectCmp a b = CompOpp (combEffectCmp b a).
Proof. apply cmpList_antisym, cmpWrite_antisym. Qed.
Lemma combEffectCmp_trans a b c :
  combEffectCmp a b = Lt -> combEffectCmp b c = Lt -> combEffectCmp a c = Lt.
Proof. apply cmpList_trans; [apply cmpWrite_eq | apply cmpWrite_trans]. Qed.

Lemma combEffectLeb_refl a : combEffectLeb a a = true.
Proof. unfold combEffectLeb. rewrite (proj2 (combEffectCmp_eq a a) eq_refl). reflexivity. Qed.
Lemma combEffectLeb_total a b : combEffectLeb a b = true \/ combEffectLeb b a = true.
Proof.
  unfold combEffectLeb. rewrite (combEffectCmp_antisym b a).
  destruct (combEffectCmp a b); cbn; auto.
Qed.
Lemma combEffectLeb_trans a b c :
  combEffectLeb a b = true -> combEffectLeb b c = true -> combEffectLeb a c = true.
Proof.
  unfold combEffectLeb.
  destruct (combEffectCmp a b) eqn:AB; try discriminate;
    destruct (combEffectCmp b c) eqn:BC; try discriminate; intros _ _.
  - apply combEffectCmp_eq in AB, BC; subst.
    now rewrite (proj2 (combEffectCmp_eq c c) eq_refl).
  - apply combEffectCmp_eq in AB; subst. now rewrite BC.
  - apply combEffectCmp_eq in BC; subst. now rewrite AB.
  - now rewrite (combEffectCmp_trans a b c AB BC).
Qed.
Lemma combEffectLeb_antisym a b :
  combEffectLeb a b = true -> combEffectLeb b a = true -> a = b.
Proof.
  unfold combEffectLeb. rewrite (combEffectCmp_antisym b a).
  destruct (combEffectCmp a b) eqn:AB; cbn; try discriminate.
  intros _ _. now apply combEffectCmp_eq.
Qed.
