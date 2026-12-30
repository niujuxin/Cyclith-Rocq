From Stdlib Require Import List ListDec String FMapPositive Lia.
Require Import Cyclith.Runtime.Comb.ConcreteCombBase.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.Layout.
Require Import Cyclith.Check.Core.Tables.
Require Import Cyclith.Check.Clock.
Require Import Cyclith.Activation.Exec.Value.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Exec.Operands.
Require Import Cyclith.Activation.Spec.Operands.
Require Import Cyclith.Activation.Spec.Address.
Require Import Cyclith.Activation.Proofs.Operands.
Require Import Cyclith.Activation.Proofs.RegionLaws.
Import ListNotations.

(* Neutral adapters for the concurrently developed native MTrs records.
   No child internal SymbolId is interpreted in the parent design. *)
Record CombPort := {
  comb_port_name : string;
  comb_port_layout : Layout;
  comb_port_symbol : SymbolId
}.
Record CombExternal := {
  comb_inputs : list CombPort;
  comb_outputs : list CombPort;
  comb_step : HMap -> HMap -> HMap * HMap
}.
Definition CombExternals := InstanceId -> option CombExternal.
Definition selectedExternal (etrs : CombExternals) i :=
  match etrs i with Some _ => true | None => false end.

Definition layoutDecision (a b : Layout) : {a=b}+{a<>b}.
Proof. decide equality; decide equality; try apply Pos.eq_dec; try apply Z.eq_dec; decide equality. Defined.
Definition layoutSame (a b : Layout) := if layoutDecision a b then true else false.

Definition namedPort (ports : list CombPort) name :=
  find (fun p => String.eqb (comb_port_name p) name) ports.
Definition dataInputs d clocks child := filter (fun row => let p := snd row in
  if instance_id_eq_dec (port_owner p) child then
    match port_direction p with
    | PortInput => negb (memberb symbol_id_eq_dec (port_internal p) clocks)
    | _ => false end else false) (port_table d).
Definition dataOutputs d child := filter (fun row => let p := snd row in
  if instance_id_eq_dec (port_owner p) child then
    match port_direction p with PortOutput => true | _ => false end
  else false) (port_table d).
Fixpoint uniqueNames (names : list string) := match names with
  | [] => true
  | name :: rest => negb (existsb (String.eqb name) rest) && uniqueNames rest end.
Definition matchPorts d (expected : list (PortId * PortDecl)) supplied :=
  uniqueNames (map (fun r => port_name (snd r)) expected) &&
  uniqueNames (map comb_port_name supplied) &&
  distinctSymbols (map comb_port_symbol supplied) &&
  Nat.eqb (List.length expected) (List.length supplied) &&
  forallb (fun row => let p := snd row in
    match namedPort supplied (port_name p), shapeOf d (port_type p) with
    | Some q,Some l => layoutSame l (comb_port_layout q)
    | _,_ => false end) expected.
Definition externalInterface d clocks child blackbox :=
  matchPorts d (dataInputs d clocks child) (comb_inputs blackbox) &&
  matchPorts d (dataOutputs d child) (comb_outputs blackbox).

Lemma layoutSame_spec a b : layoutSame a b = true <-> a = b.
Proof. unfold layoutSame. destruct (layoutDecision a b); intuition discriminate. Qed.
Lemma uniqueNames_spec xs : uniqueNames xs = true <-> NoDup xs.
Proof.
  induction xs as [|x xs IH]; cbn [uniqueNames]; [split; constructor|].
  rewrite Bool.andb_true_iff, Bool.negb_true_iff, IH.
  assert (E : existsb (String.eqb x) xs = false <-> ~ In x xs).
  { rewrite <- Bool.not_true_iff_false, existsb_exists. split.
    - intros H M. apply H. exists x. split; [exact M|apply String.eqb_refl].
    - intros H [y [M Q]]. apply String.eqb_eq in Q. subst. contradiction. }
  rewrite E. split; [intros [H N]; now constructor|intro H; now inversion H].
Qed.

Definition bindingFor e id :=
  option_map association_binding
    (find (fun a => if port_id_eq_dec (associated_port a) id then true else false)
      (associations e)).
Definition packInputs xs := Node
  (fold_right (fun kv m => PositiveMap.add (symbolKey (fst kv)) (snd kv) m)
    (PositiveMap.empty Value) xs) (PositiveMap.empty HMap).

(* Inputs are evaluated together so Missing cannot hide a hard error. *)
Definition finishIndependent {A} (rs : list (Result A)) :=
  match CombSettling.hardErrors rs with
  | O => collect (fun r => r) rs
  | rank => CombSettling.raiseHard rank end.

Definition Completed {A} (r : Result A) := r = Missing \/ exists x, r = Done x.
Definition CompletedRefines {A} (a b : Result A) :=
  forall r, Completed r -> a = r -> b = r.

Lemma refines_completed {A} (a b : Result A) :
  Refines a b -> CompletedRefines a b.
Proof.
  intros H r C E. subst r. symmetry. apply H.
  destruct C as [->|[x ->]]; discriminate.
Qed.
Lemma completed_refl {A} (a : Result A) : CompletedRefines a a.
Proof. intros r C E; exact E. Qed.
Lemma completed_next {A B} (a b : Result A) (f g : A -> Result B) :
  CompletedRefines a b -> (forall x, CompletedRefines (f x) (g x)) ->
  CompletedRefines (next a f) (next b g).
Proof.
  intros H K r C E. destruct a; cbn in E.
  - rewrite (H (Done a) ltac:(right; eauto) eq_refl). exact (K a r C E).
  - rewrite (H Missing ltac:(left; reflexivity) eq_refl). exact E.
  - destruct C as [->|[x ->]]; discriminate.
  - destruct C as [->|[x ->]]; discriminate.
  - destruct C as [->|[x ->]]; discriminate.
Qed.

Lemma hardErrors_zero_completed {A} (rs : list (Result A)) :
  CombSettling.hardErrors rs = 0 -> Forall Completed rs.
Proof.
  induction rs as [|r rs IH]; cbn [CombSettling.hardErrors]; intro H; constructor.
  - destruct r; cbn [CombSettling.hardRank] in H; try lia;
      unfold Completed; eauto.
  - apply IH. lia.
Qed.

Lemma finishIndependent_more {A} (xs ys : list (Result A)) :
  Forall2 Refines xs ys ->
  CompletedRefines (finishIndependent xs) (finishIndependent ys).
Proof.
  intro H. intros r C E.
  assert (Z : CombSettling.hardErrors xs = 0).
  { unfold finishIndependent in E.
    destruct (CombSettling.hardErrors xs) as [|[|[|n]]] eqn:Q; auto;
      destruct C as [->|[x ->]]; discriminate. }
  assert (XY : xs = ys).
  { pose proof (hardErrors_zero_completed xs Z) as F.
    clear E Z C r. induction H; inversion F; subst; auto.
    f_equal; [apply H; destruct H3 as [->|[v ->]]; discriminate|auto]. }
  now rewrite <- XY.
Qed.

Lemma finishIndependent_done {A} (rs : list (Result A)) xs :
  finishIndependent rs = Done xs <-> rs = map Done xs.
Proof.
  split.
  - unfold finishIndependent.
    destruct (CombSettling.hardErrors rs) as [|[|[|n]]] eqn:H; try discriminate.
    revert xs. induction rs as [|r rs IH]; intros xs E; cbn [collect] in E.
    + inversion E. reflexivity.
    + apply next_done in E. destruct E as [x [R E]]. cbn in R. subst r.
      apply next_done in E. destruct E as [tail [T E]]. inversion E; subst xs.
      cbn [CombSettling.hardErrors CombSettling.hardRank] in H.
      cbn. f_equal. apply IH; assumption.
  - intro E. subst rs. unfold finishIndependent.
    assert (H : CombSettling.hardErrors (map (@Done A) xs) = 0).
    { induction xs; cbn; auto. }
    rewrite H. induction xs; cbn [map collect next]; [reflexivity|now rewrite IHxs].
Qed.
