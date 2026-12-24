From Stdlib Require Export List.
From Cyclith.Runtime Require Export Native.StateCodec Native.ClockCheck Core.PatchFits.
From Cyclith.Runtime Require Import Comb.ConcreteComb.
Import ListNotations.

(* Direct execution of the native cycle function, committing its update. *)
Definition mtrsStep (m : MTrs) (i : InputsState) (s : FlopsState)
    : FlopsState * OutputsState :=
  let '(u, o) := mtrs_func m i s in (trsT s u, o).

Fixpoint mtrsRun (m : MTrs) (inputs : list InputsState) (s : FlopsState)
    : FlopsState * list OutputsState :=
  match inputs with
  | [] => (s, [])
  | i :: inputs =>
      let '(s', o) := mtrsStep m i s in
      let '(s'', outputs) := mtrsRun m inputs s' in
      (s'', o :: outputs)
  end.

Lemma mtrsStep_equation m i s :
  mtrsStep m i s =
    (trsT s (fst (mtrs_func m i s)), snd (mtrs_func m i s)).
Proof. unfold mtrsStep. destruct (mtrs_func m i s). reflexivity. Qed.

Lemma mtrsStep_of_func m i s u o :
  mtrs_func m i s = (u, o) -> mtrsStep m i s = (trsT s u, o).
Proof. intro E. unfold mtrsStep. now rewrite E. Qed.

Lemma mtrsRun_nil m s : mtrsRun m [] s = (s, []).
Proof. reflexivity. Qed.

Lemma mtrsRun_cons m i inputs s :
  mtrsRun m (i :: inputs) s =
    let '(s', o) := mtrsStep m i s in
    let '(s'', outputs) := mtrsRun m inputs s' in
    (s'', o :: outputs).
Proof. reflexivity. Qed.

Lemma mtrsRun_app m inputs1 inputs2 s :
  mtrsRun m (inputs1 ++ inputs2) s =
    let '(s', outputs1) := mtrsRun m inputs1 s in
    let '(s'', outputs2) := mtrsRun m inputs2 s' in
    (s'', outputs1 ++ outputs2).
Proof.
  revert s. induction inputs1 as [|i inputs1 IH]; intro s; cbn.
  - destruct (mtrsRun m inputs2 s). reflexivity.
  - destruct (mtrsStep m i s) as [s' o]. rewrite IH.
    destruct (mtrsRun m inputs1 s') as [s'' outputs1].
    destruct (mtrsRun m inputs2 s''). reflexivity.
Qed.

Lemma mtrsRun_length m inputs s :
  List.length (snd (mtrsRun m inputs s)) = List.length inputs.
Proof.
  revert s. induction inputs as [|i inputs IH]; intro s; cbn.
  - reflexivity.
  - destruct (mtrsStep m i s) as [s' o].
    specialize (IH s'). destruct (mtrsRun m inputs s') as [s'' outputs].
    cbn in *. now rewrite IH.
Qed.

(* Extract only a checked success. There is no default for an invalid port
   layout; the evidence must be supplied when building the module. *)
Definition succeeded {A} (r : Result A) := match r with Done _ => true | _ => false end.

Definition portsConform (ports : list PortDescriptor) m :=
  forallb (fun p => match lookup (enter m) (InstanceSlot (port_desc_symbol p)) with
    | Some v => conforms (port_desc_layout p) v | None => false end) ports.

Definition checkedValue {A} (r : Result A) (ok : succeeded r = true) : A.
Proof. destruct r; try discriminate. assumption. Defined.

Lemma checkedValue_spec {A} (r : Result A) ok : r = Done (checkedValue r ok).
Proof. destruct r; try discriminate. reflexivity. Qed.

Definition checkedMTrs (I F : Type) `{StructuredState I} `{StructuredState F}
    (rt : ConcreteCycleRuntime) (n h : nat)
    (inputs : succeeded (concreteInputs rt) = true)
    (outputs : succeeded (concreteOutputs rt) = true) : MTrs.
Proof.
  refine (checkedValue (@concreteMTrs_rep_n I F _ _ rt n h) _).
  unfold concreteMTrs_rep_n. rewrite (checkedValue_spec _ inputs), (checkedValue_spec _ outputs).
  reflexivity.
Defined.

(* FlopsFit intentionally permits omitted values. Check coverage separately
   so a missing Python field cannot pass the generated shape check. *)
Definition flopsCompleteWith (d : TypedDesign) comb symbols :=
  fix go fuel j (s : HMap) : bool :=
  match fuel, entry d j with
  | S n, Some e =>
      let edge := edgeWrittenMap d j in
      forallb (fun row => if flopsKeybIndexed symbols comb edge j (fst row) then
        match lookup (enter s) (InstanceSlot (fst row)) with Some _ => true | _ => false end
        else true) (symbol_table d) &&
      forallb (fun k => match child s k with
        | None => false | Some t => go n k t end) (selected_children e)
  | _, _ => false end.

Definition flopsComplete d :=
  flopsCompleteWith d (combWrittenMap d) (symbolMap (symbol_table d)).

Definition checkNativeState d s :=
  let comb := combWrittenMap d in
  let symbols := symbolMap (symbol_table d) in
  let fuel := List.length (instance_table d) in
  let j := rootInstance d in
  match assembleFlopsWith d comb symbols (fun _ => None) fuel j s with
  | Done t => snapshotIdentical s t && flopsCompleteWith d comb symbols fuel j s
  | _ => false end.

Lemma checkNativeState_sound d s : checkNativeState d s = true ->
  FlopsFit d emptyEtrs (rootInstance d) s.
Proof.
  unfold checkNativeState; cbn zeta; fold (assembleFlops d (fun _ => None)); fold (flopsComplete d). destruct (assembleFlops _ _ _ _ _) as [t| | | |] eqn:E;
    try discriminate.
  intros [Same _]%Bool.andb_true_iff. apply snapshotIdentical_spec in Same. subst t.
  exact (assembleFlops_sound d (fun _ => None) _ _ _ _ E).
Qed.

Definition nativeBoundary d : CheckedBoundary :=
  {| checked_boundary :=
       {| boundary_state := FlopsFit d emptyEtrs (rootInstance d);
          boundary_patch := UpdateFits d emptyEtrs (rootInstance d);
          boundary_preserves := trsT_flops_fit d emptyEtrs (rootInstance d) |};
     check_state := checkNativeState d;
     check_state_sound := checkNativeState_sound d |}.
