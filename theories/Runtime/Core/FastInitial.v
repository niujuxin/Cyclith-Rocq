From Stdlib Require Import List Bool FMapPositive.
Require Export Cyclith.Runtime.Core.DesignIndex.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Exec.Value.
Require Import Cyclith.Check.Clock.
Import ListNotations.

Definition indexedLocalCheck ix (i : InstanceId) allowed m :=
  forallb (fun kv => let s := symbolOfKey (fst kv) in
    allowed s && match ixSymbol ix s with
    | Some decl => match ixShape ix (symbol_type decl) with
      | Some l => conforms l (snd kv) | None => false end
    | None => false end) (PositiveMap.elements (variables m)).

Lemma indexedLocalCheck_eq d i allowed m :
  indexedLocalCheck (indexDesign d) i allowed m = localCheck d i allowed m.
Proof.
  unfold indexedLocalCheck, localCheck. apply initial_forallb_ext.
  intros [k v]. cbn [fst snd]. rewrite ixSymbol_eq.
  destruct (table_lookup _ _ _) as [decl|]; [rewrite ixShape_eq|]; reflexivity.
Qed.

Definition indexedInputKeyb ix clocks i s :=
  let d := idx_source ix in
  sameInstance i (rootInstance d) && negb (memberb symbol_id_eq_dec s clocks) &&
  existsb (fun row => let p := snd row in
    sameInstance (port_owner p) i && sameSymbol (port_internal p) s &&
    match port_direction p with PortInput => true | _ => false end) (port_table d) &&
  match ixSymbol ix s with
  | Some decl => match symbol_owner decl, value_role decl with
    | InstanceOwner j, InputStorage => sameInstance i j | _, _ => false end
  | None => false end.

Lemma indexedInputKeyb_eq d clocks i s :
  indexedInputKeyb (indexDesign d) clocks i s = inputKeyb d clocks i s.
Proof. unfold indexedInputKeyb, inputKeyb. rewrite ixSymbol_eq. reflexivity. Qed.

Definition indexedFlopsKeyb ix i :=
  flopsKeybIndexed (idx_symbols ix) (idx_comb ix) (idx_edge ix i) i.

Lemma indexedFlopsKeyb_eq d i s :
  indexedFlopsKeyb (indexDesign d) i s = flopsKeyb d i s.
Proof. unfold indexedFlopsKeyb, flopsKeyb, flopsKeybWith. rewrite idx_edge_eq. reflexivity. Qed.

Definition indexedAssembleFlops ix (external : InstanceId -> option (HMap -> bool)) :=
  fix go fuel i (old : HMap) : Result HMap :=
  match external i with
  | Some valid => if valid old then Done old else Invalid
  | None => match fuel with
    | O => Invalid
    | S n => match ixInstance ix i with
      | None => Invalid
      | Some e =>
        if indexedLocalCheck ix i (indexedFlopsKeyb ix i) old &&
           forallb (fun kv => memberb instance_id_eq_dec (instanceOfKey (fst kv))
             (selected_children e))
             (let 'Node _ cs := old in PositiveMap.elements cs)
        then
          take children <- collect (fun j =>
            take t <- match external j, child old j with
            | Some _, None => Invalid
            | _, existing => go n j
                (match existing with Some t => t | None => emptyTree end)
            end; Done (j,t)) (selected_children e);
          Done (fold_right (fun jt m => install m (fst jt) (snd jt))
            (Node (variables old) (PositiveMap.empty HMap)) children)
        else Invalid
      end
    end
  end.

Lemma fastInitial_collect_ext {A B} (f g : A -> Result B) xs :
  (forall x, f x = g x) -> collect f xs = collect g xs.
Proof. intro E. induction xs; cbn [collect]; [reflexivity|now rewrite E, IHxs]. Qed.

Lemma indexedAssembleFlops_eq d external n i old :
  indexedAssembleFlops (indexDesign d) external n i old =
  assembleFlops d external n i old.
Proof.
  revert i old. induction n as [|n IH]; intros i old;
    cbn [indexedAssembleFlops assembleFlops assembleFlopsWith];
    destruct (external i) as [valid|]; try reflexivity.
  rewrite ixInstance_eq. fold (entry d i).
  destruct (entry d i) as [e|]; [|reflexivity].
  rewrite indexedLocalCheck_eq.
  assert (K : indexedFlopsKeyb (indexDesign d) i = flopsKeyb d i).
  { unfold indexedFlopsKeyb, flopsKeyb, flopsKeybWith. rewrite idx_edge_eq. reflexivity. }
  rewrite K. unfold flopsKeyb, flopsKeybWith.
  destruct (_ && _); [|reflexivity].
  assert (C : collect (fun j =>
    take t <- match external j, child old j with
      | Some _, None => Invalid
      | _, existing => indexedAssembleFlops (indexDesign d) external n j
          (match existing with Some t => t | None => emptyTree end)
      end; Done (j,t)) (selected_children e) =
    collect (fun j =>
    take t <- match external j, child old j with
      | Some _, None => Invalid
      | _, existing => assembleFlops d external n j
          (match existing with Some t => t | None => emptyTree end)
      end; Done (j,t)) (selected_children e)).
  { apply fastInitial_collect_ext. intro j.
    destruct (external j), (child old j); cbn; try rewrite IH; reflexivity. }
  now rewrite C.
Qed.

(* The single-driver eligibility test and shared index maps belong to the design/external
   closure, before either per-cycle argument is supplied. *)
Definition indexedInitial ix clocks external : InputsState -> FlopsState -> Result HMap :=
  let d := idx_source ix in
  let fuel := List.length (instance_table d) in
  let root := rootInstance d in
  let eligible := routeAEligiblebWith d (idx_comb ix) external fuel root in
  fun inputs flops =>
  if eligible then
    match external root with
    | Some _ => Invalid
    | None =>
      if indexedLocalCheck ix root (indexedInputKeyb ix clocks root) inputs &&
         noChildren inputs && disjointValues inputs flops
      then take state <- indexedAssembleFlops ix external fuel root flops;
        Done (save state (Build_Env (overlayValues (variables state) (variables inputs))
          (PositiveMap.empty Value)))
      else Invalid
    end
  else Invalid.

Lemma indexedInitial_eq d clocks external i s :
  indexedInitial (indexDesign d) clocks external i s = initialCycle d clocks external i s.
Proof.
  unfold indexedInitial, initialCycle. cbn zeta.
  change (idx_source (indexDesign d)) with d.
  rewrite idx_comb_eq.
  destruct (routeAEligiblebWith _ _ _ _ _); [|reflexivity].
  destruct (external (rootInstance d)); [reflexivity|].
  rewrite indexedLocalCheck_eq.
  assert (K : localCheck d (rootInstance d)
    (indexedInputKeyb (indexDesign d) clocks (rootInstance d)) i =
    localCheck d (rootInstance d) (inputKeyb d clocks (rootInstance d)) i).
  { unfold localCheck. apply initial_forallb_ext. intros [k v].
    cbn [fst snd]. now rewrite indexedInputKeyb_eq. }
  rewrite K. destruct (_ && _ && _); [|reflexivity].
  rewrite indexedAssembleFlops_eq. reflexivity.
Qed.
