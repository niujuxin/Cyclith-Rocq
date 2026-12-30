From Stdlib Require Import List.
Require Export Cyclith.Runtime.Comb.IndexedComb.
Require Import Cyclith.Runtime.Comb.ExternalComb.
Require Import Cyclith.Runtime.Comb.ConcreteComb.
Import ListNotations.

Definition indexedMaskedExternalInput ix parent child height env e supplied row :=
  let p := snd row in
  take q <- require (namedPort supplied (port_name p));
  take binding <- require (bindingFor e (fst row));
  take v <- match binding with
    | InputValue x => indexedRunExpr ix parent height env x
    | InputDefault x => indexedRunExpr ix child height (fullEnv emptyEnv) x
    | _ => Invalid
    end;
  take value <- checked (comb_port_layout q) v;
  Done (comb_port_symbol q, value).

Lemma indexedMaskedExternalInput_eq d parent child height env e supplied row :
  indexedMaskedExternalInput (indexDesign d) parent child height env e supplied row =
  maskedExternalInput d parent child height env e supplied row.
Proof.
  unfold indexedMaskedExternalInput, maskedExternalInput.
  destruct (require (namedPort supplied (port_name (snd row)))) as [q| | | |];
    cbn [next]; try reflexivity.
  destruct (require (bindingFor e (fst row))) as [binding| | | |];
    cbn [next]; try reflexivity.
  destruct binding; cbn [next]; try reflexivity; now rewrite indexedRunExpr_eq.
Qed.

Definition indexedMaskedExternalOutput ix parent height path env e supplied outputs row :=
  let p := snd row in
  take q <- require (namedPort supplied (port_name p));
  take v <- fetch (lookup (enter outputs) (InstanceSlot (comb_port_symbol q)));
  take value <- checked (comb_port_layout q) v;
  take binding <- require (bindingFor e (fst row));
  take w <- indexedCaptureOutput ix parent height env binding value;
  Done (match w with None => [] | Some (a, v) => [scoped path a v] end).

Lemma indexedMaskedExternalOutput_eq d parent height path env e supplied outputs row :
  indexedMaskedExternalOutput (indexDesign d) parent height path env e supplied outputs row =
  maskedExternalOutput d parent height path env e supplied outputs row.
Proof.
  unfold indexedMaskedExternalOutput, maskedExternalOutput.
  repeat (apply indexed_next_ext; [reflexivity|intro]).
  now rewrite indexedCaptureOutput_eq.
Qed.

Definition compileCall ix clocks (etrs : CombExternals) height parent child path
    : PartialHMap -> Result (HMap * CombEffect) :=
  let d := idx_source ix in
  match etrs child with
  | None => fun _ => Invalid
  | Some blackbox =>
      let inputs := dataInputs d clocks child in
      let outputs := dataOutputs d child in
      let interface := externalInterface d clocks child blackbox in
      let instance := ixInstance ix child in
      if interface then fun snapshot =>
        take env <- partialNode path snapshot;
        take node <- require (descend path (treeData snapshot));
        take opaque <- require (HMap.child node child);
        take e <- require instance;
        take values <- finishIndependent (map
          (indexedMaskedExternalInput ix parent child height env e (comb_inputs blackbox))
          inputs);
        let result := comb_step blackbox (packInputs values) opaque in
        take writes <- finishIndependent (map
          (indexedMaskedExternalOutput ix parent height path env e
            (comb_outputs blackbox) (snd result)) outputs);
        Done (fst result, concat writes)
      else fun _ => Invalid
  end.

Theorem compileCall_eq d clocks etrs h parent child path snap :
  compileCall (indexDesign d) clocks etrs h parent child path snap =
  maskedExternalCall d clocks etrs h parent child path snap.
Proof.
  unfold compileCall, maskedExternalCall.
  change (idx_source (indexDesign d)) with d.
  destruct (etrs child) as [blackbox|]; cbn [require next]; [|reflexivity].
  destruct (externalInterface d clocks child blackbox); [|reflexivity].
  rewrite ixInstance_eq. fold (entry d child).
  destruct (partialNode path snap) as [env| | | |]; cbn [next]; try reflexivity.
  destruct (require (descend path (treeData snap))) as [node| | | |]; cbn [next]; try reflexivity.
  destruct (require (HMap.child node child)) as [opaque| | | |]; cbn [next]; try reflexivity.
  destruct (require (entry d child)) as [e| | | |]; cbn [next]; try reflexivity.
  assert (I : map (indexedMaskedExternalInput (indexDesign d) parent child h env e
      (comb_inputs blackbox)) (dataInputs d clocks child) =
    map (maskedExternalInput d parent child h env e (comb_inputs blackbox))
      (dataInputs d clocks child)).
  { apply map_ext. intro row. apply indexedMaskedExternalInput_eq. }
  rewrite I.
  destruct (finishIndependent _); cbn [next]; try reflexivity.
  assert (O : forall outputs,
    map (indexedMaskedExternalOutput (indexDesign d) parent h path env e
      (comb_outputs blackbox) outputs) (dataOutputs d child) =
    map (maskedExternalOutput d parent h path env e (comb_outputs blackbox) outputs)
      (dataOutputs d child)).
  { intro outputs. apply map_ext. intro row. apply indexedMaskedExternalOutput_eq. }
  now rewrite O.
Qed.

Definition compileExternalDriver ix clocks etrs height parent child path
    : PartialHMap -> Result CombEffect :=
  let call := compileCall ix clocks etrs height parent child path in
  fun snapshot => take result <- call snapshot; Done (snd result).

Lemma compileExternalDriver_eq d clocks etrs h parent child path snap :
  compileExternalDriver (indexDesign d) clocks etrs h parent child path snap =
  (take result <- maskedExternalCall d clocks etrs h parent child path snap; Done (snd result)).
Proof.
  unfold compileExternalDriver. now rewrite compileCall_eq.
Qed.

Definition compileCallAt ix clocks (etrs : CombExternals) height parent child path
    (env : PartialEnv) : PartialHMap -> Result (HMap * CombEffect) :=
  let d := idx_source ix in
  match etrs child with
  | None => fun _ => Invalid
  | Some blackbox =>
      let inputs := dataInputs d clocks child in
      let outputs := dataOutputs d child in
      let interface := externalInterface d clocks child blackbox in
      let instance := ixInstance ix child in
      if interface then fun snapshot =>
        take node <- require (descend path (treeData snapshot));
        take opaque <- require (HMap.child node child);
        take e <- require instance;
        take values <- finishIndependent (map
          (indexedMaskedExternalInput ix parent child height env e (comb_inputs blackbox))
          inputs);
        let result := comb_step blackbox (packInputs values) opaque in
        take writes <- finishIndependent (map
          (indexedMaskedExternalOutput ix parent height path env e
            (comb_outputs blackbox) (snd result)) outputs);
        Done (fst result, concat writes)
      else fun _ => Invalid
  end.

Lemma compileCallAt_eq ix clocks etrs height parent child path env snap :
  partialNode path snap = Done env ->
  compileCallAt ix clocks etrs height parent child path env snap =
  compileCall ix clocks etrs height parent child path snap.
Proof.
  intro H. unfold compileCallAt, compileCall.
  destruct (etrs child) as [blackbox|]; [|reflexivity].
  destruct (externalInterface (idx_source ix) clocks child blackbox);
    [rewrite H; reflexivity | reflexivity].
Qed.

Definition compileExternalDriverAt ix clocks etrs height parent child path
    (env : PartialEnv) (snap : PartialHMap) : Result CombEffect :=
  take result <- compileCallAt ix clocks etrs height parent child path env snap;
  Done (snd result).

Definition compileRoundDriverAt ix clocks etrs height (driver : IndexedDriver)
    (cache : EnvCache) (snap : PartialHMap) : Result CombEffect :=
  let path := indexed_driver_path driver in
  take env <- envCacheLookup cache snap path;
  match indexed_driver_body driver with
  | IXContinuous owner target value =>
      take a <- indexedResolveTarget ix owner height env target;
      take v <- indexedRunExpr ix owner height env value;
      take ignored <- indexedStore ix env a v;
      Done [scoped path a v]
  | IXProcess payload =>
      take ps <- require payload;
      let '(p, bw, nw, bmap, nmap) := ps in
      indexedProcessEffect ix path height p bw nw bmap nmap env
  | IXInput parent child _ binding pin layout =>
      take p <- require pin;
      take l <- require layout;
      take value <- match binding with
        | InputValue x => indexedRunExpr ix parent height env x
        | InputDefault x =>
            take sub <- envCacheLookup cache snap (path ++ [child]);
            indexedRunExpr ix child height sub x
        | _ => Invalid
        end;
      take v <- checked l value;
      Done [scoped (path ++ [child]) (RootAt l (InstanceSlot (port_internal p))) v]
  | IXOutput parent child _ binding pin =>
      take p <- require pin;
      take sub <- envCacheLookup cache snap (path ++ [child]);
      take value <- readPartial sub (InstanceSlot (port_internal p));
      take w <- indexedCaptureOutput ix parent height env binding value;
      Done (match w with Some (a, v) => [scoped path a v] | None => [] end)
  | IXExternal parent child =>
      compileExternalDriverAt ix clocks etrs height parent child path env snap
  end.

Lemma compileRoundDriverAt_eq d clocks etrs h driver cache snap :
  EnvCacheValid snap cache ->
  compileRoundDriverAt (indexDesign d) clocks etrs h driver cache snap =
  indexedRunDriver (indexDesign d) clocks etrs h driver snap.
Proof.
  intro Hv. unfold compileRoundDriverAt, indexedRunDriver.
  rewrite (envCacheLookup_eq cache snap (indexed_driver_path driver) Hv).
  destruct (partialNode (indexed_driver_path driver) snap) as [env| | | |] eqn:Pn;
    cbn [next]; try reflexivity.
  destruct (indexed_driver_body driver); try reflexivity.
  - destruct (require pin); cbn [next]; try reflexivity.
    destruct (require layout); cbn [next]; try reflexivity.
    destruct binding; try reflexivity.
    rewrite (envCacheLookup_eq cache snap (indexed_driver_path driver ++ [child]) Hv).
    reflexivity.
  - destruct (require pin); cbn [next]; try reflexivity.
    rewrite (envCacheLookup_eq cache snap (indexed_driver_path driver ++ [child]) Hv).
    reflexivity.
  - unfold compileExternalDriverAt.
    rewrite (compileCallAt_eq (indexDesign d) clocks etrs h parent child (indexed_driver_path driver) env snap Pn).
    rewrite compileCall_eq. reflexivity.
Qed.

Definition driverNeededPaths (dr : IndexedDriver) : list (list InstanceId) :=
  let p := indexed_driver_path dr in
  match indexed_driver_body dr with
  | IXInput _ child _ (InputDefault _) _ _ => [p; p ++ [child]]
  | IXOutput _ child _ _ _ => [p; p ++ [child]]
  | _ => [p]
  end.

Definition compileRoundKnown ix clocks etrs height :=
  let drivers := compileDrivers ix clocks (selectedExternal etrs) in
  let paths := [] :: flat_map driverNeededPaths drivers in
  let steps := map (compileRoundDriverAt ix clocks etrs height) drivers in
  fun (knownSnap : N) snapshot =>
    let cache := buildEnvCache snapshot paths in
    let rs := map (fun step => step cache snapshot) steps in
    finishEffectsKnown (indexedMergeEffectsWithKnown ix cache knownSnap) snapshot rs.

Definition compileRound ix clocks etrs height :=
  let drivers := compileDrivers ix clocks (selectedExternal etrs) in
  let paths := [] :: flat_map driverNeededPaths drivers in
  let steps := map (compileRoundDriverAt ix clocks etrs height) drivers in
  fun snapshot =>
    let cache := buildEnvCache snapshot paths in
    finishRound (indexedMergeEffectsCached ix cache) snapshot
      (map (fun step => step cache snapshot) steps).

Theorem compileRoundKnown_eq d clocks etrs h knownSnap snap :
  knownSnap = indexedKnownCountN snap ->
  compileRoundKnown (indexDesign d) clocks etrs h knownSnap snap =
  (take r <- round d clocks etrs h snap;
   Done (fst r, indexedKnownCountN (fst r), snd r)).
Proof.
  intro Hk. rewrite <- indexedRound_eq.
  unfold compileRoundKnown, indexedRound, finishEffectsKnown, Settling.finishRound.
  cbv zeta.
  set (drivers := compileDrivers (indexDesign d) clocks (selectedExternal etrs)).
  set (paths := [] :: flat_map driverNeededPaths drivers).
  set (cache := buildEnvCache snap paths).
  assert (Hv : EnvCacheValid snap cache) by apply buildEnvCache_valid.
  rewrite map_map.
  assert (Hsteps : map (fun dr => compileRoundDriverAt (indexDesign d) clocks etrs h dr cache snap) drivers =
    map (fun dr => indexedRunDriver (indexDesign d) clocks etrs h dr snap) drivers).
  { apply map_ext. intro dr. exact (compileRoundDriverAt_eq _ _ _ _ _ _ _ Hv). }
  rewrite Hsteps.
  rewrite (indexedMergeEffectsWithKnown_eq d cache knownSnap snap _ Hv Hk).
  destruct (indexedMergeEffects (indexDesign d) snap _) as [after| | | |];
    cbn [next CombSettling.hardRank];
    destruct (Nat.max _ _) as [|[|[|[|]]]]; reflexivity.
Qed.

Theorem compileRound_eq d clocks etrs h snap :
  compileRound (indexDesign d) clocks etrs h snap =
  round d clocks etrs h snap.
Proof.
  rewrite <- indexedRound_eq.
  unfold compileRound, indexedRound. cbv zeta.
  set (drivers := compileDrivers (indexDesign d) clocks (selectedExternal etrs)).
  set (paths := [] :: flat_map driverNeededPaths drivers).
  set (cache := buildEnvCache snap paths).
  assert (Hv : EnvCacheValid snap cache) by apply buildEnvCache_valid.
  rewrite map_map.
  assert (Hsteps : map (fun dr => compileRoundDriverAt (indexDesign d) clocks etrs h dr cache snap) drivers =
    map (fun dr => indexedRunDriver (indexDesign d) clocks etrs h dr snap) drivers).
  { apply map_ext. intro dr. exact (compileRoundDriverAt_eq _ _ _ _ _ _ _ Hv). }
  rewrite Hsteps. unfold Settling.finishRound.
  rewrite (indexedMergeEffectsCached_eq d cache snap _ Hv). reflexivity.
Qed.
