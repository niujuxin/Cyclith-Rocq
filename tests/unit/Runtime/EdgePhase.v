From Stdlib Require Import List ZArith.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Masked.Storage.
Require Import Cyclith.Activation.Masked.Statement.
Require Import Cyclith.Activation.Spec.Address.
Require Import Cyclith.Check.Core.Layout.
Require Import Cyclith.Check.Core.Target.
Require Import Cyclith.Runtime.Core.Result.
Require Import Cyclith.Runtime.Edge.EdgePhaseBase Cyclith.Runtime.Edge.EdgePhase.
Require Import Cyclith.Runtime.Edge.IndexedEdge.
Require Import Cyclith.Runtime.Trace.Footprints.
Require Import CyclithTests.IR.Structure CyclithTests.Check.Layout.
Require Import CyclithTests.Activation.Address CyclithTests.Activation.Assignment.
Require Import CyclithTests.Check.Assignment CyclithTests.Check.Stmt.
Require Import CyclithTests.Check.Expr.
Require Import Cyclith.Activation.Spec.Operands.
Import ListNotations.

Definition emptyPartial : PartialHMap := mkPartialHMap emptyTree emptyTree.

Example external_root_rejected :
  EdgePhase control (fun _ => Some (Done emptyTree)) 0 [] emptyPartial = Invalid.
Proof. reflexivity. Qed.

Example whole_then_partial_nba :
  option_map (fun e => lookup (partialData e) (InstanceSlot (SymId 1)))
    (match commitWrites control (fullEnv emptyEnv) [(wordAddress,val 4 9);(bitAddress,val 1 1)] with
     | Done e => Some e | _ => None end) = Some (Some (val 4 11)).
Proof. vm_compute. reflexivity. Qed.

Example commit_errors_continue_and_rank :
  Result.aggregate
    [commitWrites control (fullEnv emptyEnv) [(bitAddress,val 1 1)];
     commitWrites control (fullEnv emptyEnv) [(wordAddress,val 1 0)]] = Invalid.
Proof. vm_compute. reflexivity. Qed.

Example partial_commit_fails_cleanly :
  commitWrites control (fullEnv emptyEnv)
    [(wordAddress,val 4 9);(wordAddress,val 1 0)] = Invalid.
Proof. vm_compute. reflexivity. Qed.

Example partial_commit_allocates_masked_lane :
  (match commitWrites control (fullEnv emptyEnv) [(bitAddress,val 1 1)] with
   | Done e => (lookup (partialData e) (InstanceSlot (SymId 1)),
                maskAt e (InstanceSlot (SymId 1)))
   | _ => (None, 0%N) end) = (Some (val 4 2), 2%N) /\
  (match commitWrites control (fullEnv emptyEnv) [(wordAddress,val 4 9)] with
   | Done e => (lookup (partialData e) (InstanceSlot (SymId 1)),
                maskAt e (InstanceSlot (SymId 1)))
   | _ => (None, 0%N) end) = (Some (val 4 9), 15%N).
Proof. vm_compute. split; reflexivity. Qed.

(* Masked commit order determines whether the whole write overwrites the
   partial lane or the partial lane patches the whole write. *)
Example overlapping_commit_order_determines_value :
  (match commitWrites control (fullEnv emptyEnv)
      [(bitAddress,val 1 1);(wordAddress,val 4 9)] with
   | Done e => (lookup (partialData e) (InstanceSlot (SymId 1)),
                maskAt e (InstanceSlot (SymId 1)))
   | _ => (None, 0%N) end) = (Some (val 4 9), 15%N) /\
  (match commitWrites control (fullEnv emptyEnv)
      [(wordAddress,val 4 9);(bitAddress,val 1 1)] with
   | Done e => (lookup (partialData e) (InstanceSlot (SymId 1)),
                maskAt e (InstanceSlot (SymId 1)))
   | _ => (None, 0%N) end) = (Some (val 4 11), 15%N).
Proof. vm_compute. split; reflexivity. Qed.

Example priority_includes_missing :
  @Result.aggregate unit [Missing;Exhausted;Unsafe] = Unsafe /\
  @Result.aggregate unit [Unsafe;Invalid;Exhausted;Missing] = Invalid /\
  @Result.aggregate unit [Missing;Exhausted] = Exhausted.
Proof. repeat split; vm_compute; reflexivity. Qed.

Definition isolatedProcess body := Build_Process pass_owner pass_scope AlwaysFF
  CombinationalTrigger body (ann 0).

Definition blockingOne :=
  SAssign (stmt Blocking wordTarget (DirectRhs (widen 1))).
Definition captureWord :=
  SAssign (stmt Nonblocking wordTarget (DirectRhs (targetView wordTarget))).
Definition failedAfterWrites := isolatedProcess
  (SBlock (ann 0) pass_scope UnnamedBlock
    (SCons blockingOne (SCons captureWord (SCons (SReturn (ann 0) None) SNil)))).

Example failed_activation_rolls_back_state_and_log :
  isolatedEdge control 2 (fullEnv (wordEnv 1 9)) failedAfterWrites = Invalid /\
  isolatedEdge control 2 (fullEnv (wordEnv 1 9)) (isolatedProcess captureWord) =
    Done ([], [(wordAddress,val 4 9)]).
Proof. vm_compute. split; reflexivity. Qed.

(* Captures see preceding blocking writes inside the same process, while
   pending NBAs are deferred. Equal overlapping cross-process writes are
   rejected by masked footprint disjointness. *)
Example serial_capture_and_separate_commit :
  isolatedEdge control 2 (fullEnv (wordEnv 1 9))
    (isolatedProcess (SBlock (ann 0) pass_scope UnnamedBlock
      (SCons blockingOne (SCons captureWord SNil)))) =
    Done ([(wordAddress,val 4 1)], [(wordAddress,val 4 1)]) /\
  (match replayEffects control (fullEnv (wordEnv 1 9))
      [([(wordAddress,val 4 1)], []); ([(wordAddress,val 4 1)], [])] with
   | Invalid => true | _ => false end) = true /\
  isolatedEdge control 1 (fullEnv (wordEnv 1 9))
    (isolatedProcess (SAssign (stmt Nonblocking wordTarget (DirectRhs (widen 1))))) =
    Done ([], [(wordAddress,val 4 1)]) /\
  isolatedEdge control 1 (fullEnv (wordEnv 1 9)) (isolatedProcess captureWord) =
    Done ([], [(wordAddress,val 4 9)]).
Proof. repeat split; vm_compute; reflexivity. Qed.

Example fresh_process_snapshot :
  isolatedEdge control 1 (fullEnv (wordEnv 1 9))
    (isolatedProcess blockingOne) = Done ([(wordAddress,val 4 1)], []).
Proof. vm_compute. reflexivity. Qed.

(* Masked isolated edges evaluate siblings against the same snapshot. *)
Example siblings_read_isolated_snapshot :
  Result.aggregate (map (isolatedEdge control 1 (fullEnv (wordEnv 1 9)))
    [isolatedProcess blockingOne;
     isolatedProcess (SAssign (stmt Blocking wordTarget (DirectRhs (targetView wordTarget))))]) =
    Done [([(wordAddress,val 4 1)], []); ([(wordAddress,val 4 9)], [])].
Proof. vm_compute. reflexivity. Qed.

Example activation_errors_do_not_short_circuit :
  Result.aggregate (map (isolatedEdge control 1 (fullEnv emptyEnv))
    [isolatedProcess (SReturn (ann 0) (Some (targetView wordTarget)));
     isolatedProcess (SReturn (ann 0) None)]) = Invalid.
Proof. vm_compute. reflexivity. Qed.

Example activation_error_priority_permutation :
  failure (Result.aggregate (map (isolatedEdge control 1 (fullEnv emptyEnv))
    [isolatedProcess (SReturn (ann 0) None);
     isolatedProcess (SReturn (ann 0) (Some (targetView wordTarget)))])) =
  failure (Result.aggregate (map (isolatedEdge control 1 (fullEnv emptyEnv))
    [isolatedProcess (SReturn (ann 0) (Some (targetView wordTarget)));
     isolatedProcess (SReturn (ann 0) None)])).
Proof. vm_compute. reflexivity. Qed.

Definition missingProcess := isolatedProcess
  (SReturn (ann 0) (Some (targetView tmp))).
Definition unsafeProcess := isolatedProcess (compound BDiv).
Definition exhaustedProcess := isolatedProcess
  (SFor (ann 0) pass_scope SNil None SNil skipStmt).
Definition invalidProcess := isolatedProcess (SReturn (ann 0) None).

Example masked_activation_failure_priority :
  Result.aggregate (map (isolatedEdge control 3 (fullEnv (wordEnv 0 5)))
    [missingProcess; exhaustedProcess]) = Exhausted /\
  Result.aggregate (map (isolatedEdge control 3 (fullEnv (wordEnv 0 5)))
    [missingProcess; exhaustedProcess; unsafeProcess]) = Unsafe /\
  Result.aggregate (map (isolatedEdge control 3 (fullEnv (wordEnv 0 5)))
    [unsafeProcess; missingProcess; invalidProcess; exhaustedProcess]) = Invalid /\
  Result.aggregate (map (isolatedEdge control 3 (fullEnv (wordEnv 0 5)))
    [invalidProcess; unsafeProcess; exhaustedProcess; missingProcess]) = Invalid.
Proof. repeat split; vm_compute; reflexivity. Qed.

Example outputs_read_current_snapshot :
  extractPartialOutputs [Build_PortDescriptor "q"%string (Packed (info 4)) (SymId 1)]
    (mkPartialHMap (save emptyTree (wordEnv 1 9)) emptyTree) =
  Done (save emptyTree (bind emptyEnv (InstanceSlot (SymId 1)) (val 4 9))).
Proof. vm_compute. reflexivity. Qed.

Example output_errors_are_aggregated_by_priority :
  failure (extractPartialOutputs
    [Build_PortDescriptor "missing"%string (Packed (info 1)) (SymId 99);
     Build_PortDescriptor "malformed"%string (Packed (info 1)) (SymId 1)]
    (mkPartialHMap (save emptyTree (wordEnv 1 9)) emptyTree)) = Some ErrInvalid /\
  failure (extractPartialOutputs
    [Build_PortDescriptor "malformed"%string (Packed (info 1)) (SymId 1);
     Build_PortDescriptor "missing"%string (Packed (info 1)) (SymId 99)]
    (mkPartialHMap (save emptyTree (wordEnv 1 9)) emptyTree)) = Some ErrInvalid.
Proof. vm_compute. split; reflexivity. Qed.

Example successful_edge_outputs_are_unique u v o1 o2 :
  EdgePhase control (fun _ => None) 1
    [Build_PortDescriptor "q"%string (Packed (info 4)) (SymId 1)]
    (mkPartialHMap (save emptyTree (wordEnv 1 9)) emptyTree) = Done (u,o1) ->
  EdgePhase control (fun _ => None) 1
    [Build_PortDescriptor "q"%string (Packed (info 4)) (SymId 1)]
    (mkPartialHMap (save emptyTree (wordEnv 1 9)) emptyTree) = Done (v,o2) -> o1 = o2.
Proof.
  intros H1 H2.
  apply EdgePhase_outputs_settled in H1.
  apply EdgePhase_outputs_settled in H2.
  congruence.
Qed.

Require Import Cyclith.Check.Check.
Require Import CyclithTests.Check.StaticCheck.

(* Both processes touch the same vector. Each NBA observes only its own
   freshly assigned lane. The initially absent vector must not be fabricated. *)
Definition laneProcess id i q := edge id (block
  (assign Blocking (slice i) (lit Bit1)) (nba q (targetView (slice i)))).
Definition laneRows := [laneProcess 0 0 2; laneProcess 1 1 3].
Definition laneDesign := design laneRows [].
Definition laneSnapshot := mkPartialHMap (save emptyTree (bind emptyEnv (key 5) (val 2 0))) emptyTree.
Definition laneReplay ps :=
  let initial := partialEnter laneSnapshot in
  take effects <- Result.aggregate (map (isolatedEdge laneDesign 3 initial) ps);
  take after <- replayEffects laneDesign initial effects;
  Done (lookup (partialData after) (key 5),
        lookup (partialData after) (key 2),
        lookup (partialData after) (key 3)).

Example lane_design_valid : StaticValid laneDesign.
Proof. apply checkDesign_sound. vm_compute. reflexivity. Qed.

Example sibling_lanes_and_own_read :
  laneReplay (map snd laneRows) = Done (Some (val 2 3),Some (val 1 1),Some (val 1 1)) /\
  laneReplay (rev (map snd laneRows)) = laneReplay (map snd laneRows) /\
  (match edgeLocalWith laneDesign pass_owner 3 emptyPartial (map snd laneRows) with
   | Done u => (lookup (enter u) (key 5), lookup (enter u) (key 2), lookup (enter u) (key 3))
   | _ => (None, None, None) end) = (Some (val 2 3), Some (val 1 1), Some (val 1 1)) /\
  edgeLocalWith laneDesign pass_owner 3 emptyPartial (rev (map snd laneRows)) =
    edgeLocalWith laneDesign pass_owner 3 emptyPartial (map snd laneRows).
Proof. repeat split; vm_compute; reflexivity. Qed.

Example activate_footprint_checked_sample :
  match activateFootprintChecked laneDesign 3 (snd (laneProcess 0 0 2)) (partialEnter laneSnapshot) with
  | Done ((_, bs), ns) => (bs, ns)
  | _ => ([], [])
  end <> ([], []).
Proof. vm_compute. discriminate. Qed.

(* P1-4 regression: D7 priority Invalid > Unsafe in effectsDisjoint,
   indexedEffectsDisjoint, and replayEffects. A self-overlapping NBA
   ({x, x} <= 2'b01) succeeds in masked activation and yields Unsafe in
   effectFootprint, while a cross-edge write conflict on y yields Invalid;
   Invalid must dominate in every ordering. *)
Definition selfOverlapTarget :=
  LConcat (ea 0 vecT) (LCons (StaticCheck.dest 2) (LCons (StaticCheck.dest 2) LNil)).
Definition lit2b01 :=
  EConstant (ea 0 vecT) (Build_TypedConstant vecT (StaticBits [Bit1; Bit0])).
Definition selfOverlapProc :=
  snd (edge 10 (assign Nonblocking selfOverlapTarget lit2b01)).
Definition xLaneAddr := RootAt (Packed (info 1)) (InstanceSlot (SymId 2)).
Definition yLaneAddr := RootAt (Packed (info 1)) (InstanceSlot (SymId 3)).
Definition unsafeSelfOverlapEffect : EdgeEffect :=
  ([], [(Joined (Packed (info 2)) (More xLaneAddr (More xLaneAddr NoMore)), val 2 1)]).
Definition raceY0Effect : EdgeEffect := ([], [(yLaneAddr, val 1 0)]).
Definition raceY1Effect : EdgeEffect := ([], [(yLaneAddr, val 1 1)]).

Example effectsDisjoint_d7_invalid_dominates_unsafe :
  (match activate laneDesign 3 selfOverlapProc (partialEnter laneSnapshot) with
   | Done ((_, bs), ns) => (bs, ns)
   | _ => ([], []) end) = unsafeSelfOverlapEffect /\
  effectFootprint laneDesign unsafeSelfOverlapEffect = Unsafe /\
  effectsDisjoint laneDesign [unsafeSelfOverlapEffect; raceY0Effect; raceY1Effect] = Invalid /\
  effectsDisjoint laneDesign [raceY0Effect; unsafeSelfOverlapEffect; raceY1Effect] = Invalid /\
  effectsDisjoint laneDesign [raceY0Effect; raceY1Effect; unsafeSelfOverlapEffect] = Invalid /\
  indexedEffectsDisjoint (indexDesign laneDesign)
    [unsafeSelfOverlapEffect; raceY0Effect; raceY1Effect] = Invalid /\
  indexedEffectsDisjoint (indexDesign laneDesign)
    [raceY0Effect; raceY1Effect; unsafeSelfOverlapEffect] = Invalid /\
  effectsDisjoint laneDesign [unsafeSelfOverlapEffect; raceY0Effect] = Unsafe /\
  replayEffects laneDesign (partialEnter laneSnapshot)
    [unsafeSelfOverlapEffect; raceY0Effect; raceY1Effect] = Invalid /\
  replayEffects laneDesign (partialEnter laneSnapshot)
    [raceY0Effect; raceY1Effect; unsafeSelfOverlapEffect] = Invalid /\
  replayEffects laneDesign (partialEnter laneSnapshot)
    [unsafeSelfOverlapEffect; raceY0Effect] = Unsafe.
Proof. repeat split; vm_compute; reflexivity. Qed.
Print Assumptions effectsDisjoint_d7_invalid_dominates_unsafe.

Print Assumptions EdgePhase_root_external.
Print Assumptions projectPersistent_checked.
Print Assumptions projectPersistent_canonical.
Print Assumptions edgePatch_preserves.
Print Assumptions isolatedEdge_failure_permutation.
Print Assumptions commitWrites_append.
Print Assumptions replayNBA_concat.
Print Assumptions edgeTree_opaque.
Print Assumptions EdgePhase_outputs_settled.
Print Assumptions replayEffects_permutation.
Print Assumptions replayedUpdate_permutation.
Print Assumptions writeCoveredCheck_sound.
