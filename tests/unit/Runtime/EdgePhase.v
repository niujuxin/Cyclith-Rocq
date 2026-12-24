From Stdlib Require Import List ZArith.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value.
Require Import Cyclith.Activation.Exec.HMap Cyclith.Activation.Exec.Statement.
Require Import Cyclith.Activation.Spec.Address.
Require Import Cyclith.Activation.Spec.Statement.
Require Import Cyclith.Check.Core.Layout.
Require Import Cyclith.Check.Core.Target.
Require Import Cyclith.Runtime.Cycle.MTrs Cyclith.Runtime.Edge.EdgePhase.
Require Import CyclithTests.IR.Structure CyclithTests.Check.Layout.
Require Import CyclithTests.Activation.Address CyclithTests.Activation.Assignment.
Require Import CyclithTests.Check.Assignment CyclithTests.Check.Stmt.
Require Import CyclithTests.Check.Expr.
Require Import Cyclith.Activation.Spec.Operands.
Import ListNotations.

Fail Check MTrs_rep_n_certified.
Fail Check certified_child_correspondence.

Example external_root_rejected :
  EdgePhase control (fun _ => Some (Done emptyTree)) 0 [] emptyTree = Invalid.
Proof. reflexivity. Qed.

Example whole_then_partial_nba :
  commitEdges emptyEnv [[(wordAddress,val 4 9);(bitAddress,val 1 1)]] =
    Done (bind emptyEnv (InstanceSlot (SymId 1)) (val 4 11)).
Proof. vm_compute. reflexivity. Qed.

Example commit_errors_continue_and_rank :
  commitEdges emptyEnv
    [[(bitAddress,val 1 1)];
     [(wordAddress,val 1 0)]] = Invalid.
Proof. vm_compute. reflexivity. Qed.

Example partial_commit_rolls_back :
  fst (commitProcesses emptyEnv
    [[(wordAddress,val 4 9);(wordAddress,val 1 0)]]) = emptyEnv.
Proof. vm_compute. reflexivity. Qed.

Example independent_commit_continues :
  lookup (fst (commitProcesses emptyEnv
    [[(bitAddress,val 1 1)];[(wordAddress,val 4 9)]]))
    (InstanceSlot (SymId 1)) = Some (val 4 9).
Proof. vm_compute. reflexivity. Qed.

(* A root write may make a sibling's partial destination present. *)
Example overlapping_commit_error_depends_on_order :
  failure (Result.aggregate (snd (commitProcesses emptyEnv
    [[(bitAddress,val 1 1)];[(wordAddress,val 4 9)]]))) = Some ErrMissing /\
  failure (Result.aggregate (snd (commitProcesses emptyEnv
    [[(wordAddress,val 4 9)];[(bitAddress,val 1 1)]]))) = None.
Proof. vm_compute. split; reflexivity. Qed.

Example priority_includes_missing :
  @Result.aggregate unit [Missing;Exhausted;Unsafe] = Unsafe /\
  @Result.aggregate unit [Unsafe;Invalid;Exhausted;Missing] = Invalid /\
  @Result.aggregate unit [Missing;Exhausted] = Exhausted.
Proof. vm_compute. repeat split. Qed.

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
  activateProcesses control 2 (wordEnv 1 9)
    [failedAfterWrites; isolatedProcess captureWord] =
    (wordEnv 1 9, [Invalid; Done [(wordAddress,val 4 9)]]) /\
  activateEdges control 2 (wordEnv 1 9)
    [failedAfterWrites; isolatedProcess captureWord] = Invalid.
Proof. vm_compute. split; reflexivity. Qed.

(* Captures see preceding blocking writes, but pending NBAs are not committed
   during activation. Equal overlapping writes no longer cancel. *)
Example serial_capture_and_separate_commit :
  activateEdges control 1 (wordEnv 1 9)
    [isolatedProcess blockingOne; isolatedProcess blockingOne;
     isolatedProcess captureWord] =
    Done (wordEnv 1 1, [[];[];[(wordAddress,val 4 1)]]) /\
  activateEdges control 1 (wordEnv 1 9)
    [isolatedProcess (SAssign (stmt Nonblocking wordTarget (DirectRhs (widen 1))));
     isolatedProcess captureWord] =
    Done (wordEnv 1 9, [[(wordAddress,val 4 1)];[(wordAddress,val 4 9)]]).
Proof. vm_compute. split; reflexivity. Qed.

Example fresh_process_snapshot :
  activateEdges control 1 (wordEnv 1 9)
    [isolatedProcess (SAssign (stmt Blocking wordTarget (DirectRhs (widen 1))))]
    = Done (wordEnv 1 1,[[]]).
Proof. vm_compute. reflexivity. Qed.

(* This is intentionally an illegal cross-process race. Native serial
   visibility, not snapshot isolation, is the deterministic fallback. *)
Example siblings_read_serial_state :
  activateEdges control 1 (wordEnv 1 9)
    [isolatedProcess (SAssign (stmt Blocking wordTarget (DirectRhs (widen 1))));
     isolatedProcess (SAssign (stmt Blocking wordTarget (DirectRhs (targetView wordTarget))))]
    = Done (wordEnv 1 1,[[];[]]).
Proof. vm_compute. reflexivity. Qed.

Example activation_errors_do_not_short_circuit :
  activateEdges control 1 emptyEnv
    [isolatedProcess (SReturn (ann 0) (Some (targetView wordTarget)));
     isolatedProcess (SReturn (ann 0) None)] = Invalid.
Proof. vm_compute. reflexivity. Qed.

Example activation_error_priority_permutation :
  failure (activateEdges control 1 emptyEnv
    [isolatedProcess (SReturn (ann 0) None);
     isolatedProcess (SReturn (ann 0) (Some (targetView wordTarget)))]) =
  failure (activateEdges control 1 emptyEnv
    [isolatedProcess (SReturn (ann 0) (Some (targetView wordTarget)));
     isolatedProcess (SReturn (ann 0) None)]).
Proof. vm_compute. reflexivity. Qed.

Definition missingProcess := isolatedProcess
  (SReturn (ann 0) (Some (targetView tmp))).
Definition unsafeProcess := isolatedProcess (compound BDiv).
Definition exhaustedProcess := isolatedProcess
  (SFor (ann 0) pass_scope SNil None SNil skipStmt).
Definition invalidProcess := isolatedProcess (SReturn (ann 0) None).

(* These processes have state-independent errors for this environment. This
   checks priority, not unrestricted permutation invariance on illegal races. *)
Example native_activation_failure_priority :
  activateEdges control 3 (wordEnv 0 5)
    [missingProcess; exhaustedProcess] = Exhausted /\
  activateEdges control 3 (wordEnv 0 5)
    [missingProcess; exhaustedProcess; unsafeProcess] = Unsafe /\
  activateEdges control 3 (wordEnv 0 5)
    [unsafeProcess; missingProcess; invalidProcess; exhaustedProcess] = Invalid /\
  activateEdges control 3 (wordEnv 0 5)
    [invalidProcess; unsafeProcess; exhaustedProcess; missingProcess] = Invalid.
Proof. vm_compute. repeat split. Qed.

Example outputs_read_current_snapshot :
  extractOutputs [Build_PortDescriptor "q"%string (Packed (info 4)) (SymId 1)]
    (save emptyTree (wordEnv 1 9)) =
  Done (save emptyTree (bind emptyEnv (InstanceSlot (SymId 1)) (val 4 9))).
Proof. vm_compute. reflexivity. Qed.

Example output_errors_are_aggregated_by_priority :
  failure (extractOutputs
    [Build_PortDescriptor "missing"%string (Packed (info 1)) (SymId 99);
     Build_PortDescriptor "malformed"%string (Packed (info 1)) (SymId 1)]
    (save emptyTree (wordEnv 1 9))) = Some ErrInvalid /\
  failure (extractOutputs
    [Build_PortDescriptor "malformed"%string (Packed (info 1)) (SymId 1);
     Build_PortDescriptor "missing"%string (Packed (info 1)) (SymId 99)]
    (save emptyTree (wordEnv 1 9))) = Some ErrInvalid.
Proof. vm_compute. split; reflexivity. Qed.

Example successful_edge_outputs_are_unique u v o1 o2 :
  EdgePhase control (fun _ => None) 1
    [Build_PortDescriptor "q"%string (Packed (info 4)) (SymId 1)]
    (save emptyTree (wordEnv 1 9)) = Done (u,o1) ->
  EdgePhase control (fun _ => None) 1
    [Build_PortDescriptor "q"%string (Packed (info 4)) (SymId 1)]
    (save emptyTree (wordEnv 1 9)) = Done (v,o2) -> o1 = o2.
Proof. intros H1 H2. eapply EdgePhase_success_outputs_unique; eassumption. Qed.

Example ordered_nba_has_native_commit :
  Commits emptyEnv
    [(wordAddress,val 4 9);(bitAddress,val 1 1)]
    (bind emptyEnv (InstanceSlot (SymId 1)) (val 4 11)).
Proof.
  exact (commitEdges_success_native emptyEnv
    [[(wordAddress,val 4 9);(bitAddress,val 1 1)]] _ whole_then_partial_nba).
Qed.

Require Import Cyclith.Runtime.Edge.EdgeCorrectness Cyclith.Runtime.Trace.WriteCoverage.
Require Import Cyclith.Check.Check.
Require Import CyclithTests.Check.StaticCheck.

(* Both processes touch the same vector. Each NBA observes only its own
   freshly assigned lane. The initially absent vector must not be fabricated. *)
Definition laneProcess id i q := edge id (block
  (assign Blocking (slice i) (lit Bit1)) (nba q (targetView (slice i)))).
Definition laneRows := [laneProcess 0 0 2; laneProcess 1 1 3].
Definition laneDesign := design laneRows [].
Definition laneSnapshot := save emptyTree (bind emptyEnv (key 5) (val 2 0)).
Definition laneResult ps :=
  take e <- edgeLocalStateOrder laneDesign 3 laneSnapshot ps;
  Done (lookup e (key 5),lookup e (key 2),lookup e (key 3)).

Example lane_design_valid : StaticValid laneDesign.
Proof. apply checkDesign_sound. vm_compute. reflexivity. Qed.

Example sibling_lanes_and_own_read :
  laneResult (map snd laneRows) = Done (Some (val 2 3),Some (val 1 1),Some (val 1 1)) /\
  laneResult (rev (map snd laneRows)) = laneResult (map snd laneRows) /\
  edgeLocalStateOrder laneDesign 3 emptyTree (map snd laneRows) = Missing /\
  edgeLocalStateOrder laneDesign 3 emptyTree (rev (map snd laneRows)) = Missing.
Proof. vm_compute. repeat split. Qed.

Print Assumptions activation_write_footprints.
Print Assumptions sequential_isolated_equivalent.
Print Assumptions edge_unwritten_lane.
Print Assumptions EdgePhase_isolated_exact.
Print Assumptions EdgePhase_permutation.
Print Assumptions EdgePhase_trsT_permutation.
Print Assumptions EdgePhase_update_fits.
