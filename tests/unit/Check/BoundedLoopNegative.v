Require Import CyclithTests.Check.BoundedLoopFixtures.
Import ListNotations BoundedLoopFixtures.
Local Open Scope N_scope.
Local Open Scope string_scope.

(* Every failure mode must retain a conservative footprint; in particular no
   partially enumerated prefix may certify a disjoint driver. *)
Definition fallbackLoops :=
  [forLoop 4 0 (compare BLt i (read indexT 3)) 1 writeI;
   forLoop 4 0 (compare BLt i (integer 2)) 0 writeI;
   forLoop 4 2147483647 (compare BGe i (integer 0)) 1 writeI;
   ascending 4 2 (block [setIndex 4 (read indexT 3);writeI]);
   ascending 4 2 (block [SIf (ann 0) NoQualifier (read bitT 2)
      (setIndex 4 (integer 1)) None;writeI]);
   (* Exhaust any practical fixed analysis budget before reaching element 2. *)
   ascending 4 2147483647 (ascending 5 2147483647 writeI)].
Example mandatory_fallback_coverage :
  map (fun s => coversWhole (pair s) (snd (loopWriter s))) fallbackLoops = repeat true 6.
Proof. vm_compute. reflexivity. Qed.
Example mandatory_fallback_conflicts :
  map (fun s => rejected (checkDrivers (pair s))) fallbackLoops = repeat true 6.
Proof. vm_compute. reflexivity. Qed.
Example genuine_loop_conflict : rejected (checkDrivers
  (design [loopWriter (ascending 4 3 writeI);lastWriter])) = true.
Proof. vm_compute. reflexivity. Qed.
Definition blockingZero := process 0 true (store Blocking (cell 10 (integer 0)) (read bitT 2)).
Definition raceReader x := process 1 true (ascending 5 2
  (store Nonblocking (dst bitT 8) (get 10 x))).
Example genuine_loop_race : rejected (checkRaces (design [blockingZero;raceReader j])) = true.
Proof. vm_compute. reflexivity. Qed.
Example genuine_loop_race_exact : checkRaces (design [blockingZero;raceReader j]) =
  Err (CrossEdgeRaceError (ProcId 0) (ProcId 1)
    (BitsOf (SymId 10) 0 1) (BitsOf (SymId 10) 0 1)).
Proof. vm_compute. reflexivity. Qed.
Example dynamic_read_race : rejected (checkRaces
  (design [blockingZero;raceReader (read indexT 3)])) = true.
Proof. vm_compute. reflexivity. Qed.
Example dynamic_read_race_exact : checkRaces
  (design [blockingZero;raceReader (read indexT 3)]) =
  Err (CrossEdgeRaceError (ProcId 0) (ProcId 1)
    (BitsOf (SymId 10) 0 1) wholeMem).
Proof. vm_compute. reflexivity. Qed.
(* A target selector is an observation, even for NBA destinations. *)
Definition selectorWriter := process 0 true (setIndex 3 (integer 0)).
Definition selectorReader := process 1 true (ascending 4 2
  (store Nonblocking (cell 10 (read indexT 3)) (read bitT 2))).
Example selector_dependency_race : rejected (checkRaces (design [selectorWriter;selectorReader])) = true.
Proof. vm_compute. reflexivity. Qed.
Example selector_dependency_race_exact : checkRaces (design [selectorWriter;selectorReader]) =
  Err (CrossEdgeRaceError (ProcId 0) (ProcId 1)
    (BitsOf (SymId 3) 0 32) (BitsOf (SymId 3) 0 32)).
Proof. vm_compute. reflexivity. Qed.
Definition controlReader := process 1 true (forLoop 4 0
  (compare BLt i (read indexT 3)) 1 (store Nonblocking (dst bitT 8) (read bitT 2))).
Example control_dependency_race : rejected (checkRaces (design [selectorWriter;controlReader])) = true.
Proof. vm_compute. reflexivity. Qed.
Example control_dependency_race_exact : checkRaces (design [selectorWriter;controlReader]) =
  Err (CrossEdgeRaceError (ProcId 0) (ProcId 1)
    (BitsOf (SymId 3) 0 32) (BitsOf (SymId 3) 0 32)).
Proof. vm_compute. reflexivity. Qed.
Example zero_trip_nba_not_hidden : checkSync (design [process 0 false (ascending 4 0 writeI)]) =
  Err (SyncBoundaryError "Nonblocking" (ProcRow (ProcId 0))).
Proof. vm_compute. reflexivity. Qed.
(* Unknown outer selector freezes a path; known inner selectors cannot narrow
   it. This is independent of whether a loop can itself be expanded. *)
Definition nestedDynamic := LSelect (ea 0 bitT)
  (LSelect (ea 0 arrayT) (dst matrixT 6) (ElementIndex (read indexT 3)))
  (ElementIndex (integer 0)).
Example unknown_prefix_stays_whole : writes (design []) nestedDynamic = [BitsOf (SymId 6) 0 6].
Proof. vm_compute. reflexivity. Qed.

(* Exact fallback spans and diagnostics, not merely pointwise overlap tests. *)
Example mandatory_fallback_whole_spans :
  map (fun s => bodyWrites (pair s) false (snd (loopWriter s))) fallbackLoops =
  repeat [wholeMem] 6.
Proof. vm_compute. reflexivity. Qed.
Example mandatory_fallback_exact_conflicts :
  map (fun s => checkDrivers (pair s)) fallbackLoops = repeat
    (Err (DriverOverlapError (ProcRow (ProcId 0)) (ProcRow (ProcId 1))
      wholeMem (BitsOf (SymId 10) 2 3))) 6.
Proof. vm_compute. reflexivity. Qed.
Example genuine_loop_exact_conflict : checkDrivers (pair (ascending 4 3 writeI)) =
  Err (DriverOverlapError (ProcRow (ProcId 0)) (ProcRow (ProcId 1))
    (BitsOf (SymId 10) 2 3) (BitsOf (SymId 10) 2 3)).
Proof. vm_compute. reflexivity. Qed.
Definition combRelay := process 2 false (ascending 4 3
  (store Blocking (cell 16 i) (get 10 i))).
Definition relayReader := process 1 true (ascending 5 2
  (store Nonblocking (dst bitT 8) (get 16 j))).
Example genuine_race_via_comb_flow : checkRaces
  (design [blockingZero;relayReader;combRelay]) =
  Err (CrossEdgeRaceError (ProcId 0) (ProcId 1)
    (BitsOf (SymId 16) 0 1) (BitsOf (SymId 16) 0 1)).
Proof. vm_compute. reflexivity. Qed.
Definition clockPort := (PtId 0, Build_PortDecl (InstId 0) "clk" bitT PortInput (SymId 0) written).
Definition withClockPort ps := let d := design ps in Build_TypedDesign
  (type_table d) (field_table d) (symbol_table d) (scope_table d) (definition_table d)
  (function_table d) (package_table d) (process_table d) [clockPort]
  [(InstId 0, Build_InstanceEntry (DefId 0) None (ScId 0) written "clock_data" [] [PtId 0] []
    (map fst symbols) (map (fun r => ProcessItem (fst r)) ps) [] [])] (design_roots d).
Example zero_trip_clock_as_data_not_hidden : checkClock (withClockPort
  [process 0 true (SNull (ann 0));process 1 false (ascending 4 0
    (store Blocking (dst bitT 8) (read bitT 0)))]) =
  Err (ClockError "ClockAsData" (ProcRow (ProcId 1)) [SymId 0]).
Proof. vm_compute. reflexivity. Qed.
