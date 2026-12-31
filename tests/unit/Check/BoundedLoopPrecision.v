Require Import CyclithTests.Check.BoundedLoopFixtures.
Import ListNotations BoundedLoopFixtures.
Local Open Scope N_scope.

(* The FIFO_DEPTH=2 ownership oracle from ROUTE_B1_PLAN, including the
   easily-misclassified final fifo_valid_hw element. *)
Example fifo_payload_ownership :
  map (fun n => (lanes fifo true n, lanes fifo false n)) payloads =
  repeat ([true;true;false], [false;false;true]) 5.
Proof. vm_compute. reflexivity. Qed.
Example fifo_valid_hw_ownership :
  (lanes fifo true 15, lanes fifo false 15) = ([true;true;true], [false;false;false]).
Proof. vm_compute. reflexivity. Qed.
Example fifo_comb_valid_ownership :
  map (fun n => (lanes fifo true n, lanes fifo false n)) [16;17] =
  repeat ([false;false;false], [true;true;true]) 2.
Proof. vm_compute. reflexivity. Qed.
Example fifo_synchronous : checkSync fifo = Ok.
Proof. vm_compute. reflexivity. Qed.
Example fifo_disjoint : checkDrivers fifo = Ok.
Proof. vm_compute. reflexivity. Qed.
Example fifo_no_blocking_race : checkRaces fifo = Ok.
Proof. vm_compute. reflexivity. Qed.

Example ascending_precision : checkDrivers (pair (ascending 4 2 writeI)) = Ok.
Proof. vm_compute. reflexivity. Qed.
Example descending_precision : checkDrivers (pair
  (forLoop 4 1 (compare BGe i (integer 0)) (-1) writeI)) = Ok.
Proof. vm_compute. reflexivity. Qed.
Example nonunit_precision : lanes (pair
  (forLoop 4 0 (compare BLt i (integer 2)) 2 writeI)) true 10 = [true;false;false].
Proof. vm_compute. reflexivity. Qed.
Example assignment_init_precision : checkDrivers (pair (SFor (ann 0) (ScId 0)
  (seq [setIndex 4 (integer 0)]) (Some (compare BLt i (integer 2)))
  (seq [setIndex 4 (bin BAdd i (integer 1))]) writeI)) = Ok.
Proof. vm_compute. reflexivity. Qed.
Example nested_computed_precision : lanes (pair (ascending 4 1
  (ascending 5 2 (store Nonblocking (cell 10 (bin BAdd i j)) (read bitT 2)))))
  true 10 = [true;true;false].
Proof. vm_compute. reflexivity. Qed.
Definition loopRead x := process 1 true (ascending 5 2
  (store Nonblocking (dst bitT 8) (get 10 x))).
Definition blockingTail := process 0 true
  (store Blocking (cell 10 (integer 2)) (read bitT 2)).
Example loop_read_precision : checkRaces (design [blockingTail;loopRead j]) = Ok.
Proof. vm_compute. reflexivity. Qed.
Definition sliceLoop := ascending 4 2 (store Nonblocking
  (LSelect (ea 0 (TyId 24)) (dst vectorT 7) (IndexedPartUp (bin BMul i (integer 2)) 2))
  (EConstant (ea 0 (TyId 24)) (Build_TypedConstant (TyId 24) (StaticBits [Bit0;Bit0])))).
Example indexed_part_precision :
  existsb (fun s => overlaps s (BitsOf (SymId 7) 4 6))
    (bodyWrites (design [process 0 true sliceLoop]) false (snd (process 0 true sliceLoop))) = false.
Proof. vm_compute. reflexivity. Qed.

Example stride_four : bodyWrites (design []) false (snd (process 0 true
  (forLoop 4 0 (compare BLt i (integer 2)) 4 writeI))) = [BitsOf (SymId 10) 0 1].
Proof. vm_compute. reflexivity. Qed.
Example stride_eight : bodyWrites (design []) false (snd (process 0 true
  (forLoop 4 0 (compare BLt i (integer 2)) 8 writeI))) = [BitsOf (SymId 10) 0 1].
Proof. vm_compute. reflexivity. Qed.
Definition unsignedLoop := SFor (ann 0) (ScId 0)
  (seq [SDeclare (ann 0) (SymId 9) (Some (number unsignedT 0))])
  (Some (compare BLt (read unsignedT 9) (number unsignedT 2)))
  (seq [store Blocking (dst unsignedT 9)
    (EBinary (ea 0 unsignedT) BAdd (read unsignedT 9) (number unsignedT 1))])
  (store Nonblocking (cell 10 (read unsignedT 9)) (read bitT 2)).
Example unsigned_precision : bodyWrites (design []) false (snd (process 0 true unsignedLoop)) =
  [BitsOf (SymId 10) 0 1;BitsOf (SymId 10) 1 2].
Proof. vm_compute. reflexivity. Qed.
Definition foreachLoop := SForeach (ann 0) (ScId 0) (read arrayT 10)
  [Build_ForeachDim (Build_DeclRange 0 2) (Some (SymId 4)) indexT] writeI.
Example foreach_declaration_order : bodyWrites (design []) false
  (snd (process 0 true foreachLoop)) =
  [BitsOf (SymId 10) 0 1;BitsOf (SymId 10) 1 2;BitsOf (SymId 10) 2 3].
Proof. vm_compute. reflexivity. Qed.
Definition downSliceLoop := ascending 4 2 (store Nonblocking
  (LSelect (ea 0 pairT) (dst vectorT 7)
    (IndexedPartDown (bin BAdd (bin BMul i (integer 2)) (integer 1)) 2))
  (EConstant (ea 0 pairT) (Build_TypedConstant pairT (StaticBits [Bit0;Bit0])))).
Example indexed_down_precision : bodyWrites (design []) false
  (snd (process 0 true downSliceLoop)) = [BitsOf (SymId 7) 0 2;BitsOf (SymId 7) 2 4].
Proof. vm_compute. reflexivity. Qed.
Example zero_trip_no_ownership : bodyWrites (design []) false
  (snd (process 0 true (ascending 4 0 writeI))) = [].
Proof. vm_compute. reflexivity. Qed.
Definition prefixFallback := ascending 4 1 (forLoop 5 0
  (compare BLt j (read indexT 3)) 1 (store Nonblocking
    (LSelect (ea 0 bitT)
      (LSelect (ea 0 arrayT) (dst matrixT 6) (ElementIndex i))
      (ElementIndex j)) (read bitT 2))).
Example fallback_preserves_static_enclosing_prefix : bodyWrites (design []) false
  (snd (process 0 true prefixFallback)) = [BitsOf (SymId 6) 0 3].
Proof. vm_compute. reflexivity. Qed.

(* P1-7 regressions: 16-statement SBlock and 16-arm SCase preserve budget
   across non-loop prefix statements/arms and still expand a trailing loop. *)
Definition straight16_then_loop :=
  block (repeat (SNull (ann 0)) 16 ++ [ascending 4 2 writeI]).
Example block_16_expands_trailing_loop :
  bodyWrites (design []) false (snd (loopWriter straight16_then_loop)) =
  [BitsOf (SymId 10) 0 1; BitsOf (SymId 10) 1 2].
Proof. vm_compute. reflexivity. Qed.
Example block_16_disjoint_drivers :
  checkDrivers (pair straight16_then_loop) = Ok.
Proof. vm_compute. reflexivity. Qed.

Fixpoint caseArmsWithTail (n : nat) (tail : CaseArmSeq) : CaseArmSeq :=
  match n with
  | O => tail
  | S k => CACons (ann 0)
      (Build_NonEmpty _ (ValueLabel (integer (Z.of_nat k))) [])
      (SNull (ann 0)) (caseArmsWithTail k tail)
  end.
Definition case16_then_loop :=
  SCase (ann 0) ExactCase NoQualifier (read indexT 3)
    (caseArmsWithTail 15 (CADefault (ann 0) (ascending 4 2 writeI) CANil)).
Example case_16_expands_trailing_loop :
  bodyWrites (design []) false (snd (loopWriter case16_then_loop)) =
  [BitsOf (SymId 10) 0 1; BitsOf (SymId 10) 1 2].
Proof. vm_compute. reflexivity. Qed.
Example case_16_disjoint_drivers :
  checkDrivers (pair case16_then_loop) = Ok.
Proof. vm_compute. reflexivity. Qed.
Print Assumptions block_16_disjoint_drivers.
Print Assumptions case_16_disjoint_drivers.
