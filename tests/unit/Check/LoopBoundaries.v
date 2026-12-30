Require Import CyclithTests.Check.BoundedLoopFixtures.
Import ListNotations BoundedLoopFixtures.
Local Open Scope N_scope.

Definition observedWrites s := bodyWrites (design []) false (snd (loopWriter s)).

(* A declaration before a loop with an empty initializer is the form that
   Slang emits for a declaration in the source header. *)
Definition declaredLoop := block [SDeclare (ann 0) (SymId 4) (Some (integer 0));
  SFor (ann 0) (ScId 0) SNil (Some (compare BLt i (integer 2)))
    (seq [setIndex 4 (bin BAdd i (integer 1))]) writeI].
Example split_header_precision : observedWrites declaredLoop =
  [BitsOf (SymId 10) 0 1; BitsOf (SymId 10) 1 2].
Proof. vm_compute. reflexivity. Qed.

(* The first trip reads j=0 and the next trip reads j=2. Reusing the entry
   binding on each trip would miss the conflict with the tail driver. *)
Definition staleLocal := block [SDeclare (ann 0) (SymId 5) (Some (integer 0));
  ascending 4 2 (block [store Nonblocking (cell 10 j) (read bitT 2);
                         setIndex 5 (integer 2)])].
Example stale_local_is_forgotten : rejected (checkDrivers (pair staleLocal)) = true.
Proof. vm_compute. reflexivity. Qed.

Example repeated_loop_reaches_both_lanes : lanes (pair
  (SRepeat (ann 0) (integer 2) (ascending 4 2 writeI))) true 10 = [true;true;false].
Proof. vm_compute. reflexivity. Qed.
Example no_repeat_no_writes : observedWrites (SRepeat (ann 0) (integer 0) writeI) = [].
Proof. vm_compute. reflexivity. Qed.
Example early_return_reverts_loop : observedWrites (ascending 4 1
  (block [writeI; SReturn (ann 0) (Some (integer 0))])) = [wholeMem].
Proof. vm_compute. reflexivity. Qed.

(* Neither loop exhausts the cap in isolation. Check the actual inner
   footprint rather than an out-of-bounds select, which also widens. *)
Definition nestedCost := ascending 4 64 (ascending 5 128
  (store Nonblocking (cell 10 (bin BSub j j)) (read bitT 2))).
Example nested_cost_is_cumulative : rejected (checkDrivers (pair nestedCost)) = true.
Proof. vm_compute. reflexivity. Qed.

Definition wordT := TyId 26.
Definition wordDesign := let d := design [] in Build_TypedDesign
  ((wordT,Build_TypeEntry (TyPackedArray (Build_DeclRange 31 0) bitT (packed 32)) written)
   :: type_table d) [] ((sym 18 "word"%string wordT MutableVariable StaticLifetime)
   :: symbol_table d) (scope_table d) (definition_table d) [] [] [] []
  (instance_table d) (design_roots d).
Definition wordSlices stride bound base width := bodyWrites wordDesign false
  (snd (loopWriter (forLoop 4 0 (compare BLt i (integer bound)) stride
    (store Nonblocking (LSelect (ea 0 indexT) (dst wordT 18) (IndexedPartUp base width))
      (integer 0))))).
Example stride4_nibbles : wordSlices 4 12 i 4 =
  [BitsOf (SymId 18) 0 4; BitsOf (SymId 18) 4 8; BitsOf (SymId 18) 8 12].
Proof. vm_compute. reflexivity. Qed.
Example stride8_bytes : wordSlices 8 24 i 8 =
  [BitsOf (SymId 18) 0 8; BitsOf (SymId 18) 8 16; BitsOf (SymId 18) 16 24].
Proof. vm_compute. reflexivity. Qed.
Example scaled_bytes : wordSlices 1 3 (bin BMul (integer 8) i) 8 =
  [BitsOf (SymId 18) 0 8; BitsOf (SymId 18) 8 16; BitsOf (SymId 18) 16 24].
Proof. vm_compute. reflexivity. Qed.

(* A compound update must respect the same signed fixed-width progress
   check as a direct assignment; its captured old value is a read. *)
Definition compoundLoop start stop op amount := SFor (ann 0) (ScId 0)
  (seq [setIndex 4 (integer start)]) (Some stop)
  (seq [SAssign (Build_Assignment (ann 0) Blocking (dst indexT 4)
     (CompoundRhs (CompoundBinary (ea 0 indexT) op (CapturedOld indexT) (integer amount))))])
  writeI.
Example compound_descending : observedWrites (compoundLoop 2
  (compare BGe i (integer 0)) BSub 2) = [BitsOf (SymId 10) 2 3; BitsOf (SymId 10) 0 1].
Proof. vm_compute. reflexivity. Qed.
Example compound_wrap_fallback : observedWrites (compoundLoop 0
  (compare BGe i (integer 0)) BAdd 2147483647) = [wholeMem].
Proof. vm_compute. reflexivity. Qed.
Definition reversedEach := SForeach (ann 0) (ScId 0) (read arrayT 10)
  [Build_ForeachDim (Build_DeclRange 2 0) (Some (SymId 4)) indexT] writeI.
Example foreach_descending_order : observedWrites reversedEach =
  [BitsOf (SymId 10) 2 3; BitsOf (SymId 10) 1 2; BitsOf (SymId 10) 0 1].
Proof. vm_compute. reflexivity. Qed.

(* Wrapping from UINT_MAX to zero would falsely make the predicate false.
   Both the written and observed offsets would otherwise look disjoint. *)
Definition unsignedWrap := SFor (ann 0) (ScId 0)
  (seq [SDeclare (ann 0) (SymId 9) (Some (number unsignedT 4294967295))])
  (Some (compare BGt (read unsignedT 9) (number unsignedT 0)))
  (seq [store Blocking (dst unsignedT 9)
    (EBinary (ea 0 unsignedT) BAdd (read unsignedT 9) (number unsignedT 1))])
  (let offset := EBinary (ea 0 unsignedT) BSub (read unsignedT 9) (number unsignedT 4294967295) in
   store Nonblocking (cell 10 offset) (get 16 offset)).
Example unsigned_wrap_discards_partial_footprints :
  (observedWrites unsignedWrap,
   filter (fun span => sameSymbol (storage span) (SymId 16))
     (bodyReads (design []) (snd (loopWriter unsignedWrap)))) =
  ([wholeMem], [BitsOf (SymId 16) 0 3]).
Proof. vm_compute. reflexivity. Qed.

(* Filtering the blocking log must not remove the NBA target from the
   all-writes footprint, or widen the adjacent blocking target. *)
Definition adjacentKinds := ascending 4 2 (block
  [store Blocking (cell 10 i) (get 16 i);
   store Nonblocking (cell 10 (bin BAdd i (integer 1))) (get 16 (bin BAdd i (integer 1)))]).
Example blocking_only_keeps_exact_lanes :
  bodyWrites (design []) true (snd (loopWriter adjacentKinds)) =
    [BitsOf (SymId 10) 0 1; BitsOf (SymId 10) 1 2].
Proof. vm_compute. reflexivity. Qed.
Example all_writes_and_reads_match :
  (observedWrites adjacentKinds,
   filter (fun span => sameSymbol (storage span) (SymId 16))
     (bodyReads (design []) (snd (loopWriter adjacentKinds)))) =
  ([BitsOf (SymId 10) 0 1; BitsOf (SymId 10) 1 2;
    BitsOf (SymId 10) 1 2; BitsOf (SymId 10) 2 3],
   [BitsOf (SymId 16) 0 1; BitsOf (SymId 16) 1 2;
    BitsOf (SymId 16) 1 2; BitsOf (SymId 16) 2 3]).
Proof. vm_compute. reflexivity. Qed.
