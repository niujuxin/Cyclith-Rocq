(* Route B1-1: self-contained typed-IR fixtures, independent of Slang and CPUs.
   These intentionally exercise driver/race subchecks directly: initialization
   and partial-value runtime semantics belong to B1-2, not this gate. *)
Require Export Cyclith.Check.Check.
Require Export CyclithTests.IR.Structure.
Import ListNotations.
Local Open Scope N_scope.
Local Open Scope string_scope.
Local Open Scope list_scope.

Module BoundedLoopFixtures.
Definition bitT := pass_type.
Definition indexT := TyId 20.
Definition arrayT := TyId 21.
Definition matrixT := TyId 22.
Definition vectorT := TyId 23.
Definition pairT := TyId 24.
Definition unsignedT := TyId 25.
Definition types := type_table pass_core ++
  [(indexT, Build_TypeEntry (TyIntegral (Build_AtomicIntegralInfo AtomInt
      (Build_PackedInfo 32 Signed DeclaredTwoState))) written);
   (arrayT, Build_TypeEntry (TyUnpackedArray (Build_DeclRange 0 2) bitT) written);
   (matrixT, Build_TypeEntry (TyUnpackedArray (Build_DeclRange 0 1) arrayT) written);
   (vectorT, Build_TypeEntry (TyPackedArray (Build_DeclRange 5 0) bitT (packed 6)) written);
   (pairT, Build_TypeEntry (TyPackedArray (Build_DeclRange 1 0) bitT (packed 2)) written);
   (unsignedT, Build_TypeEntry (TyIntegral (Build_AtomicIntegralInfo AtomInt
      (Build_PackedInfo 32 Unsigned DeclaredTwoState))) written)].
Definition sym n name t role life := (SymId n, Build_Symbol name t (ScId 0)
  (InstanceOwner (InstId 0)) (DefId 1) role NoNet life None written).
Definition fifoSymbols :=
  [sym 10 "fifo_mem" arrayT MutableVariable StaticLifetime;
   sym 11 "fifo_err" arrayT MutableVariable StaticLifetime;
   sym 12 "fifo_break_any" arrayT MutableVariable StaticLifetime;
   sym 13 "fifo_break_d_mode" arrayT MutableVariable StaticLifetime;
   sym 14 "fifo_predbranch" arrayT MutableVariable StaticLifetime;
   sym 15 "fifo_valid_hw" arrayT MutableVariable StaticLifetime;
   sym 16 "fifo_valid" arrayT MutableVariable StaticLifetime;
   sym 17 "fifo_valid_m1" arrayT MutableVariable StaticLifetime].
Definition symbols :=
  [sym 0 "clk" bitT InputStorage StaticLifetime;
   sym 1 "rst_n" bitT InputStorage StaticLifetime;
   sym 2 "data" bitT InputStorage StaticLifetime;
   sym 3 "limit" indexT InputStorage StaticLifetime;
   sym 4 "i" indexT LocalAutomatic AutomaticLifetime;
   sym 5 "j" indexT LocalAutomatic AutomaticLifetime;
   sym 6 "matrix" matrixT MutableVariable StaticLifetime;
   sym 7 "vector" vectorT MutableVariable StaticLifetime;
   sym 8 "result" bitT MutableVariable StaticLifetime;
   sym 9 "u" unsignedT LocalAutomatic AutomaticLifetime] ++ fifoSymbols.
Definition design ps := Build_TypedDesign types [] symbols
  [(ScId 0, Build_Scope ModuleScope (InstanceOwner (InstId 0)) None None
      (map fst symbols) None written)] (definition_table pass_core) [] [] ps []
  [(InstId 0, Build_InstanceEntry (DefId 0) None (ScId 0) written "mixed_fifo" [] [] []
      (map fst symbols) (map (fun r => ProcessItem (fst r)) ps) [] [])]
  (Build_NonEmpty _ (InstId 0) []).
Definition read t n := ERead (ea 0 t) (SymId n).
Definition dst t n := LSymbol (ea 0 t) (SymId n).
Definition number t (n : Z) := EConstant (ea 0 t)
  (Build_TypedConstant t (StaticBits (map (fun k =>
    if Z.testbit n (Z.of_nat k) then Bit1 else Bit0) (seq 0 32)))).
Definition integer := number indexT.
Definition bit b := EConstant (ea 0 bitT) (Build_TypedConstant bitT (StaticBits [b])).
Definition bin op x y := EBinary (ea 0 indexT) op x y.
Definition compare op x y := EBinary (ea 0 bitT) op x y.
Definition i := read indexT 4.
Definition j := read indexT 5.
Definition cell n x := LSelect (ea 0 bitT) (dst arrayT n) (ElementIndex x).
Definition get n x := targetView (cell n x).
Definition store kind l x := SAssign (Build_Assignment (ann 0) kind l (DirectRhs x)).
Definition setIndex n x := store Blocking (dst indexT n) x.
Definition seq := fold_right SCons SNil.
Definition block xs := SBlock (ann 0) (ScId 0) UnnamedBlock (seq xs).
Definition forLoop n start stop step body := SFor (ann 0) (ScId 0)
  (seq [SDeclare (ann 0) (SymId n) (Some (integer start))]) (Some stop)
  (seq [setIndex n (bin BAdd (read indexT n) (integer step))]) body.
Definition ascending n bound body := forLoop n 0 (compare BLt (read indexT n) (integer bound)) 1 body.
Definition process n (edge : bool) body := (ProcId n, Build_Process (InstId 0) (ScId 0)
  (if edge then AlwaysFF else AlwaysComb)
  (if edge then ExplicitEvents (Build_NonEmpty _ (Build_EdgeEvent (SymId 0) Rising written) [])
   else CombinationalTrigger) body (ann 0)).
Definition footprint d edge := flat_map (fun r =>
  if Bool.eqb (edgeProcess (snd r)) edge then bodyWrites d false (snd r) else []) (process_table d).
Definition owns d edge n lane := existsb (fun s => overlaps s (BitsOf (SymId n) lane (lane+1)))
  (footprint d edge).
Definition lanes d edge n := map (owns d edge n) [0;1;2].
Definition writeCells kind ns x := block (map (fun n => store kind (cell n x) (read bitT 2)) ns).
Definition payloads := [10;11;12;13;14].
Definition fifoUpdate := process 0 true (SIf (ann 0) NoQualifier
  (EUnary (ea 0 bitT) ULogicalNot (read bitT 1))
  (ascending 4 3 (store Nonblocking (cell 15 i) (bit Bit0)))
  (Some (block [ascending 4 2 (writeCells Nonblocking payloads i);
    ascending 4 3 (store Nonblocking (cell 15 i) (read bitT 2));
    (* Debug injection is a same-driver ordered override, not a conflict. *)
    store Nonblocking (cell 10 (integer 0)) (read bitT 2)]))).
Definition fifoComb := process 1 false (block
  [writeCells Blocking payloads (integer 2);
   ascending 4 3 (store Blocking (cell 16 i) (get 15 i));
   store Blocking (cell 17 (integer 0)) (bit Bit0);
   forLoop 4 1 (compare BLt i (integer 3)) 1
     (store Blocking (cell 17 i) (get 16 (bin BSub i (integer 1))))]).
Definition fifo := design [fifoUpdate;fifoComb].
Definition loopWriter loop := process 0 true loop.
Definition lastWriter := process 1 false (store Blocking (cell 10 (integer 2)) (read bitT 2)).
Definition pair loop := design [loopWriter loop;lastWriter].
Definition writeI := store Nonblocking (cell 10 i) (read bitT 2).
Definition wholeMem := BitsOf (SymId 10) 0 3.
Definition coversWhole d p := forallb (fun lane => existsb (fun s =>
  overlaps s (BitsOf (SymId 10) lane (lane+1))) (bodyWrites d false p)) [0;1;2].
Definition rejected r := match r with Ok => false | Err _ => true end.
End BoundedLoopFixtures.
