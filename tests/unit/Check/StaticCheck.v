Require Import Cyclith.Check.Check.
Require Import CyclithTests.IR.Structure.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope N_scope.
Local Open Scope list_scope.
Print Assumptions checkDesign_sound.

(* Small, closed typed designs. 0 and 1 are top inputs, 2..4 scalar
   variables, 5 a vector, 6 a matrix and 7 a resolved wire. *)
Definition bitT := pass_type.
Definition vecT := TyId 1.
Definition rowT := TyId 2.
Definition matT := TyId 3.
Definition pairRange := Build_DeclRange 1 0.
Definition types := type_table pass_core ++
  [(vecT,Build_TypeEntry (TyPackedArray pairRange bitT (packed 2)) written);
   (rowT,Build_TypeEntry (TyUnpackedArray pairRange bitT) written);
   (matT,Build_TypeEntry (TyUnpackedArray pairRange rowT) written)].
Definition symbol i n t role net := (SymId n,Build_Symbol "s" t (ScId i)
  (InstanceOwner (InstId i)) (DefId 1) role net StaticLifetime None written).
Definition pins i n dir := (PtId n,Build_PortDecl (InstId i) "p" bitT dir (SymId n) written).
Definition vars := [symbol 0 0 bitT InputStorage NoNet; symbol 0 1 bitT InputStorage NoNet;
  symbol 0 2 bitT MutableVariable NoNet; symbol 0 3 bitT MutableVariable NoNet;
  symbol 0 4 bitT OutputStorage NoNet; symbol 0 5 vecT MutableVariable NoNet;
  symbol 0 6 matT MutableVariable NoNet; symbol 0 7 bitT InternalNet WireNet].
Definition ports := [pins 0 0 PortInput;pins 0 1 PortInput;pins 0 4 PortOutput].
Definition scope i syms := (ScId i,Build_Scope ModuleScope (InstanceOwner (InstId i))
  None None (map fst (syms : FiniteTable SymbolId Symbol)) None written).
Definition inst i parent syms ps links its children := (InstId i,Build_InstanceEntry
  (DefId 0) parent (ScId i) written "top" [] (map fst (ps : FiniteTable PortId PortDecl)) links
  (map fst (syms : FiniteTable SymbolId Symbol)) its children []).
Definition itemsOf (ps : FiniteTable ProcessId Process) := map (fun r => ProcessItem (fst r)) ps.
Definition design ps its := Build_TypedDesign types [] vars [scope 0 vars] (definition_table pass_core)
  [] [] ps ports [inst 0 None vars ports [] (itemsOf ps ++ its) []] (design_roots pass_core).
Definition readBit i := ERead (ea 0 bitT) (SymId i).
Definition dest i := LSymbol (ea 0 bitT) (SymId i).
Definition lit b := EConstant (ea 0 bitT) (Build_TypedConstant bitT (StaticBits [b])).
Definition assign k l x := SAssign (Build_Assignment (ann 0) k l (DirectRhs x)).
Definition put i := assign Blocking (dest i).
Definition nba i := assign Nonblocking (dest i).
Definition cont l x := ContinuousItem (Build_Continuous l x (ann 0)).
Definition wireTo i j := cont (dest i) (readBit j).
Definition proc i n k tr s := (ProcId n,Build_Process (InstId i) (ScId i) k tr s (ann 0)).
Definition comb n := proc 0 n AlwaysComb CombinationalTrigger.
Definition event x e := Build_EdgeEvent (SymId x) e written.
Definition trigger x e := ExplicitEvents (Build_NonEmpty _ (event x e) []).
Definition edge n := proc 0 n AlwaysFF (trigger 0 Rising).
Definition block a b := SBlock (ann 0) (ScId 0) UnnamedBlock (SCons a (SCons b SNil)).
Definition empty := SNull (ann 0).
Definition writer := edge 0 (put 2 (readBit 1)).
Definition reader i := edge 1 (nba 4 (readBit i)).
Definition pr n := ProcRow (ProcId n).
Definition cr n := ContinuousRow (InstId 0) n (OccId 0).
Definition bitSpan n := BitsOf (SymId n) 0 1.
Example combinational : StaticValid pass_core.
Proof. apply checkDesign_sound. vm_compute. reflexivity. Qed.
Example propagation_placeholder : WFPropagation pass_core.
Proof. exact (proj1 (proj2 combinational)). Qed.
Example broken : checkDesign (design [edge 0 (put 2 (readBit 90))] []) = Err (WFError "WFProcess" (pr 0)).
Proof. vm_compute. reflexivity. Qed.
Example broken_before_nba : checkDesign (design [comb 0 (nba 2 (readBit 90))] []) = Err (WFError "WFProcess" (pr 0)).
Proof. vm_compute. reflexivity. Qed.
Example startup : checkDesign (design [proc 0 0 InitialProcess InitialTrigger empty] []) =
  Err (SyncBoundaryError "InitialProcess" (pr 0)).
Proof. vm_compute. reflexivity. Qed.
Example initializer : checkDesign (design [] [DeclarationInitItem
  (Build_DeclarationInitialization (SymId 2) (lit Bit0) (ann 0))]) =
  Err (SyncBoundaryError "DeclarationInitItem" (SymRow (SymId 2))).
Proof. vm_compute. reflexivity. Qed.
Example comb_nba : checkDesign (design [comb 2 (nba 2 (readBit 1))] []) =
  Err (SyncBoundaryError "Nonblocking" (pr 2)).
Proof. vm_compute. reflexivity. Qed.
Example domains : checkDesign (design [writer;proc 0 1 AlwaysEdge (trigger 1 Rising) empty] []) =
  Err (ClockError "MultipleClocks" (pr 1) [SymId 0;SymId 1]).
Proof. vm_compute. reflexivity. Qed.
Example polarities : checkDesign (design [writer;proc 0 1 AlwaysEdge (trigger 0 Falling) empty] []) =
  Err (ClockError "MixedPolarity" (pr 1) [SymId 0]).
Proof. vm_compute. reflexivity. Qed.
Example async : checkDesign (design [proc 0 0 AlwaysFF
  (ExplicitEvents (Build_NonEmpty _ (event 0 Rising) [event 1 Falling])) empty] []) =
  Err (ClockError "MultipleEvents" (pr 0) [SymId 0;SymId 1]).
Proof. vm_compute. reflexivity. Qed.
Example gated : checkDesign (design [proc 0 0 AlwaysEdge (trigger 2 Rising) empty]
  [cont (dest 2) (EBinary (ea 0 bitT) BAnd (readBit 0) (readBit 1))]) =
  Err (ClockError "DerivedClock" (pr 0) [SymId 2]).
Proof. vm_compute. reflexivity. Qed.
Example dataClock : checkDesign (design [reader 0] []) = Err (ClockError "ClockAsData" (pr 1) [SymId 0]).
Proof. vm_compute. reflexivity. Qed.
Example driven : checkDesign (design [writer] [wireTo 0 1]) =
  Err (ClockError "InternalDriver" (cr 1) [SymId 0]).
Proof. vm_compute. reflexivity. Qed.

Definition slice i := LSelect (ea 0 bitT) (LSymbol (ea 0 vecT) (SymId 5))
  (FixedPart (Build_DeclRange i i)).
Definition element x y := LSelect (ea 0 bitT) (LSelect (ea 0 rowT)
  (LSymbol (ea 0 matT) (SymId 6)) (ElementIndex x)) (ElementIndex y).
Definition drive l := cont l (readBit 1).
Example independent : checkDesign (design [] [drive (slice 0);drive (slice 1);
  drive (element (lit Bit0) (readBit 1));drive (element (lit Bit1) (lit Bit0));
  drive (element (lit Bit1) (lit Bit1))]) = Ok.
Proof. vm_compute. reflexivity. Qed.
Example prefix_conflict : checkDesign (design [] [drive (element (lit Bit1) (readBit 1));
  drive (element (lit Bit1) (lit Bit0))]) =
  Err (DriverOverlapError (cr 0) (cr 1) (BitsOf (SymId 6) 0 2) (BitsOf (SymId 6) 1 2)).
Proof. vm_compute. reflexivity. Qed.
Example prefix_stops : checkDesign (design [] [drive (element (readBit 1) (lit Bit1));
  drive (element (lit Bit0) (lit Bit0))]) =
  Err (DriverOverlapError (cr 0) (cr 1) (BitsOf (SymId 6) 0 4) (BitsOf (SymId 6) 3 4)).
Proof. vm_compute. reflexivity. Qed.
Definition writeSlice := assign Blocking (slice 0) (readBit 1).
Example slice_conflict : checkDesign (design [comb 0 writeSlice;edge 1 writeSlice] []) =
  Err (DriverOverlapError (pr 0) (pr 1) (bitSpan 5) (bitSpan 5)).
Proof. vm_compute. reflexivity. Qed.
Example mixed_conflict : checkDesign (design [writer] [wireTo 2 1]) =
  Err (DriverOverlapError (pr 0) (cr 1) (bitSpan 2) (bitSpan 2)).
Proof. vm_compute. reflexivity. Qed.
Example wire_conflict : checkDesign (design [] [wireTo 7 0;wireTo 7 1]) =
  Err (DriverOverlapError (cr 0) (cr 1) (bitSpan 7) (bitSpan 7)).
Proof. vm_compute. reflexivity. Qed.
Example override : checkDesign (design [comb 0 (block (put 2 (lit Bit0))
  (SIf (ann 0) NoQualifier (readBit 1) (put 2 (lit Bit1)) None))] []) = Ok.
Proof. vm_compute. reflexivity. Qed.
Example private : checkDesign (design [edge 0 (block (put 2 (readBit 1)) (nba 3 (readBit 2)));
  reader 3] []) = Ok.
Proof. vm_compute. reflexivity. Qed.
Example private_state : checkDesign (design [edge 0 (put 2 (EBinary (ea 0 bitT) BAdd (readBit 2) (lit Bit1)))]
  [wireTo 4 2]) = Ok.
Proof. vm_compute. reflexivity. Qed.
Example nba_handoff : checkDesign (design [edge 0 (nba 2 (readBit 1));reader 2] []) = Ok.
Proof. vm_compute. reflexivity. Qed.
Definition race i := Err (CrossEdgeRaceError (ProcId 0) (ProcId 1) (bitSpan i) (bitSpan i)).
Example direct : checkDesign (design [writer;reader 2] []) = race 2.
Proof. vm_compute. reflexivity. Qed.
Example transitive : checkDesign (design [writer;reader 3] [wireTo 3 2]) = race 3.
Proof. vm_compute. reflexivity. Qed.
Example many_steps : checkDesign (design [writer;reader 3;comb 2 (put 3 (readBit 7))] [wireTo 7 2]) = race 3.
Proof. vm_compute. reflexivity. Qed.
Example distinct_lanes : checkDesign (design [edge 0 writeSlice;edge 1 (nba 4 (targetView (slice 1)))] []) = Ok.
Proof. vm_compute. reflexivity. Qed.

(* Runtime guards are independent of static validity. *)
Example uncovered : checkDesign (design [comb 0 (SCase (ann 0) ExactCase NoQualifier (readBit 1)
  (CACons (ann 0) (Build_NonEmpty _ (ValueLabel (lit Bit0)) []) (put 2 (lit Bit1)) CANil))] []) = Ok.
Proof. vm_compute. reflexivity. Qed.
Example cycle : checkDesign (design [] [wireTo 2 3;wireTo 3 2]) = Ok.
Proof. vm_compute. reflexivity. Qed.
Example dynamic_loop : checkDesign (design [comb 0 (SFor (ann 0) (ScId 0) SNil (Some (readBit 1))
  SNil (put 2 (lit Bit1)))] []) = Ok.
Proof. vm_compute. reflexivity. Qed.
Example guarded : checkDesign (design [comb 0 (SIf (ann 0) NoQualifier (readBit 1)
  (put 2 (EBinary (ea 0 bitT) BDiv (lit Bit1) (readBit 1))) None)] []) = Ok.
Proof. vm_compute. reflexivity. Qed.
Example dynamic_oob : checkDesign (design [] [cont (dest 4) (ESelect (ea 0 bitT)
  (ERead (ea 0 vecT) (SymId 5)) (ElementIndex (ERead (ea 0 vecT) (SymId 5))))]) = Ok.
Proof. vm_compute. reflexivity. Qed.

Definition twoRoots := Build_TypedDesign types [] [] [scope 0 [];scope 1 []]
  (definition_table pass_core) [] [] [] []
  [inst 0 None [] [] [] [] [];inst 1 None [] [] [] [] []]
  (Build_NonEmpty _ (InstId 0) [InstId 1]).
Example multiple_roots : checkDesign twoRoots = Err (SyncBoundaryError "MultipleRoots" (InstRow (InstId 1))).
Proof. vm_compute. reflexivity. Qed.

(* Child 1 clocks a register. Child 2 is combinational, with an input and
   output crossing both directions of the parent boundary. *)
Definition pins1 := [pins 1 8 PortInput;pins 1 9 PortInput].
Definition pins2 := [pins 2 11 PortInput;pins 2 12 PortOutput].
Definition syms1 := [symbol 1 8 bitT InputStorage NoNet;symbol 1 9 bitT InputStorage NoNet;
  symbol 1 10 bitT MutableVariable NoNet].
Definition syms2 := [symbol 2 11 bitT InputStorage NoNet;symbol 2 12 bitT OutputStorage NoNet].
Definition connect n b := Build_PortAssociation (PtId n) Named b (ann 0).
Definition family clk data output := Build_TypedDesign types [] (vars ++ syms1 ++ syms2)
  [scope 0 vars;scope 1 syms1;scope 2 syms2] (definition_table pass_core) [] []
  [writer;proc 1 1 AlwaysEdge (trigger 8 Rising) (nba 10 (readBit 9))] (ports ++ pins1 ++ pins2)
  [inst 0 None vars ports [] [ProcessItem (ProcId 0)] [InstId 1;InstId 2];
   inst 1 (Some (InstId 0)) syms1 pins1 [connect 8 clk;connect 9 (InputValue (readBit 3))]
     [ProcessItem (ProcId 1)] [];
   inst 2 (Some (InstId 0)) syms2 pins2 [connect 11 (InputValue (readBit data));
     connect 12 (OutputValue (dest output) (ChildResult bitT))] [wireTo 12 11] []]
  (design_roots pass_core).
Definition rawClock := InputValue (readBit 0).
Definition routed e := RoutedClock (SymId 0) e.
Example pure_link : checkDesign (family rawClock 1 3) = Ok.
Proof. vm_compute. reflexivity. Qed.
Example existing_route : checkDesign (family (routed Rising) 1 3) = Ok.
Proof. vm_compute. reflexivity. Qed.
Example wrong_route : checkDesign (family (routed Falling) 1 3) =
  Err (ClockError "DerivedClock" (pr 1) [SymId 8]).
Proof. vm_compute. reflexivity. Qed.
Example port_data : checkDesign (family rawClock 0 3) =
  Err (ClockError "ClockAsData" (ContinuousRow (InstId 2) 0 (OccId 0)) [SymId 11]).
Proof. vm_compute. reflexivity. Qed.
Example output_conflict : checkDesign (family rawClock 1 2) =
  Err (DriverOverlapError (pr 0) (PortRow (PtId 12)) (bitSpan 2) (bitSpan 2)).
Proof. vm_compute. reflexivity. Qed.
Example cross_hierarchy : checkDesign (family rawClock 2 3) = race 9.
Proof. vm_compute. reflexivity. Qed.

Definition resultId n := SymId (20+n).
Definition fnScope n := (ScId n, Build_Scope FunctionScope (FunctionOwner (FnId n))
  None None [resultId n] None written).
Definition fnSym n := (resultId n,Build_Symbol "result" bitT (ScId n) (FunctionOwner (FnId n))
  (DefId 1) FunctionResult NoNet AutomaticLifetime None written).
Definition fn n s := (FnId n,Build_Function (DefId 3) (ScId n) [] [] bitT (resultId n)
  [resultId n] s AutomaticLifetime written).
Definition functions a b c := Build_TypedDesign types [] [fnSym 1;fnSym 2;fnSym 3]
  [scope 0 [];fnScope 1;fnScope 2;fnScope 3]
  ((DefId 3,pass_def "f" FunctionDefinition) :: definition_table pass_core)
  [fn 1 a;fn 2 b;fn 3 c] [] [] [] [inst 0 None [] [] [] [] []] (design_roots pass_core).
Definition invoke n := SReturn (ann 0) (Some (ECall (ea 0 bitT) (FnId n) ENil)).
Definition leafFn := put 23 (lit Bit1).
Example dag : checkDesign (functions (invoke 2) (invoke 3) leafFn) = Ok.
Proof. vm_compute. reflexivity. Qed.
Example function_nba : checkDesign (functions (invoke 2) (invoke 3) (nba 23 (lit Bit1))) =
  Err (SyncBoundaryError "Nonblocking" (FnRow (FnId 3))).
Proof. vm_compute. reflexivity. Qed.
Example recursion : checkDesign (functions (invoke 1) (invoke 3) leafFn) =
  Err (CallRecursionError [FnId 1;FnId 1]).
Proof. vm_compute. reflexivity. Qed.
Example mutual : checkDesign (functions (invoke 2) (invoke 1) leafFn) =
  Err (CallRecursionError [FnId 1;FnId 2;FnId 1]).
Proof. vm_compute. reflexivity. Qed.

(* A top always_ff establishes the domain even when its child's .clk(clk)
   has no edge consumer. Pure unused forwarding is not a data use. *)
Definition clockChild its := Build_TypedDesign types [] (vars ++ syms2)
  [scope 0 vars;scope 2 syms2] (definition_table pass_core) [] []
  [writer] (ports ++ pins2)
  [inst 0 None vars ports [] [ProcessItem (ProcId 0)] [InstId 2];
   inst 2 (Some (InstId 0)) syms2 pins2
     [connect 11 rawClock;connect 12 (OutputValue (dest 3) (ChildResult bitT))]
     its []] (design_roots pass_core).
Example unused_clock_child : checkDesign (clockChild []) = Ok.
Proof. vm_compute. reflexivity. Qed.
Example child_clock_as_data : checkDesign (clockChild [wireTo 12 11]) =
  Err (ClockError "ClockAsData" (ContinuousRow (InstId 2) 0 (OccId 0)) [SymId 11]).
Proof. vm_compute. reflexivity. Qed.
Example unused_clock_child_domain :
  In (SymId 11) (clockSet (clockChild []) Rising (SymId 0)).
Proof. vm_compute. auto. Qed.
