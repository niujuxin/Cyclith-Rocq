(* The public entry point alone must expose every syntax component. *)
Require Import Cyclith.IR.IR.
Import ListNotations.
Open Scope N_scope.
Open Scope string_scope.

Definition source0 : SourceAnchor :=
  {| source_occurrence := SrcOccId 0;
     anchor_span := {| source_file := FlId 0; begin_byte := 0; end_byte := 8 |} |}.
Definition written : Origin := WrittenOrigin source0 (Some (InstId 0)).
Definition derived : Origin := AnchoredDerivedOrigin ImplicitInserted
  {| ne_head := source0; ne_tail := [] |} (Some (InstId 0)).
Definition ann (n : N) : NodeAnn := {| occurrence := OccId n; node_origin := written |}.
Definition ea (n : N) (t : TypeId) : ExprAnn := {| node_ann := ann n; result_type := t |}.
Definition t2 := TyId 2.
Definition t4 := TyId 4.
Definition t8 := TyId 8.
Definition t9 := TyId 9.
Definition packed (w : positive) : PackedInfo :=
  {| packed_width := w; packed_sign := Unsigned; declared_state := DeclaredFourState |}.
Definition mixed_packed : TypeDesc :=
  TyPackedArray {| range_left := (-1)%Z; range_right := 0%Z |} (TyId 3) (packed 6%positive).
Definition inner_packed : TypeDesc :=
  TyPackedArray {| range_left := 1%Z; range_right := (-1)%Z |} (TyId 1) (packed 3%positive).
Definition descending_unpacked : TypeDesc :=
  TyUnpackedArray {| range_left := 1%Z; range_right := (-1)%Z |} t4.
Definition xz_constant : TypedConstant :=
  {| constant_type := t4; constant_payload := StaticBits [BitZ; BitX; Bit0; Bit1] |}.
Definition unpacked_constant : StaticValue :=
  StaticElements [StaticBits [Bit1; Bit0]; StaticBits [Bit0; Bit1]].
Definition conversion89 : Conversion :=
  {| conversion_from := t8; conversion_to := t9; conversion_kind := CImplicit;
     conversion_origin := derived |}.
Definition widened_read : Expr := EConvert (ea 1 t9) conversion89 (ERead (ea 2 t8) (SymId 0)).
Definition contextual_add : Expr := EBinary (ea 3 t9) BAdd widened_read
  (EConvert (ea 4 t9) conversion89 (ERead (ea 5 t8) (SymId 1))).
Definition aggregate : Expr := EAggregate (ea 6 t4) StructuredPattern
  {| placement_type := t4; placement_slots := [PackedFieldSlot (FldId 0); PackedFieldSlot (FldId 1)] |}
  (ECons (ERead (ea 7 t2) (SymId 2)) (ECons (ERead (ea 8 t2) (SymId 3)) ENil)).
Definition slice_target (n : N) (index : SymbolId) : LValue :=
  LSelect (ea n t2) (LSymbol (ea (n+1) t8) (SymId 4))
    (IndexedPartUp (ERead (ea (n+2) t2) index) 2%positive).
Definition dynamic_concat_nba : Stmt := SAssign
  {| assignment_ann := ann 10; assignment_kind := Nonblocking;
     assignment_target := LConcat (ea 11 t4)
       (LCons (slice_target 12 (SymId 5)) (LCons (slice_target 15 (SymId 6)) LNil));
     assignment_rhs := DirectRhs (ERead (ea 18 t4) (SymId 7)) |}.
Definition compound : Stmt := SAssign
  {| assignment_ann := ann 20; assignment_kind := Blocking;
     assignment_target := slice_target 21 (SymId 5);
     assignment_rhs := CompoundRhs
       (CompoundBinary (ea 24 t2) BAdd (CapturedOld t2)
         (ERead (ea 25 t2) (SymId 7))) |}.
Definition output_context := OutputConvert conversion89 (ChildResult t8).
Definition field_sample : FieldDecl :=
  {| field_owner := t4; field_name := "lo"; field_type := t2;
     declaration_index := 1; packed_lsb_offset := 0; field_origin := written |}.
Definition enum_sample : TypeDesc := TyEnum (DefId 8) t2 (packed 2%positive)
  {| ne_head := {| enum_symbol := SymId 40; enum_name := "IDLE";
                  enum_bits := [Bit0; Bit0]; enum_origin := written |}; ne_tail := [] |}.
Definition struct_sample : TypeDesc := TyPackedStruct (DefId 9)
  {| ne_head := FldId 0; ne_tail := [FldId 1] |} (packed 4%positive).
Definition case_sample : Stmt := SCase (ann 60) StaticCaseZ Unique
  (ERead (ea 61 t2) (SymId 0))
  (CACons (ann 62)
    {| ne_head := MaskLabel {| mask_width := 2%positive;
       care_bits := [false; true]; value_bits := [false; true];
       original_case_bits := [BitZ; Bit1] |}; ne_tail := [] |}
    (SNull (ann 63)) (CADefault (ann 64) (SNull (ann 65)) CANil)).

Fail Definition mixed_ids : SymbolId := InstId 0.
Fail Definition mixed_type_ids : TypeId := SymId 0.
Fail Definition hole_in_expr : Expr := ChildResult t8.
Fail Definition old_value_in_expr : Expr := CapturedOld t8.
Fail Definition assignment_in_expr : Expr := dynamic_concat_nba.
Fail Definition expression_target : LValue := ERead (ea 0 t8) (SymId 0).
Fail Definition effectful_selector : Selection := ElementIndex dynamic_concat_nba.
Fail Definition output_context_operand : Expr := EConvert (ea 0 t9) conversion89 output_context.

Example xz_distinct : BitX <> BitZ. Proof. discriminate. Qed.
Example domain_distinct : DeclaredTwoState <> DeclaredFourState. Proof. discriminate. Qed.
Example namespaces_injective : SymId 0 <> SymId 1. Proof. discriminate. Qed.
Example no_source_is_not_written : NoSourceOrigin (BuiltinTypeOrigin "int") <> written.
Proof. discriminate. Qed.
Example ascending_not_descending :
  {| range_left := (-1)%Z; range_right := 1%Z |} <>
  {| range_left := 1%Z; range_right := (-1)%Z |}.
Proof. discriminate. Qed.
Example null_not_empty_block : SNull (ann 0) <> SBlock (ann 0) (ScId 0) UnnamedBlock SNil.
Proof. discriminate. Qed.
Example absent_else_not_null :
  SIf (ann 0) NoQualifier widened_read (SNull (ann 1)) None <>
  SIf (ann 0) NoQualifier widened_read (SNull (ann 1)) (Some (SNull (ann 2))).
Proof. discriminate. Qed.
Example open_not_output : OpenOutput ExplicitOpen <>
  OutputValue (LSymbol (ea 0 t9) (SymId 0)) output_context.
Proof. discriminate. Qed.
Example blocking_not_nba : Blocking <> Nonblocking. Proof. discriminate. Qed.
Example aliases_not_layout_identity : TyAlias (DefId 10) t4 <> struct_sample.
Proof. discriminate. Qed.
Print Assumptions absent_else_not_null.
Print Assumptions ascending_not_descending.

Definition pass_type := TyId 0.
Definition pass_scope := ScId 0.
Definition pass_owner := InstId 0.
Definition pass_symbol (name : string) (role : ValueRole) (def : DefinitionId) : Symbol :=
 {| symbol_name := name; symbol_type := pass_type; symbol_scope := pass_scope;
    symbol_owner := InstanceOwner pass_owner; symbol_definition := def;
    value_role := role; net_kind := WireNet; symbol_lifetime := StaticLifetime;
    static_value := None; symbol_origin := written |}.
Definition pass_port (name : string) (dir : PortDirection) (sid : SymbolId) : PortDecl :=
 {| port_owner := pass_owner; port_name := name; port_type := pass_type;
    port_direction := dir; port_internal := sid; port_origin := written |}.
Definition pass_def (name : string) (kind : DefinitionKind) : DefinitionEntry :=
 {| definition_kind := kind; definition_name := name; definition_source := Some (SrcOccId 0);
    definition_origin := written |}.
Definition pass_continuous : Continuous :=
 {| continuous_target := LSymbol (ea 101 pass_type) (SymId 1);
    continuous_value := ERead (ea 102 pass_type) (SymId 0); continuous_ann := ann 100 |}.
Definition pass_instance : InstanceEntry :=
 {| instance_definition := DefId 0; instance_parent := None; instance_scope := pass_scope;
    instance_origin := written; display_path := "pass"; configuration := [];
    instance_ports := [PtId 0; PtId 1]; associations := [];
    declarations := [SymId 0; SymId 1]; instance_items := [ContinuousItem pass_continuous];
    selected_children := []; generated_scopes := [] |}.
Definition pass_scope_entry : Scope :=
 {| scope_kind := ModuleScope; scope_owner := InstanceOwner pass_owner; scope_parent := None;
    scope_name := Some "pass"; scope_declarations := [SymId 0; SymId 1];
    generate_occurrence := None; scope_origin := written |}.
Definition pass_core : TypedDesign :=
 {| type_table := [(pass_type, {| type_desc := TyIntegral
       {| atom := AtomLogic; atomic_packed := packed 1%positive |};
       type_origin := NoSourceOrigin (BuiltinTypeOrigin "logic") |})];
    field_table := []; symbol_table := [(SymId 0, pass_symbol "a" InputStorage (DefId 1));
      (SymId 1, pass_symbol "y" OutputStorage (DefId 2))];
    scope_table := [(pass_scope, pass_scope_entry)];
    definition_table := [(DefId 0, pass_def "pass" ModuleDefinition);
      (DefId 1, pass_def "a" ValueDeclarationDefinition); (DefId 2, pass_def "y" ValueDeclarationDefinition)];
    function_table := []; package_table := []; process_table := [];
    port_table := [(PtId 0, pass_port "a" PortInput (SymId 0)); (PtId 1, pass_port "y" PortOutput (SymId 1))];
    instance_table := [(pass_owner, pass_instance)]; design_roots := {| ne_head := pass_owner; ne_tail := [] |} |}.

Example lookup_first_duplicate : table_lookup symbol_id_eq_dec (SymId 0) [(SymId 0, true); (SymId 0, false)] = Some true.
Proof. reflexivity. Qed.
Example lookup_absent : table_lookup symbol_id_eq_dec (SymId 2) [(SymId 0, true)] = None.
Proof. reflexivity. Qed.
Example default_position_retained :
 CADefault (ann 0) (SNull (ann 1)) (CACons (ann 2) {| ne_head := ValueLabel widened_read; ne_tail := [] |} (SNull (ann 3)) CANil) <>
 CACons (ann 2) {| ne_head := ValueLabel widened_read; ne_tail := [] |} (SNull (ann 3)) (CADefault (ann 0) (SNull (ann 1)) CANil).
Proof. discriminate. Qed.
Example missing_default_not_explicit_null : CANil <> CADefault (ann 0) (SNull (ann 1)) CANil.
Proof. discriminate. Qed.
