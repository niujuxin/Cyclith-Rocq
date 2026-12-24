Require Export Cyclith.IR.Id.

(* StaticBit precedes enum declarations; these tags are not settling information. *)
Inductive StaticBit := Bit0 | Bit1 | BitX | BitZ.
Inductive Signedness := Unsigned | Signed.
Inductive StateDomain := DeclaredTwoState | DeclaredFourState.
Record DeclRange := { range_left : Z; range_right : Z }.
Inductive IntegralAtom := AtomBit | AtomLogic | AtomReg | AtomByte | AtomShortint
  | AtomInt | AtomLongint | AtomInteger | AtomTime.
Record PackedInfo := {
  packed_width : positive; packed_sign : Signedness; declared_state : StateDomain
}.
Record AtomicIntegralInfo := { atom : IntegralAtom; atomic_packed : PackedInfo }.
Record FieldDecl := {
  field_owner : TypeId; field_name : string; field_type : TypeId;
  declaration_index : N; packed_lsb_offset : N; field_origin : Origin
}.
Record EnumMember := {
  enum_symbol : SymbolId; enum_name : string; enum_bits : list StaticBit; enum_origin : Origin
}.
(* IEEE 1800-2023 §§6.19, 7.2, 7.4; Slang mapping in types_constants.cpp.
   Preserve TypeAliasType and EnumType identity. PackedStructType uses FieldSymbol
   offsets; PackedArrayType and FixedSizeUnpackedArrayType keep direction, since
   equal bit counts do not imply the same indexing. *)
Inductive TypeDesc := TyIntegral (info : AtomicIntegralInfo)
  | TyPackedArray (bounds : DeclRange) (element : TypeId) (packed : PackedInfo)
  | TyUnpackedArray (bounds : DeclRange) (element : TypeId)
  | TyPackedStruct (definition : DefinitionId) (members : NonEmpty FieldId) (packed : PackedInfo)
  | TyEnum (definition : DefinitionId) (base : TypeId) (packed : PackedInfo) (members : NonEmpty EnumMember)
  | TyAlias (definition : DefinitionId) (target : TypeId).
Record TypeEntry := { type_desc : TypeDesc; type_origin : Origin }.

(* Bits are LSB first; fixed unpacked elements are declaration-order. *)
(* Slang constant data (types_constants.cpp), including enum and parameter
   values (§§6.19–6.20). X/Z here describe static data, not Cyclith runtime bits. *)
Inductive StaticValue := StaticBits (bits : list StaticBit)
  | StaticElements (elements : list StaticValue).
Record TypedConstant := {
  constant_type : TypeId; constant_payload : StaticValue
}.
