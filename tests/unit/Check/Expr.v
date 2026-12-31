Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.Expr.
Require Import Cyclith.Activation.Spec.Operators.
Require Import CyclithTests.IR.Structure.
Require Import CyclithTests.Check.Layout.
Import ListNotations.
Local Open Scope N_scope.

Definition arithmetic := fixture [scalar; vector;
  entry 2 (TyPackedArray (Build_DeclRange 4%Z 0%Z) (TyId 0) (info 5));
  entry 3 (TyPackedArray ascending (TyId 0) (Build_PackedInfo 4 Signed DeclaredFourState))] [].
Definition inputBit := ERead (ea 0 (TyId 0)) (SymId 0).
Definition widen n := EConvert (ea 1 (TyId n))
  (Build_Conversion (TyId 0) (TyId n) CImplicit derived) inputBit.
Definition bin n op x y := EBinary (ea 2 (TyId n)) op x y.

Example contextual_sum : PackedExpr arithmetic (bin 2 BAdd (widen 2) (widen 2)) (info 5).
Proof. apply inferPacked_sound. reflexivity. Qed.
Example missed_widening : inferPacked arithmetic (bin 2 BAdd (widen 1) (widen 1)) = None.
Proof. reflexivity. Qed.
Example independent_shift_count : inferPacked arithmetic (bin 1 BShl (widen 1) inputBit) = Some (info 4).
Proof. reflexivity. Qed.
Example comparison_width : inferPacked arithmetic (bin 1 BLt (widen 1) (widen 1)) = None.
Proof. reflexivity. Qed.
Example mixed_sign_without_conversion : inferPacked arithmetic (bin 0 BLt (widen 1) (widen 3)) = None.
Proof. reflexivity. Qed.
Example forged_read : inferPacked arithmetic (ERead (ea 0 (TyId 1)) (SymId 0)) = None.
Proof. reflexivity. Qed.
Example forged_source : inferPacked arithmetic (EConvert (ea 1 (TyId 2))
  (Build_Conversion (TyId 1) (TyId 2) CImplicit derived) inputBit) = None.
Proof. reflexivity. Qed.
Example static_unknown : inferPacked arithmetic (EConstant (ea 0 (TyId 0))
  (Build_TypedConstant (TyId 0) (StaticBits [BitX]))) = Some (info 1).
Proof. reflexivity. Qed.

Definition bus := EConcat (ea 3 (TyId 2)) (ECons inputBit (ECons (widen 1) ENil)).
Example concat_width : PackedExpr arithmetic bus (info 5).
Proof. apply inferPacked_sound. reflexivity. Qed.
Example wrong_repeat : inferPacked arithmetic
  (EReplicate (ea 2 (TyId 1)) 3 inputBit) = None.
Proof. reflexivity. Qed.
Definition matrix := fixture (entry 4 (TyPackedArray ascending (TyId 1) (info 16)) ::
  entry 5 (TyPackedArray (Build_DeclRange 1%Z 0%Z) (TyId 1) (info 8)) :: type_table arithmetic) [].
Definition part ty sel := ESelect (ea 4 (TyId ty)) (widen 4) sel.
Example packed_stride : inferPacked matrix (part 5 (IndexedPartUp inputBit 2)) = Some (info 8).
Proof. reflexivity. Qed.
Example wrong_stride : inferPacked matrix (part 1 (IndexedPartDown inputBit 2)) = None.
Proof. reflexivity. Qed.
Example fixed_slice : inferPacked matrix (part 5 (FixedPart (Build_DeclRange (-2)%Z (-1)%Z))) = Some (info 8).
Proof. reflexivity. Qed.
Example nested_index : inferPacked matrix (part 1 (ElementIndex bus)) = Some (info 4).
Proof. reflexivity. Qed.
Example malformed_index : inferPacked matrix (part 1 (ElementIndex (ERead (ea 2 (TyId 1)) (SymId 0)))) = None.
Proof. reflexivity. Qed.
Definition records := fixture (entry 3 (TyAlias (DefId 0) (TyId 2)) ::
  entry 4 (TyPackedStruct (DefId 0) (Build_NonEmpty _ (FldId 2) []) (info 5)) ::
  entry 5 (TyPackedArray (Build_DeclRange 4%Z 0%Z) (TyId 0) (info 5)) :: type_table (recordDesign 4))
  ((FldId 2, Build_FieldDecl (TyId 4) "g"%string (TyId 5) 0 0 org) :: field_table (recordDesign 4)).
Definition fieldRead ty := EMember (ea 2 (TyId 1)) (widen ty) (FldId 1).
Example alias_member : inferPacked records (fieldRead 3) = Some (info 4).
Proof. reflexivity. Qed.
Example foreign_field : inferPacked records (fieldRead 4) = None.
Proof. reflexivity. Qed.

Definition formalDecl owner := Build_Symbol "arg"%string (TyId 1) (ScId 1)
  (FunctionOwner owner) (DefId 1) FormalInput NoNet AutomaticLifetime None written.
Definition callee := Build_Function (DefId 2) (ScId 1) []
  [Build_Formal (SymId 2)] (TyId 0) (SymId 3) [] (SNull (ann 8)) AutomaticLifetime written.
Definition bitInfo2 := Build_PackedInfo 1 Unsigned DeclaredTwoState.
Definition intInfo := Build_PackedInfo 32 Signed DeclaredTwoState.
Definition calls owner := Build_TypedDesign
  (entry 4 (TyIntegral (Build_AtomicIntegralInfo AtomBit bitInfo2)) ::
   entry 5 (TyIntegral (Build_AtomicIntegralInfo AtomInt intInfo)) :: type_table arithmetic)
  [] ((SymId 2,formalDecl owner) :: symbol_table arithmetic) [] [] [(FnId 0,callee)] [] [] [] []
  (design_roots arithmetic).
Definition callDesign := calls (FnId 0).
Definition invoke n xs := ECall (ea 9 (TyId n)) (FnId 0) xs.
Definition singleArg x := ECons x ENil.
Example converted_actual : PackedExpr callDesign (invoke 0 (singleArg (widen 1))) (info 1).
Proof. apply inferPacked_sound. reflexivity. Qed.
Example missing_argument : inferExpr callDesign (invoke 0 ENil) = None.
Proof. reflexivity. Qed.
Example foreign_formal : inferExpr (calls (FnId 1)) (invoke 0 (singleArg (widen 1))) = None.
Proof. reflexivity. Qed.
Example wrong_argument_sign : inferExpr callDesign (invoke 0 (singleArg (widen 3))) = None.
Proof. reflexivity. Qed.
Example wrong_return : inferExpr callDesign (invoke 1 (singleArg (widen 1))) = None.
Proof. reflexivity. Qed.
Example bad_actual_tree : inferExpr callDesign (invoke 0 (singleArg (ERead (ea 7 (TyId 1)) (SymId 99)))) = None.
Proof. reflexivity. Qed.
Definition builtin n op x := EBuiltinValue (ea 10 (TyId n)) op x.
Example count_type : inferPacked callDesign (builtin 5 CountOnes (widen 1)) = Some intInfo.
Proof. reflexivity. Qed.
Example onehot_type : inferPacked callDesign (builtin 4 OneHot (widen 1)) = Some bitInfo2.
Proof. reflexivity. Qed.
Example onehot0_domain : inferPacked callDesign (builtin 0 OneHotZero inputBit) = None.
Proof. reflexivity. Qed.
Example signing_in_call : inferPacked callDesign (invoke 0 (singleArg
  (builtin 1 SigningUnsigned (builtin 3 SigningSigned (widen 1))))) = Some (info 1).
Proof. reflexivity. Qed.

(* P1-6 regression: 2D packed-array TyEnum unwraps its base type for select,
   producing 4-bit element width matching Activation's Spec/Operators.dimension. *)
Definition enum2d := fixture (entry 6 (TyEnum (DefId 0) (TyId 5) (info 8)
  (Build_NonEmpty _ (Build_EnumMember (SymId 0) "E0"%string (repeat Bit0 8) written) [])) ::
  type_table matrix) [].
Example enum_2d_select_4bit :
  PackedExpr enum2d (ESelect (ea 4 (TyId 1)) (widen 6) (ElementIndex inputBit)) (info 4).
Proof. apply inferPacked_sound. reflexivity. Qed.
Example enum_2d_select_1bit_rejected :
  inferPacked enum2d (ESelect (ea 4 (TyId 0)) (widen 6) (ElementIndex inputBit)) = None.
Proof. reflexivity. Qed.
Example enum_2d_matches_activation :
  dimension enum2d (List.length (type_table enum2d)) (TyId 6) =
    Some (Build_DeclRange 1%Z 0%Z, 4%positive) /\
  elementOf enum2d (TyId 6) (info 8) = Some (info 4).
Proof. split; reflexivity. Qed.
Print Assumptions enum_2d_select_4bit.
Print Assumptions enum_2d_matches_activation.

(* Signed enum alias over logic signed [3:0] selects an unsigned 1-bit element
   (matching Slang v9.1 packed_selection.sv). *)
Definition signedBitInfo := Build_PackedInfo 1 Signed DeclaredFourState.
Definition signedVecInfo := Build_PackedInfo 4 Signed DeclaredFourState.
Definition enumAliasSigned := fixture
  (entry 10 (TyAlias (DefId 0) (TyId 9)) ::
   entry 9 (TyEnum (DefId 0) (TyId 8) signedVecInfo
     (Build_NonEmpty _ (Build_EnumMember (SymId 0) "ZERO"%string (repeat Bit0 4) written) [])) ::
   entry 8 (TyPackedArray (Build_DeclRange 3%Z 0%Z) (TyId 7) signedVecInfo) ::
   entry 7 (TyIntegral (Build_AtomicIntegralInfo AtomLogic signedBitInfo)) ::
   type_table matrix) [].
Example enum_signed_alias_select_unsigned_bit :
  PackedExpr enumAliasSigned
    (ESelect (ea 4 (TyId 0)) (widen 10) (ElementIndex inputBit)) (info 1) /\
  elementOf enumAliasSigned (TyId 10) signedVecInfo = Some (info 1).
Proof. split; [apply inferPacked_sound; reflexivity|reflexivity]. Qed.
Print Assumptions enum_signed_alias_select_unsigned_bit.

(* P1-1 regression: 1-bit scalar-base TyEnum (logic/bit/reg/logic signed)
   admits bit-select and part-select, while bare 1-bit scalars remain rejected. *)
Definition enum1bit := fixture
  (entry 10 (TyEnum (DefId 0) (TyId 0) (info 1)
     (Build_NonEmpty _ (Build_EnumMember (SymId 0) "A0"%string [Bit0] written) [])) ::
   entry 11 (TyIntegral (Build_AtomicIntegralInfo AtomBit bitInfo2)) ::
   entry 12 (TyEnum (DefId 0) (TyId 11) bitInfo2
     (Build_NonEmpty _ (Build_EnumMember (SymId 0) "B0"%string [Bit0] written) [])) ::
   entry 13 (TyIntegral (Build_AtomicIntegralInfo AtomReg (info 1))) ::
   entry 14 (TyEnum (DefId 0) (TyId 13) (info 1)
     (Build_NonEmpty _ (Build_EnumMember (SymId 0) "R0"%string [Bit0] written) [])) ::
   entry 15 (TyIntegral (Build_AtomicIntegralInfo AtomLogic signedBitInfo)) ::
   entry 16 (TyEnum (DefId 0) (TyId 15) signedBitInfo
     (Build_NonEmpty _ (Build_EnumMember (SymId 0) "S0"%string [Bit0] written) [])) ::
   type_table arithmetic) [].
Example enum_1bit_scalar_selects :
  PackedExpr enum1bit (ESelect (ea 4 (TyId 0)) (widen 10) (ElementIndex inputBit)) (info 1) /\
  PackedExpr enum1bit (ESelect (ea 4 (TyId 0)) (widen 10) (FixedPart (Build_DeclRange 0%Z 0%Z))) (info 1) /\
  PackedExpr enum1bit (ESelect (ea 4 (TyId 0)) (widen 10) (IndexedPartUp inputBit 1)) (info 1) /\
  PackedExpr enum1bit (ESelect (ea 4 (TyId 11)) (widen 12) (ElementIndex inputBit)) bitInfo2 /\
  PackedExpr enum1bit (ESelect (ea 4 (TyId 0)) (widen 14) (ElementIndex inputBit)) (info 1) /\
  PackedExpr enum1bit (ESelect (ea 4 (TyId 0)) (widen 16) (ElementIndex inputBit)) (info 1) /\
  inferPacked enum1bit (ESelect (ea 4 (TyId 0)) inputBit (ElementIndex inputBit)) = None /\
  inferPacked enum1bit (ESelect (ea 4 (TyId 11)) (widen 11) (ElementIndex inputBit)) = None /\
  inferPacked enum1bit (ESelect (ea 4 (TyId 0)) (widen 13) (ElementIndex inputBit)) = None.
Proof.
  repeat match goal with |- _ /\ _ => split end;
    try (apply inferPacked_sound; reflexivity); reflexivity.
Qed.
Print Assumptions enum_1bit_scalar_selects.

(* P1-2 regression: packed arrays of signed typedefs, enums, and packed structs
   preserve element signedness, while direct signed packed arrays strip it. *)
Definition signedArr8Info := Build_PackedInfo 8 Signed DeclaredFourState.
Definition signedElemArrays := fixture
  (entry 20 (TyIntegral (Build_AtomicIntegralInfo AtomLogic signedBitInfo)) ::
   entry 21 (TyPackedArray (Build_DeclRange 3%Z 0%Z) (TyId 20) signedVecInfo) ::
   entry 22 (TyAlias (DefId 0) (TyId 21)) ::
   entry 23 (TyPackedArray (Build_DeclRange 1%Z 0%Z) (TyId 22) signedArr8Info) ::
   entry 24 (TyEnum (DefId 0) (TyId 21) signedVecInfo
     (Build_NonEmpty _ (Build_EnumMember (SymId 0) "E0"%string (repeat Bit0 4) written) [])) ::
   entry 25 (TyPackedArray (Build_DeclRange 1%Z 0%Z) (TyId 24) signedArr8Info) ::
   entry 26 (TyPackedStruct (DefId 0) (Build_NonEmpty _ (FldId 0) []) signedVecInfo) ::
   entry 27 (TyPackedArray (Build_DeclRange 1%Z 0%Z) (TyId 26) signedArr8Info) ::
   entry 28 (TyPackedArray (Build_DeclRange 1%Z 0%Z) (TyId 21) signedArr8Info) ::
   type_table arithmetic)
  [(FldId 0, Build_FieldDecl (TyId 26) "v"%string (TyId 1) 0 0 org)].
Example packed_array_signed_element_preserves_sign :
  PackedExpr signedElemArrays (ESelect (ea 4 (TyId 22)) (widen 23) (ElementIndex inputBit)) signedVecInfo /\
  PackedExpr signedElemArrays (ESelect (ea 4 (TyId 24)) (widen 25) (ElementIndex inputBit)) signedVecInfo /\
  PackedExpr signedElemArrays (ESelect (ea 4 (TyId 26)) (widen 27) (ElementIndex inputBit)) signedVecInfo /\
  PackedExpr signedElemArrays (ESelect (ea 4 (TyId 1)) (widen 28) (ElementIndex inputBit)) (info 4) /\
  inferPacked signedElemArrays (ESelect (ea 4 (TyId 21)) (widen 28) (ElementIndex inputBit)) = None.
Proof.
  repeat match goal with |- _ /\ _ => split end;
    try (apply inferPacked_sound; reflexivity); reflexivity.
Qed.
Print Assumptions packed_array_signed_element_preserves_sign.
