Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.Layout.
Require Import CyclithTests.IR.Structure.
Import ListNotations.
Local Open Scope N_scope.

Example pass_layout : WFLayouts pass_core.
Proof. apply checkLayouts_sound. reflexivity. Qed.

Definition org := NoSourceOrigin (BuiltinTypeOrigin "test"%string).
Definition entry (i : N) desc := (TyId i, Build_TypeEntry desc org).
Definition info w := Build_PackedInfo w Unsigned DeclaredFourState.
Definition scalar := entry 0 (TyIntegral (Build_AtomicIntegralInfo AtomLogic (info 1))).
Definition ascending := Build_DeclRange (-2)%Z 1%Z.
Definition vector := entry 1 (TyPackedArray ascending (TyId 0) (info 4)).
Definition fixture ts fs := Build_TypedDesign ts fs (symbol_table pass_core) []
  (definition_table pass_core) [] [] [] [] [] (design_roots pass_core).
Definition fld i ty offset := (FldId i, Build_FieldDecl (TyId 2) "f"%string (TyId ty) i offset org).
Definition recordDesign off := fixture
  [entry 2 (TyPackedStruct (DefId 0) (Build_NonEmpty _ (FldId 0) [FldId 1]) (info 5));
   vector; scalar] [fld 0 0 off; fld 1 1 0].

Example negative_bounds_and_field_order : WFLayouts (recordDesign 4).
Proof. apply checkLayouts_sound. reflexivity. Qed.
Example overlap_despite_correct_total : checkLayouts (recordDesign 3) = false.
Proof. reflexivity. Qed.
Example alias_array_cycle : checkLayouts (fixture
  [entry 0 (TyAlias (DefId 0) (TyId 1)); entry 1 (TyUnpackedArray ascending (TyId 0))] []) = false.
Proof. reflexivity. Qed.
Example bad_product : checkLayouts (fixture
  [entry 2 (TyPackedArray ascending (TyId 1) (info 15)); vector; scalar] []) = false.
Proof. reflexivity. Qed.
Definition enumDesign sign := fixture [scalar; entry 1 (TyEnum (DefId 0) (TyId 0)
  (Build_PackedInfo 1 sign DeclaredFourState)
  (Build_NonEmpty _ (Build_EnumMember (SymId 0) "a"%string [Bit0] org) []))] [].
Example enum_sign_mismatch : checkLayouts (enumDesign Signed) = false.
Proof. reflexivity. Qed.
Example enum_layout : checkLayouts (enumDesign Unsigned) = true.
Proof. reflexivity. Qed.
