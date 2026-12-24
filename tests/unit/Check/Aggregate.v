Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.Aggregate.
Require Import CyclithTests.IR.Structure.
Require Import CyclithTests.Check.Layout CyclithTests.Check.Expr.
Import ListNotations.
Local Open Scope N_scope.
Definition down := Build_DeclRange 0%Z (-1)%Z.
Definition arr := fixture [scalar; entry 1 (TyUnpackedArray down (TyId 0));
  entry 2 (TyUnpackedArray down (TyId 1))] [].
Definition bit0 := StaticBits [Bit0].
Definition row := StaticElements [bit0;bit0].
Definition grid a b := Build_TypedConstant (TyId 2) (StaticElements [a;b]).
Example rectangle : ConstantOK arr (TyId 2) (grid row row).
Proof. apply constantOKb_sound. reflexivity. Qed.
Example ragged_same_total : constantOKb arr (TyId 2)
  (grid (StaticElements [bit0]) (StaticElements [bit0;bit0;bit0])) = false.
Proof. reflexivity. Qed.
Definition slots a b := Build_AggregatePlacement (TyId 1) [ArrayElementSlot a;ArrayElementSlot b].
Definition pairOf x y := ECons x (ECons y ENil).
Example descending_slots : PlacementOK arr (TyId 1) (slots 0%Z (-1)%Z) (pairOf inputBit inputBit).
Proof. apply placementOKb_sound. reflexivity. Qed.
Example reversed_slots : placementOKb arr (TyId 1) (slots (-1)%Z 0%Z) (pairOf inputBit inputBit) = false.
Proof. reflexivity. Qed.
Example missing_operand : placementOKb arr (TyId 1) (slots 0%Z (-1)%Z) (ECons inputBit ENil) = false.
Proof. reflexivity. Qed.
Definition fields := Build_AggregatePlacement (TyId 3)
  [PackedFieldSlot (FldId 0);PackedFieldSlot (FldId 1)].
Example struct_alias : PlacementOK records (TyId 3) fields (pairOf inputBit (widen 1)).
Proof. apply placementOKb_sound. reflexivity. Qed.
Example misplaced_field : placementOKb records (TyId 3) fields (pairOf (widen 1) inputBit) = false.
Proof. reflexivity. Qed.

Require Import Cyclith.Check.Core.Expr.
Definition pattern x := EAggregate (ea 3 (TyId 1)) PositionalPattern (slots 0%Z (-1)%Z)
  (pairOf inputBit x).
Definition pick x := ESelect (ea 4 (TyId 0)) x (ElementIndex inputBit).
Example array_arithmetic : PackedExpr arr (bin 0 BAdd (pick (pattern inputBit)) inputBit) (info 1).
Proof. apply inferPacked_sound. reflexivity. Qed.
Example malformed_child : inferExpr arr (pattern (ERead (ea 0 (TyId 0)) (SymId 9))) = None.
Proof. reflexivity. Qed.
Definition matrixValue := EConstant (ea 5 (TyId 2)) (grid row row).
Example inner_dimension : PackedExpr arr (pick (ESelect (ea 6 (TyId 1)) matrixValue
  (ElementIndex inputBit))) (info 1).
Proof. apply inferPacked_sound. reflexivity. Qed.
Example slice_preserves_rank : inferExpr arr (ESelect (ea 7 (TyId 1)) matrixValue
  (FixedPart down)) = None.
Proof. reflexivity. Qed.
Example indexed_array_slice : inferExpr arr (ESelect (ea 8 (TyId 1)) (pattern inputBit)
  (IndexedPartDown inputBit 2)) = shapeOf arr (TyId 1).
Proof. reflexivity. Qed.
Example array_as_index : inferExpr arr (ESelect (ea 9 (TyId 0)) (pattern inputBit)
  (ElementIndex (pattern inputBit))) = None.
Proof. reflexivity. Qed.
