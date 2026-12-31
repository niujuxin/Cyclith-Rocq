Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.Assignment.
Require Import CyclithTests.IR.Structure.
Require Import CyclithTests.Check.Layout CyclithTests.Check.Expr CyclithTests.Check.Target.
Import ListNotations.
Local Open Scope N_scope.

Definition locals := Build_TypedDesign (type_table targets) (field_table targets)
  ((SymId 4, Build_Symbol "tmp"%string (TyId 0) pass_scope here (DefId 1)
      LocalAutomatic NoNet AutomaticLifetime None written) :: symbol_table targets)
  [] (definition_table targets) [] [] [] [] [] (design_roots targets).
Definition stmt k l rhs := Build_Assignment (ann 21) k l rhs.
Definition tmp := dest 4 0.
Example blocking_local : WFAssignment locals here (stmt Blocking tmp (DirectRhs inputBit)).
Proof. apply checkAssignment_sound. reflexivity. Qed.
Example nba_local_leaf : checkAssignment locals here (stmt Nonblocking (joined tmp)
  (DirectRhs (widen 5))) = false.
Proof. reflexivity. Qed.
Example nba_static_concat : WFAssignment locals here (stmt Nonblocking (joined (dest 3 0))
  (DirectRhs (widen 5))).
Proof. apply checkAssignment_sound. reflexivity. Qed.
Example procedural_net : checkAssignment pass_core here
  (stmt Blocking (dest 1 0) (DirectRhs inputBit)) = false.
Proof. reflexivity. Qed.
Example missing_conversion : checkAssignment locals here
  (stmt Blocking (dest 1 1) (DirectRhs inputBit)) = false.
Proof. reflexivity. Qed.
Definition castStep i j := Build_Conversion (TyId i) (TyId j) CImplicit derived.
Definition update op i := CompoundRhs (CompoundConvert (castStep 5 1)
  (CompoundBinary (ea 23 (TyId 5)) op (CapturedConvert (castStep 1 5) (CapturedOld (TyId i))) (widen 5))).
Example widened_compound : WFAssignment locals here (stmt Blocking (dest 1 1) (update BAdd 1)).
Proof. apply checkAssignment_sound. reflexivity. Qed.
Example wrong_old : checkAssignment locals here (stmt Blocking (dest 1 1) (update BAdd 0)) = false.
Proof. reflexivity. Qed.
Example invalid_operator : checkAssignment locals here (stmt Blocking (dest 1 1) (update BXnor 1)) = false.
Proof. reflexivity. Qed.
Example compound_nba : checkAssignment locals here (stmt Nonblocking (dest 1 1) (update BAdd 1)) = false.
Proof. reflexivity. Qed.

(* P1-5 regression: mixed static+automatic LConcat blocking assignments are rejected,
   while uniform automatic LConcat blocking assignments remain accepted. *)
Example blocking_mixed_concat_rejected :
  checkAssignment locals here (stmt Blocking (joined tmp) (DirectRhs (widen 5))) = false.
Proof. reflexivity. Qed.

Definition two_locals := Build_TypedDesign
  (entry 6 (TyPackedArray (Build_DeclRange 1%Z 0%Z) (TyId 0) (info 2)) :: type_table locals)
  (field_table locals)
  ((SymId 5, Build_Symbol "tmp2"%string (TyId 0) pass_scope here (DefId 1)
      LocalAutomatic NoNet AutomaticLifetime None written) :: symbol_table locals)
  [] (definition_table locals) [] [] [] [] [] (design_roots locals).
Definition localPair := LConcat (ea 14 (TyId 6)) (LCons tmp (LCons (dest 5 0) LNil)).
Example blocking_uniform_local_concat :
  WFAssignment two_locals here (stmt Blocking localPair (DirectRhs (widen 6))).
Proof. apply checkAssignment_sound. reflexivity. Qed.
Print Assumptions blocking_mixed_concat_rejected.
Print Assumptions blocking_uniform_local_concat.
