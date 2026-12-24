Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.Stmt.
Require Import CyclithTests.IR.Structure.
Require Import CyclithTests.Check.Layout CyclithTests.Check.Expr CyclithTests.Check.Target CyclithTests.Check.Assignment CyclithTests.Check.Case.
Import ListNotations.
Local Open Scope N_scope.
Definition control := Build_TypedDesign (type_table locals) (field_table locals)
  (symbol_table locals) (scope_table pass_core) (definition_table locals) [] [] [] [] [] (design_roots locals).
Definition valid := checkStmt control here pass_scope.
Definition skipStmt := SNull (ann 0).
Definition badWrite := SAssign (stmt Blocking (dest 0 0) (DirectRhs inputBit)).
Definition branch y := SIf (ann 1) Unique inputBit skipStmt y.
Definition nested s := SCase (ann 2) ExactCase Priority inputBit
  (CADefault (ann 3) skipStmt (CACons (ann 4) (@Build_NonEmpty CaseLabel (ValueLabel inputBit) []) s CANil)).
Example nested_null : WFStmt control here pass_scope (nested (branch (Some skipStmt))).
Proof. apply checkStmt_sound. reflexivity. Qed.
Example absent_else : valid (branch None) = true.
Proof. reflexivity. Qed.
Example nested_bad_else : valid (nested (branch (Some badWrite))) = false.
Proof. reflexivity. Qed.
Definition decl x := SDeclare (ann 5) (SymId 4) (Some x).
Definition stepStmt n := SIncDec (ann 6) tmp Increment PostfixWritten (castStep 0 n).
Definition loopStmt x s := SFor (ann 7) pass_scope (SCons (decl x) SNil) (Some inputBit)
  (SCons s SNil) (SRepeat (ann 8) inputBit (branch None)).
Example for_loop : WFStmt control here pass_scope (loopStmt inputBit (stepStmt 0)).
Proof. apply checkStmt_sound. reflexivity. Qed.
Example wrong_initializer : valid (loopStmt (widen 1) (stepStmt 0)) = false.
Proof. reflexivity. Qed.
Example invalid_update : valid (loopStmt inputBit (stepStmt 1)) = false.
Proof. reflexivity. Qed.
Example declaration_in_step : valid (loopStmt inputBit (decl inputBit)) = false.
Proof. reflexivity. Qed.
Example wrong_scope : valid (SBlock (ann 0) (ScId 9) UnnamedBlock SNil) = false.
Proof. reflexivity. Qed.
Definition iterate r := SForeach (ann 9) pass_scope (widen 1)
  [Build_ForeachDim r (Some (SymId 4)) (TyId 1)] skipStmt.
Example foreach_ok : valid (iterate ascending) = true.
Proof. reflexivity. Qed.
Example foreach_wrong_bounds : valid (iterate (Build_DeclRange 9%Z 6%Z)) = false.
Proof. reflexivity. Qed.
Definition ret x := SReturn (ann 10) (Some x).
Example process_return : valid (ret inputBit) = false.
Proof. reflexivity. Qed.
Example function_return : WFStmt callDesign (FunctionOwner (FnId 0)) pass_scope (ret inputBit).
Proof. apply checkStmt_sound. reflexivity. Qed.
Example wrong_return_width : checkStmt callDesign (FunctionOwner (FnId 0)) pass_scope (ret (widen 1)) = false.
Proof. reflexivity. Qed.
