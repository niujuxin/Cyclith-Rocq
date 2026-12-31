Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.Layout Cyclith.Check.Core.Expr Cyclith.Check.Core.Target.
Require Import CyclithTests.IR.Structure.
Require Import CyclithTests.Check.Layout CyclithTests.Check.Expr.
Import ListNotations.
Local Open Scope N_scope.

Definition here := InstanceOwner pass_owner.
Definition dest i ty := LSymbol (ea 10 (TyId ty)) (SymId i).
Definition storage ty := Build_Symbol "v"%string (TyId ty) pass_scope here (DefId 1)
  MutableVariable NoNet StaticLifetime None written.
Definition targets := Build_TypedDesign (type_table records) (field_table records)
  [(SymId 0, pass_symbol "i"%string InputStorage (DefId 1)); (SymId 1,storage 1);
   (SymId 2,storage 3); (SymId 3,storage 0)] [] (definition_table records)
  [] [] [] [] [] (design_roots records).
Definition atIndex x := LSelect (ea 11 (TyId 0)) (dest 1 1) (ElementIndex x).
Definition member := LMember (ea 12 (TyId 1)) (dest 2 3) (FldId 1).
Definition joined x := LConcat (ea 13 (TyId 5)) (LCons member (LCons x LNil)).
Example input_index : WFTarget targets here (atIndex inputBit) (Packed (info 1)).
Proof. apply inferTarget_sound. reflexivity. Qed.
Example bad_index : inferTarget targets here (atIndex (ERead (ea 1 (TyId 0)) (SymId 99))) = None.
Proof. reflexivity. Qed.
Example writable_concat : WFTarget targets here (joined (dest 3 0)) (Packed (info 5)).
Proof. apply inferTarget_sound. reflexivity. Qed.
Example readonly_tail : inferTarget targets here (joined (dest 0 0)) = None.
Proof. reflexivity. Qed.
Example foreign_write : inferTarget targets (InstanceOwner (InstId 1)) member = None.
Proof. reflexivity. Qed.
Example wrong_slice : inferTarget targets here (LSelect (ea 14 (TyId 1)) (dest 1 1)
  (IndexedPartUp inputBit 2)) = None.
Proof. reflexivity. Qed.
Example wrong_storage_type : inferTarget targets here (dest 1 0) = None.
Proof. reflexivity. Qed.

(* P1-3 regression: LSelect and LMember over LConcat are rejected even when
   the projected expression view is well-typed. *)
Example select_over_concat_rejected :
  inferExpr targets (targetView (LSelect (ea 14 (TyId 0)) (joined (dest 3 0)) (ElementIndex inputBit))) =
    Some (Packed (info 1)) /\
  inferTarget targets here (LSelect (ea 14 (TyId 0)) (joined (dest 3 0)) (ElementIndex inputBit)) = None /\
  inferTarget targets here (LSelect (ea 14 (TyId 0))
    (LSelect (ea 14 (TyId 1)) (joined (dest 3 0)) (FixedPart (Build_DeclRange 3%Z 0%Z)))
    (ElementIndex inputBit)) = None.
Proof. repeat split; reflexivity. Qed.

Example member_over_concat_rejected :
  inferTarget targets here (LMember (ea 14 (TyId 1)) (joined (dest 3 0)) (FldId 1)) = None /\
  inferTarget targets here (LMember (ea 14 (TyId 1))
    (LConcat (ea 13 (TyId 3)) (LCons member (LCons (dest 3 0) LNil))) (FldId 1)) = None.
Proof. split; reflexivity. Qed.

Example nested_concat_of_atoms_accepted :
  WFTarget targets here (joined (atIndex inputBit)) (Packed (info 5)).
Proof. apply inferTarget_sound. reflexivity. Qed.
Print Assumptions nested_concat_of_atoms_accepted.
