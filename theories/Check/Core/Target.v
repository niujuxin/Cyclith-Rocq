Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.Layout Cyclith.Check.Core.Hierarchy Cyclith.Check.Core.Expr.

(* IEEE 1800-2023 §§10.3–10.4, 11.5. Slang uses the same selection
   expressions in both positions (targets.cpp). Project only for typing:
   this is not an evaluation and does not read the old destination. *)
Fixpoint targetView (l : LValue) : Expr := match l with
  | LSymbol a i => ERead a i
  | LSelect a x s => ESelect a (targetView x) s
  | LMember a x f => EMember a (targetView x) f
  | LConcat a xs => EConcat a (targetViews xs) end
with targetViews (xs : LValueSeq) : ExprSeq := match xs with
  | LNil => ENil
  | LCons x rest => ECons (targetView x) (targetViews rest) end.

(* Cyclith input storage is supplied externally. Function inputs are local
   copies. Whether a particular driver may write a net or a variable is
   checked at the enclosing assignment, not inferred from a select. *)
Inductive Writable : ValueRole -> Prop :=
| WriteOutput : Writable OutputStorage
| WriteNet : Writable InternalNet
| WriteVariable : Writable MutableVariable
| WriteLocal : Writable LocalAutomatic
| WriteFormal : Writable FormalInput
| WriteResult : Writable FunctionResult.
Definition writableb (r : ValueRole) := match r with
  | OutputStorage | InternalNet | MutableVariable | LocalAutomatic
  | FormalInput | FunctionResult => true
  | _ => false end.
Lemma writableb_sound r : writableb r = true -> Writable r.
Proof. destruct r; simpl; intro H; try discriminate; constructor. Qed.

Section Targets.
Context (d : TypedDesign) (o : Owner).
Definition WriteLeaf i := HasRow (symbol_table d) i (fun s =>
  symbol_owner s = o /\ Writable (value_role s)).
Definition leafb i := rowb symbol_id_eq_dec (symbol_table d) i (fun s =>
  if owner_dec (symbol_owner s) o then writableb (value_role s) else false).
Lemma leafb_sound i : leafb i = true -> WriteLeaf i.
Proof.
  unfold leafb, WriteLeaf. intro H. eapply rowb_sound; [|exact H].
  intros s M. cbn beta in M. destruct (owner_dec (symbol_owner s) o) in M; [|discriminate].
  split; [assumption|now apply writableb_sound].
Qed.

(* An index is an expression, never a second destination (§4.9.4).
   Concatenation overlap is a separate obligation on resolved addresses.
   IEEE 1800-2023 A.8.5 forbids concatenation as the base of a select or
   member target. *)
Fixpoint WriteAtom (l : LValue) : Prop := match l with
  | LSymbol _ i => WriteLeaf i
  | LSelect _ x _ | LMember _ x _ => WriteAtom x
  | LConcat _ _ => False end.
Fixpoint atomb (l : LValue) : bool := match l with
  | LSymbol _ i => leafb i
  | LSelect _ x _ | LMember _ x _ => atomb x
  | LConcat _ _ => false end.
Lemma atomb_sound l : atomb l = true -> WriteAtom l.
Proof.
  induction l; cbn [atomb WriteAtom]; auto using leafb_sound; discriminate.
Qed.

Fixpoint WritePath (l : LValue) : Prop := match l with
  | LSymbol _ i => WriteLeaf i
  | LSelect _ x _ | LMember _ x _ => WriteAtom x
  | LConcat _ xs => WritePaths xs end
with WritePaths (xs : LValueSeq) : Prop := match xs with
  | LNil => True
  | LCons x rest => WritePath x /\ WritePaths rest end.
Fixpoint pathb (l : LValue) : bool := match l with
  | LSymbol _ i => leafb i
  | LSelect _ x _ | LMember _ x _ => atomb x
  | LConcat _ xs => pathsb xs end
with pathsb (xs : LValueSeq) : bool := match xs with
  | LNil => true
  | LCons x rest => pathb x && pathsb rest end.
Lemma writeAtom_writePath l : WriteAtom l -> WritePath l.
Proof. destruct l; cbn [WriteAtom WritePath]; tauto. Qed.
Lemma pathb_sound l : pathb l = true -> WritePath l.
Proof.
  induction l using LValue_mut with (P0 := fun xs => pathsb xs = true -> WritePaths xs);
    cbn [pathb pathsb WritePath WritePaths]; auto using leafb_sound, atomb_sound.
  rewrite andb_true_iff. tauto.
Qed.

Definition WFTarget l shape := WritePath l /\ WFExpr d (targetView l) shape.
Definition inferTarget l := if pathb l then inferExpr d (targetView l) else None.
Theorem inferTarget_sound l shape : inferTarget l = Some shape -> WFTarget l shape.
Proof.
  unfold inferTarget. destruct (pathb l) eqn:P; [|discriminate]. intro E.
  split; [now apply pathb_sound|now apply inferExpr_sound].
Qed.
End Targets.
