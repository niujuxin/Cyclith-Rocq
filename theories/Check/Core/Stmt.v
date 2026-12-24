Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.Tables Cyclith.Check.Core.Layout Cyclith.Check.Core.Hierarchy Cyclith.Check.Core.Expr Cyclith.Check.Core.Target Cyclith.Check.Core.Assignment Cyclith.Check.Core.Case.

Section Statements.
Context (d : TypedDesign) (o : Owner).
Definition Integral x := exists p, PackedExpr d x p.
Definition integralb x := match inferPacked d x with Some _ => true | None => false end.
Lemma integralb_sound x : integralb x = true -> Integral x.
Proof.
  unfold integralb. destruct (inferPacked d x) as [p|] eqn:E; [|discriminate].
  intro. exists p. now apply inferPacked_sound.
Qed.
Definition TypedValue i x := SameLayout d i (exprType x) /\ exists l, WFExpr d x l.
Definition typedValueb i x := sameLayoutb d i (exprType x) &&
  match inferExpr d x with Some _ => true | None => false end.
Lemma typedValueb_sound i x : typedValueb i x = true -> TypedValue i x.
Proof.
  unfold typedValueb. rewrite andb_true_iff. intros [M V]. split; [now apply sameLayoutb_sound|].
  destruct (inferExpr d x) as [l|] eqn:E; [|discriminate]. exists l. now apply inferExpr_sound.
Qed.
Definition OwnedScope k := HasRow (scope_table d) k (fun sc => scope_owner sc = o).
Definition ownedScopeb k := rowb scope_id_eq_dec (scope_table d) k (fun sc =>
  if owner_dec (scope_owner sc) o then true else false).
Lemma ownedScopeb_sound k : ownedScopeb k = true -> OwnedScope k.
Proof.
  unfold ownedScopeb, OwnedScope. intro H. eapply rowb_sound; [|exact H].
  intros sc M. cbn beta in M. destruct (owner_dec (scope_owner sc) o); congruence.
Qed.

(* §§6.21, 12.7. Static initialization is represented separately by the
   importer. Only automatic initializers execute at a declaration site. *)
Definition LocalDecl k i (init : option Expr) := HasRow (symbol_table d) i (fun s =>
  symbol_owner s = o /\ symbol_scope s = k /\ net_kind s = NoNet /\
  (value_role s = MutableVariable \/ value_role s = LocalAutomatic) /\
  match init with None => True | Some x => symbol_lifetime s = AutomaticLifetime /\
    TypedValue (symbol_type s) x end).
Definition localDeclb k i (init : option Expr) := rowb symbol_id_eq_dec (symbol_table d) i (fun s =>
  if owner_dec (symbol_owner s) o then if scope_id_eq_dec (symbol_scope s) k then
    match net_kind s,value_role s with
    | NoNet,MutableVariable | NoNet,LocalAutomatic => match init with
      | None => true | Some x => match symbol_lifetime s with
        | AutomaticLifetime => typedValueb (symbol_type s) x | _ => false end end
    | _,_ => false end else false else false).
Lemma localDeclb_sound k i init : localDeclb k i init = true -> LocalDecl k i init.
Proof.
  unfold localDeclb, LocalDecl. intro H. eapply rowb_sound; [|exact H]. intros s M.
  cbn beta in M. destruct (owner_dec (symbol_owner s) o); [|discriminate].
  destruct (scope_id_eq_dec (symbol_scope s) k); [|discriminate].
  destruct (net_kind s), (value_role s); try discriminate.
  all: split; [assumption|split; [assumption|split; [reflexivity|split; [auto|]]]].
  all: destruct init; [destruct (symbol_lifetime s); try discriminate;
    split; [reflexivity|now apply typedValueb_sound]|exact I].
Qed.

(* §11.4.2: Slang's standalone ++/-- has the operand type. Cyclith stores
   the identity conversion explicitly; use the target only for typing. *)
Definition UpdateOK a l cv := conversion_kind cv = CImplicit /\
  conversion_from cv = exprType (targetView l) /\ conversion_to cv = exprType (targetView l) /\
  Integral (targetView l) /\ WFAssignment d o (Build_Assignment a Blocking l (DirectRhs (targetView l))).
Definition updateb a l cv := match conversion_kind cv with
  | CImplicit => if type_id_eq_dec (conversion_from cv) (exprType (targetView l)) then
    if type_id_eq_dec (conversion_to cv) (exprType (targetView l)) then
    integralb (targetView l) && checkAssignment d o (Build_Assignment a Blocking l (DirectRhs (targetView l)))
    else false else false | _ => false end.
Lemma updateb_sound a l cv : updateb a l cv = true -> UpdateOK a l cv.
Proof.
  unfold updateb, UpdateOK. destruct (conversion_kind cv); try discriminate.
  destruct (type_id_eq_dec _ _); [|discriminate]. destruct (type_id_eq_dec _ _); [|discriminate].
  rewrite andb_true_iff. intros [X Y]. split; [reflexivity|]. split; [assumption|].
  split; [assumption|]. split; [now apply integralb_sound|now apply checkAssignment_sound].
Qed.

(* §13.4: Cyclith functions have a result type; a return from a process or
   a valueless return cannot supply that result. *)
Definition ReturnOK (v : option Expr) : Prop := match o,v with
  | FunctionOwner id,Some x => HasRow (function_table d) id (fun f => TypedValue (return_type f) x)
  | _,_ => False end.
Definition returnb (v : option Expr) := match o,v with
  | FunctionOwner id,Some x => rowb function_id_eq_dec (function_table d) id (fun f => typedValueb (return_type f) x)
  | _,_ => false end.
Lemma returnb_sound v : returnb v = true -> ReturnOK v.
Proof.
  unfold returnb, ReturnOK. destruct o,v; try discriminate. intro H.
  eapply rowb_sound; [|exact H]. intros fn M. now apply typedValueb_sound.
Qed.

(* §12.7.3: even an omitted iterator consumes one array dimension. *)
Definition IteratorOK k (it : option SymbolId) : Prop := match it with
  | None => True | Some i => LocalDecl k i None /\ HasRow (symbol_table d) i (fun s =>
      value_role s = LocalAutomatic /\ symbol_lifetime s = AutomaticLifetime /\
      exists p, PackedAt d (symbol_type s) p) end.
Definition iteratorb k (it : option SymbolId) := match it with
  | None => true | Some i => localDeclb k i None && rowb symbol_id_eq_dec (symbol_table d) i (fun s =>
    match value_role s,symbol_lifetime s,packedAtb d (symbol_type s) with
    | LocalAutomatic,AutomaticLifetime,Some _ => true | _,_,_ => false end) end.
Lemma iteratorb_sound k it : iteratorb k it = true -> IteratorOK k it.
Proof.
  destruct it as [i|]; [|intro; exact I]. cbn [iteratorb IteratorOK]. rewrite andb_true_iff.
  intros [L H]. split; [now apply localDeclb_sound|]. eapply rowb_sound; [|exact H].
  intros s M. cbn beta in M. destruct (value_role s), (symbol_lifetime s); try discriminate.
  destruct (packedAtb d (symbol_type s)) as [p|] eqn:E; [|discriminate].
  split; [reflexivity|]. split; [reflexivity|]. exists p. now apply packedAtb_sound.
Qed.
Fixpoint Dimensions k i (dims : list ForeachDim) : Prop := match dims with
  | nil => True
  | cons a rest => foreach_dimension_type a = i /\ IteratorOK k (iterator_symbol a) /\
    exists id ty, Underlying d i id ty /\ match ty with
      | TyPackedArray r j _ | TyUnpackedArray r j => foreach_range a = r /\ Dimensions k j rest
      | _ => False end end.
Fixpoint dimensionsb k i (dims : list ForeachDim) := match dims with
  | nil => true
  | cons a rest => if type_id_eq_dec (foreach_dimension_type a) i then
    iteratorb k (iterator_symbol a) && match resolve d i with
      | Some (_,TyPackedArray r j _) | Some (_,TyUnpackedArray r j) =>
        if range_dec (foreach_range a) r then dimensionsb k j rest else false
      | _ => false end else false end.
Lemma dimensionsb_sound k i dims : dimensionsb k i dims = true -> Dimensions k i dims.
Proof.
  revert i. induction dims as [|a rest IH]; intro i; cbn [dimensionsb Dimensions]; [auto|].
  destruct (type_id_eq_dec _ _); [|discriminate]. rewrite andb_true_iff. intros [L H].
  split; [assumption|]. split; [now apply iteratorb_sound|]. unfold resolve in H.
  destruct (underlying _ _ _) as [[id ty]|] eqn:E; [|discriminate]. exists id,ty.
  split; [now apply underlying_sound in E|]. destruct ty; try discriminate.
  all: match type of H with context [range_dec ?x ?y] => destruct (range_dec x y) end; [split; [assumption|now apply IH]|discriminate].
Qed.

(* §12.7.1: loop headers contain effects, not arbitrary statements.
   The absence of a stop expression is legal; termination belongs to runtime fuel or optional proof automation. *)
Inductive Header : bool -> Stmt -> Prop :=
| HeaderDecl a i x : Header true (SDeclare a i x)
| HeaderAssign b a : assignment_kind a = Blocking -> Header b (SAssign a)
| HeaderUpdate b a l op form cv : Header b (SIncDec a l op form cv).
Definition headerb (init : bool) (s : Stmt) := match s with
  | SDeclare _ _ _ => init | SAssign a => match assignment_kind a with Blocking => true | _ => false end
  | SIncDec _ _ _ _ _ => true | _ => false end.
Lemma headerb_sound b s : headerb b s = true -> Header b s.
Proof.
  destruct s; cbn [headerb]; try discriminate; intro H; try subst b; constructor.
  match goal with |- assignment_kind ?a = _ => destruct (assignment_kind a) end; congruence.
Qed.
Definition ArrayExpr x := exists l, WFExpr d x l.
Definition arrayExprb x := match inferExpr d x with Some _ => true | None => false end.
Lemma arrayExprb_sound x : arrayExprb x = true -> ArrayExpr x.
Proof.
  unfold arrayExprb. destruct (inferExpr d x) as [l|] eqn:E; [|discriminate].
  intro. exists l. now apply inferExpr_sound.
Qed.
Fixpoint WFStmt (k : ScopeId) (s : Stmt) : Prop := match s with
  | SNull _ => True
  | SBlock _ j _ xs => OwnedScope j /\ WFSeq j None xs
  | SDeclare _ i x => LocalDecl k i x
  | SAssign a => WFAssignment d o a
  | SIncDec a l _ _ cv => UpdateOK a l cv
  | SIf _ _ x yes no => Integral x /\ WFStmt k yes /\
      match no with None => True | Some y => WFStmt k y end
  | SCase _ mode _ x arms => WFCaseHead d mode x arms /\ WFArms k arms
  | SFor _ j init stop steps body => OwnedScope j /\ WFSeq j (Some true) init /\
      (match stop with None => True | Some x => Integral x end) /\
      WFSeq j (Some false) steps /\ WFStmt j body
  | SForeach _ j x dims body => OwnedScope j /\ ArrayExpr x /\ dims <> nil /\
      Dimensions j (exprType x) dims /\ WFStmt j body
  | SRepeat _ x body => Integral x /\ WFStmt k body
  | SReturn _ x => ReturnOK x end
with WFSeq (k : ScopeId) (header : option bool) (xs : StmtSeq) : Prop := match xs with
  | SNil => True
  | SCons s rest => (match header with None => True | Some b => Header b s end) /\
      WFStmt k s /\ WFSeq k header rest end
with WFArms (k : ScopeId) (xs : CaseArmSeq) : Prop := match xs with
  | CANil => True
  | CACons _ _ s rest | CADefault _ s rest => WFStmt k s /\ WFArms k rest end.

Fixpoint checkStmt (k : ScopeId) (s : Stmt) : bool := match s with
  | SNull _ => true
  | SBlock _ j _ xs => ownedScopeb j && checkSeq j None xs
  | SDeclare _ i x => localDeclb k i x
  | SAssign a => checkAssignment d o a
  | SIncDec a l _ _ cv => updateb a l cv
  | SIf _ _ x yes no => integralb x && checkStmt k yes &&
      match no with None => true | Some y => checkStmt k y end
  | SCase _ mode _ x arms => checkCaseHead d mode x arms && checkArms k arms
  | SFor _ j init stop steps body => ownedScopeb j && checkSeq j (Some true) init &&
      (match stop with None => true | Some x => integralb x end) &&
      checkSeq j (Some false) steps && checkStmt j body
  | SForeach _ j x dims body => ownedScopeb j && arrayExprb x && (match dims with nil => false | _ => true end) &&
      dimensionsb j (exprType x) dims && checkStmt j body
  | SRepeat _ x body => integralb x && checkStmt k body
  | SReturn _ x => returnb x end
with checkSeq (k : ScopeId) (header : option bool) (xs : StmtSeq) : bool := match xs with
  | SNil => true
  | SCons s rest => (match header with None => true | Some b => headerb b s end) &&
      checkStmt k s && checkSeq k header rest end
with checkArms (k : ScopeId) (xs : CaseArmSeq) : bool := match xs with
  | CANil => true
  | CACons _ _ s rest | CADefault _ s rest => checkStmt k s && checkArms k rest end.

(* A direct mutual proof reaches the nested option in SIf as well. *)
Fixpoint checkStmt_sound k s {struct s} : checkStmt k s = true -> WFStmt k s
with checkSeq_sound k h xs {struct xs} : checkSeq k h xs = true -> WFSeq k h xs
with checkArms_sound k xs {struct xs} : checkArms k xs = true -> WFArms k xs.
Proof.
  - destruct s as [a|a j name xs|a i x|a|a l op form cv|a q x yes no|a mode q x arms|
      a j init stop steps body|a j x dims body|a x body|a x]; cbn [checkStmt WFStmt];
      rewrite ?andb_true_iff.
    + auto.
    + intros [A B]. split; [now apply ownedScopeb_sound|now apply checkSeq_sound].
    + apply localDeclb_sound.
    + apply checkAssignment_sound.
    + apply updateb_sound.
    + intros [[A B] C]. split; [now apply integralb_sound|]. split; [now apply checkStmt_sound|].
      destruct no; [now apply checkStmt_sound|exact I].
    + intros [A B]. split; [now apply checkCaseHead_sound|now apply checkArms_sound].
    + intros [[[[A B] C] D] E]. split; [now apply ownedScopeb_sound|].
      split; [now apply checkSeq_sound|]. split; [destruct stop; [now apply integralb_sound|exact I]|].
      split; [now apply checkSeq_sound|now apply checkStmt_sound].
    + intros [[[[A B] C] D] E]. split; [now apply ownedScopeb_sound|].
      split; [now apply arrayExprb_sound|]. split; [destruct dims; congruence|].
      split; [now apply dimensionsb_sound|now apply checkStmt_sound].
    + intros [A B]. split; [now apply integralb_sound|now apply checkStmt_sound].
    + apply returnb_sound.
  - destruct xs; cbn [checkSeq WFSeq]; [auto|]. rewrite !andb_true_iff.
    intros [[A B] C]. split; [destruct h; [now apply headerb_sound|exact I]|].
    split; [now apply checkStmt_sound|now apply checkSeq_sound].
  - destruct xs; cbn [checkArms WFArms]; [auto| |].
    all: rewrite andb_true_iff;
      intros [A B]; split; [now apply checkStmt_sound|now apply checkArms_sound].
Qed.
End Statements.
