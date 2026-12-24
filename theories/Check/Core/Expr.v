Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.Tables Cyclith.Check.Core.Layout Cyclith.Check.Core.Hierarchy.
Require Export Cyclith.Check.Core.Packed Cyclith.Check.Core.Aggregate.
Local Open Scope N_scope.

Section Expressions.
Context (d : TypedDesign).
Definition AtLayout i l := exists h, HasLayout d h i l.
(* IEEE 1800-2023 §13.4: CallExpression.arguments already includes the
   resolved defaults. Match each converted argument to its own formal. *)
Definition ArgumentOK fn (formal : Formal) x :=
  HasRow (symbol_table d) (formal_symbol formal) (fun s =>
    symbol_owner s = FunctionOwner fn /\ value_role s = FormalInput /\
    SameLayout d (symbol_type s) (exprType x)).
Fixpoint argumentsb fn (fs : list Formal) (xs : ExprSeq) : bool :=
  match fs,xs with
  | nil,ENil => true
  | cons arg rest,ECons x tail =>
    rowb symbol_id_eq_dec (symbol_table d) (formal_symbol arg) (fun s =>
      if owner_dec (symbol_owner s) (FunctionOwner fn) then
        match value_role s with FormalInput => sameLayoutb d (symbol_type s) (exprType x)
                              | _ => false end else false) && argumentsb fn rest tail
  | _,_ => false end.
Lemma argumentsb_sound fn fs xs : argumentsb fn fs xs = true ->
  Forall2 (ArgumentOK fn) fs (operands xs).
Proof.
  revert xs. induction fs as [|arg rest IH]; intros [|x tail]; cbn [argumentsb operands];
    try discriminate; [intro; constructor|].
  rewrite andb_true_iff. intros [H R]. constructor; [|now apply IH].
  unfold ArgumentOK. eapply rowb_sound; [|exact H]. intros s M. cbn beta in M.
  destruct (owner_dec (symbol_owner s) (FunctionOwner fn)) in M; [|discriminate].
  split; [assumption|]. destruct (value_role s); try discriminate.
  split; [reflexivity|now apply sameLayoutb_sound].
Qed.
Definition CallOK fn i xs := HasRow (function_table d) fn (fun f =>
  SameLayout d (return_type f) i /\ Forall2 (ArgumentOK fn) (formals f) (operands xs)).
Definition callb fn i xs := rowb function_id_eq_dec (function_table d) fn (fun f =>
  sameLayoutb d (return_type f) i && argumentsb fn (formals f) xs).
Lemma callb_sound fn i xs : callb fn i xs = true -> CallOK fn i xs.
Proof.
  intros H. unfold CallOK. unfold callb in H. eapply rowb_sound; [|exact H].
  intros f M. cbn beta in M. rewrite andb_true_iff in M. destruct M as [T A].
  split; [now apply sameLayoutb_sound|now apply argumentsb_sound].
Qed.

(* §§20.5, 20.9: signing conversions preserve width and state domain;
   $countones returns int, $onehot and $onehot0 return bit. *)
Definition builtinResult (op : BuiltinValueOp) (q : PackedInfo) :=
  match op with
  | CountOnes => Build_PackedInfo 32 Signed DeclaredTwoState
  | OneHot | OneHotZero => Build_PackedInfo 1 Unsigned DeclaredTwoState
  | SigningSigned => Build_PackedInfo (packed_width q) Signed (declared_state q)
  | SigningUnsigned => unsignedInfo q end.

Fixpoint WFExpr (e : Expr) (l : Layout) : Prop :=
  AtLayout (exprType e) l /\
  match e with
  | ECall _ fn xs => CallOK fn (exprType e) xs /\ WFArgs xs
  | EAggregate _ _ pl xs => PlacementOK d (exprType e) pl xs /\ WFArgs xs
  | ESelect _ x s => IndexOK s /\ exists base, WFExpr x base /\
      match base,l with
      | Unpacked _ el,_ => ArrayResult el s l
      | Packed q,Packed p => SelectionOK d (exprType x) q s p
      | _,_ => False end
  | ERead _ i => HasRow (symbol_table d) i (fun s => AtLayout (symbol_type s) l)
  | EConstant _ c => AtLayout (constant_type c) l /\ Fits l (constant_payload c)
  | _ => match l with
    | Unpacked _ _ => False
    | Packed p => match e with
  | EConvert a cv x => conversion_kind cv <> CBitstream /\
      conversion_from cv = exprType x /\ conversion_to cv = result_type a /\
      exists q, WFExpr x (Packed q)
  | EBuiltinValue _ op x => exists q, WFExpr x (Packed q) /\ p = builtinResult op q
  | EUnary _ op x => exists q, WFExpr x (Packed q) /\ numeric p = unaryResult op q
  | EBinary _ op x y => exists q r, WFExpr x (Packed q) /\ WFExpr y (Packed r) /\ BinaryOK op q r p
  | EConditional _ c x y => exists b q r, WFExpr c (Packed b) /\ WFExpr x (Packed q) /\ WFExpr y (Packed r) /\
      numeric q = numeric p /\ numeric r = numeric p
  | EConcat _ xs => exists w, SeqWidth xs w /\ numeric p = (w,Unsigned)
  | EReplicate _ n x => exists q, WFExpr x (Packed q) /\ numeric p = (n * width q,Unsigned)
  | EMember _ x fi => (exists q, WFExpr x (Packed q)) /\ MemberOK d (exprType x) fi p
  | _ => False end end
  end
with WFArgs (xs : ExprSeq) : Prop := match xs with
  | ENil => True
  | ECons x rest => (exists l, WFExpr x l) /\ WFArgs rest end
with SeqWidth (xs : ExprSeq) (w : N) : Prop := match xs with
  | ENil => w = 0
  | ECons x rest => exists q n, WFExpr x (Packed q) /\ SeqWidth rest n /\ w = width q + n end
with IndexOK (s : Selection) : Prop := match s with
  | FixedPart _ => True
  | ElementIndex x | IndexedPartUp x _ | IndexedPartDown x _ => exists q, WFExpr x (Packed q) end.

Definition PackedExpr e p := WFExpr e (Packed p).
Definition asPacked (l : option Layout) := match l with Some (Packed p) => Some p | _ => None end.
Definition matchesLayout i l := match shapeOf d i with
  | Some q => if layout_dec q l then true else false | None => false end.
Lemma matchesLayout_sound i l : matchesLayout i l = true -> AtLayout i l.
Proof.
  unfold matchesLayout, shapeOf. destruct (layoutOf _ _ _) as [q|] eqn:E; [|discriminate].
  destruct (layout_dec q l); [subst q|discriminate]. intro H.
  exists (List.length (type_table d)). now apply layoutOf_sound.
Qed.
Fixpoint inferExpr (e : Expr) : option Layout :=
  match shapeOf d (exprType e) with
  | None => None
  | Some l => if match e with
    | ECall _ fn xs => callb fn (exprType e) xs && argsOKb xs
    | EAggregate _ _ pl xs => placementOKb d (exprType e) pl xs && argsOKb xs
    | ESelect _ x s => indexOKb s && match inferExpr x,l with
      | Some (Unpacked _ el),_ => arrayResultb el s l
      | Some (Packed q),Packed p => selectionb d (exprType x) q s p
      | _,_ => false end
    | ERead _ i => rowb symbol_id_eq_dec (symbol_table d) i (fun s => matchesLayout (symbol_type s) l)
    | EConstant _ c => matchesLayout (constant_type c) l && fitsb l (constant_payload c)
    | _ => match l with
      | Unpacked _ _ => false
      | Packed p => match e with
    | EConvert a cv x => ordinary cv &&
        (if type_id_eq_dec (conversion_from cv) (exprType x) then true else false) &&
        (if type_id_eq_dec (conversion_to cv) (result_type a) then true else false) &&
        match asPacked (inferExpr x) with Some _ => true | None => false end
    | EBuiltinValue _ op x => match asPacked (inferExpr x) with
        | Some q => if packed_dec p (builtinResult op q) then true else false
        | None => false end
    | EUnary _ op x => match asPacked (inferExpr x) with
        | Some q => sameNum (numeric p) (unaryResult op q) | None => false end
    | EBinary _ op x y => match asPacked (inferExpr x), asPacked (inferExpr y) with
        | Some q, Some r => binaryOKb op q r p | _, _ => false end
    | EConditional _ c x y => match asPacked (inferExpr c), asPacked (inferExpr x), asPacked (inferExpr y) with
        | Some _, Some q, Some r => sameNum (numeric q) (numeric p) && sameNum (numeric r) (numeric p)
        | _, _, _ => false end
    | EConcat _ xs => match seqWidth xs with
        | Some w => sameNum (numeric p) (w,Unsigned) | None => false end
    | EReplicate _ n x => match asPacked (inferExpr x) with
        | Some q => sameNum (numeric p) (n * width q,Unsigned) | None => false end
    | EMember _ x fi => match asPacked (inferExpr x) with
        | Some _ => memberbPacked d (exprType x) fi p | None => false end
    | _ => false end end
    end then Some l else None
  end
with argsOKb (xs : ExprSeq) : bool := match xs with
  | ENil => true
  | ECons x rest => match inferExpr x with None => false | Some _ => argsOKb rest end end
with seqWidth (xs : ExprSeq) : option N := match xs with
  | ENil => Some 0
  | ECons x rest => match asPacked (inferExpr x), seqWidth rest with
    | Some q, Some w => Some (width q + w) | _, _ => None end end
with indexOKb (s : Selection) : bool := match s with
  | FixedPart _ => true
  | ElementIndex x | IndexedPartUp x _ | IndexedPartDown x _ =>
      match asPacked (inferExpr x) with Some _ => true | None => false end end.

Definition inferPacked e := asPacked (inferExpr e).
Lemma asPacked_some l p : asPacked l = Some p -> l = Some (Packed p).
Proof. destruct l as [[q|r el]|]; simpl; congruence. Qed.

Theorem inferExpr_sound e l : inferExpr e = Some l -> WFExpr e l.
Proof.
  revert l. induction e as [a c|a i|a cv x IH|a op x IH|a op x X y Y|a c C x X y Y|
    a xs IH|a n x IH|a x IH sel IS|a x IH fi|a fn xs IX|a op x IH|a form pl xs IX|
    |x X xs XS|x X|r|x X n|x X n] using Expr_mut with
    (P0 := fun xs => (forall w, seqWidth xs = Some w -> SeqWidth xs w) /\
                     (argsOKb xs = true -> WFArgs xs))
    (P1 := fun s => indexOKb s = true -> IndexOK s).
  14: { cbn [seqWidth SeqWidth argsOKb WFArgs]. split; [intros; congruence|auto]. }
  14: { cbn [seqWidth SeqWidth argsOKb WFArgs]. destruct XS as [W A]. split.
    - intros w H. destruct (asPacked (inferExpr x)) as [q|] eqn:E in H; [|discriminate].
      destruct (seqWidth xs) as [v|] eqn:F in H; [|discriminate].
      exists q,v. split; [now apply X, asPacked_some|]. split; [now apply W|congruence].
    - destruct (inferExpr x) as [l|] eqn:E; [|discriminate]. intro H.
      split; [exists l; now apply X|now apply A]. }
  15: { cbn [IndexOK]. auto. }
  14-16: cbn [indexOKb IndexOK]; destruct (asPacked (inferExpr x)) as [q|] eqn:E;
    [intro; exists q; now apply X, asPacked_some|discriminate].
  all: intros result H; cbn [inferExpr] in H;
    destruct (shapeOf d _) as [out|] eqn:A in H; try discriminate.
  all: lazymatch goal with
    | |- WFExpr (ESelect _ _ _) _ => idtac
    | |- WFExpr (ECall _ _ _) _ => idtac
    | |- WFExpr (EAggregate _ _ _ _) _ => idtac
    | |- WFExpr (ERead _ _) _ => idtac
    | |- WFExpr (EConstant _ _) _ => idtac
    | _ => destruct out as [p|r el]; try discriminate
    end.
  all: match type of H with context [if ?b then Some _ else None] => destruct b eqn:B in H end;
    try discriminate; inversion H; subst result; cbn [WFExpr]; split.
  all: try solve [exists (List.length (type_table d)); apply layoutOf_sound; exact A].
  all: try solve [discriminate B].
  - rewrite andb_true_iff in B. destruct B as [M W]. split;
      [now apply matchesLayout_sound|now apply fitsb_sound].
  - eapply rowb_sound; [|exact B]. intros s M. now apply matchesLayout_sound.
  - rewrite !andb_true_iff in B. destruct B as [[[K F] T] V].
    destruct (type_id_eq_dec _ _) in F; [|discriminate].
    destruct (type_id_eq_dec _ _) in T; [|discriminate].
    destruct (asPacked (inferExpr x)) as [q|] eqn:E; [|discriminate].
    split; [unfold ordinary in K; destruct (conversion_kind cv); congruence|].
    split; [assumption|]. split; [assumption|]. exists q. now apply IH, asPacked_some.
  - destruct (asPacked (inferExpr x)) as [q|] eqn:E; [|discriminate].
    exists q. split; [now apply IH, asPacked_some|apply sameNum_spec; assumption].
  - destruct (asPacked (inferExpr x)) as [q|] eqn:E, (asPacked (inferExpr y)) as [r|] eqn:F; try discriminate.
    exists q,r. split; [now apply X, asPacked_some|]. split; [now apply Y, asPacked_some|apply binaryOKb_spec; assumption].
  - destruct (asPacked (inferExpr c)) as [b|] eqn:G, (asPacked (inferExpr x)) as [q|] eqn:E,
      (asPacked (inferExpr y)) as [r|] eqn:F; try discriminate.
    exists b,q,r. split; [now apply C, asPacked_some|]. split; [now apply X, asPacked_some|]. split; [now apply Y, asPacked_some|].
    now rewrite andb_true_iff, !sameNum_spec in B.
  - destruct (seqWidth xs) as [w|] eqn:E; [|discriminate].
    exists w. split; [now apply (proj1 IH)|now apply sameNum_spec].
  - destruct (asPacked (inferExpr x)) as [q|] eqn:E; [|discriminate].
    exists q. split; [now apply IH, asPacked_some|now apply sameNum_spec].
  - cbn beta iota in B. rewrite andb_true_iff in B. destruct B as [I S]. split; [now apply IS|].
    destruct (inferExpr x) as [[q|r el]|] eqn:E; try discriminate.
    + destruct out; [|discriminate]. exists (Packed q). split; [now apply IH|now apply selectionb_sound].
    + exists (Unpacked r el). split; [now apply IH|now apply arrayResultb_sound].
  - destruct (asPacked (inferExpr x)) as [q|] eqn:E; [|discriminate].
    split; [exists q; now apply IH, asPacked_some|now apply memberbPacked_sound].
  - rewrite andb_true_iff in B. destruct B as [M V]. split;
      [now apply callb_sound|now apply (proj2 IX)].
  - destruct (asPacked (inferExpr x)) as [q|] eqn:E; [|discriminate].
    exists q. split; [now apply IH, asPacked_some|].
    destruct (packed_dec p (builtinResult op q)) in B; congruence.
  - rewrite andb_true_iff in B. destruct B as [M V]. split;
      [now apply placementOKb_sound|now apply (proj2 IX)].
Qed.
Theorem inferPacked_sound e p : inferPacked e = Some p -> PackedExpr e p.
Proof. intro H. apply inferExpr_sound, asPacked_some. exact H. Qed.
End Expressions.
