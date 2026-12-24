Require Import Cyclith.Activation.Spec.Bits.
Require Import Cyclith.Activation.Spec.Operands Cyclith.Activation.Spec.Statement.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap Cyclith.Activation.Exec.Conversion Cyclith.Activation.Exec.Operands Cyclith.Activation.Exec.Operators Cyclith.Activation.Exec.Eval Cyclith.Activation.Exec.Address Cyclith.Activation.Exec.Assignment Cyclith.Activation.Exec.Control Cyclith.Activation.Exec.Deposit.
Require Import Cyclith.Activation.Spec.Control Cyclith.Activation.Spec.Address Cyclith.Activation.Spec.Operators.
Require Export Cyclith.Runtime.Core.DesignIndex.

Require Export Cyclith.Activation.Exec.Statement.

Import ListNotations.

Definition indexedRunConversion (ix : DesignIndex) (cv : Conversion) (x : SzBits) :=
  match ixPacked ix (conversion_from cv), ixPacked ix (conversion_to cv) with
  | Some p, Some q => convertPacked (conversion_kind cv) p q x
  | _,_ => None end.

Definition indexedRunRead ix owner env i l :=
  take s <- require (ixStorage ix i);
  match static_value s with
  | Some c => materialize l (constant_payload c)
  | None => take a <- require (slotOf owner i s);
            take v <- fetch (lookup env a); checked l v end.

Definition indexedSelectValue ix t v w := match v with
  | VBits x =>
    take dim <- require (ixDim ix t);
    let '(r,stride) := dim in
    take ij <- bounds r w;
    let '(i,j) := ij in
    extract x (Z.of_N (extent r - 1 - j) * Z.pos stride)%Z
      (N.succ_pos (j-i) * stride)%positive
  | VArray xs =>
    match ixShape ix t with
    | Some (Unpacked r _) =>
      take ij <- bounds r w;
      let '(i,j) := ij in
      match w with
      | Single _ => require (nth_error xs (N.to_nat i))
      | _ => Done (VArray (firstn (S (N.to_nat (j-i))) (skipn (N.to_nat i) xs))) end
    | _ => Invalid end end.

Definition indexedMemberValue ix fi x :=
  take f <- require (ixMember ix fi);
  take p <- require (ixPacked ix (field_type f));
  extract x (Z.of_N (packed_lsb_offset f)) (packed_width p).

Definition indexedAsIndex ix t v :=
  take x <- packedValue v;
  take p <- require (ixPacked ix t); Done (integer p x).

Definition indexedInvoke ix (body : Runner) fn vs :=
  take f <- require (ixFunction ix fn);
  match function_lifetime f with
  | StaticLifetime => Invalid
  | AutomaticLifetime =>
      if Nat.eqb (List.length (formals f)) (List.length vs) then
        take out <- body f (frame (formals f) vs); finishCall f out
      else Invalid end.

Section Evaluation.

Context (ix : DesignIndex) (owner : InstanceId) (body : Runner) (env : Env).

Fixpoint indexedRunExpr (e : Expr) : Result Value :=
  take l <- require (ixShape ix (exprType e));
  take v <- (match e with
  | EConstant _ c => materialize l (constant_payload c)
  | ERead _ i => indexedRunRead ix owner env i l
  | EConvert _ cv x => take a <- indexedRunExpr x; take b <- packedValue a;
      take z <- require (indexedRunConversion ix cv b); Done (VBits z)
  | EUnary _ op x => take a <- indexedRunExpr x; take b <- packedValue a; Done (VBits (unary op b))
  | EBinary _ op x y => take u <- indexedRunExpr x; take a <- packedValue u;
      match short op a with
      | Some b => Done (VBits (flag b))
      | None => take p <- require (ixPacked ix (exprType x));
          take t <- indexedRunExpr y; take b <- packedValue t;
          take z <- safe (binary op p a b); Done (VBits z) end
  | EConditional _ c x y => take u <- indexedRunExpr c; take a <- packedValue u;
      if nonzero a then indexedRunExpr x else indexedRunExpr y
  | EConcat _ xs => take vs <- indexedRunArgs xs; take z <- require (concatenate vs); Done (VBits z)
  | EReplicate _ n x => take a <- indexedRunExpr x;
      take z <- require (concatenate (repeat a (N.to_nat n))); Done (VBits z)
  | ESelect _ x s => take a <- indexedRunExpr x; take w <- indexedRunWindow s; indexedSelectValue ix (exprType x) a w
  | EMember _ x fi => take u <- indexedRunExpr x; take a <- packedValue u; indexedMemberValue ix fi a
  | ECall _ fn xs => take vs <- indexedRunArgs xs; indexedInvoke ix body fn vs
  | EBuiltinValue _ op x => take u <- indexedRunExpr x; take a <- packedValue u; Done (VBits (builtin op a))
  | EAggregate _ _ _ xs => take vs <- indexedRunArgs xs; require (Cyclith.Activation.Spec.Operators.aggregate l vs)
  end); checked l v
with indexedRunArgs (xs : ExprSeq) : Result (list Value) := match xs with
  | ENil => Done []
  | ECons x tail => take a <- indexedRunExpr x; take vs <- indexedRunArgs tail; Done (a :: vs) end
with indexedRunWindow (s : Selection) : Result Window := match s with
  | FixedPart r => Done (Fixed r)
  | ElementIndex x => take a <- indexedRunExpr x; take i <- indexedAsIndex ix (exprType x) a; Done (Single i)
  | IndexedPartUp x n => take a <- indexedRunExpr x; take i <- indexedAsIndex ix (exprType x) a; Done (upward i n)
  | IndexedPartDown x n => take a <- indexedRunExpr x; take i <- indexedAsIndex ix (exprType x) a; Done (downward i n) end.

End Evaluation.

(* Concrete automatic functions with expression returns. The bound is
   consumed only on entering a body, never on an argument or sibling. *)

Fixpoint indexedReturnBody ix owner (depth : nat) : Runner := match depth with
  | O => fun _ _ => Exhausted
  | S n => fun f env => match function_body f with
    | SReturn _ (Some x) => take v <- indexedRunExpr ix owner (indexedReturnBody ix owner n) env x; Done (Returned v)
    | _ => Invalid end end.

Definition indexedEvaluate ix owner depth := indexedRunExpr ix owner (indexedReturnBody ix owner depth).

Definition indexedLocate ix t l w := match l with
  | Packed _ =>
    take dim <- require (ixDim ix t);
    let '(r,stride) := dim in
    take ij <- bounds r w;
    let '(i,j) := ij in
    Done (Lanes (Z.of_N (extent r - 1 - j) * Z.pos stride)%Z (N.succ_pos (j-i) * stride)%positive)
  | Unpacked r _ =>
    take ij <- bounds r w;
    let '(i,j) := ij in
    Done (match w with Single _ => ElementAt (N.to_nat i)
        | _ => ArrayPart (N.to_nat i) (S (N.to_nat (j-i))) end) end.

Definition indexedLocateField ix fi :=
  take f <- require (ixMember ix fi);
  take p <- require (ixPacked ix (field_type f));
  Done (Lanes (Z.of_N (packed_lsb_offset f)) (packed_width p)).

Definition indexedDestination ix owner i :=
  take s <- require (ixStorage ix i);
  match static_value s with
  | Some _ => Invalid
  | None => if writableb (value_role s) then require (slotOf owner i s) else Invalid end.

Section Capture.

Context (ix : DesignIndex) (owner : InstanceId) (run : Runner) (env : Env).

Fixpoint indexedResolveTarget (x : LValue) : Result Address :=
  take l <- require (ixShape ix (targetType x));
  match x with
  | LSymbol _ i => take k <- indexedDestination ix owner i; Done (RootAt l k)
  | LSelect _ y s => take b <- indexedResolveTarget y; take w <- indexedRunWindow ix owner run env s;
      take u <- indexedLocate ix (targetType y) (addressLayout b) w; Done (Within l b u)
  | LMember _ y fi => take b <- indexedResolveTarget y; take u <- indexedLocateField ix fi; Done (Within l b u)
  | LConcat _ ys => take bs <- indexedResolveTargets ys; Done (Joined l bs) end
with indexedResolveTargets (xs : LValueSeq) : Result Addresses := match xs with
  | LNil => Done NoMore
  | LCons x rest => take a <- indexedResolveTarget x; take tail <- indexedResolveTargets rest; Done (More a tail) end.

End Capture.

Definition indexedAtType ix ty (r : Result Value) :=
  take l <- require (ixShape ix ty); take v <- r; checked l v.

Definition indexedCastResult ix cv r := indexedAtType ix (conversion_to cv)
  (take v <- r; take x <- packedValue v;
   take y <- require (indexedRunConversion ix cv x); Done (VBits y)).

(* The type used by binary is the OUTERMOST converted left operand. *)

Fixpoint indexedRunCaptured ix old x := match x with
  | CapturedOld _ => old
  | CapturedConvert cv inner => indexedCastResult ix cv (indexedRunCaptured ix old inner) end.

Section Capture.

Context (ix : DesignIndex) (owner : InstanceId) (run : Runner) (env : Env).

Fixpoint indexedRunCompound old ctx := match ctx with
  | CompoundBinary ann op x y => indexedAtType ix (result_type ann)
      (take u <- indexedRunCaptured ix old x; take a <- packedValue u;
       take p <- require (ixPacked ix (inputType x));
       take t <- indexedRunExpr ix owner run env y; take b <- packedValue t;
       take z <- safe (binary op p a b); Done (VBits z))
  | CompoundConvert cv inner => indexedCastResult ix cv (indexedRunCompound old inner) end.

Definition indexedRunRhs addr rhs := match rhs with
  | DirectRhs x => indexedRunExpr ix owner run env x
  | CompoundRhs ctx => indexedRunCompound (readAddress env addr) ctx end.

Definition indexedCaptureWrite stmt : Result (Address * Value) := match stmt with
  | SAssign a => take addr <- indexedResolveTarget ix owner run env (assignment_target a);
      take v <- indexedRunRhs addr (assignment_rhs a); Done (addr,v)
  | SIncDec _ target op _ _ => take addr <- indexedResolveTarget ix owner run env target;
      take v <- runUpdate env addr op; Done (addr,v)
  | _ => Invalid end.

End Capture.

Section Choice.

Context (ix : DesignIndex) (owner : InstanceId) (run : Runner) (e : Env).

Definition indexedRunLabel mode a l := match mode,l with
  | ExactCase,ValueLabel x => take v <- indexedRunExpr ix owner run e x;
      take y <- packedValue v; Done (szEqb a y)
  | StaticCaseZ,MaskLabel m => Done (masked (toLSB (szValue a)) (care_bits m) (value_bits m))
  | _,_ => Invalid end.

Fixpoint indexedRunItem mode a ls := match ls with
  | [] => Done false
  | l::tail => take hit <- indexedRunLabel mode a l; if hit then Done true else indexedRunItem mode a tail end.

Definition indexedRunTest selector t := match selector,t with
  | None,Guard x => take v <- indexedRunExpr ix owner run e x; take a <- packedValue v; Done (nonzero a)
  | Some (mode,a),Labels ls => indexedRunItem mode a (items ls)
  | _,_ => Invalid end.

Fixpoint indexedChoose selector q (xs : list (Test * Stmt)) fallback found : Result (option Stmt) :=
  match xs with
  | [] => match found,fallback with
      | Some _,_ => Done found | None,Some _ => Done fallback
      | None,None => if totalChoice q then Unsafe else Done None end
  | (t,s)::tail => take hit <- indexedRunTest selector t;
      if hit then if exclusive q then match found with
        | None => indexedChoose selector q tail fallback (Some s)
        | Some _ => Unsafe end else Done (Some s)
      else indexedChoose selector q tail fallback found end.

End Choice.

Fixpoint indexedVisit ix dims (j : N) e : option Env := match dims with
  | [] => Some e
  | dim::tail => match iterator_symbol dim with
      | None => indexedVisit ix tail j e
      | Some i => match ixStorage ix i with
        | None => None
        | Some s => match ixPacked ix (symbol_type s) with
          | None => None
          | Some p => let n := visits tail in
              let z := indexAt (foreach_range dim) (N.div j n) in
              indexedVisit ix tail (N.modulo j n) (bind e (LocalSlot i) (VBits (number (packed_width p) z))) end end end end.

Definition indexedEachTest ix dims : Probe := fun j e =>
  if N.ltb j (visits dims) then take mid <- require (indexedVisit ix dims j e); Done (Some mid)
  else Done None.

Section Statements.

Context (ix : DesignIndex) (owner : InstanceId) (run : Runner).

Definition indexedDeclareLocal e i init :=
  take s <- require (ixStorage ix i);
  match symbol_lifetime s with
  | StaticLifetime => match init with None => Done e | Some _ => Invalid end
  | AutomaticLifetime => let start := forgetLocal e i in match init with
      | None => Done start
      | Some x => take v <- indexedRunExpr ix owner run start x; Done (bind start (LocalSlot i) v) end end.

Definition indexedIssueWrite e s kind : Result (Exit * Writes) :=
  take w <- indexedCaptureWrite ix owner run e s;
  match kind with
  | Blocking => take after <- store e (fst w) (snd w); Done (FellThrough after,[])
  | Nonblocking => Done (FellThrough e,[w]) end.

Definition indexedForTest stop : Probe := fun _ e => match stop with
  | None => Done (Some e)
  | Some x => take v <- indexedRunExpr ix owner run e x; take a <- packedValue v;
      Done (if nonzero a then Some e else None) end.

Context (step : Executor).

Definition indexedBranch sel q (cs : Choices) : Command := fun e =>
  take choice <- indexedChoose ix owner run e sel q (fst cs) (snd cs) None;
  match choice with Some s => step s e | None => skip e end.

Definition indexedExecute n s : Command := fun e => match s with
  | SNull _ => skip e
  | SBlock _ _ _ xs => runSeq step xs e
  | SDeclare _ i init => take after <- indexedDeclareLocal e i init; skip after
  | SAssign a => if rhsFormb a then indexedIssueWrite e s (assignment_kind a) else Invalid
  | SIncDec _ _ _ _ _ => indexedIssueWrite e s Blocking
  | SIf _ q x yes no => indexedBranch None q (branches x yes no) e
  | SCase _ mode q x arms => take v <- indexedRunExpr ix owner run e x; take a <- packedValue v;
      indexedBranch (Some (mode,a)) q (cases arms) e
  | SFor _ _ init stop steps loop => followedBy (runSeq step init)
      (iterate (indexedForTest stop) (followedBy (step loop) (runSeq step steps)) n 0%N) e
  | SForeach _ _ _ dims loop => iterate (indexedEachTest ix dims) (step loop) n 0%N e
  | SRepeat _ x loop => take v <- indexedRunExpr ix owner run e x; take count <- indexedAsIndex ix (exprType x) v;
      iterate (repeatTest (Z.to_N count)) (step loop) n 0%N e
  | SReturn _ (Some x) => take v <- indexedRunExpr ix owner run e x; Done (Returned v,[])
  | SReturn _ None => Invalid end.

End Statements.

Fixpoint indexedRunStmt ix owner (height : nat) : Executor := match height with
  | O => fun _ _ => Exhausted
  | S n => let sub := indexedRunStmt ix owner n in indexedExecute ix owner (statementBody sub) sub n end.

Definition indexedActivate ix height proc e :=
  indexedRunStmt ix (process_owner proc) height (process_body proc) (freshFrame e).

Lemma indexed_next_ext {A B} (a b : Result A) (f g : A -> Result B) :
  a = b -> (forall x, f x = g x) -> next a f = next b g.
Proof. intros -> H. destruct b; cbn [next]; auto. Qed.

Lemma indexedInvoke_ext ix run run' fn vs :
  (forall f e, run f e = run' f e) ->
  indexedInvoke ix run fn vs = indexedInvoke ix run' fn vs.
Proof.
  intro H. unfold indexedInvoke. destruct (require (ixFunction ix fn)) as [f| | | |]; cbn [next]; auto.
  destruct (function_lifetime f); auto.
  destruct (Nat.eqb _ _); auto. now rewrite H.
Qed.

Lemma indexedRunExpr_ext ix owner run run' env x :
  (forall f e, run f e = run' f e) ->
  indexedRunExpr ix owner run env x = indexedRunExpr ix owner run' env x.
Proof.
  intro H. induction x using Expr_mut with
    (P0 := fun xs => indexedRunArgs ix owner run env xs = indexedRunArgs ix owner run' env xs)
    (P1 := fun s => indexedRunWindow ix owner run env s = indexedRunWindow ix owner run' env s);
    cbn [indexedRunExpr indexedRunArgs indexedRunWindow];
    fold (indexedRunExpr ix owner run env) (indexedRunExpr ix owner run' env)
      (indexedRunArgs ix owner run env) (indexedRunArgs ix owner run' env)
      (indexedRunWindow ix owner run env) (indexedRunWindow ix owner run' env);
    try rewrite IHx; try rewrite IHx1; try rewrite IHx2; try rewrite IHx3;
    try rewrite IHx0; try rewrite IHs; try reflexivity.
  all: try (destruct (require (ixShape ix _)); cbn [next]; auto;
    repeat match goal with I : ?a = ?b |- _ => rewrite I end; auto).
  all: try (f_equal; apply indexedInvoke_ext; exact H).
  destruct (indexedRunArgs ix owner run' env arguments); cbn [next]; auto. now rewrite (indexedInvoke_ext ix run run' function_id l0 H).
Qed.

Lemma indexedRunArgs_ext ix owner run run' env xs :
  (forall f e, run f e = run' f e) ->
  indexedRunArgs ix owner run env xs = indexedRunArgs ix owner run' env xs.
Proof. intro H. induction xs; cbn [indexedRunArgs]; auto.
  fold (indexedRunExpr ix owner run env) (indexedRunExpr ix owner run' env).
  now rewrite (indexedRunExpr_ext ix owner run run' env head H), IHxs.
Qed.
Lemma indexedRunWindow_ext ix owner run run' env s :
  (forall f e, run f e = run' f e) ->
  indexedRunWindow ix owner run env s = indexedRunWindow ix owner run' env s.
Proof. intro H. destruct s; cbn [indexedRunWindow];
  fold (indexedRunExpr ix owner run env) (indexedRunExpr ix owner run' env);
  try rewrite (indexedRunExpr_ext ix owner run run' env _ H); reflexivity.
Qed.
Lemma indexedResolveTarget_ext ix owner run run' env x :
  (forall f e, run f e = run' f e) ->
  indexedResolveTarget ix owner run env x = indexedResolveTarget ix owner run' env x.
Proof.
  intro H. induction x using LValue_mut with
    (P0 := fun xs => indexedResolveTargets ix owner run env xs = indexedResolveTargets ix owner run' env xs);
    cbn [indexedResolveTarget indexedResolveTargets];
    fold (indexedResolveTarget ix owner run env) (indexedResolveTarget ix owner run' env)
      (indexedResolveTargets ix owner run env) (indexedResolveTargets ix owner run' env);
    repeat match goal with I : ?a = ?b |- _ => rewrite I end;
    try rewrite (indexedRunWindow_ext ix owner run run' env _ H); reflexivity.
Qed.

Lemma indexedRunConversion_eq d cv x : indexedRunConversion (indexDesign d) cv x = runConversion d cv x.
Proof. unfold indexedRunConversion, runConversion. now rewrite !ixPacked_eq. Qed.
Lemma indexedRunRead_eq d owner env i l : indexedRunRead (indexDesign d) owner env i l = runRead d owner env i l.
Proof. unfold indexedRunRead, runRead. rewrite ixStorage_eq. destruct (table_lookup _ _ _); reflexivity. Qed.
Lemma indexedSelectValue_eq d t v w : indexedSelectValue (indexDesign d) t v w = selectValue d t v w.
Proof. unfold indexedSelectValue, selectValue. rewrite ixDim_eq, ixShape_eq. reflexivity. Qed.
Lemma indexedMemberValue_eq d fi x : indexedMemberValue (indexDesign d) fi x = memberValue d fi x.
Proof. unfold indexedMemberValue, memberValue. rewrite ixMember_eq. destruct (table_lookup _ _ _); cbn [option_map require next]; auto. now rewrite ixPacked_eq. Qed.
Lemma indexedAsIndex_eq d t v : indexedAsIndex (indexDesign d) t v = asIndex d t v.
Proof. unfold indexedAsIndex, asIndex. now rewrite ixPacked_eq. Qed.
Lemma indexedInvoke_eq d run fn vs : indexedInvoke (indexDesign d) run fn vs = invoke d run fn vs.
Proof. unfold indexedInvoke, invoke. now rewrite ixFunction_eq. Qed.

Theorem indexedRunExpr_eq d owner run env x :
  indexedRunExpr (indexDesign d) owner run env x = runExpr d owner run env x.
Proof.
  induction x using Expr_mut with
    (P0 := fun xs => indexedRunArgs (indexDesign d) owner run env xs = runArgs d owner run env xs)
    (P1 := fun s => indexedRunWindow (indexDesign d) owner run env s = runWindow d owner run env s);
    cbn [indexedRunExpr indexedRunArgs indexedRunWindow runExpr runArgs runWindow];
    fold (indexedRunExpr (indexDesign d) owner run env) (runExpr d owner run env)
      (indexedRunArgs (indexDesign d) owner run env) (runArgs d owner run env)
      (indexedRunWindow (indexDesign d) owner run env) (runWindow d owner run env);
    repeat match goal with I : ?a = ?b |- _ => rewrite I end;
    rewrite ?ixShape_eq, ?ixPacked_eq;
    try reflexivity.
  all: try (match goal with |- context[require (shapeOf ?design ?t)] => destruct (require (shapeOf design t)); cbn [next]; auto end).
  all: try rewrite indexedRunRead_eq; try reflexivity.
  all: repeat (rewrite indexedRunConversion_eq || rewrite indexedSelectValue_eq || rewrite indexedMemberValue_eq || rewrite indexedInvoke_eq || rewrite indexedAsIndex_eq); try reflexivity.
  all: repeat first [reflexivity | progress (rewrite ?indexedRunConversion_eq, ?indexedSelectValue_eq,
    ?indexedMemberValue_eq, ?indexedInvoke_eq, ?indexedAsIndex_eq) |
    (apply indexed_next_ext; [ | intro])].

Qed.

Lemma indexedRunArgs_eq d owner run env xs :
  indexedRunArgs (indexDesign d) owner run env xs = runArgs d owner run env xs.
Proof. induction xs; cbn [indexedRunArgs runArgs]; auto.
  fold (indexedRunExpr (indexDesign d) owner run env) (runExpr d owner run env).
  now rewrite indexedRunExpr_eq, IHxs. Qed.
Lemma indexedRunWindow_eq d owner run env s :
  indexedRunWindow (indexDesign d) owner run env s = runWindow d owner run env s.
Proof. destruct s; cbn [indexedRunWindow runWindow];
  fold (indexedRunExpr (indexDesign d) owner run env) (runExpr d owner run env);
  try rewrite indexedRunExpr_eq;
  repeat first [reflexivity | rewrite indexedAsIndex_eq | (apply indexed_next_ext; [|intro])]. Qed.
Lemma indexedLocate_eq d t l w : indexedLocate (indexDesign d) t l w = locate d t l w.
Proof. destruct l; cbn [indexedLocate locate]; now rewrite ?ixDim_eq. Qed.
Lemma indexedLocateField_eq d fi : indexedLocateField (indexDesign d) fi = locateField d fi.
Proof. unfold indexedLocateField, locateField. rewrite ixMember_eq.
  destruct (table_lookup _ _ _); cbn [option_map require next]; auto. now rewrite ixPacked_eq. Qed.
Lemma indexedDestination_eq d owner i : indexedDestination (indexDesign d) owner i = destination d owner i.
Proof. unfold indexedDestination, destination. rewrite ixStorage_eq. destruct (table_lookup _ _ _); reflexivity. Qed.
Theorem indexedResolveTarget_eq d owner run env x :
  indexedResolveTarget (indexDesign d) owner run env x = resolveTarget d owner run env x.
Proof.
  induction x using LValue_mut with
    (P0 := fun xs => indexedResolveTargets (indexDesign d) owner run env xs = resolveTargets d owner run env xs);
    cbn [indexedResolveTarget indexedResolveTargets resolveTarget resolveTargets];
    fold (indexedResolveTarget (indexDesign d) owner run env) (resolveTarget d owner run env)
      (indexedResolveTargets (indexDesign d) owner run env) (resolveTargets d owner run env);
    repeat match goal with I : ?a = ?b |- _ => rewrite I end;
    rewrite ?ixShape_eq;
    repeat first [reflexivity | progress (rewrite ?indexedDestination_eq, ?indexedRunWindow_eq,
      ?indexedLocate_eq, ?indexedLocateField_eq) | (apply indexed_next_ext; [|intro])].
Qed.

Lemma indexedAtType_eq d t r : indexedAtType (indexDesign d) t r = atType d t r.
Proof. unfold indexedAtType, atType. now rewrite ixShape_eq. Qed.
Lemma indexedCastResult_eq d cv r : indexedCastResult (indexDesign d) cv r = castResult d cv r.
Proof. unfold indexedCastResult, castResult. rewrite indexedAtType_eq.
  repeat first [reflexivity | rewrite indexedRunConversion_eq | (apply indexed_next_ext; [|intro])]. Qed.
Lemma indexedRunCaptured_eq d old x : indexedRunCaptured (indexDesign d) old x = runCaptured d old x.
Proof. induction x; cbn [indexedRunCaptured runCaptured]; auto.
  now rewrite IHx, indexedCastResult_eq. Qed.
Lemma indexedRunCompound_eq d owner run env old ctx :
  indexedRunCompound (indexDesign d) owner run env old ctx = runCompound d owner run env old ctx.
Proof. induction ctx; cbn [indexedRunCompound runCompound].
  - rewrite indexedAtType_eq, indexedRunCaptured_eq, ixPacked_eq.
    repeat first [reflexivity | rewrite indexedRunExpr_eq | (apply indexed_next_ext; [|intro])].
  - now rewrite IHctx, indexedCastResult_eq. Qed.
Lemma indexedRunRhs_eq d owner run env addr rhs :
  indexedRunRhs (indexDesign d) owner run env addr rhs = runRhs d owner run env addr rhs.
Proof. destruct rhs; cbn [indexedRunRhs runRhs]; auto using indexedRunExpr_eq, indexedRunCompound_eq. Qed.
Theorem indexedCaptureWrite_eq d owner run env s :
  indexedCaptureWrite (indexDesign d) owner run env s = captureWrite d owner run env s.
Proof. destruct s; cbn [indexedCaptureWrite captureWrite];
  try rewrite indexedResolveTarget_eq;
  repeat first [reflexivity | rewrite indexedRunRhs_eq | (apply indexed_next_ext; [|intro])]. Qed.

Lemma indexedRunLabel_eq d owner run env mode a l :
  indexedRunLabel (indexDesign d) owner run env mode a l = runLabel d owner run env mode a l.
Proof. destruct mode,l; cbn [indexedRunLabel runLabel]; try rewrite indexedRunExpr_eq; reflexivity. Qed.
Lemma indexedRunItem_eq d owner run env mode a ls :
  indexedRunItem (indexDesign d) owner run env mode a ls = runItem d owner run env mode a ls.
Proof. induction ls; cbn [indexedRunItem runItem]; auto.
  rewrite indexedRunLabel_eq. apply indexed_next_ext; [reflexivity|intro b]. destruct b; auto. Qed.
Lemma indexedRunTest_eq d owner run env sel t :
  indexedRunTest (indexDesign d) owner run env sel t = runTest d owner run env sel t.
Proof. destruct sel as [[m a]|],t; cbn [indexedRunTest runTest];
  try rewrite indexedRunExpr_eq; try apply indexedRunItem_eq; reflexivity. Qed.
Lemma indexedChoose_eq d owner run env sel q xs fallback found :
  indexedChoose (indexDesign d) owner run env sel q xs fallback found = choose d owner run env sel q xs fallback found.
Proof. revert found. induction xs as [|[t s] xs IH]; intro found; cbn [indexedChoose choose]; auto.
  rewrite indexedRunTest_eq. apply indexed_next_ext; [reflexivity|intro b].
  destruct b, (exclusive q), found; auto. Qed.
Lemma indexedVisit_eq d dims j e : indexedVisit (indexDesign d) dims j e = visit d dims j e.
Proof. revert j e. induction dims as [|dim dims IH]; intros j e; cbn [indexedVisit visit]; auto.
  destruct (iterator_symbol dim); auto. rewrite ixStorage_eq.
  destruct (table_lookup _ _ _); cbn [option_map symbol_type stripSymbol]; auto. rewrite ixPacked_eq.
  destruct (packedAtb _ _); auto. Qed.
Lemma indexedEachTest_eq d dims j e : indexedEachTest (indexDesign d) dims j e = eachTest d dims j e.
Proof. unfold indexedEachTest, eachTest. now rewrite indexedVisit_eq. Qed.

(* Pointwise congruence: no functional extensionality is needed, including
   commands stored beneath sequencing and bounded iteration. *)
Lemma indexed_followedBy_ext (a a' b b' : Command) e :
  (forall e, a e = a' e) -> (forall e, b e = b' e) -> followedBy a b e = followedBy a' b' e.
Proof. intros A B. unfold followedBy. rewrite A.
  apply indexed_next_ext; [reflexivity|intros [out ws]]. destruct out; cbn; auto. now rewrite B. Qed.
Lemma indexed_runSeq_ext (step step' : Executor) xs e :
  (forall s e, step s e = step' s e) -> runSeq step xs e = runSeq step' xs e.
Proof. intro H. revert e. induction xs; intro e; cbn [runSeq]; auto.
  apply indexed_followedBy_ext; auto. Qed.
Lemma indexed_iterate_ext (test test' : Probe) (body body' : Command) n j e :
  (forall j e, test j e = test' j e) -> (forall e, body e = body' e) ->
  iterate test body n j e = iterate test' body' n j e.
Proof. intros T B. revert j e. induction n; intros j e; cbn [iterate]; rewrite T.
  all: apply indexed_next_ext; [reflexivity|intro out]; destruct out; auto.
  apply indexed_followedBy_ext; auto. Qed.
Lemma indexed_statementBody_ext step step' f e :
  (forall s e, step s e = step' s e) -> statementBody step f e = statementBody step' f e.
Proof. intro H. unfold statementBody. now rewrite H. Qed.

Lemma indexedDeclareLocal_eq_ext d owner run run' e i init :
  (forall f e, run f e = run' f e) ->
  indexedDeclareLocal (indexDesign d) owner run e i init = declareLocal d owner run' e i init.
Proof. intro H. unfold indexedDeclareLocal, declareLocal. rewrite ixStorage_eq.
  destruct (table_lookup _ _ _) as [s|]; cbn [option_map require next stripSymbol symbol_lifetime]; auto. destruct (symbol_lifetime s),init; auto.
  now rewrite (indexedRunExpr_ext _ _ _ _ _ _ H), indexedRunExpr_eq. Qed.
Lemma indexedRunExpr_eq_ext d owner run run' env x :
  (forall f e, run f e = run' f e) ->
  indexedRunExpr (indexDesign d) owner run env x = runExpr d owner run' env x.
Proof. intro H. rewrite (indexedRunExpr_ext _ _ _ _ _ _ H). apply indexedRunExpr_eq. Qed.
Lemma indexedResolveTarget_eq_ext d owner run run' env x :
  (forall f e, run f e = run' f e) ->
  indexedResolveTarget (indexDesign d) owner run env x = resolveTarget d owner run' env x.
Proof. intro H. rewrite (indexedResolveTarget_ext _ _ _ _ _ _ H). apply indexedResolveTarget_eq. Qed.
Lemma indexedRunCompound_ext ix owner run run' env old ctx :
  (forall f e, run f e = run' f e) ->
  indexedRunCompound ix owner run env old ctx = indexedRunCompound ix owner run' env old ctx.
Proof. intro H. induction ctx; cbn [indexedRunCompound].
  - repeat first [reflexivity | rewrite (indexedRunExpr_ext _ _ _ _ _ _ H) | (apply indexed_next_ext; [|intro])].
  - now rewrite IHctx. Qed.
Lemma indexedCaptureWrite_ext ix owner run run' env s :
  (forall f e, run f e = run' f e) ->
  indexedCaptureWrite ix owner run env s = indexedCaptureWrite ix owner run' env s.
Proof. intro H. destruct s; cbn [indexedCaptureWrite];
  try rewrite (indexedResolveTarget_ext _ _ _ _ _ _ H);
  repeat first [reflexivity | (apply indexed_next_ext; [|intro])].
  unfold indexedRunRhs. match goal with |- context[assignment_rhs ?assignment] => destruct (assignment_rhs assignment) end;
    auto using indexedRunExpr_ext, indexedRunCompound_ext. Qed.
Lemma indexedIssueWrite_eq_ext d owner run run' env s kind :
  (forall f e, run f e = run' f e) ->
  indexedIssueWrite (indexDesign d) owner run env s kind = issueWrite d owner run' env s kind.
Proof. intro H. unfold indexedIssueWrite, issueWrite.
  rewrite (indexedCaptureWrite_ext _ _ _ _ _ _ H), indexedCaptureWrite_eq. reflexivity. Qed.

Lemma indexedRunLabel_ext ix owner run run' env mode a l :
  (forall f e, run f e = run' f e) ->
  indexedRunLabel ix owner run env mode a l = indexedRunLabel ix owner run' env mode a l.
Proof. intro H. destruct mode,l; cbn [indexedRunLabel]; try rewrite (indexedRunExpr_ext _ _ _ _ _ _ H); reflexivity. Qed.
Lemma indexedRunItem_ext ix owner run run' env mode a ls :
  (forall f e, run f e = run' f e) ->
  indexedRunItem ix owner run env mode a ls = indexedRunItem ix owner run' env mode a ls.
Proof. intro H. induction ls; cbn [indexedRunItem]; auto.
  rewrite (indexedRunLabel_ext _ _ _ _ _ _ _ _ H).
  apply indexed_next_ext; [reflexivity|intro b]. destruct b; auto. Qed.
Lemma indexedRunTest_ext ix owner run run' env sel t :
  (forall f e, run f e = run' f e) ->
  indexedRunTest ix owner run env sel t = indexedRunTest ix owner run' env sel t.
Proof. intro H. destruct sel as [[m a]|],t; cbn [indexedRunTest];
  try rewrite (indexedRunExpr_ext _ _ _ _ _ _ H); try (apply indexedRunItem_ext; exact H); reflexivity. Qed.
Lemma indexedChoose_ext ix owner run run' env sel q xs fallback found :
  (forall f e, run f e = run' f e) ->
  indexedChoose ix owner run env sel q xs fallback found = indexedChoose ix owner run' env sel q xs fallback found.
Proof. intro H. revert found. induction xs as [|[t s] xs IH]; intro found; cbn [indexedChoose]; auto.
  rewrite (indexedRunTest_ext _ _ _ _ _ _ _ H).
  apply indexed_next_ext; [reflexivity|intro b]. destruct b, (exclusive q), found; auto. Qed.
Lemma indexedBranch_eq_ext d owner run run' step step' sel q cs e :
  (forall f e, run f e = run' f e) -> (forall s e, step s e = step' s e) ->
  indexedBranch (indexDesign d) owner run step sel q cs e = branch d owner run' step' sel q cs e.
Proof. intros R S. unfold indexedBranch, branch.
  rewrite (indexedChoose_ext _ _ _ _ _ _ _ _ _ _ R), indexedChoose_eq.
  apply indexed_next_ext; [reflexivity|intro choice]. destruct choice; auto. Qed.
Lemma indexedForTest_eq_ext d owner run run' stop j e :
  (forall f e, run f e = run' f e) ->
  indexedForTest (indexDesign d) owner run stop j e = forTest d owner run' stop j e.
Proof. intro R. destruct stop; cbn [indexedForTest forTest]; auto.
  now rewrite (indexedRunExpr_eq_ext _ _ _ _ _ _ R). Qed.
Lemma indexedExecute_eq_ext d owner run run' step step' n s e :
  (forall f e, run f e = run' f e) -> (forall s e, step s e = step' s e) ->
  indexedExecute (indexDesign d) owner run step n s e = execute d owner run' step' n s e.
Proof.
  intros R S. destruct s; cbn [indexedExecute execute].
  all: try reflexivity.
  all: try (apply indexed_runSeq_ext; exact S).
  all: try (rewrite (indexedDeclareLocal_eq_ext _ _ _ _ _ _ _ R); reflexivity).
  all: try (apply indexedIssueWrite_eq_ext; exact R).
  all: try (destruct (rhsFormb _); [apply indexedIssueWrite_eq_ext; exact R|reflexivity]).
  all: try (apply indexedBranch_eq_ext; assumption).
  all: try rewrite (indexedRunExpr_eq_ext _ _ _ _ _ _ R).
  all: repeat first [reflexivity | rewrite indexedAsIndex_eq | (apply indexed_next_ext; [|intro])].
  all: try (apply indexedBranch_eq_ext; assumption).
  all: try (apply indexed_iterate_ext; [apply indexedEachTest_eq|apply S]).
  all: try (apply indexed_iterate_ext; [intros; reflexivity|apply S]).
  all: try (apply indexed_followedBy_ext;
    [intro; apply indexed_runSeq_ext; exact S|intro; apply indexed_iterate_ext;
      [intros; apply indexedForTest_eq_ext; exact R|intro; apply indexed_followedBy_ext;
        [apply S|intro; apply indexed_runSeq_ext; exact S]]]).
  - rewrite (indexedChoose_ext _ _ _ _ _ _ _ _ _ _ R), indexedChoose_eq. reflexivity.
  - destruct x1; auto.
  - apply indexed_runSeq_ext. exact S.
  - destruct x as [out ws]. destruct out; cbn; auto.
    apply indexed_next_ext; [|reflexivity]. apply indexed_iterate_ext.
    + intros. apply indexedForTest_eq_ext. exact R.
    + intro. apply indexed_followedBy_ext; [apply S|intro; apply indexed_runSeq_ext; exact S].
  - destruct value; auto. now rewrite (indexedRunExpr_eq_ext _ _ _ _ _ _ R).
Qed.
Theorem indexedRunStmt_eq d owner height s e :
  indexedRunStmt (indexDesign d) owner height s e = runStmt d owner height s e.
Proof. revert s e. induction height; intros s e; cbn [indexedRunStmt runStmt]; auto.
  apply indexedExecute_eq_ext; auto. intros f env. apply indexed_statementBody_ext. exact IHheight. Qed.
Theorem indexedActivate_eq d height p e :
  indexedActivate (indexDesign d) height p e = activate d height p e.
Proof. unfold indexedActivate, activate. apply indexedRunStmt_eq. Qed.

Lemma indexedReturnBody_eq d owner depth f e :
  indexedReturnBody (indexDesign d) owner depth f e = returnBody d owner depth f e.
Proof.
  revert f e. induction depth; intros f e; [reflexivity|].
  cbn [indexedReturnBody returnBody]. destruct (function_body f); try reflexivity.
  destruct value; [|reflexivity]. now rewrite (indexedRunExpr_eq_ext _ _ _ _ _ _ IHdepth).
Qed.

Lemma indexedEvaluate_eq d owner depth env x :
  indexedEvaluate (indexDesign d) owner depth env x = evaluate d owner depth env x.
Proof. apply indexedRunExpr_eq_ext. apply indexedReturnBody_eq. Qed.
