From Stdlib Require Import List Bool FMapPositive NArith ZArith Lia.
Require Export Cyclith.Runtime.Core.FastInitial.
Require Export Cyclith.Runtime.Core.DesignIndex.
Require Import Cyclith.Activation.Exec.Region.
Require Import Cyclith.Activation.Exec.Prepare.
Require Import Cyclith.Activation.Exec.Invoke.
Require Import Cyclith.Activation.Exec.Conversion.
Require Import Cyclith.Activation.Exec.Operators.
Require Import Cyclith.Activation.Spec.Operators.
Require Import Cyclith.Activation.Spec.Address.
Require Export Cyclith.Activation.Masked.Statement.
Require Import Cyclith.Runtime.Trace.DriverRegions.
Require Import Cyclith.Runtime.Trace.Footprints.
Require Import Cyclith.Check.Core.Aggregate.
Require Import Cyclith.Check.Core.Layout.
Require Import Cyclith.Check.Access.
Require Import Cyclith.Activation.Spec.Bits.
Import ListNotations.

(* ===== Pure Indexed Helpers ===== *)

Lemma indexed_next_ext {A B} (a b : Result A) (f g : A -> Result B) :
  a = b -> (forall x, f x = g x) -> next a f = next b g.
Proof. intros -> H. destruct b; cbn [next]; auto. Qed.

Definition indexedRunConversion (ix : DesignIndex) (cv : Conversion) (x : SzBits) :=
  match ixPacked ix (conversion_from cv), ixPacked ix (conversion_to cv) with
  | Some p, Some q => convertPacked (conversion_kind cv) p q x
  | _,_ => None end.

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

Definition indexedAtType ix ty (r : Result Value) :=
  take l <- require (ixShape ix ty); take v <- r; checked l v.

Definition indexedCastResult ix cv r := indexedAtType ix (conversion_to cv)
  (take v <- r; take x <- packedValue v;
   take y <- require (indexedRunConversion ix cv x); Done (VBits y)).

Fixpoint indexedRunCaptured ix old x := match x with
  | CapturedOld _ => old
  | CapturedConvert cv inner => indexedCastResult ix cv (indexedRunCaptured ix old inner) end.

Lemma indexedInvoke_ext ix run run' fn vs :
  (forall f e, run f e = run' f e) ->
  indexedInvoke ix run fn vs = indexedInvoke ix run' fn vs.
Proof.
  intro H. unfold indexedInvoke. destruct (require (ixFunction ix fn)) as [f| | | |]; cbn [next]; auto.
  destruct (function_lifetime f); auto.
  destruct (Nat.eqb _ _); auto. now rewrite H.
Qed.

Lemma indexedRunConversion_eq d cv x : indexedRunConversion (indexDesign d) cv x = runConversion d cv x.
Proof. unfold indexedRunConversion, runConversion. now rewrite !ixPacked_eq. Qed.
Lemma indexedAsIndex_eq d t v : indexedAsIndex (indexDesign d) t v = asIndex d t v.
Proof. unfold indexedAsIndex, asIndex. now rewrite ixPacked_eq. Qed.
Lemma indexedInvoke_eq d run fn vs : indexedInvoke (indexDesign d) run fn vs = invoke d run fn vs.
Proof. unfold indexedInvoke, invoke. now rewrite ixFunction_eq. Qed.
Lemma indexedLocate_eq d t l w : indexedLocate (indexDesign d) t l w = locate d t l w.
Proof. destruct l; cbn [indexedLocate locate]; now rewrite ?ixDim_eq. Qed.
Lemma indexedLocateField_eq d fi : indexedLocateField (indexDesign d) fi = locateField d fi.
Proof. unfold indexedLocateField, locateField. rewrite ixMember_eq.
  destruct (table_lookup _ _ _); cbn [option_map require next]; auto. now rewrite ixPacked_eq. Qed.
Lemma indexedDestination_eq d owner i : indexedDestination (indexDesign d) owner i = destination d owner i.
Proof. unfold indexedDestination, destination. rewrite ixStorage_eq. destruct (table_lookup _ _ _); reflexivity. Qed.
Lemma indexedAtType_eq d t r : indexedAtType (indexDesign d) t r = atType d t r.
Proof. unfold indexedAtType, atType. now rewrite ixShape_eq. Qed.
Lemma indexedCastResult_eq d cv r : indexedCastResult (indexDesign d) cv r = castResult d cv r.
Proof. unfold indexedCastResult, castResult. rewrite indexedAtType_eq.
  repeat first [reflexivity | rewrite indexedRunConversion_eq | (apply indexed_next_ext; [|intro])]. Qed.
Lemma indexedRunCaptured_eq d old x : indexedRunCaptured (indexDesign d) old x = runCaptured d old x.
Proof. induction x; cbn [indexedRunCaptured runCaptured]; auto.
  now rewrite IHx, indexedCastResult_eq. Qed.

(* ===== Indexed Masked Storage ===== *)

Definition indexedAllocateSlot ix e k :=
  match lookup (partialData e) k with
  | Some _ => Done e
  | None =>
      take s <- require (ixStorage ix (slotSymbol k));
      take l <- require (ixShape ix (symbol_type s));
      Done (bindPartial e k (zeroValue l) 0%N)
  end.

Definition indexedDepositOne ix e w :=
  let s := region w in let k := slot (leaf s) in
  take start <- indexedAllocateSlot ix e k;
  take old <- fetch (lookup (partialData start) k);
  take offset <- require (pathOffset (positions (leaf s)) old);
  take after <- Prepare.depositOne (partialData start) w;
  take v <- fetch (lookup after k);
  let written := N.shiftl (N.ones (N.pos (spanWidth s))) (offset + Z.to_N (startBit s))%N in
  let m := N.lor (maskAt start k) written in
  Done (bindPartial start k (canonicalValue v m) m).

Fixpoint indexedDeposit ix e ws :=
  match ws with
  | [] => Done e
  | w :: rest => take mid <- indexedDepositOne ix e w; indexedDeposit ix mid rest
  end.

Definition indexedStore ix e a v :=
  match a with
  | RootAt l k => take x <- checked l v; Done (bindFull e k x)
  | _ => take ws <- prepare a v; indexedDeposit ix e ws
  end.

Fixpoint indexedCommitWrites ix e (ws : Writes) :=
  match ws with
  | [] => Done e
  | (a, v) :: rest => take mid <- indexedStore ix e a v; indexedCommitWrites ix mid rest
  end.

Lemma indexedAllocateSlot_eq d e k :
  indexedAllocateSlot (indexDesign d) e k = allocateSlot d e k.
Proof.
  unfold indexedAllocateSlot, allocateSlot.
  destruct (lookup (partialData e) k); [reflexivity|].
  rewrite ixStorage_eq.
  destruct (table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d)) as [s|];
    cbn [option_map require next stripSymbol symbol_type]; [|reflexivity].
  rewrite ixShape_eq. reflexivity.
Qed.

Lemma indexedDepositOne_eq d e w :
  indexedDepositOne (indexDesign d) e w = depositOne d e w.
Proof.
  unfold indexedDepositOne, depositOne.
  now rewrite indexedAllocateSlot_eq.
Qed.

Lemma indexedDeposit_eq d e ws :
  indexedDeposit (indexDesign d) e ws = deposit d e ws.
Proof.
  revert e. induction ws as [|w rest IH]; intro e; cbn [indexedDeposit deposit];
    [reflexivity|].
  rewrite indexedDepositOne_eq.
  destruct (depositOne d e w); cbn [next]; try reflexivity.
  apply IH.
Qed.

Theorem indexedStore_eq d e a v :
  indexedStore (indexDesign d) e a v = store d e a v.
Proof.
  destruct a; cbn [indexedStore store]; try reflexivity.
  all: destruct (prepare _ v); cbn [next]; try reflexivity; apply indexedDeposit_eq.
Qed.

Theorem indexedCommitWrites_eq d e ws :
  indexedCommitWrites (indexDesign d) e ws = commitWrites d e ws.
Proof.
  revert e. induction ws as [|[a v] rest IH]; intro e;
    cbn [indexedCommitWrites commitWrites]; [reflexivity|].
  rewrite indexedStore_eq.
  destruct (store d e a v); cbn [next]; try reflexivity.
  apply IH.
Qed.

(* ===== Indexed Masked Evaluation ===== *)

Section Evaluation.

Context (ix : DesignIndex) (owner : InstanceId) (body : Runner) (env : PartialEnv).

Fixpoint indexedEvalPartial (e : Expr) : Result PartialValue :=
  take l <- require (ixShape ix (exprType e));
  take v <- (match e with
  | EConstant _ c => take v <- materialize l (constant_payload c); Done (fullValue v)
  | ERead _ i =>
      take s <- require (ixStorage ix i);
      match static_value s with
      | Some c => take v <- materialize l (constant_payload c); Done (fullValue v)
      | None => take k <- require (slotOf owner i s); fetch (partialLookup env k)
      end
  | EConvert _ cv x =>
      take pa <- indexedEvalPartial x; take a <- demand pa; take b <- packedValue a;
      take z <- require (indexedRunConversion ix cv b); Done (fullValue (VBits z))
  | EUnary _ op x =>
      take pa <- indexedEvalPartial x; take a <- demand pa; take b <- packedValue a;
      Done (fullValue (VBits (unary op b)))
  | EBinary _ op x y =>
      take pu <- indexedEvalPartial x; take u <- demand pu; take a <- packedValue u;
      match short op a with
      | Some b => Done (fullValue (VBits (flag b)))
      | None => take p <- require (ixPacked ix (exprType x));
          take pt <- indexedEvalPartial y; take t <- demand pt; take b <- packedValue t;
          take z <- safe (binary op p a b); Done (fullValue (VBits z))
      end
  | EConditional _ c x y =>
      take pu <- indexedEvalPartial c; take u <- demand pu; take a <- packedValue u;
      if nonzero a then indexedEvalPartial x else indexedEvalPartial y
  | EConcat _ xs =>
      take vs <- indexedRunArgs xs; take z <- require (concatenate vs);
      Done (fullValue (VBits z))
  | EReplicate _ n x =>
      take pa <- indexedEvalPartial x; take a <- demand pa;
      take z <- require (concatenate (repeat a (N.to_nat n))); Done (fullValue (VBits z))
  | ESelect _ x s =>
      let xl := match ixShape ix (exprType x) with Some lx => lx | None => l end in
      take raw <- indexedEvalPartial x;
      take p <- selectBase (storageRooted x) raw;
      take w <- indexedRunWindow s;
      take u <- indexedLocate ix (exprType x) xl w;
      partialProject p u
  | EMember _ x fi =>
      take raw <- indexedEvalPartial x;
      take p <- selectBase (storageRooted x) raw;
      take u <- indexedLocateField ix fi;
      partialProject p u
  | ECall _ fn xs =>
      take vs <- indexedRunArgs xs;
      take v <- indexedInvoke ix body fn vs;
      Done (fullValue v)
  | EBuiltinValue _ op x =>
      take pu <- indexedEvalPartial x; take u <- demand pu; take a <- packedValue u;
      Done (fullValue (VBits (builtin op a)))
  | EAggregate _ _ _ xs =>
      take vs <- indexedRunArgs xs;
      take v <- require (Cyclith.Activation.Spec.Operators.aggregate l vs);
      Done (fullValue v)
  end);
  take x <- checked l (partialPayload v);
  Done (mkPartialValue x (knownMask v))
with indexedRunArgs (xs : ExprSeq) : Result (list Value) :=
  match xs with
  | ENil => Done []
  | ECons x tail =>
      take pa <- indexedEvalPartial x; take a <- demand pa;
      take vs <- indexedRunArgs tail; Done (a :: vs)
  end
with indexedRunWindow (s : Selection) : Result Window :=
  match s with
  | FixedPart r => Done (Fixed r)
  | ElementIndex x =>
      take pa <- indexedEvalPartial x; take a <- demand pa;
      take i <- indexedAsIndex ix (exprType x) a; Done (Single i)
  | IndexedPartUp x n =>
      take pa <- indexedEvalPartial x; take a <- demand pa;
      take i <- indexedAsIndex ix (exprType x) a; Done (upward i n)
  | IndexedPartDown x n =>
      take pa <- indexedEvalPartial x; take a <- demand pa;
      take i <- indexedAsIndex ix (exprType x) a; Done (downward i n)
  end.

End Evaluation.

Definition indexedEvalDemand ix owner body e x :=
  take p <- indexedEvalPartial ix owner body e x; demand p.

Lemma indexedEvalPartial_ext ix owner run run' env x :
  (forall f e, run f e = run' f e) ->
  indexedEvalPartial ix owner run env x = indexedEvalPartial ix owner run' env x.
Proof.
  intro H. induction x using Expr_mut with
    (P0 := fun xs => indexedRunArgs ix owner run env xs = indexedRunArgs ix owner run' env xs)
    (P1 := fun s => indexedRunWindow ix owner run env s = indexedRunWindow ix owner run' env s);
    cbn [indexedEvalPartial indexedRunArgs indexedRunWindow];
    fold (indexedEvalPartial ix owner run env) (indexedEvalPartial ix owner run' env)
      (indexedRunArgs ix owner run env) (indexedRunArgs ix owner run' env)
      (indexedRunWindow ix owner run env) (indexedRunWindow ix owner run' env);
    repeat match goal with I : ?a = ?b |- _ => rewrite I end;
    try reflexivity.
  destruct (require (ixShape ix _)); cbn [next]; [|reflexivity..].
  destruct (indexedRunArgs ix owner run' env arguments); cbn [next]; [|reflexivity..].
  now rewrite (indexedInvoke_ext ix run run' function_id l0 H).
Qed.

Lemma indexedRunArgs_ext ix owner run run' env xs :
  (forall f e, run f e = run' f e) ->
  indexedRunArgs ix owner run env xs = indexedRunArgs ix owner run' env xs.
Proof.
  intro H. induction xs; cbn [indexedRunArgs]; [reflexivity|].
  fold (indexedEvalPartial ix owner run env) (indexedEvalPartial ix owner run' env).
  now rewrite (indexedEvalPartial_ext ix owner run run' env head H), IHxs.
Qed.

Lemma indexedRunWindow_ext ix owner run run' env s :
  (forall f e, run f e = run' f e) ->
  indexedRunWindow ix owner run env s = indexedRunWindow ix owner run' env s.
Proof.
  intro H. destruct s; cbn [indexedRunWindow];
    fold (indexedEvalPartial ix owner run env) (indexedEvalPartial ix owner run' env);
    try rewrite (indexedEvalPartial_ext ix owner run run' env _ H); reflexivity.
Qed.

Theorem indexedEvalPartial_eq d owner run env x :
  indexedEvalPartial (indexDesign d) owner run env x = evalPartial d owner run env x.
Proof.
  induction x using Expr_mut with
    (P0 := fun xs => indexedRunArgs (indexDesign d) owner run env xs = runArgs d owner run env xs)
    (P1 := fun s => indexedRunWindow (indexDesign d) owner run env s = runWindow d owner run env s);
    cbn [indexedEvalPartial indexedRunArgs indexedRunWindow evalPartial runArgs runWindow];
    fold (indexedEvalPartial (indexDesign d) owner run env) (evalPartial d owner run env)
      (indexedRunArgs (indexDesign d) owner run env) (runArgs d owner run env)
      (indexedRunWindow (indexDesign d) owner run env) (runWindow d owner run env);
    repeat match goal with I : ?a = ?b |- _ => rewrite I end;
    rewrite ?ixShape_eq, ?ixPacked_eq, ?ixStorage_eq;
    repeat first [
      reflexivity
    | progress (rewrite ?indexedRunConversion_eq, ?indexedLocate_eq,
        ?indexedLocateField_eq, ?indexedInvoke_eq, ?indexedAsIndex_eq)
    | match goal with
      | |- context[require (option_map stripSymbol (table_lookup symbol_id_eq_dec ?i ?t))] =>
          destruct (table_lookup symbol_id_eq_dec i t); reflexivity
      end
    | (apply indexed_next_ext; [|intro])
    ].
Qed.

Lemma indexedRunArgs_eq d owner run env xs :
  indexedRunArgs (indexDesign d) owner run env xs = runArgs d owner run env xs.
Proof.
  induction xs; cbn [indexedRunArgs runArgs]; [reflexivity|].
  fold (indexedEvalPartial (indexDesign d) owner run env) (evalPartial d owner run env).
  now rewrite indexedEvalPartial_eq, IHxs.
Qed.

Lemma indexedRunWindow_eq d owner run env s :
  indexedRunWindow (indexDesign d) owner run env s = runWindow d owner run env s.
Proof.
  destruct s; cbn [indexedRunWindow runWindow];
    fold (indexedEvalPartial (indexDesign d) owner run env) (evalPartial d owner run env);
    try rewrite indexedEvalPartial_eq;
    repeat first [reflexivity | rewrite indexedAsIndex_eq | (apply indexed_next_ext; [|intro])].
Qed.

Lemma indexedEvalDemand_ext ix owner run run' env x :
  (forall f e, run f e = run' f e) ->
  indexedEvalDemand ix owner run env x = indexedEvalDemand ix owner run' env x.
Proof.
  intro H. unfold indexedEvalDemand.
  now rewrite (indexedEvalPartial_ext ix owner run run' env x H).
Qed.

Lemma indexedEvalDemand_eq d owner run env x :
  indexedEvalDemand (indexDesign d) owner run env x = evalDemand d owner run env x.
Proof. unfold indexedEvalDemand, evalDemand. now rewrite indexedEvalPartial_eq. Qed.

Lemma indexedEvalDemand_eq_ext d owner run run' env x :
  (forall f e, run f e = run' f e) ->
  indexedEvalDemand (indexDesign d) owner run env x = evalDemand d owner run' env x.
Proof.
  intro H. rewrite (indexedEvalDemand_ext _ _ _ _ _ _ H). apply indexedEvalDemand_eq.
Qed.

(* ===== Indexed Partial Target Resolution ===== *)

Section Target.

Context (ix : DesignIndex) (owner : InstanceId) (run : Runner) (env : PartialEnv).

Fixpoint indexedResolvePartialTarget (x : LValue) : Result Address :=
  take l <- require (ixShape ix (targetType x));
  match x with
  | LSymbol _ i => take k <- indexedDestination ix owner i; Done (RootAt l k)
  | LSelect _ y s =>
      take b <- indexedResolvePartialTarget y;
      take w <- indexedRunWindow ix owner run env s;
      take u <- indexedLocate ix (targetType y) (addressLayout b) w;
      Done (Within l b u)
  | LMember _ y fi =>
      take b <- indexedResolvePartialTarget y;
      take u <- indexedLocateField ix fi;
      Done (Within l b u)
  | LConcat _ ys =>
      take bs <- indexedResolvePartialTargets ys;
      Done (Joined l bs)
  end
with indexedResolvePartialTargets (xs : LValueSeq) : Result Addresses :=
  match xs with
  | LNil => Done NoMore
  | LCons x rest =>
      take a <- indexedResolvePartialTarget x;
      take tail <- indexedResolvePartialTargets rest;
      Done (More a tail)
  end.

End Target.

Lemma indexedResolvePartialTarget_ext ix owner run run' env x :
  (forall f e, run f e = run' f e) ->
  indexedResolvePartialTarget ix owner run env x =
  indexedResolvePartialTarget ix owner run' env x.
Proof.
  intro H. induction x using LValue_mut with
    (P0 := fun xs => indexedResolvePartialTargets ix owner run env xs =
                     indexedResolvePartialTargets ix owner run' env xs);
    cbn [indexedResolvePartialTarget indexedResolvePartialTargets];
    fold (indexedResolvePartialTarget ix owner run env)
      (indexedResolvePartialTarget ix owner run' env)
      (indexedResolvePartialTargets ix owner run env)
      (indexedResolvePartialTargets ix owner run' env);
    repeat match goal with I : ?a = ?b |- _ => rewrite I end;
    try rewrite (indexedRunWindow_ext ix owner run run' env _ H); reflexivity.
Qed.

Theorem indexedResolvePartialTarget_eq d owner run env x :
  indexedResolvePartialTarget (indexDesign d) owner run env x =
  resolvePartialTarget d owner run env x.
Proof.
  induction x using LValue_mut with
    (P0 := fun xs => indexedResolvePartialTargets (indexDesign d) owner run env xs =
                     resolvePartialTargets d owner run env xs);
    cbn [indexedResolvePartialTarget indexedResolvePartialTargets
         resolvePartialTarget resolvePartialTargets];
    fold (indexedResolvePartialTarget (indexDesign d) owner run env)
      (resolvePartialTarget d owner run env)
      (indexedResolvePartialTargets (indexDesign d) owner run env)
      (resolvePartialTargets d owner run env);
    repeat match goal with I : ?a = ?b |- _ => rewrite I end;
    rewrite ?ixShape_eq;
    repeat first [
      reflexivity
    | progress (rewrite ?indexedDestination_eq, ?indexedRunWindow_eq,
        ?indexedLocate_eq, ?indexedLocateField_eq)
    | (apply indexed_next_ext; [|intro])
    ].
Qed.

Lemma indexedResolvePartialTarget_eq_ext d owner run run' env x :
  (forall f e, run f e = run' f e) ->
  indexedResolvePartialTarget (indexDesign d) owner run env x =
  resolvePartialTarget d owner run' env x.
Proof.
  intro H. rewrite (indexedResolvePartialTarget_ext _ _ _ _ _ _ H).
  apply indexedResolvePartialTarget_eq.
Qed.

(* ===== Indexed Partial Capture & Choice ===== *)

Section Capture.

Context (ix : DesignIndex) (owner : InstanceId) (run : Runner) (env : PartialEnv).

Fixpoint indexedRunCompound old ctx :=
  match ctx with
  | CompoundBinary ann op x y =>
      indexedAtType ix (result_type ann)
        (take u <- indexedRunCaptured ix old x; take a <- packedValue u;
         take p <- require (ixPacked ix (inputType x));
         take t <- indexedEvalDemand ix owner run env y; take b <- packedValue t;
         take z <- safe (binary op p a b); Done (VBits z))
  | CompoundConvert cv inner =>
      indexedCastResult ix cv (indexedRunCompound old inner)
  end.

Definition indexedRunRhs addr rhs :=
  match rhs with
  | DirectRhs x => indexedEvalDemand ix owner run env x
  | CompoundRhs ctx => indexedRunCompound (readAddress env addr) ctx
  end.

Definition indexedCapturePartialWrite stmt : Result (Address * Value) :=
  match stmt with
  | SAssign a =>
      take addr <- indexedResolvePartialTarget ix owner run env (assignment_target a);
      take v <- indexedRunRhs addr (assignment_rhs a);
      Done (addr, v)
  | SIncDec _ target op _ _ =>
      take addr <- indexedResolvePartialTarget ix owner run env target;
      take v <- runUpdate env addr op;
      Done (addr, v)
  | _ => Invalid
  end.

End Capture.

Lemma indexedRunCompound_ext ix owner run run' env old ctx :
  (forall f e, run f e = run' f e) ->
  indexedRunCompound ix owner run env old ctx =
  indexedRunCompound ix owner run' env old ctx.
Proof.
  intro H. induction ctx; cbn [indexedRunCompound];
    [repeat first [reflexivity | rewrite (indexedEvalDemand_ext _ _ _ _ _ _ H) | (apply indexed_next_ext; [|intro])] |
     now rewrite IHctx].
Qed.

Lemma indexedRunCompound_eq d owner run env old ctx :
  indexedRunCompound (indexDesign d) owner run env old ctx =
  runCompound d owner run env old ctx.
Proof.
  induction ctx; cbn [indexedRunCompound runCompound].
  - rewrite indexedAtType_eq, indexedRunCaptured_eq, ixPacked_eq.
    repeat first [reflexivity | rewrite indexedEvalDemand_eq | (apply indexed_next_ext; [|intro])].
  - now rewrite IHctx, indexedCastResult_eq.
Qed.

Lemma indexedRunRhs_ext ix owner run run' env addr rhs :
  (forall f e, run f e = run' f e) ->
  indexedRunRhs ix owner run env addr rhs =
  indexedRunRhs ix owner run' env addr rhs.
Proof.
  intro H. destruct rhs; cbn [indexedRunRhs];
    auto using indexedEvalDemand_ext, indexedRunCompound_ext.
Qed.

Lemma indexedRunRhs_eq d owner run env addr rhs :
  indexedRunRhs (indexDesign d) owner run env addr rhs =
  runRhs d owner run env addr rhs.
Proof.
  destruct rhs; cbn [indexedRunRhs runRhs];
    auto using indexedEvalDemand_eq, indexedRunCompound_eq.
Qed.

Lemma indexedCapturePartialWrite_ext ix owner run run' env stmt :
  (forall f e, run f e = run' f e) ->
  indexedCapturePartialWrite ix owner run env stmt =
  indexedCapturePartialWrite ix owner run' env stmt.
Proof.
  intro H. destruct stmt; cbn [indexedCapturePartialWrite]; try reflexivity.
  - rewrite (indexedResolvePartialTarget_ext _ _ _ _ _ _ H).
    apply indexed_next_ext; [reflexivity|intro addr].
    now rewrite (indexedRunRhs_ext _ _ _ _ _ _ _ H).
  - now rewrite (indexedResolvePartialTarget_ext _ _ _ _ _ _ H).
Qed.

Lemma indexedCapturePartialWrite_eq d owner run env stmt :
  indexedCapturePartialWrite (indexDesign d) owner run env stmt =
  capturePartialWrite d owner run env stmt.
Proof.
  destruct stmt; cbn [indexedCapturePartialWrite capturePartialWrite]; try reflexivity.
  - rewrite indexedResolvePartialTarget_eq.
    apply indexed_next_ext; [reflexivity|intro addr].
    now rewrite indexedRunRhs_eq.
  - now rewrite indexedResolvePartialTarget_eq.
Qed.

Section Choice.

Context (ix : DesignIndex) (owner : InstanceId) (run : Runner) (e : PartialEnv).

Definition indexedRunLabel mode a l :=
  match mode, l with
  | ExactCase, ValueLabel x =>
      take v <- indexedEvalDemand ix owner run e x;
      take y <- packedValue v; Done (szEqb a y)
  | StaticCaseZ, MaskLabel m =>
      Done (masked (toLSB (szValue a)) (care_bits m) (value_bits m))
  | _, _ => Invalid
  end.

Fixpoint indexedRunItem mode a ls :=
  match ls with
  | [] => Done false
  | l :: tail =>
      take hit <- indexedRunLabel mode a l;
      if hit then Done true else indexedRunItem mode a tail
  end.

Definition indexedRunTest selector t :=
  match selector, t with
  | None, Guard x =>
      take v <- indexedEvalDemand ix owner run e x;
      take a <- packedValue v; Done (nonzero a)
  | Some (mode, a), Labels ls => indexedRunItem mode a (items ls)
  | _, _ => Invalid
  end.

Fixpoint indexedChoosePartial selector q (xs : list (Test * Stmt)) fallback found
    : Result (option Stmt) :=
  match xs with
  | [] => match found, fallback with
      | Some _, _ => Done found
      | None, Some _ => Done fallback
      | None, None => if totalChoice q then Unsafe else Done None
      end
  | (t, s) :: tail =>
      take hit <- indexedRunTest selector t;
      if hit then
        if exclusive q then
          match found with
          | None => indexedChoosePartial selector q tail fallback (Some s)
          | Some _ => Unsafe
          end
        else Done (Some s)
      else indexedChoosePartial selector q tail fallback found
  end.

End Choice.

Lemma indexedRunLabel_ext ix owner run run' e mode a l :
  (forall f env, run f env = run' f env) ->
  indexedRunLabel ix owner run e mode a l =
  indexedRunLabel ix owner run' e mode a l.
Proof.
  intro H. destruct mode, l; cbn [indexedRunLabel];
    try rewrite (indexedEvalDemand_ext _ _ _ _ _ _ H); reflexivity.
Qed.

Lemma indexedRunLabel_eq d owner run e mode a l :
  indexedRunLabel (indexDesign d) owner run e mode a l =
  runLabel d owner run e mode a l.
Proof.
  destruct mode, l; cbn [indexedRunLabel runLabel];
    try rewrite indexedEvalDemand_eq; reflexivity.
Qed.

Lemma indexedRunItem_ext ix owner run run' e mode a ls :
  (forall f env, run f env = run' f env) ->
  indexedRunItem ix owner run e mode a ls =
  indexedRunItem ix owner run' e mode a ls.
Proof.
  intro H. induction ls; cbn [indexedRunItem]; [reflexivity|].
  rewrite (indexedRunLabel_ext _ _ _ _ _ _ _ _ H).
  apply indexed_next_ext; [reflexivity|intro b]. destruct b; auto.
Qed.

Lemma indexedRunItem_eq d owner run e mode a ls :
  indexedRunItem (indexDesign d) owner run e mode a ls =
  runItem d owner run e mode a ls.
Proof.
  induction ls; cbn [indexedRunItem runItem]; [reflexivity|].
  rewrite indexedRunLabel_eq.
  apply indexed_next_ext; [reflexivity|intro b]. destruct b; auto.
Qed.

Lemma indexedRunTest_ext ix owner run run' e sel t :
  (forall f env, run f env = run' f env) ->
  indexedRunTest ix owner run e sel t =
  indexedRunTest ix owner run' e sel t.
Proof.
  intro H. destruct sel as [[m a]|], t; cbn [indexedRunTest];
    try rewrite (indexedEvalDemand_ext _ _ _ _ _ _ H);
    try apply indexedRunItem_ext; auto.
Qed.

Lemma indexedRunTest_eq d owner run e sel t :
  indexedRunTest (indexDesign d) owner run e sel t =
  runTest d owner run e sel t.
Proof.
  destruct sel as [[m a]|], t; cbn [indexedRunTest runTest];
    try rewrite indexedEvalDemand_eq;
    try apply indexedRunItem_eq; reflexivity.
Qed.

Lemma indexedChoosePartial_ext ix owner run run' e sel q xs fallback found :
  (forall f env, run f env = run' f env) ->
  indexedChoosePartial ix owner run e sel q xs fallback found =
  indexedChoosePartial ix owner run' e sel q xs fallback found.
Proof.
  intro H. revert found. induction xs as [|[t s] xs IH]; intro found;
    cbn [indexedChoosePartial]; [reflexivity|].
  rewrite (indexedRunTest_ext _ _ _ _ _ _ _ H).
  apply indexed_next_ext; [reflexivity|intro b].
  destruct b, (exclusive q), found; auto.
Qed.

Lemma indexedChoosePartial_eq d owner run e sel q xs fallback found :
  indexedChoosePartial (indexDesign d) owner run e sel q xs fallback found =
  choosePartial d owner run e sel q xs fallback found.
Proof.
  revert found. induction xs as [|[t s] xs IH]; intro found;
    cbn [indexedChoosePartial choosePartial]; [reflexivity|].
  rewrite indexedRunTest_eq.
  apply indexed_next_ext; [reflexivity|intro b].
  destruct b, (exclusive q), found; auto.
Qed.

(* ===== Indexed Partial Statements & Activation ===== *)

Fixpoint indexedVisitPartial ix dims (j : N) e : option PartialEnv :=
  match dims with
  | [] => Some e
  | dim :: tail => match iterator_symbol dim with
      | None => indexedVisitPartial ix tail j e
      | Some i => match ixStorage ix i with
        | None => None
        | Some s => match ixPacked ix (symbol_type s) with
          | None => None
          | Some p =>
              let n := visits tail in
              let z := indexAt (foreach_range dim) (N.div j n) in
              indexedVisitPartial ix tail (N.modulo j n)
                (bindFull e (LocalSlot i) (VBits (number (packed_width p) z)))
          end
        end
      end
  end.

Definition indexedEachTest ix dims : Masked.Statement.Probe := fun j e =>
  if N.ltb j (visits dims) then
    take mid <- require (indexedVisitPartial ix dims j e); Done (Some mid)
  else Done None.

Lemma indexedVisitPartial_eq d dims j e :
  indexedVisitPartial (indexDesign d) dims j e = visitPartial d dims j e.
Proof.
  revert j e. induction dims as [|dim dims IH]; intros j e;
    cbn [indexedVisitPartial visitPartial]; [reflexivity|].
  destruct (iterator_symbol dim); [|apply IH].
  rewrite ixStorage_eq.
  destruct (table_lookup symbol_id_eq_dec _ (symbol_table d));
    cbn [option_map symbol_type stripSymbol]; [|reflexivity].
  rewrite ixPacked_eq.
  destruct (packedAtb d _); [apply IH | reflexivity].
Qed.

Lemma indexedEachTest_eq d dims j e :
  indexedEachTest (indexDesign d) dims j e = Masked.Statement.eachTest d dims j e.
Proof. unfold indexedEachTest, Masked.Statement.eachTest. now rewrite indexedVisitPartial_eq. Qed.

Section Statements.

Context (ix : DesignIndex) (owner : InstanceId) (run : Runner).

Definition indexedDeclareLocal e i init :=
  take s <- require (ixStorage ix i);
  match symbol_lifetime s with
  | StaticLifetime => match init with None => Done e | Some _ => Invalid end
  | AutomaticLifetime => let start := forgetPartial e i in
      match init with
      | None => Done start
      | Some x =>
          take v <- indexedEvalDemand ix owner run start x;
          Done (bindFull start (LocalSlot i) v)
      end
  end.

Definition indexedIssueWrite e s kind : Result (PartialExit * (Writes * Writes)) :=
  take w <- indexedCapturePartialWrite ix owner run e s;
  match kind with
  | Blocking =>
      take after <- indexedStore ix e (fst w) (snd w);
      Done (PFellThrough after, (if sharedAddress (fst w) then [w] else [], []))
  | Nonblocking => Done (PFellThrough e, ([], [w]))
  end.

Definition indexedForTest stop : Masked.Statement.Probe := fun _ e =>
  match stop with
  | None => Done (Some e)
  | Some x =>
      take v <- indexedEvalDemand ix owner run e x;
      take a <- packedValue v;
      Done (if nonzero a then Some e else None)
  end.

Context (step : Masked.Statement.Executor).

Definition indexedBranch sel q (cs : Choices) : Masked.Statement.Command := fun e =>
  take choice <- indexedChoosePartial ix owner run e sel q (fst cs) (snd cs) None;
  match choice with Some s => step s e | None => Masked.Statement.skip e end.

Definition indexedExecute n s : Masked.Statement.Command := fun e =>
  match s with
  | SNull _ => Masked.Statement.skip e
  | SBlock _ _ _ xs => Masked.Statement.runSeq step xs e
  | SDeclare _ i init => take after <- indexedDeclareLocal e i init; Masked.Statement.skip after
  | SAssign a => if rhsFormb a then indexedIssueWrite e s (assignment_kind a) else Invalid
  | SIncDec _ _ _ _ _ => indexedIssueWrite e s Blocking
  | SIf _ q x yes no => indexedBranch None q (branches x yes no) e
  | SCase _ mode q x arms =>
      take v <- indexedEvalDemand ix owner run e x;
      take a <- packedValue v;
      indexedBranch (Some (mode, a)) q (cases arms) e
  | SFor _ _ init stop steps loop =>
      Masked.Statement.followedBy (Masked.Statement.runSeq step init)
        (Masked.Statement.iterate (indexedForTest stop)
          (Masked.Statement.followedBy (step loop) (Masked.Statement.runSeq step steps)) n 0%N) e
  | SForeach _ _ _ dims loop =>
      Masked.Statement.iterate (indexedEachTest ix dims) (step loop) n 0%N e
  | SRepeat _ x loop =>
      take v <- indexedEvalDemand ix owner run e x;
      take count <- indexedAsIndex ix (exprType x) v;
      Masked.Statement.iterate (Masked.Statement.repeatTest (Z.to_N count)) (step loop) n 0%N e
  | SReturn _ (Some x) =>
      take v <- indexedEvalDemand ix owner run e x; Done (PReturned v, ([], []))
  | SReturn _ None => Invalid
  end.

End Statements.

Definition indexedStatementBody (step : Masked.Statement.Executor) : Runner :=
  fun f e =>
  take result <- step (function_body f) (fullEnv e);
  match snd result with
  | ([], []) => match fst result with
    | PReturned v => Done (Returned v)
    | PFellThrough after => Done (FellThrough (fullProjection after))
    end
  | _ => Invalid
  end.

Fixpoint indexedRunStmtPartial ix owner (height : nat) (s : Stmt) (e : PartialEnv)
    : Result (PartialExit * (Writes * Writes)) :=
  match height with
  | O => Exhausted
  | S n =>
      let sub := indexedRunStmtPartial ix owner n in
      indexedExecute ix owner (indexedStatementBody sub) sub n s e
  end.

Definition indexedRunExpr ix owner (height : nat) e x :=
  indexedEvalDemand ix owner (indexedStatementBody (indexedRunStmtPartial ix owner height)) e x.

Definition indexedResolveTarget ix owner height e target :=
  indexedResolvePartialTarget ix owner
    (indexedStatementBody (indexedRunStmtPartial ix owner height)) e target.

Definition indexedActivate ix height proc (e : PartialEnv)
    : Result (PartialEnv * Writes * Writes) :=
  take result <- indexedRunStmtPartial ix (process_owner proc) height
    (process_body proc) (freshPartial e);
  match fst result with
  | PFellThrough after => Done ((after, fst (snd result)), snd (snd result))
  | PReturned _ => Invalid
  end.

Lemma indexed_followedBy_ext (a a' b b' : Masked.Statement.Command) e :
  (forall e, a e = a' e) -> (forall e, b e = b' e) ->
  Masked.Statement.followedBy a b e = Masked.Statement.followedBy a' b' e.
Proof.
  intros A B. unfold Masked.Statement.followedBy. rewrite A.
  apply indexed_next_ext; [reflexivity|intros [out ws]].
  destruct out; cbn; auto. now rewrite B.
Qed.

Lemma indexed_runSeq_ext (step step' : Masked.Statement.Executor) xs e :
  (forall s e, step s e = step' s e) ->
  Masked.Statement.runSeq step xs e = Masked.Statement.runSeq step' xs e.
Proof.
  intro H. revert e. induction xs; intro e; cbn [Masked.Statement.runSeq]; auto.
  apply indexed_followedBy_ext; auto.
Qed.

Lemma indexed_iterate_ext (test test' : Masked.Statement.Probe)
    (body body' : Masked.Statement.Command) n j e :
  (forall j e, test j e = test' j e) -> (forall e, body e = body' e) ->
  Masked.Statement.iterate test body n j e =
  Masked.Statement.iterate test' body' n j e.
Proof.
  intros T B. revert j e. induction n; intros j e;
    cbn [Masked.Statement.iterate]; rewrite T.
  all: apply indexed_next_ext; [reflexivity|intro out]; destruct out; auto.
  apply indexed_followedBy_ext; auto.
Qed.

Lemma indexedStatementBody_ext step step' f e :
  (forall s e, step s e = step' s e) ->
  indexedStatementBody step f e = Masked.Statement.statementBody step' f e.
Proof.
  intro H. unfold indexedStatementBody, Masked.Statement.statementBody. now rewrite H.
Qed.

Lemma indexedDeclareLocal_eq_ext d owner run run' e i init :
  (forall f env, run f env = run' f env) ->
  indexedDeclareLocal (indexDesign d) owner run e i init =
  Masked.Statement.declareLocal d owner run' e i init.
Proof.
  intro H. unfold indexedDeclareLocal, Masked.Statement.declareLocal. rewrite ixStorage_eq.
  destruct (table_lookup symbol_id_eq_dec i (symbol_table d)) as [s|];
    cbn [option_map require next stripSymbol symbol_lifetime]; auto.
  destruct (symbol_lifetime s), init; auto.
  now rewrite (indexedEvalDemand_eq_ext _ _ _ _ _ _ H).
Qed.

Lemma indexedIssueWrite_eq_ext d owner run run' e s kind :
  (forall f env, run f env = run' f env) ->
  indexedIssueWrite (indexDesign d) owner run e s kind =
  Masked.Statement.issueWrite d owner run' e s kind.
Proof.
  intro H. unfold indexedIssueWrite, Masked.Statement.issueWrite.
  rewrite (indexedCapturePartialWrite_ext _ _ _ _ _ _ H), indexedCapturePartialWrite_eq.
  apply indexed_next_ext; [reflexivity|intro w].
  destruct kind; [now rewrite indexedStore_eq | reflexivity].
Qed.

Lemma indexedForTest_eq_ext d owner run run' stop j e :
  (forall f env, run f env = run' f env) ->
  indexedForTest (indexDesign d) owner run stop j e =
  Masked.Statement.forTest d owner run' stop j e.
Proof.
  intro H. destruct stop; cbn [indexedForTest Masked.Statement.forTest]; auto.
  now rewrite (indexedEvalDemand_eq_ext _ _ _ _ _ _ H).
Qed.

Lemma indexedBranch_eq_ext d owner run run' step step' sel q cs e :
  (forall f env, run f env = run' f env) -> (forall s env, step s env = step' s env) ->
  indexedBranch (indexDesign d) owner run step sel q cs e =
  Masked.Statement.branch d owner run' step' sel q cs e.
Proof.
  intros R S. unfold indexedBranch, Masked.Statement.branch.
  rewrite (indexedChoosePartial_ext _ _ _ _ _ _ _ _ _ _ R), indexedChoosePartial_eq.
  apply indexed_next_ext; [reflexivity|intro choice]. destruct choice; auto.
Qed.

Lemma indexedExecute_eq_ext d owner run run' step step' n s e :
  (forall f env, run f env = run' f env) -> (forall s env, step s env = step' s env) ->
  indexedExecute (indexDesign d) owner run step n s e =
  Masked.Statement.execute d owner run' step' n s e.
Proof.
  intros R S. destruct s; cbn [indexedExecute Masked.Statement.execute].
  - reflexivity.
  - apply indexed_runSeq_ext; exact S.
  - rewrite (indexedDeclareLocal_eq_ext _ _ _ _ _ _ _ R). reflexivity.
  - destruct (rhsFormb _); [apply indexedIssueWrite_eq_ext; exact R | reflexivity].
  - apply indexedIssueWrite_eq_ext; exact R.
  - apply indexedBranch_eq_ext; assumption.
  - rewrite (indexedEvalDemand_eq_ext _ _ _ _ _ _ R).
    apply indexed_next_ext; [reflexivity|intro v].
    apply indexed_next_ext; [reflexivity|intro a].
    apply indexedBranch_eq_ext; assumption.
  - apply indexed_followedBy_ext;
      [intro; apply indexed_runSeq_ext; exact S |
       intro; apply indexed_iterate_ext;
         [intros; apply indexedForTest_eq_ext; exact R |
          intro; apply indexed_followedBy_ext;
            [apply S | intro; apply indexed_runSeq_ext; exact S]]].
  - apply indexed_iterate_ext; [apply indexedEachTest_eq | apply S].
  - rewrite (indexedEvalDemand_eq_ext _ _ _ _ _ _ R).
    apply indexed_next_ext; [reflexivity|intro v].
    rewrite indexedAsIndex_eq.
    apply indexed_next_ext; [reflexivity|intro cnt].
    apply indexed_iterate_ext; [intros; reflexivity | apply S].
  - destruct value; [now rewrite (indexedEvalDemand_eq_ext _ _ _ _ _ _ R) | reflexivity].
Qed.

Theorem indexedRunStmtPartial_eq d owner height s e :
  indexedRunStmtPartial (indexDesign d) owner height s e =
  runStmtPartial d owner height s e.
Proof.
  revert s e. induction height; intros s e;
    cbn [indexedRunStmtPartial runStmtPartial]; [reflexivity|].
  apply indexedExecute_eq_ext; auto.
  intros f env. apply indexedStatementBody_ext. exact IHheight.
Qed.

Theorem indexedRunExpr_eq d owner height e x :
  indexedRunExpr (indexDesign d) owner height e x =
  runExpr d owner height e x.
Proof.
  unfold indexedRunExpr, runExpr.
  apply indexedEvalDemand_eq_ext. intros f env.
  apply indexedStatementBody_ext. apply indexedRunStmtPartial_eq.
Qed.

Theorem indexedResolveTarget_eq d owner height e target :
  indexedResolveTarget (indexDesign d) owner height e target =
  resolveTarget d owner height e target.
Proof.
  unfold indexedResolveTarget, resolveTarget.
  apply indexedResolvePartialTarget_eq_ext. intros f env.
  apply indexedStatementBody_ext. apply indexedRunStmtPartial_eq.
Qed.

Theorem indexedActivate_eq d height p e :
  indexedActivate (indexDesign d) height p e = activate d height p e.
Proof.
  unfold indexedActivate, activate. now rewrite indexedRunStmtPartial_eq.
Qed.

(* ===== Fast Precomputed Footprint Mask Checker (Optimization #3) ===== *)

Lemma testbit_spanMask s sp n :
  N.testbit (spanMask s sp) n = true <->
  InitialBase.sameSymbol (storage sp) s = true /\ (low sp <= n < high sp)%N.
Proof.
  unfold spanMask. destruct (InitialBase.sameSymbol (storage sp) s) eqn:E.
  - split.
    + intro H. split; [reflexivity|].
      destruct (N.lt_ge_cases n (low sp)) as [Lt|Ge].
      * rewrite N.shiftl_spec_low in H by exact Lt. discriminate.
      * rewrite N.shiftl_spec_high' in H by exact Ge.
        unfold lowOnes in H. rewrite N.ones_spec_iff in H. lia.
    + intros [_ [Lo Hi]].
      rewrite N.shiftl_spec_high' by exact Lo.
      unfold lowOnes. rewrite N.ones_spec_iff. lia.
  - rewrite N.bits_0. split; [discriminate | intros [H _]; congruence].
Qed.

Lemma testbit_spansMask s spans n :
  N.testbit (spansMask s spans) n = true <->
  exists sp, In sp spans /\ storage sp = s /\ (low sp <= n < high sp)%N.
Proof.
  induction spans as [|sp rest IH]; cbn [spansMask fold_right].
  - rewrite N.bits_0. split; [discriminate | intros [x [[] _]]].
  - change (fold_right (fun p m => N.lor (spanMask s p) m) 0%N rest)
      with (spansMask s rest).
    rewrite N.lor_spec, Bool.orb_true_iff, testbit_spanMask, IH. split.
    + intros [[Same B]|[x [I [Eq B]]]].
      * apply sameSymbol_exact in Same. exists sp. split; [now left | auto].
      * exists x. split; [now right | auto].
    + intros [x [[<-|I] [Eq B]]].
      * left. split; [now apply sameSymbol_exact | exact B].
      * right. exists x. auto.
Qed.

Fixpoint laneBaseOffset (l : Layout) (path : list nat) (start : Z) (width : positive)
    : option N :=
  match l, path with
  | Packed p, [] =>
      if (0 <=? start)%Z && (start + Z.pos width <=? Z.pos (packed_width p))%Z
      then Some (Z.to_N start) else None
  | Unpacked r el, j :: rest =>
      if (N.of_nat j <? extent r)%N then
        option_map (fun n => (N.of_nat j * sizeOf el + n)%N)
          (laneBaseOffset el rest start width)
      else None
  | _, _ => None
  end.

Lemma laneBaseOffset_sound l path start width base :
  laneBaseOffset l path start width = Some base ->
  forall bit, (start <= bit < start + Z.pos width)%Z ->
  laneOffset l path bit = Some (Z.of_N (base + Z.to_N (bit - start))).
Proof.
  revert l base. induction path as [|j rest IH]; intros [p|r el] base H bit B;
    cbn [laneBaseOffset] in H; try discriminate.
  - destruct (_ && _) eqn:Ok; [|discriminate].
    apply andb_true_iff in Ok as [Lo Hi]. apply Z.leb_le in Lo. apply Z.leb_le in Hi.
    injection H as <-. cbn [laneOffset].
    assert (BitOk : ((0 <=? bit)%Z && (bit <? Z.pos (packed_width p))%Z) = true).
    { apply andb_true_iff. split; [apply Z.leb_le | apply Z.ltb_lt]; lia. }
    rewrite BitOk. f_equal. lia.
  - destruct (N.of_nat j <? extent r)%N eqn:Ok; [|discriminate].
    destruct (laneBaseOffset el rest start width) as [m|] eqn:M; [|discriminate].
    cbn [option_map] in H. injection H as <-.
    cbn [laneOffset]. rewrite Ok.
    rewrite (IH el m M bit B). cbn [option_map]. f_equal. lia.
Qed.

Definition indexedSpanLaneCheck ix (s : Span) key bit : bool :=
  match slot key with
  | LocalSlot _ => false
  | InstanceSlot i =>
      if symbol_id_eq_dec i (storage s) then
        match ixSymbol ix i with
        | None => false
        | Some decl =>
            match ixShape ix (symbol_type decl) with
            | None => false
            | Some l =>
                match laneOffset l (positions key) bit with
                | None => false
                | Some n => (Z.of_N (low s) <=? n)%Z && (n <? Z.of_N (high s))%Z
                end
            end
        end
      else false
  end.

Lemma indexedSpanLaneCheck_eq d s key bit :
  indexedSpanLaneCheck (indexDesign d) s key bit = spanLaneCheck d s key bit.
Proof.
  unfold indexedSpanLaneCheck, spanLaneCheck, laneCoordinate.
  destruct (slot key) as [i|i]; [|reflexivity].
  destruct (symbol_id_eq_dec i (storage s)); [|reflexivity].
  rewrite ixSymbol_eq.
  destruct (table_lookup symbol_id_eq_dec i (symbol_table d)) as [decl|];
    [|reflexivity].
  rewrite ixShape_eq.
  destruct (shapeOf d (symbol_type decl)); reflexivity.
Qed.

Definition indexedCoveredLaneCheck ix spans key bit : bool :=
  existsb (fun s => indexedSpanLaneCheck ix s key bit) spans.

Lemma indexedCoveredLaneCheck_eq d spans key bit :
  indexedCoveredLaneCheck (indexDesign d) spans key bit =
  coveredLaneCheck d spans key bit.
Proof.
  unfold indexedCoveredLaneCheck, coveredLaneCheck.
  induction spans as [|s rest IH]; cbn [existsb]; [reflexivity|].
  now rewrite indexedSpanLaneCheck_eq, IH.
Qed.

Lemma coveredLaneCheck_iff_mask d spans sym decl l path bit n :
  table_lookup symbol_id_eq_dec sym (symbol_table d) = Some decl ->
  shapeOf d (symbol_type decl) = Some l ->
  laneOffset l path bit = Some (Z.of_N n) ->
  coveredLaneCheck d spans (Build_LeafAddr (InstanceSlot sym) path) bit =
  N.testbit (spansMask sym spans) n.
Proof.
  intros Hsym Hshape Hoff.
  apply eq_true_iff_eq.
  rewrite testbit_spansMask.
  unfold coveredLaneCheck. rewrite existsb_exists. split.
  - intros [sp [I C]]. unfold spanLaneCheck, laneCoordinate in C.
    cbn [slot positions] in C.
    destruct (symbol_id_eq_dec sym (storage sp)) as [Eq|]; [|discriminate].
    rewrite Hsym, Hshape, Hoff in C.
    apply andb_true_iff in C as [Lo Hi]. apply Z.leb_le in Lo. apply Z.ltb_lt in Hi.
    exists sp. split; [exact I|]. split; [symmetry; exact Eq | lia].
  - intros [sp [I [Eq [Lo Hi]]]].
    exists sp. split; [exact I|]. unfold spanLaneCheck, laneCoordinate.
    cbn [slot positions].
    destruct (symbol_id_eq_dec sym (storage sp)) as [_|D]; [|exfalso; auto].
    rewrite Hsym, Hshape, Hoff.
    apply andb_true_iff. split; [apply Z.leb_le | apply Z.ltb_lt]; lia.
Qed.

Lemma mask_covers_range_iff m base width :
  N.eqb (N.land m (N.shiftl (lowOnes width) base)) (N.shiftl (lowOnes width) base) = true <->
  forall n, (base <= n < base + width)%N -> N.testbit m n = true.
Proof.
  rewrite N.eqb_eq. split.
  - intros H n [Lo Hi].
    assert (Bit : N.testbit (N.shiftl (lowOnes width) base) n = true).
    { rewrite N.shiftl_spec_high' by exact Lo.
      unfold lowOnes. rewrite N.ones_spec_iff. lia. }
    rewrite <- H, N.land_spec, Bool.andb_true_iff in Bit. exact (proj1 Bit).
  - intro H. apply N.bits_inj. intro n. rewrite N.land_spec.
    destruct (N.testbit (N.shiftl (lowOnes width) base) n) eqn:B;
      [rewrite Bool.andb_true_r | apply Bool.andb_false_r].
    apply H.
    destruct (N.lt_ge_cases n base) as [Lt|Ge].
    + rewrite N.shiftl_spec_low in B by exact Lt. discriminate.
    + rewrite N.shiftl_spec_high' in B by exact Ge.
      unfold lowOnes in B. rewrite N.ones_spec_iff in B. lia.
Qed.

Lemma layoutLanes_surjective l n :
  (n < sizeOf l)%N ->
  exists path bit, In (path, bit) (layoutLanes l) /\ laneOffset l path bit = Some (Z.of_N n).
Proof.
  revert n. induction l as [p|r el IH]; intros n H; cbn [sizeOf width] in H.
  - exists [], (Z.of_N n). split.
    + cbn [layoutLanes]. apply in_map_iff. exists (Z.of_N n). split; [reflexivity|].
      apply intervalBits_complete. split; [lia|].
      rewrite Z.add_0_l. change (Z.pos (packed_width p)) with (Z.of_N (N.pos (packed_width p))).
      apply N2Z.inj_lt. exact H.
    + cbn [laneOffset].
      assert (Ok : ((0 <=? Z.of_N n)%Z && (Z.of_N n <? Z.pos (packed_width p))%Z) = true).
      { apply andb_true_iff. split; [apply Z.leb_le; lia | apply Z.ltb_lt].
        change (Z.pos (packed_width p)) with (Z.of_N (N.pos (packed_width p))).
        apply N2Z.inj_lt. exact H. }
      now rewrite Ok.
  - destruct (N.eq_dec (sizeOf el) 0%N) as [Z0|NZ].
    + rewrite Z0, N.mul_0_r in H. lia.
    + set (q := (n / sizeOf el)%N). set (rem := (n mod sizeOf el)%N).
      assert (RemLt : (rem < sizeOf el)%N) by (apply N.mod_lt; exact NZ).
      assert (QLt : (q < extent r)%N).
      { apply N.Div0.div_lt_upper_bound; rewrite N.mul_comm; exact H. }
      assert (Eq : (n = q * sizeOf el + rem)%N).
      { pose proof (N.Div0.div_mod n (sizeOf el)) as DM. rewrite N.mul_comm in DM. exact DM. }
      destruct (IH rem RemLt) as [path [bit [InL Off]]].
      exists (N.to_nat q :: path), bit. split.
      * cbn [layoutLanes]. apply in_flat_map. exists (N.to_nat q). split.
        -- apply in_seq. split; [lia|]. cbn. lia.
        -- apply in_map_iff. exists (path, bit). auto.
      * cbn [laneOffset].
        rewrite N2Nat.id.
        assert (QB : (q <? extent r)%N = true) by (now apply N.ltb_lt).
        rewrite QB, Off. cbn [option_map]. f_equal.
        rewrite Eq, N2Z.inj_add, N2Z.inj_mul. lia.
Qed.

Definition indexedSegmentCoveredCheck ix spans maskMap (s : Segment) : bool :=
  match slot (leaf s) with
  | InstanceSlot sym =>
      match ixSymbol ix sym with
      | Some decl =>
          match ixShape ix (symbol_type decl) with
          | Some symL =>
              match laneBaseOffset symL (positions (leaf s)) (startBit s) (spanWidth s) with
              | Some base =>
                  let m := N.shiftl (lowOnes (N.pos (spanWidth s))) base in
                  N.eqb (N.land (lookupSpanMask maskMap sym) m) m
              | None =>
                  forallb (indexedCoveredLaneCheck ix spans (leaf s))
                    (intervalBits (startBit s) (Z.pos (spanWidth s)))
              end
          | None =>
              forallb (indexedCoveredLaneCheck ix spans (leaf s))
                (intervalBits (startBit s) (Z.pos (spanWidth s)))
          end
      | None =>
          forallb (indexedCoveredLaneCheck ix spans (leaf s))
            (intervalBits (startBit s) (Z.pos (spanWidth s)))
      end
  | LocalSlot _ =>
      forallb (indexedCoveredLaneCheck ix spans (leaf s))
        (intervalBits (startBit s) (Z.pos (spanWidth s)))
  end.

Lemma indexedSegmentCoveredCheck_eq d spans s :
  indexedSegmentCoveredCheck (indexDesign d) spans (buildSpanMaskMap spans) s =
  segmentCoveredCheck d spans s.
Proof.
  unfold indexedSegmentCoveredCheck, segmentCoveredCheck.
  destruct (leaf s) as [sl path] eqn:L. cbn [slot positions].
  destruct sl as [sym|sym];
    [|apply initial_forallb_ext; intro bit; apply indexedCoveredLaneCheck_eq].
  rewrite ixSymbol_eq.
  destruct (table_lookup symbol_id_eq_dec sym (symbol_table d)) as [decl|] eqn:Hsym;
    [|apply initial_forallb_ext; intro bit; apply indexedCoveredLaneCheck_eq].
  rewrite ixShape_eq.
  destruct (shapeOf d (symbol_type decl)) as [symL|] eqn:Hshape;
    [|apply initial_forallb_ext; intro bit; apply indexedCoveredLaneCheck_eq].
  destruct (laneBaseOffset symL path (startBit s) (spanWidth s)) as [base|] eqn:Hbase;
    [|apply initial_forallb_ext; intro bit; apply indexedCoveredLaneCheck_eq].
  rewrite lookupSpanMask_buildSpanMaskMap.
  apply eq_true_iff_eq.
  rewrite mask_covers_range_iff, forallb_forall. split.
  - intros H bit InB. unfold intervalBits in InB.
    apply in_map_iff in InB as [k [<- InK]]. apply in_seq in InK.
    assert (BitB : (startBit s <= startBit s + Z.of_nat k < startBit s + Z.pos (spanWidth s))%Z) by lia.
    pose proof (laneBaseOffset_sound symL path (startBit s) (spanWidth s) base Hbase _ BitB) as Off.
    rewrite (coveredLaneCheck_iff_mask d spans sym decl symL path _ _ Hsym Hshape Off).
    apply H. lia.
  - intros H n [Lo Hi].
    set (bit := (startBit s + Z.of_N (n - base))%Z).
    assert (BitB : (startBit s <= bit < startBit s + Z.pos (spanWidth s))%Z) by lia.
    assert (InB : In bit (intervalBits (startBit s) (Z.pos (spanWidth s))))
      by (apply intervalBits_complete; exact BitB).
    pose proof (laneBaseOffset_sound symL path (startBit s) (spanWidth s) base Hbase bit BitB) as Off.
    replace (base + Z.to_N (bit - startBit s))%N with n in Off by lia.
    specialize (H bit InB).
    rewrite (coveredLaneCheck_iff_mask d spans sym decl symL path bit n Hsym Hshape Off) in H.
    exact H.
Qed.

Definition indexedWriteCoveredCheck (ix : DesignIndex) (spans : list Span)
    (maskMap : PositiveMap.t N) (w : Address * Value) : bool :=
  match fst w with
  | RootAt l (InstanceSlot sym) =>
      match ixSymbol ix sym with
      | Some decl =>
          match ixShape ix (symbol_type decl) with
          | Some symL =>
              if layout_dec l symL then
                let m := lowOnes (sizeOf l) in
                N.eqb (N.land (lookupSpanMask maskMap sym) m) m
              else
                forallb (fun lane => indexedCoveredLaneCheck ix spans
                  (Build_LeafAddr (InstanceSlot sym) (fst lane)) (snd lane))
                  (layoutLanes l)
          | None =>
              forallb (fun lane => indexedCoveredLaneCheck ix spans
                (Build_LeafAddr (InstanceSlot sym) (fst lane)) (snd lane))
                (layoutLanes l)
          end
      | None =>
          forallb (fun lane => indexedCoveredLaneCheck ix spans
            (Build_LeafAddr (InstanceSlot sym) (fst lane)) (snd lane))
            (layoutLanes l)
      end
  | RootAt l (LocalSlot sym) =>
      forallb (fun lane => indexedCoveredLaneCheck ix spans
        (Build_LeafAddr (LocalSlot sym) (fst lane)) (snd lane)) (layoutLanes l)
  | _ => match prepare (fst w) (snd w) with
    | Done pieces =>
        forallb (fun p => indexedSegmentCoveredCheck ix spans maskMap (region p)) pieces
    | _ => false
    end
  end.

Lemma indexedWriteCoveredCheck_eq d spans w :
  indexedWriteCoveredCheck (indexDesign d) spans (buildSpanMaskMap spans) w =
  writeCoveredCheck d spans w.
Proof.
  destruct w as [a v]. destruct a as [l [sym|sym]|l base u|l aa];
    cbn [indexedWriteCoveredCheck writeCoveredCheck fst snd].
  - rewrite ixSymbol_eq.
    destruct (table_lookup symbol_id_eq_dec sym (symbol_table d)) as [decl|] eqn:Hsym;
      [|apply initial_forallb_ext; intro lane; apply indexedCoveredLaneCheck_eq].
    rewrite ixShape_eq.
    destruct (shapeOf d (symbol_type decl)) as [symL|] eqn:Hshape;
      [|apply initial_forallb_ext; intro lane; apply indexedCoveredLaneCheck_eq].
    destruct (layout_dec l symL) as [Eq|];
      [|apply initial_forallb_ext; intro lane; apply indexedCoveredLaneCheck_eq].
    subst symL. rewrite lookupSpanMask_buildSpanMaskMap.
    apply eq_true_iff_eq.
    replace (lowOnes (sizeOf l)) with (N.shiftl (lowOnes (sizeOf l)) 0%N)
      by (apply N.shiftl_0_r).
    rewrite mask_covers_range_iff, forallb_forall. split.
    + intros H [path bit] InL. cbn [fst snd].
      assert (ExZ : exists z, laneOffset l path bit = Some z).
      { clear Hsym Hshape H sym decl v spans d.
        revert path bit InL. induction l as [p|r el IH]; intros path bit InL;
          cbn [layoutLanes] in InL.
        - apply in_map_iff in InL as [b [E InB]]. injection E as <- <-.
          unfold intervalBits in InB. apply in_map_iff in InB as [k [<- InK]].
          apply in_seq in InK. cbn [laneOffset].
          assert (Ok : ((0 <=? 0 + Z.of_nat k)%Z && (0 + Z.of_nat k <? Z.pos (packed_width p))%Z) = true).
          { apply andb_true_iff. split; [apply Z.leb_le | apply Z.ltb_lt]; lia. }
          rewrite Ok. eexists; reflexivity.
        - apply in_flat_map in InL as [j [InJ InM]].
          apply in_seq in InJ.
          apply in_map_iff in InM as [[p' b'] [E InP]].
          injection E as <- <-.
          destruct (IH p' b' InP) as [z Oz].
          cbn [laneOffset].
          assert (JB : (N.of_nat j <? extent r)%N = true) by (apply N.ltb_lt; lia).
          rewrite JB, Oz. cbn [option_map]. eexists; reflexivity. }
      destruct ExZ as [z Oz].
      pose proof (laneOffset_bounds l path bit z Oz) as B.
      assert (Off : laneOffset l path bit = Some (Z.of_N (Z.to_N z)))
        by (rewrite Z2N.id by lia; exact Oz).
      rewrite (coveredLaneCheck_iff_mask d spans sym decl l path bit (Z.to_N z) Hsym Hshape Off).
      apply H. lia.
    + intros H n [_ Hi].
      destruct (layoutLanes_surjective l n Hi) as [path [bit [InL Off]]].
      specialize (H (path, bit) InL). cbn [fst snd] in H.
      rewrite (coveredLaneCheck_iff_mask d spans sym decl l path bit n Hsym Hshape Off) in H.
      exact H.
  - apply initial_forallb_ext; intro lane; apply indexedCoveredLaneCheck_eq.
  - destruct (prepare (Within l base u) v); try reflexivity.
    apply initial_forallb_ext; intro p; apply indexedSegmentCoveredCheck_eq.
  - destruct (prepare (Joined l aa) v); try reflexivity.
    apply initial_forallb_ext; intro p; apply indexedSegmentCoveredCheck_eq.
Qed.

Definition indexedLogCoveredCheck ix spans maskMap ws :=
  forallb (indexedWriteCoveredCheck ix spans maskMap) ws.

Lemma indexedLogCoveredCheck_eq d spans ws :
  indexedLogCoveredCheck (indexDesign d) spans (buildSpanMaskMap spans) ws =
  logCoveredCheck d spans ws.
Proof.
  unfold indexedLogCoveredCheck, logCoveredCheck.
  apply initial_forallb_ext; intro w; apply indexedWriteCoveredCheck_eq.
Qed.

Definition indexedActivateFootprintChecked (ix : DesignIndex) (height : nat) (p : Process)
    (bw nw : list Span) (bmap nmap : PositiveMap.t N) (e : PartialEnv)
    : Result (PartialEnv * Writes * Writes) :=
  take result <- indexedActivate ix height p e;
  if indexedLogCoveredCheck ix bw bmap (snd (fst result)) &&
     indexedLogCoveredCheck ix nw nmap (snd result)
  then Done result else Invalid.

Theorem indexedActivateFootprintChecked_eq d height p e :
  indexedActivateFootprintChecked (indexDesign d) height p
    (bodyWrites d true p) (bodyWrites d false p)
    (buildSpanMaskMap (bodyWrites d true p)) (buildSpanMaskMap (bodyWrites d false p)) e =
  activateFootprintChecked d height p e.
Proof.
  unfold indexedActivateFootprintChecked, activateFootprintChecked, activationLogsCheck.
  rewrite indexedActivate_eq.
  destruct (activate d height p e); cbn [next]; try reflexivity.
  rewrite !indexedLogCoveredCheck_eq. reflexivity.
Qed.
