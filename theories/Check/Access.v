From Stdlib Require Import FMapPositive.
Require Export Cyclith.Check.Diagnostic.
Require Import Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap Cyclith.Activation.Exec.Operands Cyclith.Activation.Exec.Operators Cyclith.Activation.Exec.Region Cyclith.Activation.Exec.Prepare Cyclith.Activation.Exec.Invoke.
Require Import Cyclith.Activation.Spec.Bits Cyclith.Activation.Spec.Control Cyclith.Activation.Spec.Operands Cyclith.Activation.Spec.Operators Cyclith.Activation.Spec.Address.
Require Import Cyclith.Activation.Masked.Storage Cyclith.Activation.Masked.Eval Cyclith.Activation.Masked.Address Cyclith.Activation.Masked.Assignment Cyclith.Activation.Masked.Statement.
Import ListNotations.
Local Open Scope N_scope.

(* Linear coordinates avoid enumerating large memories. An array path contributes
   declaration-order offsets times the size of its remaining dimensions; packed
   fields and slices contribute LSB offsets. Reuse native logic for signed indices,
   stride, direction, alias resolution, and part-select endpoints. *)
Fixpoint sizeOf l := match l with
  | Packed p => width p | Unpacked r sub => extent r * sizeOf sub end.
Definition bitsIn d t := match shapeOf d t with Some l => sizeOf l | None => 0 end.
Definition whole d i t := BitsOf i 0 (bitsIn d t).

(* A path carries a single focus until the first non-static selector. Once
   widened, no subsequent selection can narrow it again (§11.5.3). *)
Record Access := Focus { baseSpan : option Span; frozen : bool; operands : list Span }.
Definition values a := match baseSpan a with
  | Some s => s :: operands a | None => operands a end.
Definition plain := Focus None true.
Definition narrow a t extra segment :=
  let more := operands a ++ extra in
  match baseSpan a, frozen a with
  | Some p, false =>
    let atOffset off n := Focus (Some (BitsOf (storage p) (low p + off) (low p + off + n))) false more in
    match segment tt, t with
    | Done (Lanes i n), _ => atOffset (Z.to_N i) (N.pos n)
    | Done (ElementAt i), Some (Unpacked _ l) => atOffset (N.of_nat i * sizeOf l) (sizeOf l)
    | Done (ArrayPart i n), Some (Unpacked _ l) =>
        atOffset (N.of_nat i * sizeOf l) (N.of_nat n * sizeOf l)
    | _,_ => Focus (Some p) true more end
  | _,_ => Focus (baseSpan a) true more end.
Section Footprint.
Context (d : TypedDesign).
Definition selectAccess a t s extra :=
  let l := shapeOf d t in
  narrow a l extra (fun _ =>
    take layout <- require l;
    take w <- runWindow d (ne_head (design_roots d))
      (statementBody (runStmtPartial d (ne_head (design_roots d)) (List.length (function_table d) + 32)%nat)) (fullEnv emptyEnv) s;
    locate d t layout w).
Fixpoint access (e : Expr) : Access := match e with
  | EConstant _ _ => plain []
  | ERead a i => Focus (Some (whole d i (result_type a))) false []
  | EMember _ x fi => narrow (access x) None [] (fun _ => locateField d fi)
  | ESelect _ x s => selectAccess (access x) (exprType x) s (selectionReads s)
  | EUnary _ _ x | EConvert _ _ x | EReplicate _ _ x | EBuiltinValue _ _ x => plain (values (access x))
  | EBinary _ _ x y => plain (values (access x) ++ values (access y))
  | EConditional _ c x y => plain (values (access c) ++ values (access x) ++ values (access y))
  | EConcat _ xs | ECall _ _ xs | EAggregate _ _ _ xs => plain (argumentReads xs) end
with argumentReads xs := match xs with
  | ENil => [] | ECons x rest => values (access x) ++ argumentReads rest end
with selectionReads s := match s with
  | FixedPart _ => []
  | ElementIndex x | IndexedPartUp x _ | IndexedPartDown x _ => values (access x) end.
Definition reads e := values (access e).

(* In a concatenation, each destination has its own prefix. A simple target
   does not read its old value. Compound RHS views and ++/-- do. *)
Fixpoint targets (l : LValue) : list Access := match l with
  | LSymbol a i => [Focus (Some (whole d i (result_type a))) false []]
  | LSelect _ x s => map (fun a => selectAccess a (exprType (targetView x)) s (selectionReads s)) (targets x)
  | LMember _ x fi => map (fun a => narrow a None [] (fun _ => locateField d fi)) (targets x)
  | LConcat _ xs => targetList xs end
with targetList xs := match xs with
  | LNil => [] | LCons x rest => targets x ++ targetList rest end.
Definition shared i := rowb symbol_id_eq_dec (symbol_table d) i (fun s =>
  match symbol_owner s, symbol_lifetime s with InstanceOwner _,StaticLifetime => true | _,_ => false end).
Definition writes l := flat_map (fun a => match baseSpan a with
  | Some s => if shared (storage s) then [s] else [] | None => [] end) (targets l).
Definition indices l := flat_map operands (targets l).
End Footprint.

(* Static statement sites include both branches, loop headers, case labels,
   and index expressions. There is no path feasibility or coverage test. *)
Inductive Site := Observe : Expr -> Site | Store : AssignKind -> LValue -> Site.
Definition optSite x := match x with Some e => [Observe e] | _ => [] end.
Fixpoint sites s := match s with
  | SNull _ => [] | SBlock _ _ _ xs => seqSites xs
  | SDeclare _ _ init | SReturn _ init => optSite init
  | SAssign a => [Store (assignment_kind a) (assignment_target a); Observe (rhsView a)]
  | SIncDec _ l _ _ _ => [Store Blocking l; Observe (targetView l)]
  | SIf _ _ e y n => Observe e :: (sites y ++ match n with Some z => sites z | _ => [] end)
  | SCase _ _ _ e arms => Observe e :: armSites arms
  | SFor _ _ init stop step body => seqSites init ++ optSite stop ++ seqSites step ++ sites body
  | SForeach _ _ e _ body | SRepeat _ e body => Observe e :: sites body end
with seqSites xs := match xs with SNil => [] | SCons s rest => sites s ++ seqSites rest end
with armSites arms := match arms with
  | CANil => [] | CADefault _ s rest => sites s ++ armSites rest
  | CACons _ ls s rest => flat_map (fun l => match l with
      | ValueLabel e => [Observe e] | _ => [] end) (items ls) ++ sites s ++ armSites rest end.
Definition edgeProcess p := match process_keyword p with AlwaysFF | AlwaysEdge => true | _ => false end.

Definition continuousItems d := flat_map (fun r =>
  let xs := instance_items (snd r) in
  flat_map (fun pair => match snd pair with
    | ContinuousItem c => [(ContinuousRow (fst r) (fst pair) (occurrence (continuous_ann c)), c)]
    | _ => [] end) (combine (seq 0 (List.length xs)) xs)) (instance_table d).
Definition connections d := flat_map (fun r => flat_map (fun a =>
  let i := associated_port a in match table_lookup port_id_eq_dec i (port_table d) with
  | Some p => [(i,p,association_binding a)] | None => [] end) (associations (snd r))) (instance_table d).

Definition Overlaps a b := storage a = storage b /\ low a < high b /\ low b < high a.
Definition overlaps a b := if symbol_id_eq_dec (storage a) (storage b)
  then (low a <? high b) && (low b <? high a) else false.
Lemma overlaps_spec a b : overlaps a b = true <-> Overlaps a b.
Proof.
  unfold overlaps, Overlaps. destruct (symbol_id_eq_dec _ _).
  - rewrite andb_true_iff, !N.ltb_lt. tauto.
  - split; [discriminate|tauto].
Qed.

(* B1-1 interface: syntactic sites are never replaced by evaluated statements.
   A plan decorates them with constant environments. None means that the entire
   attempted expansion was discarded, not that a partial prefix was proved.
   The caller retains its enclosing environment on that fallback. *)
Definition footprintBudget : nat := 4096.
Definition footprintRunner d := statementBody
  (runStmtPartial d (ne_head (design_roots d)) (List.length (function_table d) + 32)%nat).
Definition contextExpr d e x :=
  evalDemand d (ne_head (design_roots d)) (footprintRunner d) (fullEnv e) x.

(* Only whole deterministic header assignments establish planner bindings.
   Static instance variables start absent, just like automatic locals; this
   is analysis state, never publication or speculative runtime execution.
   Values and coordinates are computed by the activation implementation. *)
Definition contextLocal d i := rowb symbol_id_eq_dec (symbol_table d) i
  (fun s => match value_role s, symbol_lifetime s with
    | LocalAutomatic, AutomaticLifetime | MutableVariable, StaticLifetime => true | _,_ => false end).
Definition contextHeaderSymbol s := match s with
  | SDeclare _ i _ => Some i
  | SAssign a => match assignment_kind a, assignment_target a with
      | Blocking, LSymbol _ i => Some i | _,_ => None end
  | SIncDec _ (LSymbol _ i) _ _ _ => Some i
  | _ => None end.
Fixpoint headerSymbols xs := match xs with
  | SNil => [] | SCons s tail => match contextHeaderSymbol s with
    | Some i => i :: headerSymbols tail | None => headerSymbols tail end end.
Definition contextHeader d e s : option Env :=
  match contextHeaderSymbol s with
  | None => None
  | Some i => if contextLocal d i then
      match s with
      | SDeclare _ _ (Some x) => match table_lookup symbol_id_eq_dec i (symbol_table d) with
          | Some decl => match symbol_lifetime decl with
            | AutomaticLifetime => match contextExpr d (forgetLocal e i) x with
                | Done v => Some (bind e (LocalSlot i) v) | _ => None end
            | StaticLifetime => None end
          | None => None end
      | SAssign _ | SIncDec _ _ _ _ _ =>
          match capturePartialWrite d (ne_head (design_roots d)) (footprintRunner d) (fullEnv e) s with
          | Done (a,v) => match store d (fullEnv e) a v with Done mid => Some (partialData mid) | _ => None end
          | _ => None end
      | _ => None end
    else None end.
Fixpoint contextHeaders d e xs : option Env := match xs with
  | SNil => Some e | SCons s tail => match contextHeader d e s with
    | Some mid => contextHeaders d mid tail | None => None end end.

Definition sameSymbol i j := if symbol_id_eq_dec i j then true else false.
Fixpoint targetSymbols l := match l with
  | LSymbol _ i => [i] | LSelect _ x _ | LMember _ x _ => targetSymbols x
  | LConcat _ xs => targetSymbolsList xs end
with targetSymbolsList xs := match xs with
  | LNil => [] | LCons l tail => targetSymbols l ++ targetSymbolsList tail end.
Fixpoint mutatedSymbols s := match s with
  | SDeclare _ i _ => [i]
  | SAssign a => targetSymbols (assignment_target a)
  | SIncDec _ l _ _ _ => targetSymbols l
  | SBlock _ _ _ xs => mutatedSeq xs
  | SIf _ _ _ y n => mutatedSymbols y ++ match n with Some z => mutatedSymbols z | _ => [] end
  | SCase _ _ _ _ arms => mutatedArms arms
  | SFor _ _ init _ step body => mutatedSeq init ++ mutatedSeq step ++ mutatedSymbols body
  | SForeach _ _ _ dims body => flat_map (fun dim => match iterator_symbol dim with
      | Some i => [i] | None => [] end) dims ++ mutatedSymbols body
  | SRepeat _ _ body => mutatedSymbols body | _ => [] end
with mutatedSeq xs := match xs with
  | SNil => [] | SCons s tail => mutatedSymbols s ++ mutatedSeq tail end
with mutatedArms xs := match xs with
  | CANil => [] | CACons _ _ s tail | CADefault _ s tail => mutatedSymbols s ++ mutatedArms tail end.
Definition avoids xs ys := negb (existsb (fun i => existsb (sameSymbol i) ys) xs).
Definition contextStop d e stop : option bool := match stop with
  | None => None
  | Some x => match contextExpr d e x with
      | Done (VBits b) => Some (nonzero b) | _ => None end end.

(* The step must make representable progress; in particular a signed MAX++
   cannot be accepted merely because its wrapped result falsifies the test. *)
Definition contextSlot d i := match table_lookup symbol_id_eq_dec i (symbol_table d) with
  | Some decl => match symbol_lifetime decl with StaticLifetime => InstanceSlot i | _ => LocalSlot i end
  | None => LocalSlot i end.
Definition localInteger d e i := match table_lookup symbol_id_eq_dec i (symbol_table d), lookup e (contextSlot d i) with
  | Some decl, Some v => match asIndex d (symbol_type decl) v with Done z => Some z | _ => None end
  | _,_ => None end.
Fixpoint exactStepExpr d e x : option Z := match x with
  | EConvert _ _ y => match exactStepExpr d e y, contextExpr d e x with
      | Some a, Done v => match asIndex d (exprType x) v with
          | Done b => if Z.eqb a b then Some b else None | _ => None end | _,_ => None end
  | EBinary _ op y z => match exactStepExpr d e y, exactStepExpr d e z, contextExpr d e x with
      | Some a, Some b, Done v => match asIndex d (exprType x) v with
          | Done c => let expected := match op with BAdd => Some (a+b)%Z | BSub => Some (a-b)%Z
              | BMul => Some (a*b)%Z | _ => None end in
              match expected with Some k => if Z.eqb k c then Some c else None | None => None end
          | _ => None end | _,_,_ => None end
  | ERead _ _ | EConstant _ _ => match contextExpr d e x with
      | Done v => match asIndex d (exprType x) v with Done z => Some z | _ => None end | _ => None end
  | _ => None end.
Definition progressingStep d before after s := match contextHeaderSymbol s with
  | Some i => match localInteger d before i, localInteger d after i with
      | Some a, Some b => negb (Z.eqb a b) &&
          match s with
          | SIncDec _ _ op _ _ => Z.eqb b (match op with Increment => Z.succ a | Decrement => Z.pred a end)
           | SAssign ass => match exactStepExpr d before (rhsView ass) with
               | Some z => Z.eqb z b | _ => false end
          | _ => false end
      | _,_ => false end | _ => false end.
Fixpoint progressingHeaders d before xs := match xs with
  | SNil => Some before
  | SCons s tail => match contextHeader d before s with
      | Some after => if progressingStep d before after s then progressingHeaders d after tail else None
      | None => None end end.
Fixpoint noEarlyReturn s := match s with
  | SReturn _ _ => false | SBlock _ _ _ xs => noReturnSeq xs
  | SIf _ _ _ y n => noEarlyReturn y && match n with Some z => noEarlyReturn z | _ => true end
  | SCase _ _ _ _ arms => noReturnArms arms
  | SFor _ _ _ _ _ b | SForeach _ _ _ _ b | SRepeat _ _ b => noEarlyReturn b
  | _ => true end
with noReturnSeq xs := match xs with SNil => true | SCons s tail => noEarlyReturn s && noReturnSeq tail end
with noReturnArms xs := match xs with CANil => true
  | CACons _ _ s tail | CADefault _ s tail => noEarlyReturn s && noReturnArms tail end.

(* Successful plans include the final false test. Failure/cap exhaustion throws
   away every iteration accumulated by this loop. Body/step mutation of an
   enclosing induction variable is checked by the traversal, not assumed. *)
Fixpoint forContexts d fuel stop step e : option (list Env) :=
  match contextStop d e stop with
  | Some false => Some [e]
  | Some true => match fuel with
      | O => None
      | S n => match progressingHeaders d e step with
          | Some mid => match forContexts d n stop step mid with
              | Some tail => Some (e :: tail) | None => None end
          | None => None end end
  | None => None end.

(* A site carries a list of environments, including [] for unreachable loop
   bodies. This preserves one entry per syntactic site, even for zero trips. *)
Definition ContextSite := (Site * list Env)%type.
Definition decorate e s : list ContextSite := map (fun site => (site,[e])) (sites s).
Definition forgetContexts (xs : list ContextSite) := map fst xs.
Lemma decorate_sites e s : forgetContexts (decorate e s) = sites s.
Proof. unfold forgetContexts, decorate. rewrite map_map. apply map_id. Qed.

(* Flatten one site's contexts across iterations without duplicating the site.
   The shape witness is explicit, making syntactic preservation independent of
   any arithmetic or termination argument. *)
Fixpoint mergeContexts (shape : list Site) (runs : list (list ContextSite)) : list ContextSite :=
  match shape with
  | [] => []
  | site :: tail => (site,flat_map (fun xs => match xs with
      | [] => [] | (_,es) :: _ => es end) runs) ::
      mergeContexts tail (map (@List.tl ContextSite) runs) end.
Lemma mergeContexts_sites shape runs : forgetContexts (mergeContexts shape runs) = shape.
Proof. revert runs. induction shape; intros; unfold forgetContexts in *; cbn [mergeContexts]; [reflexivity|].
  cbn [map fst]. f_equal. apply IHshape. Qed.

Section ContextualFootprint.
Context (d : TypedDesign) (env : Env).
Definition selectAccessIn a t s extra :=
  let l := shapeOf d t in
  narrow a l extra (fun _ =>
    take layout <- require l;
    take w <- runWindow d (ne_head (design_roots d))
      (statementBody (runStmtPartial d (ne_head (design_roots d)) (List.length (function_table d) + 32)%nat)) (fullEnv env) s;
    locate d t layout w).
Fixpoint accessIn (e : Expr) : Access := match e with
  | EConstant _ _ => plain []
  | ERead a i => Focus (Some (whole d i (result_type a))) false []
  | EMember _ x fi => narrow (accessIn x) None [] (fun _ => locateField d fi)
  | ESelect _ x s => selectAccessIn (accessIn x) (exprType x) s (selectionReadsIn s)
  | EUnary _ _ x | EConvert _ _ x | EReplicate _ _ x | EBuiltinValue _ _ x => plain (values (accessIn x))
  | EBinary _ _ x y => plain (values (accessIn x) ++ values (accessIn y))
  | EConditional _ c x y => plain (values (accessIn c) ++ values (accessIn x) ++ values (accessIn y))
  | EConcat _ xs | ECall _ _ xs | EAggregate _ _ _ xs => plain (argumentReadsIn xs) end
with argumentReadsIn xs := match xs with
  | ENil => [] | ECons x rest => values (accessIn x) ++ argumentReadsIn rest end
with selectionReadsIn s := match s with
  | FixedPart _ => []
  | ElementIndex x | IndexedPartUp x _ | IndexedPartDown x _ => values (accessIn x) end.
Definition readsIn e := values (accessIn e).

(* In a concatenation, each destination has its own prefix. A simple target
   does not read its old value. Compound RHS views and ++/-- do. *)
Fixpoint targetsIn (l : LValue) : list Access := match l with
  | LSymbol a i => [Focus (Some (whole d i (result_type a))) false []]
  | LSelect _ x s => map (fun a => selectAccessIn a (exprType (targetView x)) s (selectionReadsIn s)) (targetsIn x)
  | LMember _ x fi => map (fun a => narrow a None [] (fun _ => locateField d fi)) (targetsIn x)
  | LConcat _ xs => targetListIn xs end
with targetListIn xs := match xs with
  | LNil => [] | LCons x rest => targetsIn x ++ targetListIn rest end.
Definition writesIn l := flat_map (fun a => match baseSpan a with
  | Some s => if shared d (storage s) then [s] else [] | None => [] end) (targetsIn l).
Definition indicesIn l := flat_map operands (targetsIn l).
End ContextualFootprint.

(* Runtime/Trace B1-1 bridge interface:
   - legacy sites/seqSites/armSites, access/targets/reads/writes remain unchanged.
   - accessIn/targetsIn/readsIn/writesIn/indicesIn take (d, Env) and reuse
     runWindow/locate. Frozen prefixes cannot narrow again.
   - contextSites below returns (Site * list Env); its first projection is
     exactly sites, even for zero-trip loops. mergeContexts combines iterations.
   - bodyReads/bodyWrites consume the same contextSites plan (read/write parity).
   - evaluator design is canonically rooted at process_owner, never ambient
     design_roots, so projectRoot invariance is definitional.
   - loop planning is transactional: failure returns decorate enclosing-env;
     body mutations of induction variables forbid expansion. Trace coverage
     must relate dynamic iterations to these environments; emptyEnv selector
     constancy alone is NOT sufficient for contextual sites. *)
Definition footprintDesign d owner : TypedDesign :=
  {| type_table := type_table d; field_table := field_table d;
     symbol_table := symbol_table d; scope_table := scope_table d;
     definition_table := definition_table d; function_table := function_table d;
     package_table := package_table d; process_table := process_table d;
     port_table := port_table d; instance_table := instance_table d;
     design_roots := {| ne_head := owner; ne_tail := [] |} |}.
Definition forgetContextSymbol e i := Build_Env
  (PositiveMap.remove (symbolKey i) (own e)) (PositiveMap.remove (symbolKey i) (locals e)).
Definition forgetSymbols e xs := fold_left forgetContextSymbol xs e.
Definition stableContext e s := forgetSymbols e (mutatedSymbols s).
Definition contextSiteReads d (site : Site) e := match site with
  | Observe x => readsIn d e x | Store _ l => indicesIn d e l end.
Definition contextSiteWrites d (blockingOnly : bool) (site : Site) e := match site with
  | Store Blocking l => writesIn d e l
  | Store Nonblocking l => if blockingOnly then [] else writesIn d e l
  | _ => [] end.

(* Count syntactic loop nodes so straight-line sequences and non-loop branches
   do not halve the remaining loop expansion budget. *)
Fixpoint loopCountStmt (s : Stmt) : nat := match s with
  | SBlock _ _ _ xs => loopCountSeq xs
  | SIf _ _ _ y no => (loopCountStmt y + match no with Some z => loopCountStmt z | None => 0 end)%nat
  | SCase _ _ _ _ arms => loopCountArms arms
  | SFor _ _ init _ step body => S (loopCountSeq init + loopCountSeq step + loopCountStmt body)%nat
  | SForeach _ _ _ _ body | SRepeat _ _ body => S (loopCountStmt body)
  | _ => 0%nat end
with loopCountSeq (xs : StmtSeq) : nat := match xs with
  | SNil => 0%nat
  | SCons s tail => (loopCountStmt s + loopCountSeq tail)%nat end
with loopCountArms arms : nat := match arms with
  | CANil => 0%nat
  | CADefault _ s tail | CACons _ _ s tail => (loopCountStmt s + loopCountArms tail)%nat end.

Definition splitBudget (remaining c1 c2 : nat) : nat * nat :=
  match c1, c2 with
  | O, _ | _, O => (remaining, remaining)
  | _, _ =>
      let b1 := N.to_nat (N.div (N.of_nat remaining * N.of_nat c1) (N.of_nat (c1 + c2)%nat)) in
      (b1, (remaining - b1)%nat)
  end.

(* Recursion fuel bounds the whole expansion tree: a loop divides its remaining
   allowance among its iterations, rather than resetting the cap for children.
   Sequence transfer is restricted to deterministic local headers; everything
   else forgets every syntactically mutated local before visiting successors. *)
Fixpoint rawContextSites d (fuel budget : nat) e s : list ContextSite :=
  match fuel with
  | O => decorate (stableContext e s) s
  | S n => match budget with
  | O => decorate (stableContext e s) s
  | S remaining => match s with
    | SBlock _ _ _ xs => contextSeqSites d n remaining e xs
    | SDeclare _ i _ => decorate (forgetLocal e i) s
    | SIf _ _ x y no =>
        let safe := stableContext e s in
        let '(b1, b2) := splitBudget remaining (loopCountStmt y)
          (match no with Some z => loopCountStmt z | None => 0 end) in
        (Observe x,[safe]) :: (rawContextSites d n b1 safe y ++
          match no with Some z => rawContextSites d n b2 safe z | _ => [] end)
    | SCase _ _ _ x arms =>
        let safe := stableContext e s in
        (Observe x,[safe]) :: contextArmSites d n remaining safe arms
    | SFor _ _ init stop step body =>
        let safe := stableContext e s in
        let fallback := decorate safe s in
        let vars := headerSymbols init ++ headerSymbols step in
        if avoids vars (mutatedSymbols body) && noEarlyReturn body then
          match contextHeaders d (stableContext e body) init with
          | None => fallback
          | Some start => match forContexts d remaining stop step start with
            | None => fallback
            | Some tests =>
              let active := firstn (Nat.pred (List.length tests)) tests in
              let allowance := N.to_nat (N.div (N.of_nat (remaining - List.length active)) (N.of_nat (S (2 * List.length active)))) in
              contextSeqSites d n allowance (stableContext e body) init ++
              map (fun site => (site,tests)) (match stop with Some x => [Observe x] | _ => [] end) ++
              mergeContexts (seqSites step)
                (map (fun mid => contextSeqSites d n allowance mid step) active) ++
              mergeContexts (sites body)
                (map (fun mid => rawContextSites d n allowance mid body) active)
            end end
        else fallback
    | SForeach _ _ x dims body =>
        let safe := stableContext e s in
        let vars := flat_map (fun dim => match iterator_symbol dim with
          | Some i => [i] | None => [] end) dims in
        if avoids vars (mutatedSymbols body) && noEarlyReturn body && N.leb (visits dims) (N.of_nat remaining) then
          let runs := map (fun j => match visit d dims (N.of_nat j) (stableContext e body) with
            | Some mid => rawContextSites d n (N.to_nat (N.div (N.of_nat (remaining - N.to_nat (visits dims))) (N.of_nat (S (N.to_nat (visits dims)))))) mid body
            | None => decorate safe body end) (seq 0 (N.to_nat (visits dims))) in
          (Observe x,[safe]) :: mergeContexts (sites body) runs
        else decorate safe s
    | SRepeat _ x body =>
        let safe := stableContext e s in
        match contextExpr d e x with
        | Done v => match asIndex d (exprType x) v with
          | Done count => if noEarlyReturn body && N.leb (Z.to_N count) (N.of_nat remaining) then
              (Observe x,[safe]) :: mergeContexts (sites body)
                (repeat (rawContextSites d n (N.to_nat (N.div (N.of_nat (remaining - N.to_nat (Z.to_N count))) (N.of_nat (S (N.to_nat (Z.to_N count)))))) safe body)
                  (N.to_nat (Z.to_N count)))
            else decorate safe s
          | _ => decorate safe s end
        | _ => decorate safe s end
    | _ => decorate e s end end end
with contextSeqSites d (fuel budget : nat) e xs : list ContextSite :=
  match fuel with
  | O => map (fun site => (site,[forgetSymbols e (mutatedSeq xs)])) (seqSites xs)
  | S n => match budget with
  | O => map (fun site => (site,[forgetSymbols e (mutatedSeq xs)])) (seqSites xs)
  | S remaining => match xs with
    | SNil => []
    | SCons s tail =>
        let '(b1, b2) := splitBudget remaining (loopCountStmt s) (loopCountSeq tail) in
        rawContextSites d n b1 e s ++ contextSeqSites d n b2
          (match contextHeader d e s with
            | Some mid => mid | None => stableContext e s end) tail end end end
with contextArmSites d (fuel budget : nat) e arms : list ContextSite :=
  match fuel with
  | O => map (fun site => (site,[forgetSymbols e (mutatedArms arms)])) (armSites arms)
  | S n => match budget with
  | O => map (fun site => (site,[forgetSymbols e (mutatedArms arms)])) (armSites arms)
  | S remaining => match arms with
    | CANil => []
    | CADefault _ s tail =>
        let '(b1, b2) := splitBudget remaining (loopCountStmt s) (loopCountArms tail) in
        rawContextSites d n b1 e s ++ contextArmSites d n b2 e tail
    | CACons _ ls s tail =>
        let '(b1, b2) := splitBudget remaining (loopCountStmt s) (loopCountArms tail) in
        map (fun site => (site,[e])) (flat_map (fun l => match l with
          | ValueLabel x => [Observe x] | _ => [] end) (items ls)) ++
        rawContextSites d n b1 e s ++ contextArmSites d n b2 e tail end end end.
Theorem rawContextSites_syntax d fuel :
  (forall budget e s, forgetContexts (rawContextSites d fuel budget e s) = sites s) /\
  (forall budget e xs, forgetContexts (contextSeqSites d fuel budget e xs) = seqSites xs) /\
  (forall budget e arms, forgetContexts (contextArmSites d fuel budget e arms) = armSites arms).
Proof.
  assert (App : forall (xs ys : list ContextSite),
      forgetContexts (xs ++ ys) = forgetContexts xs ++ forgetContexts ys) by apply map_app.
  assert (Decorated : forall es shape,
      forgetContexts (map (fun site : Site => (site, es)) shape) = shape).
  { intros. unfold forgetContexts. rewrite map_map. apply map_id. }
  assert (Cons : forall site es plan,
      forgetContexts ((site,es)::plan) = site :: forgetContexts plan) by reflexivity.
  induction fuel as [|n [IH [IQ IA]]].
  - repeat split; intros; cbn [rawContextSites contextSeqSites contextArmSites];
      first [apply decorate_sites | apply Decorated].
  - repeat split; intros budget e s; destruct budget; try apply decorate_sites; try apply Decorated;
      destruct s; cbn [rawContextSites contextSeqSites contextArmSites sites seqSites armSites];
      repeat match goal with
      | |- context [match ?x with _ => _ end] => destruct x eqn:?
      end;
      rewrite ?decorate_sites, ?Cons, ?App, ?IH, ?IQ, ?IA, ?mergeContexts_sites, ?Decorated;
      reflexivity.
Qed.

(* Reindex the plan by the original syntax. This is deliberately a separate
   boundary: no optimizer may remove a syntactic site, including zero-trip
   body stores checked by SyncBoundary. *)
Definition contextSites d fuel budget e s :=
  mergeContexts (sites s) [rawContextSites d fuel budget e s].
Theorem contextSites_syntax d fuel budget e s :
  forgetContexts (contextSites d fuel budget e s) = sites s.
Proof. apply mergeContexts_sites. Qed.
Definition processContextSites d p := contextSites (footprintDesign d (process_owner p))
  footprintBudget footprintBudget emptyEnv (process_body p).
Definition bodyReads d p := let canonical := footprintDesign d (process_owner p) in
  flat_map (fun pair => flat_map (contextSiteReads canonical (fst pair)) (snd pair))
    (processContextSites d p).
Definition bodyWrites d (blockingOnly : bool) p := let canonical := footprintDesign d (process_owner p) in
  flat_map (fun pair => flat_map (contextSiteWrites canonical blockingOnly (fst pair)) (snd pair))
    (processContextSites d p).

Lemma footprintDesign_idempotent d first owner :
  footprintDesign (footprintDesign d first) owner = footprintDesign d owner.
Proof. reflexivity. Qed.
Lemma bodyReads_root_invariant d owner p :
  bodyReads (footprintDesign d owner) p = bodyReads d p.
Proof. unfold bodyReads, processContextSites. rewrite footprintDesign_idempotent. reflexivity. Qed.
Lemma bodyWrites_root_invariant d owner blockingOnly p :
  bodyWrites (footprintDesign d owner) blockingOnly p = bodyWrites d blockingOnly p.
Proof. unfold bodyWrites, processContextSites. rewrite footprintDesign_idempotent. reflexivity. Qed.

Theorem processContextSites_syntax d p :
  forgetContexts (processContextSites d p) = sites (process_body p).
Proof. apply contextSites_syntax. Qed.

(* Single-pass process footprint: compute (reads, writes_all, writes_blocking)
   from one processContextSites traversal (budget 4096), avoiding duplicate
   targetsIn evaluation on stores and duplicate processContextSites calls. *)
Definition ProcessFootprint := (list Span * list Span * list Span)%type.

Definition collectSitesFootprint (canonical : TypedDesign) (cs : list ContextSite)
    : ProcessFootprint :=
  fold_right (fun pair acc =>
    let '(rs, wa, wb) := acc in
    match fst pair with
    | Observe e =>
        (flat_map (fun env => readsIn canonical env e) (snd pair) ++ rs, wa, wb)
    | Store Blocking l =>
        let perEnv := map (fun env =>
          let ts := targetsIn canonical env l in
          (flat_map operands ts,
           flat_map (fun a => match baseSpan a with
             | Some s => if shared canonical (storage s) then [s] else []
             | None => [] end) ts)) (snd pair) in
        (flat_map fst perEnv ++ rs,
         flat_map snd perEnv ++ wa,
         flat_map snd perEnv ++ wb)
    | Store Nonblocking l =>
        let perEnv := map (fun env =>
          let ts := targetsIn canonical env l in
          (flat_map operands ts,
           flat_map (fun a => match baseSpan a with
             | Some s => if shared canonical (storage s) then [s] else []
             | None => [] end) ts)) (snd pair) in
        (flat_map fst perEnv ++ rs,
         flat_map snd perEnv ++ wa,
         wb)
    end) ([], [], []) cs.

Lemma flat_map_fst_map {A B C} (f : A -> list B) (g : A -> list C) (xs : list A) :
  flat_map fst (map (fun x => (f x, g x)) xs) = flat_map f xs.
Proof. induction xs as [|x xs IH]; simpl; [reflexivity|f_equal; exact IH]. Qed.

Lemma flat_map_snd_map {A B C} (f : A -> list B) (g : A -> list C) (xs : list A) :
  flat_map snd (map (fun x => (f x, g x)) xs) = flat_map g xs.
Proof. induction xs as [|x xs IH]; simpl; [reflexivity|f_equal; exact IH]. Qed.

Lemma flat_map_nil {A B} (xs : list A) :
  flat_map (fun _ : A => ([] : list B)) xs = [].
Proof. induction xs; simpl; auto. Qed.

Lemma collectSitesFootprint_eq canonical cs :
  collectSitesFootprint canonical cs =
  (flat_map (fun pair => flat_map (contextSiteReads canonical (fst pair)) (snd pair)) cs,
   flat_map (fun pair => flat_map (contextSiteWrites canonical false (fst pair)) (snd pair)) cs,
   flat_map (fun pair => flat_map (contextSiteWrites canonical true (fst pair)) (snd pair)) cs).
Proof.
  unfold collectSitesFootprint.
  induction cs as [|[site envs] cs IH]; [reflexivity|].
  cbn [fold_right flat_map fst snd].
  rewrite IH.
  destruct site as [e|k l]; unfold contextSiteReads, contextSiteWrites, indicesIn, writesIn; simpl.
  - rewrite ?flat_map_nil. reflexivity.
  - destruct k; simpl.
    + rewrite flat_map_fst_map, !flat_map_snd_map. reflexivity.
    + rewrite flat_map_fst_map, flat_map_snd_map, ?flat_map_nil. reflexivity.
Qed.

Definition processFootprint d p : ProcessFootprint :=
  collectSitesFootprint (footprintDesign d (process_owner p)) (processContextSites d p).

Lemma processFootprint_eq d p :
  processFootprint d p = (bodyReads d p, bodyWrites d false p, bodyWrites d true p).
Proof. unfold processFootprint, bodyReads, bodyWrites. apply collectSitesFootprint_eq. Qed.

Lemma processFootprint_reads d p : fst (fst (processFootprint d p)) = bodyReads d p.
Proof. now rewrite processFootprint_eq. Qed.

Lemma processFootprint_writes_all d p : snd (fst (processFootprint d p)) = bodyWrites d false p.
Proof. now rewrite processFootprint_eq. Qed.

Lemma processFootprint_writes_blocking d p : snd (processFootprint d p) = bodyWrites d true p.
Proof. now rewrite processFootprint_eq. Qed.

Definition designFootprints (d : TypedDesign) : PositiveMap.t ProcessFootprint :=
  fold_right (fun r m => PositiveMap.add (tblProcKey (fst r)) (processFootprint d (snd r)) m)
    (PositiveMap.empty ProcessFootprint) (process_table d).

Lemma designFootprints_find d id :
  PositiveMap.find (tblProcKey id) (designFootprints d) =
  option_map (processFootprint d) (table_lookup process_id_eq_dec id (process_table d)).
Proof.
  unfold designFootprints.
  induction (process_table d) as [|[j p] tail IH]; simpl.
  - apply PositiveMap.gempty.
  - destruct (process_id_eq_dec id j) as [->|D].
    + apply PositiveMap.gss.
    + rewrite PositiveMap.gso.
      * exact IH.
      * intro E. apply D. exact (tblProcKey_inj _ _ E).
Qed.

Definition lookupFootprint (fps : PositiveMap.t ProcessFootprint) (d : TypedDesign)
    (id : ProcessId) (p : Process) : ProcessFootprint :=
  match PositiveMap.find (tblProcKey id) fps with
  | Some pf => pf
  | None => processFootprint d p
  end.

Lemma lookupFootprint_design d id p :
  UniqueKeys (process_table d) ->
  In (id, p) (process_table d) ->
  lookupFootprint (designFootprints d) d id p = processFootprint d p.
Proof.
  intros U M. unfold lookupFootprint. rewrite designFootprints_find.
  rewrite (proj2 (lookup_spec process_id_eq_dec (process_table d) id p U) M).
  reflexivity.
Qed.

Lemma lookupFootprint_reads d id p :
  UniqueKeys (process_table d) -> In (id, p) (process_table d) ->
  fst (fst (lookupFootprint (designFootprints d) d id p)) = bodyReads d p.
Proof. intros U M. now rewrite (lookupFootprint_design d id p U M), processFootprint_reads. Qed.

Lemma lookupFootprint_writes_all d id p :
  UniqueKeys (process_table d) -> In (id, p) (process_table d) ->
  snd (fst (lookupFootprint (designFootprints d) d id p)) = bodyWrites d false p.
Proof. intros U M. now rewrite (lookupFootprint_design d id p U M), processFootprint_writes_all. Qed.

Lemma lookupFootprint_writes_blocking d id p :
  UniqueKeys (process_table d) -> In (id, p) (process_table d) ->
  snd (lookupFootprint (designFootprints d) d id p) = bodyWrites d true p.
Proof. intros U M. now rewrite (lookupFootprint_design d id p U M), processFootprint_writes_blocking. Qed.
