Require Export Cyclith.Check.Diagnostic.
Require Import Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap Cyclith.Activation.Exec.Operands Cyclith.Activation.Exec.Operators Cyclith.Activation.Exec.Eval Cyclith.Activation.Exec.Address Cyclith.Activation.Exec.Statement.
Require Import Cyclith.Activation.Spec.Operands Cyclith.Activation.Spec.Operators Cyclith.Activation.Spec.Address.
Import ListNotations.
Local Open Scope N_scope.

(* Linear coordinates avoid enumerating large memories. An array path contributes
   declaration-order offsets times the size of its remaining dimensions; packed
   fields and slices contribute LSB offsets. Reuse /for signed indices,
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
      (statementBody (runStmt d (ne_head (design_roots d)) (List.length (function_table d) + 32)%nat)) emptyEnv s;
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
Definition bodyReads d p := flat_map (fun site => match site with
  | Observe e => reads d e | Store _ l => indices d l end) (sites (process_body p)).
Definition bodyWrites d (blockingOnly : bool) p := flat_map (fun site => match site with
  | Store Blocking l => writes d l
  | Store Nonblocking l => if blockingOnly then [] else writes d l
  | _ => [] end) (sites (process_body p)).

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
