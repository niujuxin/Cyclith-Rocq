Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Spec.Bits Cyclith.Activation.Spec.Storage Cyclith.Activation.Spec.Operands Cyclith.Activation.Spec.Operators.
Import ListNotations.

(* IEEE §§13.4–5. The statement layer owns body execution. A call cannot
   inspect either map of its caller. Defaults have already been inserted. *)
Definition Body := Function -> Env -> Exit -> Prop.
Definition Invoked d (body : Body) fn vs v := exists f out,
  table_lookup function_id_eq_dec fn (function_table d) = Some f /\
  function_lifetime f = AutomaticLifetime /\ List.length (formals f) = List.length vs /\
  body f (frame (formals f) vs) out /\ Yields f out v.

Definition Cast d cv x v := exists p q y,
  packedAtb d (conversion_from cv) = Some p /\ packedAtb d (conversion_to cv) = Some q /\
  Converted (conversion_kind cv) p q x y /\ v = VBits y.

(* Successful finite evaluation. The existential premises describe exactly
   the demanded subtrees. No running time, failure code or search bound. *)
Section Semantics.
Context (d : TypedDesign) (owner : InstanceId) (body : Body) (env : Env).
Fixpoint Eval (e : Expr) (v : Value) : Prop :=
  exists l, shapeOf d (exprType e) = Some l /\ ValueFits l v /\
  match e with
  | EConstant _ c => Represents l (constant_payload c) v
  | ERead _ i => Reads d owner env i l v
  | EConvert _ cv x => exists a, Eval x (VBits a) /\ Cast d cv a v
  | EUnary _ op x => exists a, Eval x (VBits a) /\ v = VBits (unary op a)
  | EBinary _ op x y => exists a, Eval x (VBits a) /\
      match short op a with
      | Some b => v = VBits (flag b)
      | None => exists p b z, packedAtb d (exprType x) = Some p /\
          Eval y (VBits b) /\ binary op p a b = Some z /\ v = VBits z end
  | EConditional _ c x y => exists a, Eval c (VBits a) /\
      (if nonzero a then Eval x v else Eval y v)
  | EConcat _ xs => exists vs z, ArgumentsEval xs vs /\ concatenate vs = Some z /\ v = VBits z
  | EReplicate _ n x => exists a z, Eval x a /\
      concatenate (repeat a (N.to_nat n)) = Some z /\ v = VBits z
  | ESelect _ x s => exists a w, Eval x a /\ WindowEval s w /\ SelectedValue d (exprType x) a w v
  | EMember _ x fi => exists a, Eval x (VBits a) /\ Member d fi a v
  | ECall _ fn xs => exists vs, ArgumentsEval xs vs /\ Invoked d body fn vs v
  | EBuiltinValue _ op x => exists a, Eval x (VBits a) /\ v = VBits (builtin op a)
  | EAggregate _ _ _ xs => exists vs, ArgumentsEval xs vs /\ aggregate l vs = Some v
  end
with ArgumentsEval (xs : ExprSeq) (vs : list Value) : Prop := match xs with
  | ENil => vs = []
  | ECons x tail => exists a rest, Eval x a /\ ArgumentsEval tail rest /\ vs = a :: rest end
with WindowEval (s : Selection) (w : Window) : Prop := match s with
  | FixedPart r => w = Fixed r
  | ElementIndex x | IndexedPartUp x _ | IndexedPartDown x _ =>
    exists a p, Eval x (VBits a) /\ packedAtb d (exprType x) = Some p /\
      let i := integer p a in w = match s with
        | IndexedPartUp _ n => upward i n | IndexedPartDown _ n => downward i n
        | _ => Single i end end.
End Semantics.

Definition Agrees d owner e f uses := forall i s a,
  In (Ref None i) uses -> table_lookup symbol_id_eq_dec i (symbol_table d) = Some s ->
  slotOf owner i s = Some a -> lookup e a = lookup f a.

(* A bounded approximant is a relation on function bodies only. The union
   below has no chosen bound. The statement layer can replace this direct
   return instance without changing Eval. *)
Fixpoint ReturnTree d owner (depth : nat) : Body :=
  match depth with
  | O => fun _ _ _ => False
  | S n => fun f e out => exists ann x v,
      function_body f = SReturn ann (Some x) /\
      Eval d owner (ReturnTree d owner n) e x v /\ out = Returned v end.
Definition FiniteEval d owner env x v := exists depth,
  Eval d owner (ReturnTree d owner depth) env x v.
