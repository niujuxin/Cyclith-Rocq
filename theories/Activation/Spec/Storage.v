Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.Layout Cyclith.Check.Core.Expr.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap.
Import ListNotations.

Fixpoint ValueFits (l : Layout) (v : Value) : Prop :=
  match l, v with
  | Packed p, VBits x => szWidth x = packed_width p
  | Unpacked r el, VArray xs =>
      N.of_nat (List.length xs) = extent r /\ Forall (ValueFits el) xs
  | _, _ => False
  end.

(* A partial environment constrains present bindings. Coverage and permission
   to write are separate obligations. Named constants stay in TypedDesign. *)
Definition slotOf (owner : InstanceId) (s : SymbolId) (decl : Symbol) : option Slot :=
  match value_role decl, symbol_owner decl with
  | (InputStorage | OutputStorage | InternalNet | MutableVariable), InstanceOwner i =>
      if instance_id_eq_dec owner i then Some (InstanceSlot s) else None
  | LocalAutomatic, InstanceOwner i =>
      if instance_id_eq_dec owner i then Some (LocalSlot s) else None
  | (LocalAutomatic | FormalInput | FunctionResult), FunctionOwner _ => Some (LocalSlot s)
  | _, _ => None end.

Definition SlotLayout d owner a l := exists s decl,
  table_lookup symbol_id_eq_dec s (symbol_table d) = Some decl /\
  slotOf owner s decl = Some a /\ AtLayout d (symbol_type decl) l.
Definition EnvFits d owner e := forall a v, lookup e a = Some v ->
  exists l, SlotLayout d owner a l /\ ValueFits l v.

Definition EnvEquiv e f := forall a, lookup e a = lookup f a.

(* Observe absence of a subtree separately from its local symbol bindings. *)
Definition TreeEquiv m n := forall path,
  match descend path m, descend path n with
  | Some s, Some t => EnvEquiv (enter s) (enter t)
  | None, None => True
  | _, _ => False end.

(* A root is supplied externally. Below it, instance IDs are immediate
   edges, not a global index. Variable bindings may be partial, but the
   skeleton includes every selected occurrence, even a stateless one. *)
Section InstanceState.
Context (d : TypedDesign).

Inductive TreeFits (i : InstanceId) (m : HMap) : Prop :=
| FitsNode : forall e, entry d i = Some e -> EnvFits d i (enter m) ->
    (forall j, In j (selected_children e) <-> exists t, child m j = Some t) ->
    (forall j t, child m j = Some t -> TreeFits j t) -> TreeFits i m.

Inductive Selected : InstanceId -> list InstanceId -> InstanceId -> Prop :=
| Here : forall i, Selected i [] i
| Below : forall i e j rest k, entry d i = Some e -> In j (selected_children e) ->
    Selected j rest k -> Selected i (j :: rest) k.

End InstanceState.
