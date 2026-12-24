From Stdlib Require Import FMapPositive.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value.
Import ListNotations.

Definition instanceKey (i : InstanceId) := let 'InstId n := i in N.succ_pos n.

Definition symbolKey (s : SymbolId) := let 'SymId n := s in N.succ_pos n.

(* IEEE 1800-2023 §§23.3, 27. Each node is one elaborated occurrence.
   Generate scopes qualify names statically; only selected instance children
   own subtrees. An empty module is distinct from a missing child. *)
Definition ValueMap := PositiveMap.t Value.

Scheme All for PositiveMap.tree.

Inductive HMap := Node : ValueMap -> PositiveMap.t HMap -> HMap.

Definition emptyTree := Node (PositiveMap.empty Value) (PositiveMap.empty HMap).

Definition variables (m : HMap) := let 'Node v _ := m in v.

Definition child (m : HMap) i :=
  let 'Node _ cs := m in PositiveMap.find (instanceKey i) cs.

Definition install (m : HMap) i t :=
  let 'Node v cs := m in Node v (PositiveMap.add (instanceKey i) t cs).

Fixpoint descend (path : list InstanceId) (m : HMap) : option HMap :=
  match path with
  | [] => Some m
  | i :: rest => match child m i with Some t => descend rest t | None => None end
  end.

(* A process sees only its own instance and current invocation (§6.21).
   Neither the parent nor a sibling can be reached by a symbol lookup. *)
Inductive Slot := InstanceSlot : SymbolId -> Slot | LocalSlot : SymbolId -> Slot.

Record Env := { own : ValueMap; locals : ValueMap }.

Definition enter (m : HMap) := Build_Env (variables m) (PositiveMap.empty Value).

Definition emptyEnv := enter emptyTree.

Definition freshFrame e := Build_Env (own e) (PositiveMap.empty Value).

Definition save (m : HMap) e := let 'Node _ cs := m in Node (own e) cs.

Definition lookup e a :=
  match a with
  | InstanceSlot s => PositiveMap.find (symbolKey s) (own e)
  | LocalSlot s => PositiveMap.find (symbolKey s) (locals e)
  end.

Definition bind e a v :=
  match a with
  | InstanceSlot s => Build_Env (PositiveMap.add (symbolKey s) v (own e)) (locals e)
  | LocalSlot s => Build_Env (own e) (PositiveMap.add (symbolKey s) v (locals e))
  end.

Record LeafAddr := { slot : Slot; positions : list nat }.

Definition readLeaf e a :=
  match lookup e (slot a) with Some v => leafAt (positions a) v | None => None end.

Definition writeLeaf e a y :=
  match lookup e (slot a) with
  | Some v => option_map (bind e (slot a)) (replaceLeaf (positions a) y v)
  | None => None end.

(* Bad addresses and width mismatches are distinct. Neither is a bottom
   element of the settling order. Keep the actual width for diagnostics. *)
Inductive ReadResult (w : positive) :=
| MissingLeaf | WrongWidth : positive -> ReadResult w | ReadBits : bits (Z.pos w) -> ReadResult w.

Arguments MissingLeaf {w}.
Arguments WrongWidth {w} _.
Arguments ReadBits {w} _.

Definition readWidth e a w :=
  match readLeaf e a with
  | None => @MissingLeaf w
  | Some v => match atWidth w v with
              | Some x => ReadBits x | None => WrongWidth (szWidth v) end
  end.

Definition readLane e a i :=
  match readLeaf e a with
  | Some x => if Z.leb 0 i && Z.ltb i (Z.pos (szWidth x))
              then Some (lane (szValue x) i) else None
  | None => None end.

Definition entry (d : TypedDesign) i := table_lookup instance_id_eq_dec i (instance_table d).

(* Build the shape only. Reading a variable still requires a binding. *)
Fixpoint populate (ids : list InstanceId) (f : InstanceId -> option HMap) :=
  match ids with
  | [] => Some emptyTree
  | j :: rest =>
      match f j, populate rest f with
      | Some t, Some m => Some (install m j t)
      | _, _ => None end
  end.
Fixpoint skeleton (d : TypedDesign) (fuel : nat) (i : InstanceId) : option HMap :=
  match fuel with
  | O => None
  | S n => match entry d i with
           | Some e => populate (selected_children e) (skeleton d n)
           | None => None end
  end.
Definition initialTree (d : TypedDesign) := skeleton d (List.length (instance_table d)).
