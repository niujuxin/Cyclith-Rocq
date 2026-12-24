From Stdlib Require Import FMapPositive.
Require Export Cyclith.Activation.Exec.Value.
Require Export Cyclith.Activation.Exec.HMap.

Definition InputsState := HMap.
Definition FlopsState := HMap.
Definition OutputsState := HMap.
Definition FlopsUpdate := HMap.

Definition overlayValues (old patch : ValueMap) : ValueMap :=
  PositiveMap.map2 (fun x y => match y with Some _ => y | None => x end) old patch.

(* Structural recursion follows the finite patch, including opaque etrs
   children. A missing node keeps the whole old subtree. A present node
   recursively patches it; it never replaces an opaque slot wholesale. *)
Fixpoint trsT (old : FlopsState) (patch : FlopsUpdate) {struct patch} : FlopsState :=
  let 'Node ov oc := old in
  let 'Node pv pc := patch in
  Node (overlayValues ov pv)
    ((fix merge (updates previous : PositiveMap.tree HMap) {struct updates}
        : PositiveMap.tree HMap :=
      match updates with
      | PositiveMap.Leaf _ => previous
      | PositiveMap.Node ul uv ur =>
          let '(ol, v, or) := match previous with
            | PositiveMap.Leaf _ =>
                (PositiveMap.Leaf HMap, None, PositiveMap.Leaf HMap)
            | PositiveMap.Node l x r => (l, x, r) end in
          PositiveMap.Node (merge ul ol)
            (match uv with
             | None => v
             | Some u => Some (trsT (match v with Some t => t | None => emptyTree end) u)
             end) (merge ur or)
      end) pc oc).

Lemma overlayValues_find old patch k :
  PositiveMap.find k (overlayValues old patch) =
  match PositiveMap.find k patch with
  | Some v => Some v | None => PositiveMap.find k old end.
Proof.
  unfold overlayValues, PositiveMap.map2. rewrite PositiveMap.gmap2 by reflexivity.
  destruct (PositiveMap.find k patch), (PositiveMap.find k old); reflexivity.
Qed.

Theorem trsT_variables old patch k :
  PositiveMap.find k (variables (trsT old patch)) =
  match PositiveMap.find k (variables patch) with
  | Some v => Some v | None => PositiveMap.find k (variables old) end.
Proof. destruct old, patch. apply overlayValues_find. Qed.

Theorem trsT_child old patch i :
  child (trsT old patch) i =
  match child patch i with
  | None => child old i
  | Some upd => Some (trsT (match child old i with Some t => t | None => emptyTree end) upd)
  end.
Proof.
  destruct old as [ov oc], patch as [pv pc]. unfold child. cbn [trsT].
  generalize (instanceKey i) as k. revert oc.
  induction pc as [|pl IHl po pr IHr]; intros oc k.
  - now rewrite PositiveMap.gempty.
  -
  destruct oc as [|ol oo or]; destruct k; cbn;
    try rewrite IHl; try rewrite IHr; try rewrite PositiveMap.gempty;
    try reflexivity; destruct po; reflexivity.
Qed.

Corollary trsT_missing_child old patch i : child patch i = None ->
  child (trsT old patch) i = child old i.
Proof. intro E. now rewrite trsT_child, E. Qed.

Corollary trsT_missing_value old patch s :
  PositiveMap.find (symbolKey s) (variables patch) = None ->
  PositiveMap.find (symbolKey s) (variables (trsT old patch)) =
  PositiveMap.find (symbolKey s) (variables old).
Proof. intro E. now rewrite trsT_variables, E. Qed.

Lemma trsT_empty_observations old :
  (forall k, PositiveMap.find k (variables (trsT old emptyTree)) =
             PositiveMap.find k (variables old)) /\
  (forall i, child (trsT old emptyTree) i = child old i).
Proof.
  split.
  - intro k. rewrite trsT_variables.
    change (match PositiveMap.find k (PositiveMap.empty Value) with
      | Some v => Some v | None => PositiveMap.find k (variables old) end =
        PositiveMap.find k (variables old)).
    now rewrite PositiveMap.gempty.
  - intro i. rewrite trsT_child.
    change (match PositiveMap.find (instanceKey i) (PositiveMap.empty HMap) with
      | Some u => Some (trsT (match child old i with Some t => t | None => emptyTree end) u)
      | None => child old i end = child old i).
    now rewrite PositiveMap.gempty.
Qed.
