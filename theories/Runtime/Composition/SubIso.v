From Stdlib Require Import List.
From Cyclith Require Import IR.IR.
From Cyclith.Runtime Require Export Composition.StateProjection Composition.SubTables.

(* The structural evidence is independent of the current values.  In
   particular a schema cannot establish a correspondence by rejecting all
   states.  A callee may itself contain opaque slots: the map descends into
   those slots, rather than interpreting them as parent-side storage. *)
Definition StateSchema ds dp i j r := rename_instance r i = j /\ TableIso ds dp r i.
Definition SubIsoAt ds dp i j r s t := StateSchema ds dp i j r /\ projectState r s = t.
Definition SubIso ds dp j r := SubIsoAt ds dp (rootInstance ds) j r.

Theorem SubIso_total ds dp j r s : StateSchema ds dp (rootInstance ds) j r ->
  exists! t, SubIso ds dp j r s t.
Proof.
  intro Schema. exists (projectState r s). split; [now split|]. intros t [_ E]. exact E.
Qed.

Theorem SubIso_leaf ds dp j r s t p k : SubIso ds dp j r s t ->
  option_map (fun x => lookup (enter x) (InstanceSlot (rename_symbol r k)))
    (descend (renamedPath r p) t) =
  option_map (fun x => lookup (enter x) (InstanceSlot k)) (descend p s).
Proof.
  intros [_ <-]. rewrite projectState_path. destruct (descend p s); cbn [option_map];
    now try rewrite projectState_value.
Qed.

Theorem SubIso_child ds dp i j r s t e k x :
  SubIsoAt ds dp i j r s t -> entry ds i = Some e -> In k (selected_children e) ->
  child s k = Some x -> exists y, child t (rename_instance r k) = Some y /\
    SubIsoAt ds dp k (rename_instance r k) r x y.
Proof.
  intros [[_ T] <-] E K X. destruct T as [i a b A B Names Rec Keys Layouts].
  assert (a=e) by congruence. subst a. rewrite projectState_child,X.
  exists (projectState r x). split; [reflexivity|]. split; [split|]; auto.
Qed.

Theorem SubIso_identity ds dp j s t : StateSchema ds dp (rootInstance ds) j identityRenaming ->
  (SubIso ds dp j identityRenaming s t <-> s = t).
Proof. intro H. unfold SubIso,SubIsoAt. rewrite projectState_identity. tauto. Qed.

Theorem SubIso_projection d j s t : TableIso d d identityRenaming j ->
  (SubIsoAt d d j j identityRenaming s t <-> s = t).
Proof.
  intro T. unfold SubIsoAt,StateSchema. rewrite projectState_identity.
  split; [tauto|intro E; split; [split; [reflexivity|exact T]|exact E]].
Qed.

Theorem SubIso_trsT ds dp j r s t u v : SubIso ds dp j r s t ->
  (SubIso ds dp j r (trsT s u) (trsT t v) <->
   projectState r (trsT s u) = trsT t v).
Proof. intros [T _]. unfold SubIso, SubIsoAt. tauto. Qed.
