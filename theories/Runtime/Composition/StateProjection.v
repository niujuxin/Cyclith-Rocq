From Stdlib Require Import List Bool FMapPositive.
From Cyclith Require Import IR.IR.
Require Export Cyclith.Runtime.Cycle.MTrsBase.
Import ListNotations.

(* An unchanged key space must preserve even the shape of a noncanonical
   positive trie: equality of find results alone would not imply [=]. *)
Definition reindex {A} (f : positive -> positive) (m : PositiveMap.t A) :=
  if forallb (fun kv => Pos.eqb (f (fst kv)) (fst kv)) (PositiveMap.elements m)
  then m else fold_right (fun kv => PositiveMap.add (f (fst kv)) (snd kv))
    (PositiveMap.empty A) (PositiveMap.elements m).

Lemma reindex_find {A} f (m : PositiveMap.t A) k :
  (forall x y, f x = f y -> x=y) ->
  PositiveMap.find (f k) (reindex f m) = PositiveMap.find k m.
Proof.
  intro Inj. unfold reindex. destruct (forallb _ _) eqn:E.
  - rewrite forallb_forall in E.
    assert (Fix : forall i v, PositiveMap.find i m = Some v -> f i = i).
    { intros i v H. apply PositiveMap.elements_correct in H. apply Pos.eqb_eq, (E _ H). }
    destruct (PositiveMap.find k m) as [x|] eqn:K.
    + now rewrite (Fix _ _ K).
    + destruct (PositiveMap.find (f k) m) as [y|] eqn:Y; auto.
      pose proof (Inj _ _ (Fix _ _ Y)). congruence.
  - clear E. assert (Aux : forall (xs : list (positive*A)),
      (forall i v, In (i,v) xs -> PositiveMap.find i m = Some v) ->
      (forall v, PositiveMap.find k m = Some v -> In (k,v) xs) ->
      PositiveMap.find (f k) (fold_right (fun kv => PositiveMap.add (f (fst kv)) (snd kv))
        (PositiveMap.empty A) xs) = PositiveMap.find k m).
    { induction xs as [|[i v] xs IH]; intros All K.
      - rewrite PositiveMap.gempty. destruct (PositiveMap.find k m) as [a|]; auto.
        contradiction (K a eq_refl).
      - cbn [fold_right fst snd]. destruct (Pos.eq_dec k i) as [->|N].
        + rewrite PositiveMap.gss. symmetry. apply All. now left.
        + rewrite PositiveMap.gso by (intro H; apply N, Inj; congruence).
          apply IH; [intros; apply All; now right|]. intros w H. destruct (K w H); [congruence|assumption]. }
    apply Aux; intros; [now apply PositiveMap.elements_complete|now apply PositiveMap.elements_correct].
Qed.

Lemma reindex_id {A} f (m : PositiveMap.t A) :
  (forall k, f k = k) -> reindex f m = m.
Proof.
  intro H. unfold reindex. destruct (forallb _ _) eqn:E; auto.
  exfalso. apply Bool.not_true_iff_false in E. apply E,forallb_forall.
  intros. apply Pos.eqb_eq,H.
Qed.

Definition symIndex r k := symbolKey (rename_symbol r (symbolOfKey k)).
Definition instIndex r k := instanceKey (rename_instance r (instanceOfKey k)).
Lemma symIndex_key r s : symIndex r (symbolKey s) = symbolKey (rename_symbol r s).
Proof. destruct s. unfold symIndex,symbolOfKey,symbolKey. now rewrite N.pos_pred_succ. Qed.
Lemma instIndex_key r i : instIndex r (instanceKey i) = instanceKey (rename_instance r i).
Proof. destruct i. unfold instIndex,instanceOfKey,instanceKey. now rewrite N.pos_pred_succ. Qed.
Lemma symIndex_inj r x y : symIndex r x = symIndex r y -> x = y.
Proof.
  intro E. apply (f_equal (fun k => symbolKey (unrename_symbol r (symbolOfKey k)))) in E.
  assert (K : forall s, symbolOfKey (symbolKey s) = s) by
    (intros [n]; unfold symbolOfKey,symbolKey; now rewrite N.pos_pred_succ).
  unfold symIndex in E. rewrite !K, !symbol_roundtrip, !symbolOfKey_inverse in E. exact E.
Qed.
Lemma instIndex_inj r x y : instIndex r x = instIndex r y -> x = y.
Proof.
  intro E. apply (f_equal (fun k => instanceKey (unrename_instance r (instanceOfKey k)))) in E.
  assert (K : forall i, instanceOfKey (instanceKey i) = i) by
    (intros [n]; unfold instanceOfKey,instanceKey; now rewrite N.pos_pred_succ).
  unfold instIndex in E. rewrite !K, !instance_roundtrip, !instanceOfKey_inverse in E. exact E.
Qed.

Fixpoint projectState (r : StateRenaming) (s : HMap) : HMap :=
  let 'Node vs cs := s in Node (reindex (symIndex r) vs)
    (reindex (instIndex r)
      ((fix below (t : PositiveMap.tree HMap) := match t with
        | PositiveMap.Leaf _ => PositiveMap.Leaf HMap
        | PositiveMap.Node l v h => PositiveMap.Node (below l)
            (match v with Some x => Some (projectState r x) | None => None end) (below h)
        end) cs)).

Theorem projectState_value r s k :
  lookup (enter (projectState r s)) (InstanceSlot (rename_symbol r k)) =
  lookup (enter s) (InstanceSlot k).
Proof.
  destruct s. unfold lookup,enter. cbn [projectState variables own].
  rewrite <- symIndex_key. apply reindex_find, symIndex_inj.
Qed.

Theorem projectState_child r s j : child (projectState r s) (rename_instance r j) =
  option_map (projectState r) (child s j).
Proof.
  destruct s as [vs cs]. unfold child. cbn [projectState].
  rewrite <- instIndex_key, reindex_find by apply instIndex_inj.
  generalize (instanceKey j). induction cs; intros k; destruct k; cbn; auto.
Qed.

Theorem projectState_identity s : projectState identityRenaming s = s.
Proof.
  revert s. fix IH 1. intros [vs cs]. cbn [projectState].
  rewrite (reindex_id _ _ symbolOfKey_inverse), (reindex_id _ _ instanceOfKey_inverse).
  f_equal. induction cs as [|l L v h H]; [reflexivity|].
  cbn. rewrite L,H. destruct v; [rewrite IH|]; reflexivity.
Qed.

Fixpoint renamedPath r (path : list InstanceId) := match path with
  | [] => [] | i::rest => rename_instance r i :: renamedPath r rest end.
Theorem projectState_path r s p : descend (renamedPath r p) (projectState r s) =
  option_map (projectState r) (descend p s).
Proof.
  revert s. induction p; intros s; [reflexivity|]. cbn [renamedPath descend].
  rewrite projectState_child. destruct (child s a); [apply IHp|reflexivity].
Qed.

(* Sparse patches need not have the same syntax. When both are themselves
   renamed, their pointwise action commutes, including newly created slots. *)
Lemma projectState_trsT_value r s u k :
  lookup (enter (trsT (projectState r s) (projectState r u)))
    (InstanceSlot (rename_symbol r k)) = lookup (enter (trsT s u)) (InstanceSlot k).
Proof.
  unfold lookup,enter. cbn [own]. rewrite !trsT_variables.
  pose proof (projectState_value r u k) as U. pose proof (projectState_value r s k) as S.
  unfold lookup,enter in U,S. cbn [own] in U,S. now rewrite U,S.
Qed.

Theorem projectState_trsT_path r p s u k :
  option_map (fun t => lookup (enter t) (InstanceSlot (rename_symbol r k)))
    (descend (renamedPath r p) (trsT (projectState r s) (projectState r u))) =
  option_map (fun t => lookup (enter t) (InstanceSlot k)) (descend p (trsT s u)).
Proof.
  revert s u. induction p as [|i p IH]; intros s u.
  - cbn [renamedPath descend option_map]. now rewrite projectState_trsT_value.
  - cbn [renamedPath descend]. rewrite !trsT_child, !projectState_child.
    destruct (child u i), (child s i); cbn [option_map]; [apply IH|exact (IH emptyTree h)| |reflexivity].
    rewrite projectState_path. destruct (descend p h); cbn [option_map];
      now try rewrite projectState_value.
Qed.
