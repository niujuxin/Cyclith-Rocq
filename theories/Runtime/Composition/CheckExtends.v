From Stdlib Require Import List Bool FMapPositive.
From Cyclith.Runtime Require Import Core.Initial Comb.ConcreteComb Comb.ExternalComb
  Comb.ScopedEffects Comb.FlatOrder.
From Cyclith.Activation.Proofs Require Import StorageLaws.
Import ListNotations.

Lemma instanceOfKey_instanceKey j : instanceOfKey (instanceKey j) = j.
Proof.
  apply instanceKey_inj. apply instanceOfKey_inverse.
Qed.

Fixpoint checkExtends (boxes : CombExternals) (fuel : nat) (a b : HMap) : bool :=
  match fuel with
  | O => false
  | S n =>
      let 'Node av ac := a in
      let 'Node bv bc := b in
      forallb (fun kv =>
        match PositiveMap.find (fst kv) bv with
        | Some v => if valueDecision (snd kv) v then true else false
        | None => false
        end) (PositiveMap.elements av) &&
      forallb (fun kv =>
        let j := instanceOfKey (fst kv) in
        match PositiveMap.find (fst kv) bc with
        | None => false
        | Some y =>
            match PositiveMap.find (fst kv) ac with
            | None => false
            | Some x => match boxes j with
                        | Some _ => snapshotIdentical x y
                        | None => checkExtends boxes n x y
                        end
            end
        end) (PositiveMap.elements ac) &&
      forallb (fun kv =>
        match PositiveMap.find (fst kv) ac with
        | Some _ => true
        | None => false
        end) (PositiveMap.elements bc)
  end.

Lemma checkExtends_local boxes fuel a b :
  checkExtends boxes (S fuel) a b = true ->
  forall k v, PositiveMap.find k (variables a) = Some v ->
    PositiveMap.find k (variables b) = Some v.
Proof.
  destruct a as [av ac], b as [bv bc]. cbn.
  repeat rewrite andb_true_iff. intros [[V _] _] k v F.
  apply PositiveMap.elements_correct in F. rewrite forallb_forall in V.
  specialize (V (k,v) F). cbn in V.
  destruct (PositiveMap.find k bv) as [w|] eqn:G; try discriminate.
  destruct (valueDecision v w); try discriminate. congruence.
Qed.

Lemma checkExtends_children boxes fuel a b :
  checkExtends boxes (S fuel) a b = true -> forall j x,
  child a j = Some x -> exists y, child b j = Some y /\
    (match boxes j with Some _ => snapshotIdentical x y
     | None => checkExtends boxes fuel x y end) = true.
Proof.
  destruct a as [av ac], b as [bv bc]. cbn.
  repeat rewrite andb_true_iff. intros [[_ A] _] j x F.
  unfold child in *.
  assert (EF : In (instanceKey j,x) (PositiveMap.elements ac)) by
    (apply PositiveMap.elements_correct; exact F).
  rewrite forallb_forall in A. specialize (A (instanceKey j,x) EF). cbn [fst snd] in A.
  destruct (PositiveMap.find (instanceKey j) bc) as [y|] eqn:G in A.
  - rewrite F in A. rewrite instanceOfKey_instanceKey in A.
    destruct (boxes j).
    + exists y. split; [exact G|exact A].
    + exists y. split; [exact G|].
      fold checkExtends. exact A.
  - discriminate.
Qed.

Lemma checkExtends_sound : forall boxes fuel a b,
  checkExtends boxes fuel a b = true -> Extends boxes a b.
Proof.
  intros boxes fuel. induction fuel as [|fuel IH]; intros a b C; cbn in C.
  - discriminate.
  - destruct a as [av ac], b as [bv bc]. cbn in C.
    pose proof C as Cfull.
    repeat rewrite andb_true_iff in C. destruct C as [[V A] B].
    assert (Local : forall k v, PositiveMap.find k av = Some v ->
      PositiveMap.find k bv = Some v).
    { intros k v F. exact (checkExtends_local boxes fuel (Node av ac) (Node bv bc) Cfull k v F). }
    assert (Child : forall j x, PositiveMap.find (instanceKey j) ac = Some x ->
      exists y, PositiveMap.find (instanceKey j) bc = Some y /\
      (match boxes j with Some _ => snapshotIdentical x y
       | None => checkExtends boxes fuel x y end) = true).
    { intros j x F. exact (checkExtends_children boxes fuel (Node av ac) (Node bv bc) Cfull j x F). }
    unfold Extends. split.
    + intros path s v E. unfold FlatLe, bindingAt in *.
      destruct path as [|j path]; cbn in *.
      * destruct (PositiveMap.find (symbolKey s) av) as [u|] eqn:F; try discriminate.
        specialize (Local _ _ F). congruence.
      * destruct (PositiveMap.find (instanceKey j) ac) as [x|] eqn:F; try discriminate.
        destruct (Child j x F) as [y [G Q]].
        destruct (boxes j) as [opaque|] eqn:Box.
        -- apply snapshotIdentical_spec in Q. subst y. rewrite G. exact E.
         -- pose proof (IH x y Q) as [L _]. rewrite G. exact (L path s v E).
    + split.
      * intros [|j path]; cbn; [split; discriminate|].
        destruct (PositiveMap.find (instanceKey j) ac) as [x|] eqn:F.
        -- destruct (Child j x F) as [y [G Q]]. rewrite G.
           destruct (boxes j); [apply snapshotIdentical_spec in Q; subst; tauto|].
           destruct (IH x y Q) as [_ [S _]]. specialize (S path). tauto.
        -- (* The reverse forallb rules out a child present only in b. *)
           destruct (PositiveMap.find (instanceKey j) bc) as [y|] eqn:G; [|tauto].
           assert (In (instanceKey j,y) (PositiveMap.elements bc)) by
              (apply PositiveMap.elements_correct; exact G).
           rewrite forallb_forall in B. specialize (B _ H). cbn in B. rewrite F in B. discriminate.
      * intros [|i path] j x y Pth J X Y; cbn in X,Y.
        -- injection X as <-. injection Y as <-. cbn.
           destruct (PositiveMap.find (instanceKey j) ac) as [u|] eqn:F.
           ++ destruct (Child j u F) as [w [G Q]]. rewrite G.
              destruct (boxes j); [now apply snapshotIdentical_spec in Q; subst|contradiction].
           ++ destruct (PositiveMap.find (instanceKey j) bc) as [w|] eqn:G; [|reflexivity].
              apply PositiveMap.elements_correct in G. rewrite forallb_forall in B.
              specialize (B _ G). cbn in B. rewrite F in B. discriminate.
        -- destruct (PositiveMap.find (instanceKey i) ac) as [u|] eqn:F; [|discriminate].
           destruct (Child i u F) as [w [G Q]]. rewrite G in Y.
           inversion Pth as [|? ? K Tail]; subst. rewrite K in Q.
           exact (proj2 (proj2 (IH u w Q)) path j x y Tail J X Y).
Qed.
