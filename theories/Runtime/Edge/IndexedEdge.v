From Stdlib Require Import List Bool NArith FMapPositive Sorting.Permutation.
Require Import Cyclith.Runtime.Edge.EdgePhaseBase.
Require Export Cyclith.Runtime.Core.FastInitial.
Require Export Cyclith.Runtime.Core.IndexedExec.
Require Export Cyclith.Runtime.Edge.EdgePhase.
Require Import Cyclith.Runtime.Edge.Canonical.
Require Import Cyclith.Check.Access.
Import ListNotations.

Definition EdgeHook := InstanceId -> option (Result FlopsUpdate).

Definition indexedIsolatedEdge ix height snapshot p bw nw bmap nmap
    : Result EdgeEffect :=
  take run <- indexedActivateFootprintChecked ix height p bw nw bmap nmap snapshot;
  Done (snd (fst run), snd run).

Lemma indexedIsolatedEdge_eq d height snapshot p :
  indexedIsolatedEdge (indexDesign d) height snapshot p
    (bodyWrites d true p) (bodyWrites d false p)
    (buildSpanMaskMap (bodyWrites d true p)) (buildSpanMaskMap (bodyWrites d false p)) =
  isolatedEdge d height snapshot p.
Proof.
  unfold indexedIsolatedEdge, isolatedEdge.
  now rewrite indexedActivateFootprintChecked_eq.
Qed.

Definition indexedEffectFootprint ix (effect : EdgeEffect) : Result PartialEnv :=
  indexedCommitWrites ix
    (mkPartialEnv emptyEnv (PositiveMap.empty N) (PositiveMap.empty N))
    (fst effect ++ snd effect).

Lemma indexedEffectFootprint_eq d effect :
  indexedEffectFootprint (indexDesign d) effect = effectFootprint d effect.
Proof.
  unfold indexedEffectFootprint, effectFootprint.
  apply indexedCommitWrites_eq.
Qed.

(* Optimization #4: O(P) footprint computation while preserving exact head
   error short-circuiting before aggregate on tail. *)
Fixpoint allPairsApart (fs : list PartialEnv) : bool :=
  match fs with
  | [] => true
  | f :: rest => forallb (footprintsApart f) rest && allPairsApart rest
  end.

Lemma aggregate_cons_done {A} (x : Result A) xs v vs :
  aggregate (x :: xs) = Done (v :: vs) -> x = Done v /\ aggregate xs = Done vs.
Proof.
  cbn [aggregate].
  destruct x as [a| | | |]; destruct (aggregate xs) as [bs| | | |];
    cbn; try discriminate.
  injection 1 as <- <-. auto.
Qed.

Lemma effectsDisjoint_of_done d effects fs :
  aggregate (map (effectFootprint d) effects) = Done fs ->
  effectsDisjoint d effects = if allPairsApart fs then Done tt else Invalid.
Proof.
  revert fs. induction effects as [|e rest IH]; intros fs H;
    cbn [map effectsDisjoint] in *.
  - cbn [aggregate] in H. injection H as <-. reflexivity.
  - destruct fs as [|f others].
    + cbn [aggregate] in H.
      destruct (effectFootprint d e), (aggregate (map (effectFootprint d) rest));
        discriminate.
    + apply aggregate_cons_done in H as [FE AR].
      rewrite FE, AR. cbn [next allPairsApart].
      destruct (forallb (footprintsApart f) others); cbn [andb];
        [exact (IH others AR) | reflexivity].
Qed.

(* R7a: O(P*S) PositiveMap.t N mask accumulator replacing O(P^2*S) allPairsApart. *)
Definition lookupFootprintMask (m : PositiveMap.t N) (k : positive) : N :=
  match PositiveMap.find k m with Some x => x | None => 0%N end.

Definition envMask (f : PartialEnv) (k : positive) (v : Value) : N :=
  match PositiveMap.find k (partialMasks f) with
  | Some m => m
  | None => fullMask v
  end.

Lemma maskAt_envMask f k v :
  PositiveMap.find k (own (partialData f)) = Some v ->
  maskAt f (InstanceSlot (symbolOfKey k)) = envMask f k v.
Proof.
  intro H. unfold maskAt, envMask, maskEntry, lookup.
  rewrite symbolOfKey_inverse. cbn. rewrite H. reflexivity.
Qed.

Definition footprintDisjointFrom (seen : PositiveMap.t N) (f : PartialEnv) : bool :=
  forallb (fun kv =>
    N.eqb (N.land (lookupFootprintMask seen (fst kv)) (envMask f (fst kv) (snd kv))) 0%N)
    (PositiveMap.elements (own (partialData f))).

Definition addFootprintMasks (seen : PositiveMap.t N) (f : PartialEnv) : PositiveMap.t N :=
  fold_left (fun acc kv =>
    let k := fst kv in
    let prev := lookupFootprintMask acc k in
    PositiveMap.add k (N.lor (envMask f k (snd kv)) prev) acc)
    (PositiveMap.elements (own (partialData f))) seen.

Lemma lookupFootprintMask_addList xs seen f k :
  lookupFootprintMask (fold_left (fun acc kv =>
    let j := fst kv in
    PositiveMap.add j (N.lor (envMask f j (snd kv)) (lookupFootprintMask acc j)) acc) xs seen) k =
  N.lor (lookupFootprintMask seen k)
    (fold_right (fun kv acc => if Pos.eqb (fst kv) k then N.lor (envMask f (fst kv) (snd kv)) acc else acc) 0%N xs).
Proof.
  revert seen. induction xs as [|[j v] rest IH]; intro seen; cbn [fold_left fold_right fst snd].
  - symmetry; apply N.lor_0_r.
  - rewrite IH. unfold lookupFootprintMask.
    destruct (Pos.eqb j k) eqn:E.
    + apply Pos.eqb_eq in E. subst j. rewrite PositiveMap.gss.
      apply N.bits_inj; intro i; rewrite !N.lor_spec.
      destruct (N.testbit (envMask f k v) i),
        (N.testbit (match PositiveMap.find k seen with Some x => x | None => 0%N end) i),
        (N.testbit _ i); reflexivity.
    + assert (Ne : j <> k) by (intro Eq; subst; rewrite Pos.eqb_refl in E; discriminate).
      rewrite PositiveMap.gso by congruence. reflexivity.
Qed.

Lemma footprint_land_lor_zero a b c :
  N.eqb (N.land (N.lor a b) c) 0%N = N.eqb (N.land a c) 0%N && N.eqb (N.land b c) 0%N.
Proof.
  apply eq_true_iff_eq. rewrite andb_true_iff, !N.eqb_eq. split.
  - intro H. split; apply N.bits_inj; intro i; rewrite N.land_spec, N.bits_0;
      pose proof (f_equal (fun x => N.testbit x i) H) as E;
      cbn beta in E; rewrite N.land_spec, N.lor_spec, N.bits_0 in E;
      destruct (N.testbit a i), (N.testbit b i), (N.testbit c i); cbn in *; congruence.
  - intros [H1 H2]. apply N.bits_inj; intro i.
    rewrite N.land_spec, N.lor_spec, N.bits_0.
    pose proof (f_equal (fun x => N.testbit x i) H1) as E1.
    pose proof (f_equal (fun x => N.testbit x i) H2) as E2.
    cbn beta in E1, E2. rewrite N.land_spec, N.bits_0 in E1, E2.
    destruct (N.testbit a i), (N.testbit b i), (N.testbit c i); cbn in *; congruence.
Qed.

Lemma footprintDisjointFrom_add seen f1 f2 :
  footprintDisjointFrom (addFootprintMasks seen f1) f2 =
  footprintDisjointFrom seen f2 && footprintsApart f1 f2.
Proof.
  apply eq_true_iff_eq. rewrite andb_true_iff.
  unfold footprintDisjointFrom, addFootprintMasks, footprintsApart.
  rewrite !forallb_forall. split.
  - intro H. split.
    + intros [k v] In2. specialize (H (k, v) In2). cbn [fst snd] in *.
      rewrite lookupFootprintMask_addList, footprint_land_lor_zero, andb_true_iff in H.
      exact (proj1 H).
    + intros [k v1] In1. cbn [fst snd] in *.
      pose proof (PositiveMap.elements_complete _ _ _ In1) as F1.
      rewrite (maskAt_envMask f1 k v1 F1).
      destruct (PositiveMap.find k (own (partialData f2))) as [v2|] eqn:F2.
      * rewrite (maskAt_envMask f2 k v2 F2).
        pose proof (PositiveMap.elements_correct _ _ F2) as In2.
        specialize (H (k, v2) In2). cbn [fst snd] in H.
        rewrite lookupFootprintMask_addList, footprint_land_lor_zero, andb_true_iff in H.
        destruct H as [_ H].
        rewrite N.land_comm. apply N.eqb_eq. apply N.eqb_eq in H.
        apply N.bits_inj; intro i. rewrite N.land_spec, N.bits_0.
        pose proof (f_equal (fun x => N.testbit x i) H) as E.
        cbn beta in E. rewrite N.land_spec, N.bits_0 in E.
        destruct (N.testbit (envMask f1 k v1) i) eqn:B1; [|apply Bool.andb_false_r].
        destruct (N.testbit (envMask f2 k v2) i) eqn:B2; [|reflexivity].
        rewrite Bool.andb_true_r in E.
        assert (Hsub : forall xs, In (k, v1) xs ->
          N.testbit (fold_right (fun kv acc => if Pos.eqb (fst kv) k
            then N.lor (envMask f1 (fst kv) (snd kv)) acc else acc) 0%N xs) i = true).
        { clear -B1. intro xs. induction xs as [|[j w] rest IH]; intro InX; [contradiction|].
          cbn [fold_right fst snd]. destruct InX as [Eq|Ir].
          - injection Eq as <- <-. rewrite Pos.eqb_refl, N.lor_spec, B1. reflexivity.
          - destruct (Pos.eqb j k); [rewrite N.lor_spec, (IH Ir), Bool.orb_true_r; reflexivity | exact (IH Ir)]. }
        rewrite (Hsub _ In1) in E. discriminate.
      * unfold maskAt, lookup. rewrite symbolOfKey_inverse. cbn. rewrite F2.
        rewrite N.land_0_r, N.eqb_refl. reflexivity.
  - intros [Hseen H12] [k v2] In2. cbn [fst snd] in *.
    rewrite lookupFootprintMask_addList, footprint_land_lor_zero, andb_true_iff.
    split; [exact (Hseen (k, v2) In2)|].
    apply N.eqb_eq. apply N.bits_inj. intro i. rewrite N.land_spec, N.bits_0.
    destruct (N.testbit (envMask f2 k v2) i) eqn:B2; [|apply Bool.andb_false_r].
    assert (Hfold : forall xs,
      (forall w, In (k, w) xs -> N.testbit (envMask f1 k w) i = false) ->
      N.testbit (fold_right (fun kv acc => if Pos.eqb (fst kv) k
        then N.lor (envMask f1 (fst kv) (snd kv)) acc else acc) 0%N xs) i = false).
    { clear -k i. intro xs. induction xs as [|[j w] rest IH]; intro Hw; [apply N.bits_0|].
      cbn [fold_right fst snd]. destruct (Pos.eqb j k) eqn:E.
      - apply Pos.eqb_eq in E. subst j. rewrite N.lor_spec, (Hw w (or_introl eq_refl)).
        apply IH. intros w' Iw'. apply Hw; now right.
      - apply IH. intros w' Iw'. apply Hw; now right. }
    rewrite Hfold; [reflexivity|].
    intros v1 In1.
    specialize (H12 (k, v1) In1). cbn [fst snd] in H12.
    rewrite (maskAt_envMask f1 k v1 (PositiveMap.elements_complete _ _ _ In1)) in H12.
    rewrite (maskAt_envMask f2 k v2 (PositiveMap.elements_complete _ _ _ In2)) in H12.
    apply N.eqb_eq in H12.
    pose proof (f_equal (fun x => N.testbit x i) H12) as E.
    cbn beta in E. rewrite N.land_spec, B2, Bool.andb_true_r, N.bits_0 in E. exact E.
Qed.

Fixpoint allPairsApartFastGo (seen : PositiveMap.t N) (fs : list PartialEnv) : bool :=
  match fs with
  | [] => true
  | f :: rest =>
      footprintDisjointFrom seen f && allPairsApartFastGo (addFootprintMasks seen f) rest
  end.

Definition allPairsApartFast (fs : list PartialEnv) : bool :=
  allPairsApartFastGo (PositiveMap.empty N) fs.

Lemma footprintDisjointFrom_empty f : footprintDisjointFrom (PositiveMap.empty N) f = true.
Proof.
  unfold footprintDisjointFrom.
  induction (PositiveMap.elements (own (partialData f))); cbn; [reflexivity|].
  unfold lookupFootprintMask. rewrite PositiveMap.gempty, N.land_0_l, N.eqb_refl. exact IHl.
Qed.

Lemma allPairsApartFastGo_eq seen fs :
  allPairsApartFastGo seen fs =
  forallb (footprintDisjointFrom seen) fs && allPairsApart fs.
Proof.
  revert seen. induction fs as [|f rest IH]; intro seen;
    cbn [allPairsApartFastGo allPairsApart]; [reflexivity|].
  rewrite IH.
  assert (Hstep : forallb (footprintDisjointFrom (addFootprintMasks seen f)) rest =
    forallb (footprintDisjointFrom seen) rest && forallb (footprintsApart f) rest).
  { clear IH. induction rest as [|g gr IHr]; cbn; [reflexivity|].
    rewrite footprintDisjointFrom_add, IHr.
    destruct (footprintDisjointFrom seen g), (footprintsApart f g),
      (forallb (footprintDisjointFrom seen) gr), (forallb (footprintsApart f) gr);
      reflexivity. }
  rewrite Hstep. cbn [forallb].
  destruct (footprintDisjointFrom seen f), (forallb (footprintDisjointFrom seen) rest),
    (forallb (footprintsApart f) rest), (allPairsApart rest); reflexivity.
Qed.

Lemma allPairsApartFast_eq fs : allPairsApartFast fs = allPairsApart fs.
Proof.
  unfold allPairsApartFast. rewrite allPairsApartFastGo_eq.
  assert (H : forallb (footprintDisjointFrom (PositiveMap.empty N)) fs = true).
  { induction fs; cbn; [reflexivity | rewrite footprintDisjointFrom_empty; exact IHfs]. }
  now rewrite H.
Qed.

Definition indexedEffectsDisjoint (ix : DesignIndex) (effects : list EdgeEffect)
    : Result unit :=
  match effects with
  | [] => Done tt
  | effect :: rest =>
      take head <- indexedEffectFootprint ix effect;
      take others <- aggregate (map (indexedEffectFootprint ix) rest);
      if allPairsApartFast (head :: others) then Done tt else Invalid
  end.

Theorem indexedEffectsDisjoint_eq d es :
  indexedEffectsDisjoint (indexDesign d) es = effectsDisjoint d es.
Proof.
  destruct es as [|e rest]; [reflexivity|].
  cbn [indexedEffectsDisjoint effectsDisjoint].
  rewrite indexedEffectFootprint_eq.
  destruct (effectFootprint d e) as [head| | | |] eqn:HE; cbn [next]; try reflexivity.
  assert (M : map (indexedEffectFootprint (indexDesign d)) rest =
              map (effectFootprint d) rest).
  { apply map_ext. apply indexedEffectFootprint_eq. }
  rewrite M.
  destruct (aggregate (map (effectFootprint d) rest)) as [others| | | |] eqn:AR;
    cbn [next]; try reflexivity.
  rewrite allPairsApartFast_eq. cbn [allPairsApart].
  destruct (forallb (footprintsApart head) others); cbn [andb].
  - symmetry. apply effectsDisjoint_of_done. exact AR.
  - reflexivity.
Qed.

Fixpoint indexedReplayBlocking ix current (effects : list EdgeEffect) :=
  match effects with
  | [] => Done current
  | effect :: rest =>
      take after <- indexedCommitWrites ix current (fst effect);
      indexedReplayBlocking ix after rest
  end.

Lemma indexedReplayBlocking_eq d current effects :
  indexedReplayBlocking (indexDesign d) current effects =
  replayBlocking d current effects.
Proof.
  revert current. induction effects as [|e rest IH]; intro current;
    cbn [indexedReplayBlocking replayBlocking]; [reflexivity|].
  rewrite indexedCommitWrites_eq.
  destruct (Masked.Storage.commitWrites d current (fst e)); cbn [next]; try reflexivity.
  apply IH.
Qed.

Fixpoint indexedReplayNBA ix current (effects : list EdgeEffect) :=
  match effects with
  | [] => Done current
  | effect :: rest =>
      take after <- indexedCommitWrites ix current (snd effect);
      indexedReplayNBA ix after rest
  end.

Lemma indexedReplayNBA_eq d current effects :
  indexedReplayNBA (indexDesign d) current effects =
  replayNBA d current effects.
Proof.
  revert current. induction effects as [|e rest IH]; intro current;
    cbn [indexedReplayNBA replayNBA]; [reflexivity|].
  rewrite indexedCommitWrites_eq.
  destruct (Masked.Storage.commitWrites d current (snd e)); cbn [next]; try reflexivity.
  apply IH.
Qed.

Definition indexedReplayEffects ix snapshot supplied :=
  let effects := canonicalEdgeEffects supplied in
  take ignored <- indexedEffectsDisjoint ix effects;
  take blocked <- indexedReplayBlocking ix snapshot effects;
  indexedReplayNBA ix (freshPartial blocked) effects.

Lemma indexedReplayEffects_eq d snapshot supplied :
  indexedReplayEffects (indexDesign d) snapshot supplied =
  replayEffects d snapshot supplied.
Proof.
  unfold indexedReplayEffects, replayEffects.
  rewrite indexedEffectsDisjoint_eq.
  destruct (effectsDisjoint d (canonicalEdgeEffects supplied)); cbn [next]; try reflexivity.
  rewrite indexedReplayBlocking_eq.
  destruct (replayBlocking d snapshot (canonicalEdgeEffects supplied)); cbn [next]; try reflexivity.
  apply indexedReplayNBA_eq.
Qed.

Fixpoint indexedProjectPersistentRows (mi : MaskIndex) owner (after : PartialEnv)
    (rows : list (positive * Value)) : Result ValueMap :=
  match rows with
  | [] => Done (PositiveMap.empty Value)
  | (k, v) :: rest =>
      take tail <- indexedProjectPersistentRows mi owner after rest;
      let s := symbolOfKey k in
      if indexedMaskedFlopsKeyb (midx_base mi) owner s then
        let required := indexedPersistentMask mi owner s in
        if N.eqb (N.land (maskAt after (InstanceSlot s)) required) required then
          Done (PositiveMap.add k (indexedCanonicalize mi owner s v) tail)
        else Missing
      else Done tail
  end.

Lemma indexedProjectPersistentRows_eq d owner after rows :
  indexedProjectPersistentRows (buildMaskIndex (indexDesign d)) owner after rows =
  projectPersistentRows d owner after rows.
Proof.
  induction rows as [|[k v] rest IH];
    cbn [indexedProjectPersistentRows projectPersistentRows]; [reflexivity|].
  rewrite IH.
  destruct (projectPersistentRows d owner after rest); cbn [next]; try reflexivity.
  rewrite midx_base_build, indexedMaskedFlopsKeyb_eq,
    indexedPersistentMask_eq, indexedCanonicalize_eq.
  reflexivity.
Qed.

(* R7b: Skip redundant indexedMaskedFlopsKeyb and indexedLocalCanonicalb checks
   after indexedProjectPersistentRows by checking conforms in a single pass
   while preserving exact Missing-over-Invalid error priority. *)
Definition indexedSymbolConforms (ix : DesignIndex) (s : SymbolId) (v : Value) : bool :=
  match ixSymbol ix s with
  | Some decl =>
      match ixShape ix (symbol_type decl) with
      | Some l => conforms l v
      | None => false
      end
  | None => false
  end.

Fixpoint indexedProjectPersistentRowsChecked (mi : MaskIndex) owner (after : PartialEnv)
    (rows : list (positive * Value)) : Result (ValueMap * bool) :=
  match rows with
  | [] => Done (PositiveMap.empty Value, true)
  | (k, v) :: rest =>
      take tail <- indexedProjectPersistentRowsChecked mi owner after rest;
      let '(vs, ok) := tail in
      let s := symbolOfKey k in
      if indexedMaskedFlopsKeyb (midx_base mi) owner s then
        let required := indexedPersistentMask mi owner s in
        if N.eqb (N.land (maskAt after (InstanceSlot s)) required) required then
          let cv := indexedCanonicalize mi owner s v in
          let ok' := ok && indexedSymbolConforms (midx_base mi) s cv in
          Done (PositiveMap.add k cv vs, ok')
        else Missing
      else Done (vs, ok)
  end.

Lemma indexedProjectPersistentRowsChecked_eq d owner after rows :
  NoDup (map fst rows) ->
  match indexedProjectPersistentRowsChecked (buildMaskIndex (indexDesign d)) owner after rows with
  | Done (vs, ok) =>
      projectPersistentRows d owner after rows = Done vs /\
      (ok = localCanonicalCheck d owner (Node vs (PositiveMap.empty HMap)))
  | r =>
      (projectPersistentRows d owner after rows =
        match r with
        | Missing => Missing | Invalid => Invalid
        | Unsafe => Unsafe | Exhausted => Exhausted | Done _ => Invalid
        end)
  end.
Proof.
  induction rows as [|[k v] rest IH]; intro Hnd.
  - cbn [indexedProjectPersistentRowsChecked projectPersistentRows].
    split; [reflexivity|]. symmetry.
    unfold localCanonicalCheck, localCheck, localCanonicalb; cbn. reflexivity.
  - inversion Hnd as [|? ? NotIn Hnd']; subst.
    specialize (IH Hnd').
    cbn [indexedProjectPersistentRowsChecked projectPersistentRows].
    destruct (indexedProjectPersistentRowsChecked (buildMaskIndex (indexDesign d)) owner after rest)
      as [[vs ok]| | | |] eqn:R; cbn [next];
      try (rewrite IH; reflexivity).
    destruct IH as [Hproj Hok]. rewrite Hproj. cbn [next].
    rewrite midx_base_build, indexedMaskedFlopsKeyb_eq,
      indexedPersistentMask_eq, indexedCanonicalize_eq.
    destruct (maskedFlopsKeyb d owner (symbolOfKey k)) eqn:Hkey; [|auto].
    destruct (N.eqb (N.land (maskAt after (InstanceSlot (symbolOfKey k)))
      (persistentMask d owner (symbolOfKey k))) (persistentMask d owner (symbolOfKey k))) eqn:Hreq;
      [|reflexivity].
    split; [reflexivity|].
    set (cv := canonicalize d owner (symbolOfKey k) v).
    rewrite <- (indexedLocalCanonicalCheck_eq d owner (Node (PositiveMap.add k cv vs) (PositiveMap.empty HMap))).
    rewrite <- (indexedLocalCanonicalCheck_eq d owner (Node vs (PositiveMap.empty HMap))) in Hok.
    assert (Hfresh : PositiveMap.find k vs = None).
    { clear -NotIn Hproj. revert vs Hproj. induction rest as [|[j w] rr IHr]; intros vs Hproj;
        cbn [projectPersistentRows] in Hproj.
      - injection Hproj as <-. apply PositiveMap.gempty.
      - destruct (projectPersistentRows d owner after rr) as [t| | | |] eqn:T; try discriminate.
        cbn [next] in Hproj.
        assert (Hj : j <> k) by (intro E; subst; apply NotIn; now left).
        assert (NotIn' : ~ In k (map fst rr)) by (intro I; apply NotIn; now right).
        destruct (maskedFlopsKeyb d owner (symbolOfKey j));
          [destruct (N.eqb _ _); [injection Hproj as <-; rewrite PositiveMap.gso by congruence; exact (IHr NotIn' t eq_refl) | discriminate]
          |injection Hproj as <-; exact (IHr NotIn' t eq_refl)]. }
    assert (Hperm : Permutation (PositiveMap.elements (PositiveMap.add k cv vs))
      ((k, cv) :: PositiveMap.elements vs)).
    { assert (Hnd1 : NoDup (PositiveMap.elements (PositiveMap.add k cv vs))).
      { pose proof (PositiveMap.elements_3w (PositiveMap.add k cv vs)) as NW.
        induction NW; [constructor | constructor; [intro I; apply H; apply SetoidList.InA_alt; exists x; split; [reflexivity | exact I] | exact IHNW]]. }
      assert (Hnd2 : NoDup ((k, cv) :: PositiveMap.elements vs)).
      { constructor.
        - intro InE. apply PositiveMap.elements_complete in InE. congruence.
        - pose proof (PositiveMap.elements_3w vs) as NW.
          induction NW; [constructor | constructor; [intro I; apply H; apply SetoidList.InA_alt; exists x; split; [reflexivity | exact I] | exact IHNW]]. }
      apply NoDup_Permutation; [exact Hnd1 | exact Hnd2 |].
      intros [j w]. split.
      - intro InE. apply PositiveMap.elements_complete in InE.
        destruct (Pos.eq_dec k j) as [<-|Ne].
        + rewrite PositiveMap.gss in InE. injection InE as <-. now left.
        + rewrite PositiveMap.gso in InE by congruence. right. now apply PositiveMap.elements_correct.
      - intros [Eq | InE].
        + injection Eq as <- <-. apply PositiveMap.elements_correct, PositiveMap.gss.
        + apply PositiveMap.elements_complete in InE.
          assert (Ne : k <> j) by (intro Eq; subst; congruence).
          apply PositiveMap.elements_correct. rewrite PositiveMap.gso by (exact (not_eq_sym Ne)). exact InE. }
    unfold indexedLocalCanonicalCheck, indexedLocalCheck, indexedLocalCanonicalb in *.
    rewrite midx_base_build in *.
    assert (Hfp : forall {A} (p : A -> bool) xs ys, Permutation xs ys -> forallb p xs = forallb p ys).
    { intros A p xs ys Hp; induction Hp; cbn; try congruence.
      destruct (p x), (p y), (forallb p l); reflexivity. }
    rewrite (Hfp _ _ _ _ Hperm).
    cbn [variables forallb].
    rewrite (Hfp _ _ _ _ Hperm).
    cbn [forallb fst snd].
    rewrite (indexedMaskedFlopsKeyb_eq d owner (symbolOfKey k)), Hkey.
    rewrite (indexedCanonicalMaskb_eq d owner (symbolOfKey k) cv).
    unfold cv. rewrite (canonicalize_sound d owner (symbolOfKey k) v).
    unfold indexedSymbolConforms. rewrite ixSymbol_eq.
    destruct (table_lookup symbol_id_eq_dec (symbolOfKey k) (symbol_table d)) as [decl|].
    + rewrite ixShape_eq, Hok. cbn [variables andb].
      destruct (shapeOf d (symbol_type decl)); cbn [andb];
        apply eq_true_iff_eq; rewrite !andb_true_iff; intuition discriminate.
    + rewrite Hok. cbn [variables andb].
      apply eq_true_iff_eq; rewrite !andb_true_iff; intuition discriminate.
Qed.

Definition indexedProjectPersistent (mi : MaskIndex) owner after : Result FlopsUpdate :=
  take res <- indexedProjectPersistentRowsChecked mi owner after
    (PositiveMap.elements (own (partialData after)));
  if snd res then Done (Node (fst res) (PositiveMap.empty HMap)) else Invalid.

Lemma indexedProjectPersistent_eq d owner after :
  indexedProjectPersistent (buildMaskIndex (indexDesign d)) owner after =
  projectPersistent d owner after.
Proof.
  unfold indexedProjectPersistent, projectPersistent.
  assert (Hnd : NoDup (map fst (PositiveMap.elements (own (partialData after))))).
  { pose proof (PositiveMap.elements_3w (own (partialData after))) as NW.
    induction NW; [constructor|].
    constructor; [|exact IHNW].
    intro InM. apply in_map_iff in InM as [[j w] [E InE]]. cbn in E. subst j.
    apply H. apply SetoidList.InA_alt. exists (fst x, w). split; [reflexivity | exact InE]. }
  pose proof (indexedProjectPersistentRowsChecked_eq d owner after
    (PositiveMap.elements (own (partialData after))) Hnd) as H.
  destruct (indexedProjectPersistentRowsChecked (buildMaskIndex (indexDesign d)) owner after
    (PositiveMap.elements (own (partialData after)))) as [[vs ok]| | | |];
    cbn [next fst snd] in *.
  - destruct H as [Hproj Hok]. rewrite Hproj, Hok. cbn [next]. reflexivity.
  - rewrite H. reflexivity.
  - rewrite H. reflexivity.
  - rewrite H. reflexivity.
  - rewrite H. reflexivity.
Qed.

Definition compileEdgeLocal (mi : MaskIndex) (owner : InstanceId) (height : nat) :=
  let ix := midx_base mi in
  let d := idx_source ix in
  let ps := map (fun p =>
    let bw := bodyWrites d true p in
    let nw := bodyWrites d false p in
    (p, bw, nw, buildSpanMaskMap bw, buildSpanMaskMap nw)) (idx_edge_rows ix owner) in
  fun snapshot =>
    let initial := partialEnter snapshot in
    take effects <- aggregate (map (fun item =>
      let '(p, bw, nw, bmap, nmap) := item in
      indexedIsolatedEdge ix height initial p bw nw bmap nmap) ps);
    take after <- indexedReplayEffects ix initial effects;
    indexedProjectPersistent mi owner after.

Theorem compileEdgeLocal_eq d owner h snap :
  compileEdgeLocal (buildMaskIndex (indexDesign d)) owner h snap =
  edgeLocal d owner h snap.
Proof.
  unfold compileEdgeLocal, edgeLocal, edgeLocalWith. cbv zeta.
  rewrite midx_base_build. change (idx_source (indexDesign d)) with d.
  rewrite idx_edge_rows_eq.
  fold (EdgePhaseBase.localEdges d owner).
  rewrite map_map.
  assert (E : map (fun p =>
      indexedIsolatedEdge (indexDesign d) h (partialEnter snap) p
        (bodyWrites d true p) (bodyWrites d false p)
        (buildSpanMaskMap (bodyWrites d true p)) (buildSpanMaskMap (bodyWrites d false p)))
      (EdgePhaseBase.localEdges d owner) =
    map (isolatedEdge d h (partialEnter snap)) (EdgePhaseBase.localEdges d owner)).
  { apply map_ext. intro p. apply indexedIsolatedEdge_eq. }
  rewrite E.
  destruct (aggregate _); cbn [next]; try reflexivity.
  rewrite indexedReplayEffects_eq.
  destruct (replayEffects d (partialEnter snap) _); cbn [next]; try reflexivity.
  apply indexedProjectPersistent_eq.
Qed.

Fixpoint compileEdgeTree (mi : MaskIndex) (fuel height : nat) (owner : InstanceId)
    : EdgeHook -> PartialHMap -> Result FlopsUpdate :=
  let ix := midx_base mi in
  let inline := match fuel with
    | O => fun (_ : EdgeHook) (_ : PartialHMap) => Invalid
    | S n => match ixInstance ix owner with
      | None => fun _ _ => Invalid
      | Some occurrence =>
          let here := compileEdgeLocal mi owner height in
          let below := map (fun j => (j, compileEdgeTree mi n height j))
            (selected_children occurrence) in
          fun external settled =>
            let hereResult := here settled in
            let children := map (fun pair =>
              take snapshot <- partialChild settled (fst pair);
              take update <- snd pair external snapshot;
              Done (fst pair, update)) below in
            take updates <- aggregate ((take u <- hereResult; Done (owner, u)) :: children);
            match updates with
            | [] => Invalid
            | (_, hereUpdate) :: more => Done (fold_right
                (fun pair tree => install tree (fst pair) (snd pair)) hereUpdate more)
            end
      end
    end in
  fun external settled =>
    match external owner with
    | Some update => update
    | None => inline external settled
    end.

Theorem compileEdgeTree_eq d fuel h owner ext snap :
  compileEdgeTree (buildMaskIndex (indexDesign d)) fuel h owner ext snap =
  edgeTree d ext fuel h owner snap.
Proof.
  revert owner snap. induction fuel as [|n IH]; intros owner snap;
    cbn [compileEdgeTree edgeTree]; destruct (ext owner); try reflexivity.
  rewrite midx_base_build, ixInstance_eq. fold (entry d owner).
  destruct (entry d owner) as [occ|]; [|reflexivity].
  cbv zeta. rewrite compileEdgeLocal_eq, map_map.
  generalize (selected_children occ). intro ids.
  assert (E : map (fun j =>
      take snapshot <- partialChild snap j;
      take update <- compileEdgeTree (buildMaskIndex (indexDesign d)) n h j ext snapshot;
      Done (j, update)) ids =
    map (fun j =>
      take snapshot <- partialChild snap j;
      take update <- edgeTree d ext n h j snapshot;
      Done (j, update)) ids).
  { apply map_ext. intro j.
    destruct (partialChild snap j); cbn [next]; try reflexivity.
    now rewrite IH. }
  cbn [fst snd]. now rewrite E.
Qed.

Definition indexedEdgePhase (mi : MaskIndex) (height : nat)
    : EdgeHook -> list PortDescriptor -> PartialHMap -> Result (FlopsUpdate * OutputsState) :=
  let ix := midx_base mi in
  let d := idx_source ix in
  let root := rootInstance d in
  let tree := compileEdgeTree mi (List.length (instance_table d)) height root in
  fun external ports settled =>
    match external root with
    | Some _ => Invalid
    | None =>
        let update := tree external settled in
        let outputs := extractPartialOutputs ports settled in
        take both <- aggregate [update; outputs];
        match both with [u; o] => Done (u, o) | _ => Invalid end
    end.

Theorem indexedEdgePhase_eq d h ext ports snap :
  indexedEdgePhase (buildMaskIndex (indexDesign d)) h ext ports snap =
  EdgePhase d ext h ports snap.
Proof.
  unfold indexedEdgePhase, EdgePhase. cbv zeta.
  rewrite midx_base_build. change (idx_source (indexDesign d)) with d.
  now rewrite compileEdgeTree_eq.
Qed.
