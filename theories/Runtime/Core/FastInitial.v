From Stdlib Require Import List Bool FMapPositive NArith.
Require Export Cyclith.Runtime.Core.DesignIndex.
Require Export Cyclith.Runtime.Core.FastInitialBase.
Require Export Cyclith.Runtime.Core.Initial.
Require Export Cyclith.Runtime.Core.Persistence.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Exec.Value.
Require Import Cyclith.Check.Clock.
Require Import Cyclith.Check.Access.
Require Import Cyclith.Check.Core.Layout.
Require Import Cyclith.Check.Drivers.
Require Import Cyclith.Activation.Proofs.StorageLaws.
Import ListNotations.

Definition lookupSpanMask (m : PositiveMap.t N) (s : SymbolId) : N :=
  match PositiveMap.find (symbolKey s) m with
  | Some mask => mask
  | None => 0%N
  end.

Definition buildSpanMaskMap (spans : list Span) : PositiveMap.t N :=
  fold_left (fun acc p =>
    let k := symbolKey (storage p) in
    let bits := N.shiftl (lowOnes (N.sub (high p) (low p))) (low p) in
    let prev := match PositiveMap.find k acc with Some m => m | None => 0%N end in
    PositiveMap.add k (N.lor bits prev) acc) spans (PositiveMap.empty N).

Lemma buildSpanMaskMap_acc spans acc s :
  lookupSpanMask (fold_left (fun acc p =>
    let k := symbolKey (storage p) in
    let bits := N.shiftl (lowOnes (N.sub (high p) (low p))) (low p) in
    let prev := match PositiveMap.find k acc with Some m => m | None => 0%N end in
    PositiveMap.add k (N.lor bits prev) acc) spans acc) s =
  N.lor (lookupSpanMask acc s) (spansMask s spans).
Proof.
  revert acc. induction spans as [|p rest IH]; intro acc;
    [cbn [fold_left spansMask fold_right]; symmetry; apply N.lor_0_r|].
  cbn [fold_left]. rewrite IH.
  change (spansMask s (p :: rest)) with (N.lor (spanMask s p) (spansMask s rest)).
  unfold lookupSpanMask, spanMask.
  destruct (InitialBase.sameSymbol (storage p) s) eqn:Same.
  - apply sameSymbol_exact in Same. subst s. rewrite PositiveMap.gss.
    destruct (PositiveMap.find (symbolKey (storage p)) acc) as [m|].
    + apply N.bits_inj; intro idx; rewrite !N.lor_spec.
      destruct (N.testbit (N.shiftl (lowOnes (high p - low p)) (low p)) idx),
               (N.testbit m idx),
               (N.testbit (spansMask (storage p) rest) idx); reflexivity.
    + rewrite N.lor_0_r, N.lor_0_l. reflexivity.
  - assert (D : storage p <> s).
    { intro E. apply (proj2 (sameSymbol_exact (storage p) s)) in E. congruence. }
    rewrite PositiveMap.gso by (intro H; apply D; now apply symbolKey_inj).
    now rewrite N.lor_0_l.
Qed.

Lemma lookupSpanMask_buildSpanMaskMap spans s :
  lookupSpanMask (buildSpanMaskMap spans) s = spansMask s spans.
Proof.
  unfold buildSpanMaskMap. rewrite buildSpanMaskMap_acc.
  unfold lookupSpanMask. rewrite PositiveMap.gempty. apply N.lor_0_l.
Qed.

Definition buildFullMaskMap (ix : DesignIndex) : PositiveMap.t N :=
  PositiveMap.map (fun decl =>
    match ixShape ix (symbol_type decl) with
    | Some l => lowOnes (sizeOf l)
    | None => 0%N
    end) (idx_symbols ix).

Lemma lookup_buildFullMaskMap d s :
  lookupSpanMask (buildFullMaskMap (indexDesign d)) s = symbolFullMask d s.
Proof.
  unfold lookupSpanMask, buildFullMaskMap, symbolFullMask.
  unfold PositiveMap.map. rewrite PositiveMap.gmapi.
  change (PositiveMap.find (symbolKey s) (idx_symbols (indexDesign d)))
    with (ixSymbol (indexDesign d) s).
  rewrite ixSymbol_eq.
  destruct (table_lookup symbol_id_eq_dec s (symbol_table d)) as [decl|];
    cbn [option_map]; [|reflexivity].
  rewrite ixShape_eq. unfold bitsIn.
  destruct (shapeOf d (symbol_type decl)); reflexivity.
Qed.

Definition buildEdgeMaskMap (d : TypedDesign) (rows : list Process) : PositiveMap.t N :=
  buildSpanMaskMap (flat_map (bodyWrites d false) rows).

Lemma edgeMask_flat_map d i s :
  spansMask s (flat_map (bodyWrites d false) (indexedLocalEdges d i)) =
  edgeMask d i s.
Proof.
  unfold edgeMask, indexedLocalEdges.
  f_equal. induction (edgeRows d) as [|row rows IH]; [reflexivity|].
  cbn [filter map flat_map].
  destruct (InitialBase.sameInstance i (process_owner (snd row))) eqn:H1;
    destruct (InitialBase.sameInstance (process_owner (snd row)) i) eqn:H2.
  - cbn [map flat_map]. now rewrite IH.
  - apply sameInstance_exact in H1. symmetry in H1.
    apply (proj2 (sameInstance_exact _ _)) in H1. congruence.
  - apply sameInstance_exact in H2. symmetry in H2.
    apply (proj2 (sameInstance_exact _ _)) in H2. congruence.
  - exact IH.
Qed.

Record MaskIndex := {
  midx_base : DesignIndex;
  midx_full : PositiveMap.t N;
  midx_edge_masks : InstanceId -> PositiveMap.t N
}.

Definition buildMaskIndex (ix : DesignIndex) : MaskIndex :=
  let d := idx_source ix in
  let owners := nodup instance_id_eq_dec (edgeOwners d) in
  let edgeMasks := cacheValues instanceKey owners
    (fun owner => buildEdgeMaskMap d (idx_edge_rows ix owner)) in
  {| midx_base := ix;
     midx_full := buildFullMaskMap ix;
     midx_edge_masks := cached instanceKey edgeMasks (fun _ => PositiveMap.empty N) |}.

Lemma midx_base_build ix : midx_base (buildMaskIndex ix) = ix.
Proof. reflexivity. Qed.

Lemma midx_edge_masks_lookup d i s :
  lookupSpanMask (midx_edge_masks (buildMaskIndex (indexDesign d)) i) s =
  edgeMask d i s.
Proof.
  unfold buildMaskIndex; cbn [midx_edge_masks].
  change (idx_source (indexDesign d)) with d.
  transitivity (lookupSpanMask (buildEdgeMaskMap d (idx_edge_rows (indexDesign d) i)) s).
  - f_equal.
    apply (cached_values_default instanceKey instanceKey_inj
      (nodup instance_id_eq_dec (edgeOwners d))
      (fun owner => buildEdgeMaskMap d (idx_edge_rows (indexDesign d) owner))
      (fun _ => PositiveMap.empty N)).
    intros j H. rewrite idx_edge_rows_eq.
    fold (indexedLocalEdges d j).
    rewrite indexedLocalEdges_outside; [reflexivity|].
    intro M. apply H. now apply nodup_In.
  - unfold buildEdgeMaskMap. rewrite lookupSpanMask_buildSpanMaskMap.
    rewrite idx_edge_rows_eq. exact (edgeMask_flat_map d i s).
Qed.

Definition indexedMaskedFlopsKeyb (ix : DesignIndex) (i : InstanceId) : SymbolId -> bool :=
  flopsKeybIndexed (idx_symbols ix) (PositiveMap.empty unit) (idx_edge ix i) i.

Lemma indexedMaskedFlopsKeyb_eq d i s :
  indexedMaskedFlopsKeyb (indexDesign d) i s = maskedFlopsKeyb d i s.
Proof.
  unfold indexedMaskedFlopsKeyb, maskedFlopsKeyb.
  rewrite idx_edge_eq. reflexivity.
Qed.

Definition indexedSymbolFullMask (mi : MaskIndex) (s : SymbolId) : N :=
  lookupSpanMask (midx_full mi) s.

Lemma indexedSymbolFullMask_eq d s :
  indexedSymbolFullMask (buildMaskIndex (indexDesign d)) s = symbolFullMask d s.
Proof. apply lookup_buildFullMaskMap. Qed.

Definition indexedPersistentMask (mi : MaskIndex) (i : InstanceId) (s : SymbolId) : N :=
  let ix := midx_base mi in
  if indexedMaskedFlopsKeyb ix i s then
    if writtenb (idx_comb ix) s then
      N.land (lookupSpanMask (midx_edge_masks mi i) s) (indexedSymbolFullMask mi s)
    else indexedSymbolFullMask mi s
  else 0%N.

Lemma indexedPersistentMask_eq d i s :
  indexedPersistentMask (buildMaskIndex (indexDesign d)) i s = persistentMask d i s.
Proof.
  unfold indexedPersistentMask, persistentMask.
  rewrite midx_base_build, indexedMaskedFlopsKeyb_eq, idx_comb_eq,
    midx_edge_masks_lookup, indexedSymbolFullMask_eq.
  reflexivity.
Qed.

Definition indexedCanonicalMaskb (mi : MaskIndex) (i : InstanceId) (s : SymbolId) (v : Value) : bool :=
  if indexedFlopsKeyb (midx_base mi) i s then true
  else canonicalValueb (indexedPersistentMask mi i s) v.

Lemma indexedCanonicalMaskb_eq d i s v :
  indexedCanonicalMaskb (buildMaskIndex (indexDesign d)) i s v = canonicalMaskb d i s v.
Proof.
  unfold indexedCanonicalMaskb, canonicalMaskb.
  rewrite midx_base_build, indexedFlopsKeyb_eq, indexedPersistentMask_eq.
  reflexivity.
Qed.

Definition indexedCanonicalize (mi : MaskIndex) (i : InstanceId) (s : SymbolId) (v : Value) : Value :=
  if indexedFlopsKeyb (midx_base mi) i s then v
  else Persistence.maskValue (indexedPersistentMask mi i s) v.

Lemma indexedCanonicalize_eq d i s v :
  indexedCanonicalize (buildMaskIndex (indexDesign d)) i s v = canonicalize d i s v.
Proof.
  unfold indexedCanonicalize, canonicalize.
  rewrite midx_base_build, indexedFlopsKeyb_eq, indexedPersistentMask_eq.
  reflexivity.
Qed.

Definition indexedLocalCanonicalb (mi : MaskIndex) (i : InstanceId) (m : HMap) : bool :=
  forallb (fun kv => indexedCanonicalMaskb mi i (symbolOfKey (fst kv)) (snd kv))
    (PositiveMap.elements (variables m)).

Lemma indexedLocalCanonicalb_eq d i m :
  indexedLocalCanonicalb (buildMaskIndex (indexDesign d)) i m = localCanonicalb d i m.
Proof.
  unfold indexedLocalCanonicalb, localCanonicalb.
  apply initial_forallb_ext. intros [k v]. cbn [fst snd].
  apply indexedCanonicalMaskb_eq.
Qed.

Definition indexedLocalCanonicalCheck (mi : MaskIndex) (i : InstanceId) (m : HMap) : bool :=
  indexedLocalCheck (midx_base mi) i (indexedMaskedFlopsKeyb (midx_base mi) i) m &&
  indexedLocalCanonicalb mi i m.

Lemma indexedLocalCanonicalCheck_eq d i m :
  indexedLocalCanonicalCheck (buildMaskIndex (indexDesign d)) i m = localCanonicalCheck d i m.
Proof.
  unfold indexedLocalCanonicalCheck, localCanonicalCheck.
  rewrite midx_base_build, indexedLocalCheck_eq, indexedLocalCanonicalb_eq.
  f_equal. unfold localCheck. apply initial_forallb_ext. intros [k v]. cbn [fst snd].
  now rewrite indexedMaskedFlopsKeyb_eq.
Qed.

Definition indexedAssembleMaskedFlops (mi : MaskIndex)
    (external : InstanceId -> option (HMap -> bool)) :=
  let ix := midx_base mi in
  fix go fuel i (old : HMap) : Result HMap :=
  match external i with
  | Some valid => if valid old then Done old else Invalid
  | None => match fuel with
    | O => Invalid
    | S n => match ixInstance ix i with
      | None => Invalid
      | Some e =>
        if indexedLocalCanonicalCheck mi i old &&
           forallb (fun kv => memberb instance_id_eq_dec (instanceOfKey (fst kv))
             (selected_children e))
             (let 'Node _ cs := old in PositiveMap.elements cs)
        then
          take children <- collect (fun j =>
            take t <- match external j, child old j with
            | Some _, None => Invalid
            | _, existing => go n j
                (match existing with Some t => t | None => emptyTree end)
            end; Done (j,t)) (selected_children e);
          Done (fold_right (fun jt m => install m (fst jt) (snd jt))
            (Node (variables old) (PositiveMap.empty HMap)) children)
        else Invalid
      end
    end
  end.

Lemma indexedAssembleMaskedFlops_eq d ext n i old :
  indexedAssembleMaskedFlops (buildMaskIndex (indexDesign d)) ext n i old =
  assembleMaskedFlops d ext n i old.
Proof.
  revert i old. induction n as [|n IH]; intros i old;
    cbn [indexedAssembleMaskedFlops assembleMaskedFlops assembleMaskedFlopsWith];
    destruct (ext i) as [valid|]; try reflexivity.
  rewrite midx_base_build, ixInstance_eq. fold (entry d i).
  destruct (entry d i) as [e|]; [|reflexivity].
  rewrite indexedLocalCanonicalCheck_eq.
  destruct (_ && _); [|reflexivity].
  assert (C : collect (fun j =>
    take t <- match ext j, child old j with
      | Some _, None => Invalid
      | _, existing => indexedAssembleMaskedFlops (buildMaskIndex (indexDesign d)) ext n j
          (match existing with Some t => t | None => emptyTree end)
      end; Done (j,t)) (selected_children e) =
    collect (fun j =>
    take t <- match ext j, child old j with
      | Some _, None => Invalid
      | _, existing => assembleMaskedFlops d ext n j
          (match existing with Some t => t | None => emptyTree end)
      end; Done (j,t)) (selected_children e)).
  { apply fastInitial_collect_ext. intro j.
    destruct (ext j), (child old j); cbn; try rewrite IH; reflexivity. }
  now rewrite C.
Qed.

Definition indexedNodeLocalMasks (mi : MaskIndex) (i : InstanceId) (vs : ValueMap) : ValueMap :=
  let ix := midx_base mi in
  let comb := idx_comb ix in
  let edge := idx_edge ix i in
  let syms := idx_symbols ix in
  let emask := midx_edge_masks mi i in
  let fmask := midx_full mi in
  fold_right (fun kv masks =>
    let s := symbolOfKey (fst kv) in
    if writtenb comb s && flopsKeybIndexed syms (PositiveMap.empty unit) edge i s then
      let m := N.land (lookupSpanMask emask s) (lookupSpanMask fmask s) in
      PositiveMap.add (fst kv) (Initial.buildMaskValue (snd kv) m) masks
    else masks) (PositiveMap.empty Value) (PositiveMap.elements vs).

Lemma indexedNodeLocalMasks_eq d i vs :
  indexedNodeLocalMasks (buildMaskIndex (indexDesign d)) i vs = nodeLocalMasks d i vs.
Proof.
  unfold indexedNodeLocalMasks, nodeLocalMasks.
  rewrite midx_base_build, idx_comb_eq, idx_edge_eq.
  induction (PositiveMap.elements vs) as [|[k v] rest IH]; cbn [fold_right];
    [reflexivity|].
  cbn [fst snd]. rewrite IH.
  change (flopsKeybIndexed (idx_symbols (indexDesign d)) (PositiveMap.empty unit)
    (edgeWrittenMap d i) i (symbolOfKey k))
    with (maskedFlopsKeyb d i (symbolOfKey k)).
  unfold persistentMask.
  destruct (writtenb (combWrittenMap d) (symbolOfKey k)) eqn:C;
    destruct (maskedFlopsKeyb d i (symbolOfKey k)) eqn:F;
    cbn [andb]; try reflexivity.
  cbv zeta.
  rewrite midx_edge_masks_lookup.
  replace (lookupSpanMask (midx_full (buildMaskIndex (indexDesign d))) (symbolOfKey k))
    with (symbolFullMask d (symbolOfKey k))
    by (symmetry; exact (lookup_buildFullMaskMap d (symbolOfKey k))).
  reflexivity.
Qed.

Fixpoint indexedMasksTree (mi : MaskIndex)
    (external : InstanceId -> option (HMap -> bool)) fuel i (m : HMap) : HMap :=
  match external i with
  | Some _ => emptyTree
  | None => match fuel with
    | O => emptyTree
    | S n => let 'Node vs cs := m in
      Node (indexedNodeLocalMasks mi i vs)
        (PositiveMap.mapi (fun k t => indexedMasksTree mi external n (instanceOfKey k) t) cs)
    end
  end.

Lemma pmap_xmapi_ext {A B} (f g : positive -> A -> B) (t : PositiveMap.tree A) (i : positive) :
  (forall k x, f k x = g k x) -> PositiveMap.xmapi f t i = PositiveMap.xmapi g t i.
Proof.
  intro H. revert i. induction t as [|l IHl v r IHr]; intro i;
    cbn [PositiveMap.xmapi]; [reflexivity|].
  f_equal; [apply IHl | destruct v; [cbn; f_equal; apply H | reflexivity] | apply IHr].
Qed.

Lemma indexedMasksTree_eq d ext n i m :
  indexedMasksTree (buildMaskIndex (indexDesign d)) ext n i m =
  masksTree d ext n i m.
Proof.
  revert i m. induction n as [|n IH]; intros i m;
    cbn [indexedMasksTree masksTree]; destruct (ext i); try reflexivity.
  destruct m as [vs cs]. f_equal.
  - apply indexedNodeLocalMasks_eq.
  - unfold PositiveMap.mapi. apply pmap_xmapi_ext. intros k t. apply IH.
Qed.

Definition indexedMaskedInitial (mi : MaskIndex) (clocks : list SymbolId)
    (external : InstanceId -> option (HMap -> bool))
    : InputsState -> FlopsState -> Result PartialHMap :=
  let ix := midx_base mi in
  let d := idx_source ix in
  let fuel := List.length (instance_table d) in
  let root := rootInstance d in
  let eligible := routeAEligiblebWith d (idx_comb ix) external fuel root in
  let routeA := indexedInitial ix clocks external in
  let inputAllowed := indexedInputKeyb ix clocks root in
  fun inputs flops =>
  if eligible then
    take state <- routeA inputs flops;
    Done (mkPartialHMap state emptyTree)
  else match external root with
  | Some _ => Invalid
  | None =>
    if indexedLocalCheck ix root inputAllowed inputs &&
       noChildren inputs && disjointValues inputs flops
    then take state <- indexedAssembleMaskedFlops mi external fuel root flops;
      Done (mkPartialHMap
        (save state (Build_Env (overlayValues (variables state) (variables inputs))
          (PositiveMap.empty Value)))
        (indexedMasksTree mi external fuel root state))
    else Invalid
  end.

Lemma indexedMaskedInitial_eq d clocks ext i s :
  indexedMaskedInitial (buildMaskIndex (indexDesign d)) clocks ext i s =
  initialMaskedCycle d clocks ext i s.
Proof.
  unfold indexedMaskedInitial, initialMaskedCycle. cbn zeta.
  rewrite midx_base_build. change (idx_source (indexDesign d)) with d.
  rewrite idx_comb_eq. fold (routeAEligibleb d ext).
  destruct (routeAEligibleb d ext (List.length (instance_table d)) (rootInstance d)).
  - rewrite indexedInitial_eq. reflexivity.
  - destruct (ext (rootInstance d)); [reflexivity|].
    rewrite indexedLocalCheck_eq.
    assert (K : localCheck d (rootInstance d)
      (indexedInputKeyb (indexDesign d) clocks (rootInstance d)) i =
      localCheck d (rootInstance d) (inputKeyb d clocks (rootInstance d)) i).
    { unfold localCheck. apply initial_forallb_ext. intros [k v].
      cbn [fst snd]. now rewrite indexedInputKeyb_eq. }
    rewrite K. destruct (_ && _ && _); [|reflexivity].
    rewrite indexedAssembleMaskedFlops_eq.
    destruct (assembleMaskedFlops d ext (List.length (instance_table d)) (rootInstance d) s);
      cbn [next]; try reflexivity.
    now rewrite indexedMasksTree_eq.
Qed.
