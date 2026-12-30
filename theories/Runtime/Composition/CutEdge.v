From Stdlib Require Import List.
From Cyclith.Runtime Require Export Composition.CutBoundary Composition.CutEdgeBase.
From Cyclith.Runtime Require Import Composition.EdgeAssembly.
From Cyclith.Runtime Require Import Edge.EdgePhase.
From Cyclith.Activation.Proofs Require Import StorageLaws Operands.
Import ListNotations.

Definition edgeChild d ext fuel h t j :=
  take x <- partialChild t j; edgeTree d ext fuel h j x.

Lemma edge_assembly d ext n h j t e u : ext j = None -> entry d j = Some e ->
  (edgeTree d ext (S n) h j t = Done u <-> exists here pairs,
    edgeLocal d j h t = Done here /\
    gather (edgeChild d ext n h t) (selected_children e) = map Done pairs /\
    u = mounted here pairs).
Proof.
  intros X E. cbn [edgeTree]. rewrite X,E.
  assert (M : map (fun k => take snapshot <- partialChild t k;
    take update <- edgeTree d ext n h k snapshot; Done (k,update)) (selected_children e) =
    gather (edgeChild d ext n h t) (selected_children e)).
  { apply map_ext. intro k. apply next_next_pair. }
  rewrite M. split.
  - intro R. apply next_done in R as [xs [A R]]. apply activation_aggregate_inv in A.
    destruct xs as [|[k v] xs]; [discriminate|]. cbn [map] in A. injection A as H B.
    apply next_done in H as [w [W H]]. injection H as <- <-. injection R as <-.
    exists w,xs. auto.
  - intros [w [xs [W [B ->]]]]. rewrite W,B. cbn [next].
    cbn [aggregate]. now rewrite aggregate_done.
Qed.

(* Local synchronization is deliberately about snapshots and edge
   derivations. No parent-cycle result appears in this inductive frame. *)
Inductive CutFrame d cut P hb hf :
    InstanceId -> HMap -> HMap -> PartialHMap -> PartialHMap -> Prop :=
| frame_cut j bo fo bs fs : cut j = true -> P j bo fo bs fs ->
    CutFrame d cut P hb hf j bo fo bs fs
| frame_open j bo fo bs fs e : cut j = false ->
    variables bo = variables fo -> entry d j = Some e ->
    partialEnter bs = partialEnter fs ->
    (forall u, edgeLocal d j hf fs = Done u -> edgeLocal d j hb bs = Done u) ->
    (forall k, In k (selected_children e) -> exists b f x y,
      child bo k = Some b /\ child fo k = Some f /\
      partialChild bs k = Done x /\ partialChild fs k = Done y /\
      CutFrame d cut P hb hf k b f x y) ->
    CutFrame d cut P hb hf j bo fo bs fs
| frame_open_obs j bo fo bs fs e : cut j = false ->
    variables bo = variables fo -> entry d j = Some e ->
    (forall ports, extractPartialOutputs ports bs = extractPartialOutputs ports fs) ->
    (forall u, edgeLocal d j hf fs = Done u -> edgeLocal d j hb bs = Done u) ->
    (forall k, In k (selected_children e) -> exists b f x y,
      child bo k = Some b /\ child fo k = Some f /\
      partialChild bs k = Done x /\ partialChild fs k = Done y /\
      CutFrame d cut P hb hf k b f x y) ->
    CutFrame d cut P hb hf j bo fo bs fs.

Lemma edgeLocal_partialEnter d j h bs fs : partialEnter bs = partialEnter fs ->
  edgeLocal d j h bs = edgeLocal d j h fs.
Proof. intro E. unfold edgeLocal, edgeLocalWith. now rewrite E. Qed.

Lemma frame_open_same_height d cut P h j bo fo bs fs e :
  cut j = false -> variables bo = variables fo -> entry d j = Some e ->
  partialEnter bs = partialEnter fs ->
  (forall k, In k (selected_children e) -> exists b f x y,
    child bo k = Some b /\ child fo k = Some f /\
    partialChild bs k = Done x /\ partialChild fs k = Done y /\
    CutFrame d cut P h h k b f x y) ->
  CutFrame d cut P h h j bo fo bs fs.
Proof.
  intros C V E Env Kids. eapply frame_open; try eassumption.
  intros u Run. now rewrite (edgeLocal_partialEnter d j h bs fs Env).
Qed.

Theorem edgeTree_cut_replace d cut P R ext hb hf fuel j bo fo bs fs fu :
  (forall k, cut k = false -> ext k = None) ->
  (forall k b f x y u n, cut k = true -> P k b f x y ->
    edgeTree d (fun _ => None) n hf k y = Done u ->
    exists v, ext k = Some (Done v) /\ R k (trsT b v) (trsT f u)) ->
  CutFrame d cut P hb hf j bo fo bs fs ->
  edgeTree d (fun _ => None) fuel hf j fs = Done fu ->
  exists bu, edgeTree d ext fuel hb j bs = Done bu /\
    CutRel d cut R j (trsT bo bu) (trsT fo fu).
Proof.
  intros External Local. revert j bo fo bs fs fu.
  induction fuel as [|fuel IH]; intros j bo fo bs fs fu Frame Flat.
  - cbn [edgeTree] in Flat. discriminate.
  - inversion Frame as [j0 b0 f0 x0 y0 Cut PC
      |j0 b0 f0 x0 y0 e Cut Old Entry Env Sync Kids
      |j0 b0 f0 x0 y0 e Cut Old Entry Out Sync Kids]; subst.
    + destruct (Local j bo fo bs fs fu (S fuel) Cut PC Flat) as [v [V Rel]].
      exists v. split; [cbn [edgeTree]; now rewrite V|now constructor].
    + destruct (proj1 (edge_assembly d (fun _ => None) fuel hf j fs e fu
        eq_refl Entry) Flat) as [here [fp [L [G ->]]]].
      assert (Each : forall k, In k (selected_children e) -> exists v u b f,
        edgeChild d ext fuel hb bs k = Done v /\
        edgeChild d (fun _ => None) fuel hf fs k = Done u /\
        child bo k = Some b /\ child fo k = Some f /\
        CutRel d cut R k (trsT b v) (trsT f u)).
      { intros k K. destruct (Kids k K) as [b [f [x [y [B [F [X [Y Sub]]]]]]]].
        destruct (mounted_success _ _ _ G here) as [_ Present].
        destruct (Present k K) as [u [U _]].
        assert (T : edgeTree d (fun _ => None) fuel hf k y = Done u).
        { unfold edgeChild in U. now rewrite Y in U. }
        destruct (IH _ _ _ _ _ _ Sub T) as [v [V Rel]].
        exists v,u,b,f. split; [unfold edgeChild; now rewrite X|auto]. }
      destruct (gather_complete (edgeChild d ext fuel hb bs) (selected_children e)
        ltac:(intros k K; destruct (Each k K) as [v [u [b [f [V _]]]]]; eauto))
        as [bp BG].
      exists (mounted here bp). split.
      * apply (proj2 (edge_assembly d ext fuel hb j bs e _ (External j Cut) Entry)).
        exists here,bp. split; [now apply Sync|auto].
      * destruct (mounted_success _ _ _ BG here) as [BV BP].
        destruct (mounted_success _ _ _ G here) as [FV FP].
        eapply CutInline; [exact Cut| |exact Entry|].
        -- assert (PV : variables (mounted here bp) = variables (mounted here fp)) by congruence.
           destruct bo as [ov oc], fo as [fv fc].
           destruct (mounted here bp) as [uv uc], (mounted here fp) as [vv vc].
           cbn [variables] in Old, PV. subst fv vv. reflexivity.
        -- intros k K. destruct (Each k K) as [v [u [b [f [V [U [B [F Rel]]]]]]]].
           destruct (BP k K) as [v' [V' C]]. destruct (FP k K) as [u' [U' D]].
           assert (v'=v) by congruence. assert (u'=u) by congruence. subst v' u'.
           exists (trsT b v),(trsT f u). split; [now rewrite trsT_child,C,B|].
           split; [now rewrite trsT_child,D,F|exact Rel].
    + destruct (proj1 (edge_assembly d (fun _ => None) fuel hf j fs e fu
        eq_refl Entry) Flat) as [here [fp [L [G ->]]]].
      assert (Each : forall k, In k (selected_children e) -> exists v u b f,
        edgeChild d ext fuel hb bs k = Done v /\
        edgeChild d (fun _ => None) fuel hf fs k = Done u /\
        child bo k = Some b /\ child fo k = Some f /\
        CutRel d cut R k (trsT b v) (trsT f u)).
      { intros k K. destruct (Kids k K) as [b [f [x [y [B [F [X [Y Sub]]]]]]]].
        destruct (mounted_success _ _ _ G here) as [_ Present].
        destruct (Present k K) as [u [U _]].
        assert (T : edgeTree d (fun _ => None) fuel hf k y = Done u).
        { unfold edgeChild in U. now rewrite Y in U. }
        destruct (IH _ _ _ _ _ _ Sub T) as [v [V Rel]].
        exists v,u,b,f. split; [unfold edgeChild; now rewrite X|auto]. }
      destruct (gather_complete (edgeChild d ext fuel hb bs) (selected_children e)
        ltac:(intros k K; destruct (Each k K) as [v [u [b [f [V _]]]]]; eauto))
        as [bp BG].
      exists (mounted here bp). split.
      * apply (proj2 (edge_assembly d ext fuel hb j bs e _ (External j Cut) Entry)).
        exists here,bp. split; [now apply Sync|auto].
      * destruct (mounted_success _ _ _ BG here) as [BV BP].
        destruct (mounted_success _ _ _ G here) as [FV FP].
        eapply CutInline; [exact Cut| |exact Entry|].
        -- assert (PV : variables (mounted here bp) = variables (mounted here fp)) by congruence.
           destruct bo as [ov oc], fo as [fv fc].
           destruct (mounted here bp) as [uv uc], (mounted here fp) as [vv vc].
           cbn [variables] in Old, PV. subst fv vv. reflexivity.
        -- intros k K. destruct (Each k K) as [v [u [b [f [V [U [B [F Rel]]]]]]]].
           destruct (BP k K) as [v' [V' C]]. destruct (FP k K) as [u' [U' D]].
           assert (v'=v) by congruence. assert (u'=u) by congruence. subst v' u'.
           exists (trsT b v),(trsT f u). split; [now rewrite trsT_child,C,B|].
           split; [now rewrite trsT_child,D,F|exact Rel].
Qed.

Lemma edgePhase_inv d ext h ports t u o :
  EdgePhase d ext h ports t = Done (u,o) ->
  ext (rootInstance d) = None /\
  edgeTree d ext (length (instance_table d)) h (rootInstance d) t = Done u /\
  extractPartialOutputs ports t = Done o.
Proof.
  unfold EdgePhase. destruct (ext (rootInstance d)); [discriminate|].
  destruct (edgeTree _ _ _ _ _ _), (extractPartialOutputs _ _); cbn; try discriminate.
  now injection 1 as <- <-.
Qed.

Lemma edgePhase_make d ext h ports t u o : ext (rootInstance d) = None ->
  edgeTree d ext (length (instance_table d)) h (rootInstance d) t = Done u ->
  extractPartialOutputs ports t = Done o -> EdgePhase d ext h ports t = Done (u,o).
Proof. intros X E O. unfold EdgePhase. now rewrite X,E,O. Qed.

Lemma external_absent rt h t j : cutMask rt j = false ->
  externalUpdate (concrete_design rt) (concrete_clocks rt) (concrete_imports rt) h t j = None.
Proof.
  unfold cutMask, selectedExternal, externalUpdate.
  destruct (importedComb (concrete_imports rt) j); congruence.
Qed.
