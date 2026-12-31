From Stdlib Require Import List Bool NArith ZArith FMapPositive Lia
  Sorting.Permutation Relations.Relation_Operators Relations.Operators_Properties.
Require Export Cyclith.Runtime.Event.EventState.
Require Export Cyclith.Runtime.Event.DriverFootprints.
Require Import Cyclith.Check.Core.Layout.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Check.Access.
Require Import Cyclith.Check.Drivers.
Require Import Cyclith.Check.Check.
Require Import Cyclith.Activation.Exec.Prepare.
Require Import Cyclith.Activation.Masked.Storage.
Require Import Cyclith.Activation.Masked.StorageLaws.
Require Import Cyclith.Activation.Masked.LaneLaws.
Require Import Cyclith.Activation.Proofs.Operands.
Require Import Cyclith.Activation.Proofs.StorageLaws.
Require Import Cyclith.Activation.Proofs.RegionLaws.
Require Import Cyclith.Activation.Proofs.InstanceState.
Require Import Cyclith.Runtime.Core.Persistence.
Require Import Cyclith.Runtime.Core.PatchFits.
Require Import Cyclith.Runtime.Edge.EdgePhaseBase.
Require Import Cyclith.Runtime.Edge.EdgePhase.
Require Import Cyclith.Runtime.Edge.Canonical.
Require Import Cyclith.Runtime.Edge.Preservation.
Require Import Cyclith.Runtime.Comb.ConcreteComb.
Require Import Cyclith.Runtime.Comb.CombOrigin.
Require Import Cyclith.Runtime.Comb.CombTargets.
Require Import Cyclith.Runtime.Trace.LayoutBounds.
Require Import Cyclith.Runtime.Trace.SelectBounds.
Require Import Cyclith.Runtime.Trace.DriverRegions.
Require Import Cyclith.Runtime.Trace.WriteCoverage.
Require Import Cyclith.Runtime.Trace.Footprints.
Import ListNotations.

(* ========================================================================= *)
(* 1. LocatedEdge, enumerateEdges, and edgeTree Correspondence               *)
(* ========================================================================= *)

Record LocatedEdge := mkLocatedEdge {
  edge_path : list InstanceId;
  edge_proc_id : ProcessId;
  edge_proc : Process
}.

Fixpoint enumerateEdgesAt (d : TypedDesign) (fuel : nat) (path : list InstanceId)
    (owner : InstanceId) : list LocatedEdge :=
  match fuel with
  | O => []
  | S n =>
      match entry d owner with
      | None => []
      | Some occ =>
          map (fun row => mkLocatedEdge path (fst row) (snd row))
              (filter (fun row => sameInstance owner (process_owner (snd row))) (edgeRows d)) ++
          flat_map (fun j => enumerateEdgesAt d n (path ++ [j]) j) (selected_children occ)
      end
  end.

Definition enumerateEdges (d : TypedDesign) : list LocatedEdge :=
  enumerateEdgesAt d (List.length (instance_table d)) [] (rootInstance d).

Lemma positiveMap_mapi_const {A B : Type} (f : A -> B) (m : PositiveMap.tree A) :
  PositiveMap.mapi (fun _ v => f v) m = PositiveMap.map f m.
Proof. reflexivity. Qed.

Lemma partialChild_descend_partialNode path :
  forall m sub,
    (fix go (p : list InstanceId) (cur : PartialHMap) {struct p} : Result PartialHMap :=
      match p with
      | [] => Done cur
      | j :: rest => take nxt <- partialChild cur j; go rest nxt
      end) path m = Done sub ->
    partialNode path m = Done (partialEnter sub).
Proof.
  induction path as [|j rest IH]; intros [td tm] sub H; cbn in H.
  - injection H as <-. unfold partialNode, partialEnter. cbn [descend treeData treeMasks].
    rewrite positiveMap_mapi_const. reflexivity.
  - unfold partialChild in H. cbn [treeData treeMasks] in H.
    destruct (child td j) as [td'|] eqn:Cd; cbn [fetch next] in H; [|discriminate].
    specialize (IH (mkPartialHMap td'
      (match child tm j with Some ms => ms | None => emptyTree end)) sub H).
    unfold partialNode in IH |- *. cbn [descend treeData treeMasks] in IH |- *.
    rewrite Cd.
    destruct (child tm j) as [tm'|] eqn:Cm; [exact IH|].
    assert (Hempty : match descend rest emptyTree with
      | Some node => variables node | None => PositiveMap.empty Value end =
      PositiveMap.empty Value).
    { destruct rest; [reflexivity | cbn [descend]; rewrite child_empty; reflexivity]. }
    rewrite Hempty in IH. exact IH.
Qed.

Lemma enumerateEdgesAt_path_prefix d fuel path owner e :
  In e (enumerateEdgesAt d fuel path owner) ->
  exists suf, edge_path e = path ++ suf.
Proof.
  revert path owner. induction fuel as [|n IH]; intros path owner Hin;
    cbn [enumerateEdgesAt] in Hin; [contradiction|].
  destruct (entry d owner) as [occ|]; [|contradiction].
  apply in_app_or in Hin as [Hin|Hin].
  - apply in_map_iff in Hin as [row [<- _]]. exists []. cbn [edge_path]. now rewrite app_nil_r.
  - apply in_flat_map in Hin as [j [_ Hin]].
    destruct (IH (path ++ [j]) j Hin) as [suf Hsuf].
    exists (j :: suf). rewrite Hsuf, <- app_assoc. reflexivity.
Qed.

Lemma enumerateEdgesAt_props d fuel path owner e :
  PathOwner d path owner ->
  In e (enumerateEdgesAt d fuel path owner) ->
  PathOwner d (edge_path e) (process_owner (edge_proc e)) /\
  In (edge_proc_id e, edge_proc e) (edgeRows d) /\
  In (edge_proc_id e, edge_proc e) (process_table d) /\
  edgeProcess (edge_proc e) = true.
Proof.
  revert path owner. induction fuel as [|n IH]; intros path owner Hpo Hin;
    cbn [enumerateEdgesAt] in Hin; [contradiction|].
  destruct (entry d owner) as [occ|] eqn:Eo; [|contradiction].
  apply in_app_or in Hin as [Hin|Hin].
  - apply in_map_iff in Hin as [[id p] [<- Hflt]].
    apply filter_In in Hflt as [Hedge Hsame].
    cbn [fst snd edge_path edge_proc_id edge_proc] in *.
    apply sameInstance_exact in Hsame. subst owner.
    pose proof Hedge as Hedge'. unfold edgeRows in Hedge'.
    apply filter_In in Hedge' as [Hproc Hep]. cbn [snd] in Hep.
    repeat split; assumption.
  - apply in_flat_map in Hin as [j [Hj Hin]].
    assert (HpoJ : PathOwner d (path ++ [j]) j).
    { unfold PathOwner in *.
      exact (selected_app d (rootInstance d) path owner [j] j Hpo
        (Below d owner occ j [] j Eo Hj (Here d j))). }
    exact (IH (path ++ [j]) j HpoJ Hin).
Qed.

Lemma enumerateEdges_props d e :
  In e (enumerateEdges d) ->
  PathOwner d (edge_path e) (process_owner (edge_proc e)) /\
  In (edge_proc_id e, edge_proc e) (edgeRows d) /\
  In (edge_proc_id e, edge_proc e) (process_table d) /\
  edgeProcess (edge_proc e) = true.
Proof.
  intro Hin.
  exact (enumerateEdgesAt_props d (List.length (instance_table d)) [] (rootInstance d) e
    (Here d (rootInstance d)) Hin).
Qed.

Lemma NoDup_filter {A : Type} (f : A -> bool) (xs : list A) :
  NoDup xs -> NoDup (filter f xs).
Proof.
  induction xs as [|x xs IH]; intro Hnd; cbn [filter]; [constructor|].
  inversion Hnd as [|? ? Hni Hnd']; subst.
  destruct (f x); [|exact (IH Hnd')].
  constructor; [intro Hin; apply filter_In in Hin as [Hin _]; exact (Hni Hin) | exact (IH Hnd')].
Qed.

Lemma NoDup_map_fst_filter {A B : Type} (f : A * B -> bool) (xs : list (A * B)) :
  NoDup (map fst xs) -> NoDup (map fst (filter f xs)).
Proof.
  induction xs as [|[a b] xs IH]; intro Hnd; cbn [map filter] in *; [constructor|].
  inversion Hnd as [|? ? Hni Hnd']; subst.
  destruct (f (a, b)); [|exact (IH Hnd')].
  cbn [map fst]. constructor; [|exact (IH Hnd')].
  intro Hin. apply Hni. apply in_map_iff in Hin as [[a' b'] [Heq Hflt]].
  cbn [fst] in Heq. subst a'. apply filter_In in Hflt as [Hin _].
  apply in_map_iff. exists (a, b'). auto.
Qed.

Lemma map_flat_map_eq {A B C : Type} (g : B -> C) (f : A -> list B) (xs : list A) :
  map g (flat_map f xs) = flat_map (fun x => map g (f x)) xs.
Proof.
  induction xs as [|x xs IH]; cbn [flat_map map]; [reflexivity|].
  rewrite map_app, IH. reflexivity.
Qed.

Lemma enumerateEdgesAt_NoDup_id d (W : WF d) fuel :
  forall path owner,
    PathOwner d path owner ->
    NoDup (map edge_proc_id (enumerateEdgesAt d fuel path owner)).
Proof.
  assert (Up : UniqueKeys (process_table d)) by (unfold WF, WFTables in W; tauto).
  assert (HndEdge : NoDup (map fst (edgeRows d))).
  { unfold edgeRows. exact (NoDup_map_fst_filter _ _ Up). }
  induction fuel as [|n IH]; intros path owner Hpo; cbn [enumerateEdgesAt]; [constructor|].
  destruct (entry d owner) as [occ|] eqn:Eo; [|constructor].
  assert (HndCh : NoDup (selected_children occ)).
  { destruct W as [_ [_ [[_ [_ [Insts _]]] _]]].
    rewrite Forall_forall in Insts.
    exact (proj1 (proj2 (proj2 (Insts (owner, occ) (lookup_in _ _ _ _ Eo))))). }
  rewrite map_app. apply NoDup_app.
  - rewrite map_map. cbn [edge_proc_id].
    exact (NoDup_map_fst_filter _ _ HndEdge).
  - rewrite map_flat_map_eq.
    apply NoDup_flat_map_disjoint; [exact HndCh| |].
    + intros j Hj.
      apply IH. unfold PathOwner in *.
      exact (selected_app d (rootInstance d) path owner [j] j Hpo
        (Below d owner occ j [] j Eo Hj (Here d j))).
    + intros j1 j2 id Hj1 Hj2 NeJ H1 H2.
      apply in_map_iff in H1 as [e1 [Eid1 In1]].
      apply in_map_iff in H2 as [e2 [Eid2 In2]].
      assert (Hpo1 : PathOwner d (path ++ [j1]) j1)
        by (unfold PathOwner in *; exact (selected_app d (rootInstance d) path owner [j1] j1 Hpo
              (Below d owner occ j1 [] j1 Eo Hj1 (Here d j1)))).
      assert (Hpo2 : PathOwner d (path ++ [j2]) j2)
        by (unfold PathOwner in *; exact (selected_app d (rootInstance d) path owner [j2] j2 Hpo
              (Below d owner occ j2 [] j2 Eo Hj2 (Here d j2)))).
      destruct (enumerateEdgesAt_props d n (path ++ [j1]) j1 e1 Hpo1 In1) as [Po1 [_ [InP1 _]]].
      destruct (enumerateEdgesAt_props d n (path ++ [j2]) j2 e2 Hpo2 In2) as [Po2 [_ [InP2 _]]].
      assert (Hpeq : edge_proc e1 = edge_proc e2).
      { pose proof (proj2 (lookup_spec process_id_eq_dec _ _ _ Up) InP1) as T1.
        pose proof (proj2 (lookup_spec process_id_eq_dec _ _ _ Up) InP2) as T2.
        rewrite Eid1 in T1. rewrite Eid2 in T2. congruence. }
      rewrite Hpeq in Po1.
      pose proof (unique_instance_path d W (edge_path e1) (edge_path e2) _ Po1 Po2) as HpathEq.
      destruct (enumerateEdgesAt_path_prefix d n (path ++ [j1]) j1 e1 In1) as [s1 Hs1].
      destruct (enumerateEdgesAt_path_prefix d n (path ++ [j2]) j2 e2 In2) as [s2 Hs2].
      rewrite Hs1, Hs2, <- !app_assoc in HpathEq.
      apply app_inv_head in HpathEq. cbn [app] in HpathEq.
      injection HpathEq as EqJ _. exact (NeJ EqJ).
  - intros id H1 H2.
    apply in_map_iff in H1 as [e1 [Eid1 In1]].
    apply in_map_iff in H2 as [e2 [Eid2 In2]].
    apply in_map_iff in In1 as [[id1 p1] [<- Hflt]].
    apply filter_In in Hflt as [Hedge1 Hsame1]. cbn [fst snd edge_proc_id] in Eid1, Hsame1.
    apply sameInstance_exact in Hsame1.
    apply in_flat_map in In2 as [j [Hj In2]].
    assert (HpoJ : PathOwner d (path ++ [j]) j)
      by (unfold PathOwner in *; exact (selected_app d (rootInstance d) path owner [j] j Hpo
            (Below d owner occ j [] j Eo Hj (Here d j)))).
    destruct (enumerateEdgesAt_props d n (path ++ [j]) j e2 HpoJ In2) as [Po2 [_ [InP2 _]]].
    unfold edgeRows in Hedge1. apply filter_In in Hedge1 as [InP1 _].
    assert (Hpeq : p1 = edge_proc e2).
    { pose proof (proj2 (lookup_spec process_id_eq_dec _ _ _ Up) InP1) as T1.
      pose proof (proj2 (lookup_spec process_id_eq_dec _ _ _ Up) InP2) as T2.
      rewrite Eid1 in T1. rewrite Eid2 in T2. congruence. }
    subst p1. rewrite <- Hsame1 in Po2.
    pose proof (unique_instance_path d W path (edge_path e2) owner Hpo Po2) as HpathEq.
    destruct (enumerateEdgesAt_path_prefix d n (path ++ [j]) j e2 In2) as [s2 Hs2].
    rewrite Hs2 in HpathEq. apply (f_equal (@List.length InstanceId)) in HpathEq.
    rewrite !length_app in HpathEq. cbn [List.length] in HpathEq. lia.
Qed.

Theorem enumerateEdges_NoDup_id d (W : WF d) :
  NoDup (map edge_proc_id (enumerateEdges d)).
Proof.
  exact (enumerateEdgesAt_NoDup_id d W (List.length (instance_table d)) [] (rootInstance d)
    (Here d (rootInstance d))).
Qed.

Theorem enumerateEdges_NoDup d (W : WF d) :
  NoDup (enumerateEdges d).
Proof.
  pose proof (enumerateEdges_NoDup_id d W) as Hnd.
  clear -Hnd. induction (enumerateEdges d) as [|x xs IH]; cbn [map] in Hnd; [constructor|].
  inversion Hnd as [|? ? Hni Hnd']; subst.
  constructor; [intro Hin; apply Hni, in_map; exact Hin | exact (IH Hnd')].
Qed.

Lemma enumerateEdges_id_inj d (W : WF d) e1 e2 :
  In e1 (enumerateEdges d) ->
  In e2 (enumerateEdges d) ->
  edge_proc_id e1 = edge_proc_id e2 ->
  e1 = e2.
Proof.
  intros I1 I2 Hid.
  exact (NoDup_map_inj edge_proc_id (enumerateEdges d) e1 e2
    (enumerateEdges_NoDup_id d W) I1 I2 Hid).
Qed.

Lemma edgeTree_children_decomp d fuel h owner snap u :
  edgeTree d emptyExternalUpdate fuel h owner snap = Done u ->
  exists n occ u_here children,
    fuel = S n /\
    entry d owner = Some occ /\
    edgeLocal d owner h snap = Done u_here /\
    u = fold_right (fun pair tree => install tree (fst pair) (snd pair)) u_here children /\
    Forall2 (fun j jt =>
      fst jt = j /\
      exists sub,
        partialChild snap j = Done sub /\
        edgeTree d emptyExternalUpdate n h j sub = Done (snd jt))
      (selected_children occ) children.
Proof.
  destruct fuel as [|n]; cbn [edgeTree]; [discriminate|].
  destruct (entry d owner) as [occ|] eqn:Eo; [|discriminate].
  set (f := fun j => take sub <- partialChild snap j;
    take upd <- edgeTree d emptyExternalUpdate n h j sub; Done (j, upd)).
  intro H.
  destruct (aggregate ((take u0 <- edgeLocal d owner h snap; Done (owner, u0)) ::
                       map f (selected_children occ))) as [updates| | | |] eqn:Hagg;
    cbn [next] in H; try discriminate.
  apply aggregate_inv in Hagg.
  destruct updates as [|[o0 u_here] children]; [discriminate|].
  injection Hagg as Hhead Htail.
  destruct (edgeLocal d owner h snap) as [uh| | | |] eqn:Hloc; cbn [next] in Hhead; try discriminate.
  injection Hhead as _ ->. injection H as <-.
  exists n, occ, u_here, children. repeat split; try reflexivity; try assumption.
  clear Hloc Eo.
  revert children Htail.
  induction (selected_children occ) as [|j js IH]; intros [|jt cs] Htail;
    cbn [map] in Htail; try discriminate; [constructor|].
  injection Htail as Hj Hrest. constructor; [|exact (IH cs Hrest)].
  unfold f in Hj.
  destruct (partialChild snap j) as [sub| | | |] eqn:Hc; cbn [next] in Hj; try discriminate.
  destruct (edgeTree d emptyExternalUpdate n h j sub) as [uj| | | |] eqn:He;
    cbn [next] in Hj; try discriminate.
  injection Hj as <-. cbn [fst snd]. split; [reflexivity | exists sub; auto].
Qed.

Lemma edgeTree_enumerateEdgesAt_isolated d fuel h :
  forall path owner settled sub u,
    (fix go (p : list InstanceId) (cur : PartialHMap) {struct p} : Result PartialHMap :=
      match p with
      | [] => Done cur
      | j :: rest => take nxt <- partialChild cur j; go rest nxt
      end) path settled = Done sub ->
    edgeTree d emptyExternalUpdate fuel h owner sub = Done u ->
    forall e,
      In e (enumerateEdgesAt d fuel path owner) ->
      exists ep bs ns,
        partialNode (edge_path e) settled = Done ep /\
        isolatedEdge d h ep (edge_proc e) = Done (bs, ns).
Proof.
  induction fuel as [|n IH]; intros path owner settled sub u Hsub Htree e Hin;
    [cbn [enumerateEdgesAt] in Hin; contradiction|].
  destruct (edgeTree_children_decomp d (S n) h owner sub u Htree)
    as [n' [occ [u_here [children [Hn [Eo [Hloc [_ Hch]]]]]]]].
  injection Hn as <-.
  cbn [enumerateEdgesAt] in Hin. rewrite Eo in Hin.
  apply in_app_or in Hin as [Hin|Hin].
  - apply in_map_iff in Hin as [[id p] [<- Hflt]]. cbn [fst snd edge_path edge_proc].
    unfold edgeLocal, edgeLocalWith in Hloc.
    destruct (aggregate (map (isolatedEdge d h (partialEnter sub)) (localEdges d owner)))
      as [effs| | | |] eqn:Hagg; cbn [next] in Hloc; try discriminate.
    apply aggregate_inv in Hagg.
    assert (HinP : In p (localEdges d owner)).
    { unfold localEdges. apply in_map_iff. exists (id, p). auto. }
    assert (HinRes : In (isolatedEdge d h (partialEnter sub) p) (map Done effs)).
    { rewrite <- Hagg. apply in_map. exact HinP. }
    apply in_map_iff in HinRes as [[bs ns] [Heq _]].
    exists (partialEnter sub), bs, ns.
    split; [exact (partialChild_descend_partialNode path settled sub Hsub) | symmetry; exact Heq].
  - apply in_flat_map in Hin as [j [Hj Hin]].
    assert (Hex : exists jt sub_j,
      fst jt = j /\ partialChild sub j = Done sub_j /\
      edgeTree d emptyExternalUpdate n h j sub_j = Done (snd jt)).
    { clear -Hch Hj. induction Hch as [|a b la lb [Hf [sub_a [Hc Ht]]] Hrest IH]; [contradiction|].
      destruct Hj as [<-|Hj]; [exists b, sub_a; auto | exact (IH Hj)]. }
    destruct Hex as [[j0 uj] [sub_j [Hj0 [Hc Ht]]]]. cbn [fst snd] in Hj0, Ht. subst j0.
    assert (HsubJ :
      (fix go (p : list InstanceId) (cur : PartialHMap) {struct p} : Result PartialHMap :=
        match p with
        | [] => Done cur
        | k :: rest => take nxt <- partialChild cur k; go rest nxt
        end) (path ++ [j]) settled = Done sub_j).
    { clear -Hsub Hc. revert settled Hsub.
      induction path as [|a rest IHp]; intros cur Hsub; cbn in Hsub |- *.
      - injection Hsub as <-. rewrite Hc. reflexivity.
      - destruct (partialChild cur a) as [nxt| | | |] eqn:Ca; cbn [next] in Hsub |- *; try discriminate.
        exact (IHp nxt Hsub). }
    exact (IH (path ++ [j]) j settled sub_j uj HsubJ Ht e Hin).
Qed.

Theorem edgeTree_isolatedEdge_done d h settled u :
  edgeTree d emptyExternalUpdate (List.length (instance_table d)) h (rootInstance d) settled = Done u ->
  forall e, In e (enumerateEdges d) ->
    exists ep bs ns,
      partialNode (edge_path e) settled = Done ep /\
      isolatedEdge d h ep (edge_proc e) = Done (bs, ns).
Proof.
  intros Htree e Hin.
  exact (edgeTree_enumerateEdgesAt_isolated d (List.length (instance_table d)) h
    [] (rootInstance d) settled settled u eq_refl Htree e Hin).
Qed.

Definition path_eqb (p1 p2 : list InstanceId) : bool :=
  if list_eq_dec instance_id_eq_dec p1 p2 then true else false.

Lemma enumerateEdgesAt_path_slice_exact d fuel path owner :
  forall n occ,
    fuel = S n ->
    entry d owner = Some occ ->
    filter (fun e => path_eqb (edge_path e) path) (enumerateEdgesAt d fuel path owner) =
    map (fun row => mkLocatedEdge path (fst row) (snd row))
        (filter (fun row => sameInstance owner (process_owner (snd row))) (edgeRows d)).
Proof.
  intros n occ -> Eo. cbn [enumerateEdgesAt]. rewrite Eo, filter_app.
  assert (H1 : filter (fun e => path_eqb (edge_path e) path)
    (map (fun row => mkLocatedEdge path (fst row) (snd row))
         (filter (fun row => sameInstance owner (process_owner (snd row))) (edgeRows d))) =
    map (fun row => mkLocatedEdge path (fst row) (snd row))
        (filter (fun row => sameInstance owner (process_owner (snd row))) (edgeRows d))).
  { induction (filter (fun row => sameInstance owner (process_owner (snd row))) (edgeRows d))
      as [|r rs IH]; cbn [map filter]; [reflexivity|].
    unfold path_eqb. cbn [edge_path].
    destruct (list_eq_dec instance_id_eq_dec path path); [f_equal; exact IH | contradiction]. }
  assert (H2 : filter (fun e => path_eqb (edge_path e) path)
    (flat_map (fun j => enumerateEdgesAt d n (path ++ [j]) j) (selected_children occ)) = []).
  { induction (selected_children occ) as [|j js IH]; cbn [flat_map filter]; [reflexivity|].
    rewrite filter_app, IH, app_nil_r.
    assert (Hall : forall xs,
      (forall e, In e xs -> exists suf, edge_path e = (path ++ [j]) ++ suf) ->
      filter (fun e => path_eqb (edge_path e) path) xs = []).
    { induction xs as [|e xs IHx]; intros Hxs; [reflexivity|].
      cbn [filter]. destruct (Hxs e (or_introl eq_refl)) as [suf Hsuf].
      unfold path_eqb. destruct (list_eq_dec instance_id_eq_dec (edge_path e) path) as [Heq|].
      - exfalso. rewrite Hsuf in Heq. apply (f_equal (@List.length InstanceId)) in Heq.
        rewrite !length_app in Heq. cbn [List.length] in Heq. lia.
      - exact (IHx (fun x Hx => Hxs x (or_intror Hx))). }
    apply Hall. intros e Hin. exact (enumerateEdgesAt_path_prefix d n (path ++ [j]) j e Hin). }
  rewrite H1, H2, app_nil_r. reflexivity.
Qed.

Lemma filter_path_eqb_disjoint_prefix d fuel p1 p2 owner :
  (forall suf, p2 <> p1 ++ suf) ->
  filter (fun e => path_eqb (edge_path e) p2) (enumerateEdgesAt d fuel p1 owner) = [].
Proof.
  intro Hno.
  assert (Hall : forall xs,
    (forall e, In e xs -> exists suf, edge_path e = p1 ++ suf) ->
    filter (fun e => path_eqb (edge_path e) p2) xs = []).
  { induction xs as [|e xs IH]; intro Hxs; [reflexivity|].
    cbn [filter]. destruct (Hxs e (or_introl eq_refl)) as [suf Hsuf].
    unfold path_eqb. destruct (list_eq_dec instance_id_eq_dec (edge_path e) p2) as [Heq|].
    - exfalso. exact (Hno suf (eq_trans (eq_sym Heq) Hsuf)).
    - exact (IH (fun x Hx => Hxs x (or_intror Hx))). }
  apply Hall. intros e Hin. exact (enumerateEdgesAt_path_prefix d fuel p1 owner e Hin).
Qed.

Lemma enumerateEdgesAt_descend_slice d (W : WF d) fuel :
  forall h root_path root_owner sub_path target_owner sub u,
    edgeTree d emptyExternalUpdate fuel h root_owner sub = Done u ->
    Selected d root_owner sub_path target_owner ->
    filter (fun e => path_eqb (edge_path e) (root_path ++ sub_path))
      (enumerateEdgesAt d fuel root_path root_owner) =
    map (fun row => mkLocatedEdge (root_path ++ sub_path) (fst row) (snd row))
        (filter (fun row => sameInstance target_owner (process_owner (snd row))) (edgeRows d)).
Proof.
  induction fuel as [|n IH]; intros h root_path root_owner sub_path target_owner sub u Htr Hsel.
  - cbn [edgeTree] in Htr. discriminate.
  - destruct (edgeTree_children_decomp d (S n) h root_owner sub u Htr)
      as [n' [occ [u_here [children [Hn [Eo [_ [_ Hch]]]]]]]].
    injection Hn as <-.
    inversion Hsel as [i | i occ' j rest k Ei Hj Hsel']; subst.
    + rewrite app_nil_r.
      exact (enumerateEdgesAt_path_slice_exact d (S n) root_path target_owner n occ eq_refl Eo).
    + assert (occ' = occ) by congruence. subst occ'.
      cbn [enumerateEdgesAt]. rewrite Eo, filter_app.
      assert (Hcur : filter (fun e => path_eqb (edge_path e) (root_path ++ j :: rest))
        (map (fun row => mkLocatedEdge root_path (fst row) (snd row))
             (filter (fun row => sameInstance root_owner (process_owner (snd row))) (edgeRows d))) = []).
      { induction (filter _ (edgeRows d)) as [|r rs IHr]; [reflexivity|].
        cbn [map filter]. unfold path_eqb. cbn [edge_path].
        destruct (list_eq_dec instance_id_eq_dec root_path (root_path ++ j :: rest)) as [Heq|].
        - exfalso. apply (f_equal (@List.length InstanceId)) in Heq.
          rewrite length_app in Heq. cbn [List.length] in Heq. lia.
        - exact IHr. }
      rewrite Hcur. cbn [app].
      assert (HndCh : NoDup (selected_children occ)).
      { destruct W as [_ [_ [[_ [_ [Insts _]]] _]]].
        rewrite Forall_forall in Insts.
        exact (proj1 (proj2 (proj2 (Insts (root_owner, occ) (lookup_in _ _ _ _ Eo))))). }
      assert (HexJ : exists sub_j uj,
        edgeTree d emptyExternalUpdate n h j sub_j = Done uj).
      { clear -Hch Hj. induction Hch as [|a b la lb [Hf [sa [_ Ht]]] Hrest IHc]; [contradiction|].
        destruct Hj as [<-|Hj]; [exists sa, (snd b); exact Ht | exact (IHc Hj)]. }
      destruct HexJ as [sub_j [uj HtrJ]].
      replace (root_path ++ j :: rest) with ((root_path ++ [j]) ++ rest) by (rewrite <- app_assoc; reflexivity).
      clear Hcur Htr Hch Eo.
      induction (selected_children occ) as [|k0 ks IHks]; [contradiction|].
      inversion HndCh as [|? ? Hni Hnd']; subst.
      cbn [flat_map]. rewrite filter_app.
      destruct Hj as [-> | Hj].
      * rewrite (IH h (root_path ++ [j]) j rest target_owner sub_j uj HtrJ Hsel').
        assert (Htail : filter (fun e => path_eqb (edge_path e) ((root_path ++ [j]) ++ rest))
          (flat_map (fun j0 => enumerateEdgesAt d n (root_path ++ [j0]) j0) ks) = []).
        { clear -Hni. induction ks as [|k1 ks IHk]; [reflexivity|].
          cbn [flat_map]. rewrite filter_app, (IHk (fun H => Hni (or_intror H))), app_nil_r.
          apply filter_path_eqb_disjoint_prefix. intros suf Heq.
          rewrite <- !app_assoc in Heq. apply app_inv_head in Heq. cbn [app] in Heq.
          injection Heq as Ej _. subst k1. exact (Hni (or_introl eq_refl)). }
        rewrite Htail, app_nil_r. reflexivity.
      * assert (Hne : k0 <> j) by (intro E; subst; exact (Hni Hj)).
        rewrite filter_path_eqb_disjoint_prefix.
        -- cbn [app]. exact (IHks Hj Hnd').
        -- intros suf Heq. rewrite <- !app_assoc in Heq. apply app_inv_head in Heq.
           cbn [app] in Heq. injection Heq as Ej _. exact (Hne (eq_sym Ej)).
Qed.

Theorem enumerateEdges_path_slice d (W : WF d) h settled u path owner :
  edgeTree d emptyExternalUpdate (List.length (instance_table d)) h (rootInstance d) settled = Done u ->
  PathOwner d path owner ->
  filter (fun e => path_eqb (edge_path e) path) (enumerateEdges d) =
  map (fun row => mkLocatedEdge path (fst row) (snd row))
      (filter (fun row => sameInstance owner (process_owner (snd row))) (edgeRows d)).
Proof.
  intros Htr Hpo.
  exact (enumerateEdgesAt_descend_slice d W (List.length (instance_table d))
    h [] (rootInstance d) path owner settled u Htr Hpo).
Qed.

Theorem enumerateEdges_complete d (W : WF d) h settled u path owner id p :
  edgeTree d emptyExternalUpdate (List.length (instance_table d)) h (rootInstance d) settled = Done u ->
  PathOwner d path owner ->
  In (id, p) (edgeRows d) ->
  process_owner p = owner ->
  In (mkLocatedEdge path id p) (enumerateEdges d).
Proof.
  intros Htr Hpo Hin Hown.
  pose proof (enumerateEdges_path_slice d W h settled u path owner Htr Hpo) as Hsl.
  assert (Hmem : In (mkLocatedEdge path id p)
    (filter (fun e => path_eqb (edge_path e) path) (enumerateEdges d))).
  { rewrite Hsl. apply in_map_iff. exists (id, p). split; [reflexivity|].
    apply filter_In. split; [exact Hin|].
    cbn [snd]. rewrite Hown. unfold sameInstance.
    destruct (instance_id_eq_dec owner owner); [reflexivity | contradiction]. }
  apply filter_In in Hmem as [Hmem _]. exact Hmem.
Qed.

(* ========================================================================= *)
(* 2. Event-Driven Scheduler Semantics (IEEE 1800-2023 Stratified Queue)     *)
(* ========================================================================= *)

Record NbaEvent := mkNbaEvent {
  nba_path : list InstanceId;
  nba_writes : Writes
}.

Inductive ActiveEvent :=
| EvComb (drv : LocatedDriver)
| EvEdge (e : LocatedEdge)
| EvNBA (ev : NbaEvent).

Record EventConfig := mkEventConfig {
  cfg_store : EventState;
  cfg_active : list ActiveEvent;
  cfg_nba : list NbaEvent;
  cfg_faults : list LocatedDriver
}.

Definition Quiescent (c : EventConfig) : Prop :=
  cfg_active c = [] /\ cfg_nba c = [] /\ cfg_faults c = [].

Definition addDriver (drv : LocatedDriver) (fs : list LocatedDriver) : list LocatedDriver :=
  if in_dec LocatedDriver_eq_dec drv fs then fs else drv :: fs.

Definition removeDriver (drv : LocatedDriver) (fs : list LocatedDriver) : list LocatedDriver :=
  filter (fun x => if LocatedDriver_eq_dec x drv then false else true) fs.

(* CRITICAL: NEVER exclude drv itself — self-triggering comb drivers MUST be
   re-queued whenever ChangedLane overlaps DriverReadLane! *)
Definition triggeredComb (d : TypedDesign) (clocks : list SymbolId)
    (s1 s2 : EventState) : list LocatedDriver :=
  filter (driverTriggeredBy d s1 s2) (enumerateDrivers d clocks (fun _ => false)).

Definition TransientCombFault {A : Type} (r : Result A) : Prop :=
  match r with
  | Unsafe | Missing | Exhausted => True
  | Done _ | Invalid => False
  end.

Inductive ExecStep (d : TypedDesign) (clocks : list SymbolId) (h : nat)
    : EventConfig -> EventConfig -> Prop :=
| StepCombDone : forall s l1 l2 drv nba faults eff s',
    runDriver d clocks emptyComb h drv (fullOf s) = Done eff ->
    applyEffectEvent d s eff = Done s' ->
    ExecStep d clocks h
      (mkEventConfig s (l1 ++ EvComb drv :: l2) nba faults)
      (mkEventConfig s' ((l1 ++ l2) ++ map EvComb (triggeredComb d clocks s s'))
                     nba (removeDriver drv faults))
| StepCombUnsafe : forall s l1 l2 drv nba faults,
    runDriver d clocks emptyComb h drv (fullOf s) = Unsafe ->
    ExecStep d clocks h
      (mkEventConfig s (l1 ++ EvComb drv :: l2) nba faults)
      (mkEventConfig s (l1 ++ l2) nba (addDriver drv faults))
| StepCombMissing : forall s l1 l2 drv nba faults,
    runDriver d clocks emptyComb h drv (fullOf s) = Missing ->
    ExecStep d clocks h
      (mkEventConfig s (l1 ++ EvComb drv :: l2) nba faults)
      (mkEventConfig s (l1 ++ l2) nba (addDriver drv faults))
| StepCombExhausted : forall s l1 l2 drv nba faults,
    runDriver d clocks emptyComb h drv (fullOf s) = Exhausted ->
    ExecStep d clocks h
      (mkEventConfig s (l1 ++ EvComb drv :: l2) nba faults)
      (mkEventConfig s (l1 ++ l2) nba (addDriver drv faults))
| StepEdge : forall s l1 l2 e nba faults n bs ns s',
    descend (edge_path e) s = Some n ->
    isolatedEdge d h (fullEnv (enter n)) (edge_proc e) = Done (bs, ns) ->
    applyWritesAtPath d (edge_path e) s bs = Done s' ->
    ExecStep d clocks h
      (mkEventConfig s (l1 ++ EvEdge e :: l2) nba faults)
      (mkEventConfig s' ((l1 ++ l2) ++ map EvComb (triggeredComb d clocks s s'))
                     (nba ++ match ns with [] => [] | _ => [mkNbaEvent (edge_path e) ns] end)
                     faults)
| ExecMoveNBA : forall s nba faults,
    nba <> [] ->
    ExecStep d clocks h
      (mkEventConfig s [] nba faults)
      (mkEventConfig s (map EvNBA nba) [] faults)
| StepNBA : forall s l1 l2 ev nba faults s',
    applyWritesAtPath d (nba_path ev) s (nba_writes ev) = Done s' ->
    ExecStep d clocks h
      (mkEventConfig s (l1 ++ EvNBA ev :: l2) nba faults)
      (mkEventConfig s' ((l1 ++ l2) ++ map EvComb (triggeredComb d clocks s s'))
                     nba faults).

Definition ExecSteps (d : TypedDesign) (clocks : list SymbolId) (h : nat)
    : EventConfig -> EventConfig -> Prop :=
  clos_refl_trans EventConfig (ExecStep d clocks h).

Definition ExecTimeSlot (d : TypedDesign) (clocks : list SymbolId) (h : nat)
    (c0 c1 : EventConfig) : Prop :=
  ExecSteps d clocks h c0 c1 /\ Quiescent c1.

Definition TrsInit (d : TypedDesign) (clocks : list SymbolId) (h : nat)
    (r0 : FlopsState) (s_init : EventState) : Prop :=
  exists s0 c1,
    initEventState d r0 = Done s0 /\
    ExecTimeSlot d clocks h
      (mkEventConfig s0 (map EvComb (enumerateDrivers d clocks (fun _ => false))) [] []) c1 /\
    cfg_store c1 = s_init.

Definition TrsInitAt (d : TypedDesign) (clocks : list SymbolId) (h : nat)
    (i0 : InputsState) (r0 : FlopsState) (s_init : EventState) : Prop :=
  exists s0 c1,
    initEventStateAt d clocks i0 r0 = Done s0 /\
    ExecTimeSlot d clocks h
      (mkEventConfig s0 (map EvComb (enumerateDrivers d clocks (fun _ => false))) [] []) c1 /\
    cfg_store c1 = s_init.

Definition TrsI (d : TypedDesign) (clocks : list SymbolId) (h : nat)
    (i : InputsState) (s_prev s_mid : EventState) : Prop :=
  exists s0 c1,
    writeRootInputs d clocks s_prev i = Done s0 /\
    ExecTimeSlot d clocks h
      (mkEventConfig s0 (map EvComb (triggeredComb d clocks s_prev s0)) [] []) c1 /\
    cfg_store c1 = s_mid.

Definition TrsC (d : TypedDesign) (clocks : list SymbolId) (h : nat)
    (s_mid s_next : EventState) : Prop :=
  exists c1,
    ExecTimeSlot d clocks h
      (mkEventConfig s_mid (map EvEdge (enumerateEdges d)) [] []) c1 /\
    cfg_store c1 = s_next.

Definition DriverConsistent (d : TypedDesign) (clocks : list SymbolId) (h : nat)
    (s : EventState) (drv : LocatedDriver) : Prop :=
  exists eff s',
    runDriver d clocks emptyComb h drv (fullOf s) = Done eff /\
    applyEffectEvent d s eff = Done s' /\
    EventStateEq s s'.

Definition AllCombConsistent (d : TypedDesign) (clocks : list SymbolId) (h : nat)
    (s : EventState) : Prop :=
  forall drv,
    In drv (enumerateDrivers d clocks (fun _ => false)) ->
    DriverConsistent d clocks h s drv.

Definition NbaEventWellFormed (d : TypedDesign) (ev : NbaEvent) : Prop :=
  exists e,
    In e (enumerateEdges d) /\
    nba_path ev = edge_path e /\
    (forall owner a v, PathOwner d (nba_path ev) owner ->
      In (a, v) (nba_writes ev) -> WriteTargetsFit d owner a v) /\
    LogCovered d (bodyWrites d false (edge_proc e)) (nba_writes ev).

Definition SchedulerInv (d : TypedDesign) (clocks : list SymbolId) (h : nat)
    (c : EventConfig) : Prop :=
  EventStateFit d (cfg_store c) /\
  AllDeclaredPresent d (cfg_store c) /\
  (forall drv, In (EvComb drv) (cfg_active c) ->
    In drv (enumerateDrivers d clocks (fun _ => false))) /\
  (forall e, In (EvEdge e) (cfg_active c) -> In e (enumerateEdges d)) /\
  (forall ev, In (EvNBA ev) (cfg_active c) -> NbaEventWellFormed d ev) /\
  (forall ev, In ev (cfg_nba c) -> NbaEventWellFormed d ev) /\
  (forall drv, In drv (cfg_faults c) ->
    In drv (enumerateDrivers d clocks (fun _ => false))) /\
  (forall drv,
    In drv (enumerateDrivers d clocks (fun _ => false)) ->
    ~ In (EvComb drv) (cfg_active c) ->
    ~ In drv (cfg_faults c) ->
    DriverConsistent d clocks h (cfg_store c) drv) /\
  (forall drv,
    In drv (cfg_faults c) ->
    ~ In (EvComb drv) (cfg_active c) ->
    TransientCombFault (runDriver d clocks emptyComb h drv (fullOf (cfg_store c)))).

(* Basic helper lemmas for addDriver, removeDriver, triggeredComb, ExecSteps *)

Lemma in_addDriver x drv fs :
  In x (addDriver drv fs) <-> x = drv \/ In x fs.
Proof.
  unfold addDriver. destruct (in_dec LocatedDriver_eq_dec drv fs) as [Hin|Hni].
  - split; [intro; right; assumption | intros [->|H]; assumption].
  - cbn [In]. split; [intros [->|H]; auto | intros [->|H]; auto].
Qed.

Lemma in_removeDriver x drv fs :
  In x (removeDriver drv fs) <-> In x fs /\ x <> drv.
Proof.
  unfold removeDriver. rewrite filter_In.
  destruct (LocatedDriver_eq_dec x drv); split; intros [H1 H2]; try congruence; auto.
Qed.

Lemma removeDriver_nil drv : removeDriver drv [] = [].
Proof. reflexivity. Qed.

Lemma in_triggeredComb d clocks s1 s2 drv :
  In drv (triggeredComb d clocks s1 s2) <->
  In drv (enumerateDrivers d clocks (fun _ => false)) /\
  exists path sym bit, ChangedLane s1 s2 path sym bit /\ DriverReadLane d drv path sym bit.
Proof.
  unfold triggeredComb. rewrite filter_In, driverTriggeredBy_spec. reflexivity.
Qed.

Lemma triggeredComb_nil_of_no_change d clocks s1 s2 :
  (forall path sym bit, ~ ChangedLane s1 s2 path sym bit) ->
  triggeredComb d clocks s1 s2 = [].
Proof.
  intro Hno.
  destruct (triggeredComb d clocks s1 s2) as [|drv rest] eqn:E; [reflexivity|].
  exfalso.
  assert (Hin : In drv (triggeredComb d clocks s1 s2)) by (rewrite E; now left).
  apply in_triggeredComb in Hin as [_ [p [sym [bit [Ch _]]]]].
  exact (Hno p sym bit Ch).
Qed.

Lemma execSteps_refl d clocks h c : ExecSteps d clocks h c c.
Proof. apply rt_refl. Qed.

Lemma execSteps_step d clocks h c1 c2 :
  ExecStep d clocks h c1 c2 -> ExecSteps d clocks h c1 c2.
Proof. apply rt_step. Qed.

Lemma execSteps_trans d clocks h c1 c2 c3 :
  ExecSteps d clocks h c1 c2 -> ExecSteps d clocks h c2 c3 -> ExecSteps d clocks h c1 c3.
Proof. apply rt_trans. Qed.

Lemma execSteps_ind_left d clocks h (P : EventConfig -> EventConfig -> Prop) :
  (forall c, P c c) ->
  (forall c1 c2 c3, ExecStep d clocks h c1 c2 -> ExecSteps d clocks h c2 c3 -> P c2 c3 -> P c1 c3) ->
  forall c1 c2, ExecSteps d clocks h c1 c2 -> P c1 c2.
Proof.
  intros Hrefl Hstep c1 c2 H.
  apply clos_rt_rt1n in H.
  induction H as [c | c1 c2 c3 H12 H23 IH].
  - exact (Hrefl c).
  - exact (Hstep c1 c2 c3 H12 (clos_rt1n_rt _ _ _ _ H23) IH).
Qed.

Lemma execSteps_ind_right d clocks h (P : EventConfig -> EventConfig -> Prop) :
  (forall c, P c c) ->
  (forall c1 c2 c3, ExecSteps d clocks h c1 c2 -> P c1 c2 -> ExecStep d clocks h c2 c3 -> P c1 c3) ->
  forall c1 c2, ExecSteps d clocks h c1 c2 -> P c1 c2.
Proof.
  intros Hrefl Hstep c1 c2 H.
  apply clos_rt_rtn1 in H.
  induction H as [| c2 c3 H23 H12 IH].
  - exact (Hrefl c1).
  - exact (Hstep c1 c2 c3 (clos_rtn1_rt _ _ _ _ H12) IH H23).
Qed.

Lemma execStep_frame_append_left d clocks h pre s q nba fs s' q' nba' fs' :
  q <> [] ->
  ExecStep d clocks h (mkEventConfig s q nba fs) (mkEventConfig s' q' nba' fs') ->
  ExecStep d clocks h (mkEventConfig s (pre ++ q) nba fs) (mkEventConfig s' (pre ++ q') nba' fs').
Proof.
  intros Hne Hstep.
  inversion Hstep; subst; try contradiction.
  - rewrite app_assoc.
    replace (pre ++ (l1 ++ l2) ++ map EvComb (triggeredComb d clocks s s'))
      with (((pre ++ l1) ++ l2) ++ map EvComb (triggeredComb d clocks s s'))
      by (rewrite !app_assoc; reflexivity).
    eapply StepCombDone; eassumption.
  - rewrite app_assoc.
    replace (pre ++ l1 ++ l2) with ((pre ++ l1) ++ l2) by (rewrite app_assoc; reflexivity).
    eapply StepCombUnsafe; eassumption.
  - rewrite app_assoc.
    replace (pre ++ l1 ++ l2) with ((pre ++ l1) ++ l2) by (rewrite app_assoc; reflexivity).
    eapply StepCombMissing; eassumption.
  - rewrite app_assoc.
    replace (pre ++ l1 ++ l2) with ((pre ++ l1) ++ l2) by (rewrite app_assoc; reflexivity).
    eapply StepCombExhausted; eassumption.
  - rewrite app_assoc.
    replace (pre ++ (l1 ++ l2) ++ map EvComb (triggeredComb d clocks s s'))
      with (((pre ++ l1) ++ l2) ++ map EvComb (triggeredComb d clocks s s'))
      by (rewrite !app_assoc; reflexivity).
    eapply StepEdge; eassumption.
  - rewrite app_assoc.
    replace (pre ++ (l1 ++ l2) ++ map EvComb (triggeredComb d clocks s s'))
      with (((pre ++ l1) ++ l2) ++ map EvComb (triggeredComb d clocks s s'))
      by (rewrite !app_assoc; reflexivity).
    eapply StepNBA; eassumption.
Qed.

Lemma execStep_comb_only_step d clocks h c c' :
  (forall ev, In ev (cfg_active c) -> exists drv, ev = EvComb drv) ->
  cfg_nba c = [] ->
  ExecStep d clocks h c c' ->
  (forall ev, In ev (cfg_active c') -> exists drv, ev = EvComb drv) /\
  cfg_nba c' = [] /\
  ((exists l1 l2 drv eff,
      cfg_active c = l1 ++ EvComb drv :: l2 /\
      runDriver d clocks emptyComb h drv (fullOf (cfg_store c)) = Done eff /\
      applyEffectEvent d (cfg_store c) eff = Done (cfg_store c') /\
      cfg_active c' = (l1 ++ l2) ++ map EvComb (triggeredComb d clocks (cfg_store c) (cfg_store c')) /\
      cfg_faults c' = removeDriver drv (cfg_faults c)) \/
   (exists l1 l2 drv,
      cfg_active c = l1 ++ EvComb drv :: l2 /\
      TransientCombFault (runDriver d clocks emptyComb h drv (fullOf (cfg_store c))) /\
      cfg_store c' = cfg_store c /\
      cfg_active c' = l1 ++ l2 /\
      cfg_faults c' = addDriver drv (cfg_faults c))).
Proof.
  intros Hcomb Hnba Hstep.
  inversion Hstep; subst; unfold SchedulerInv; cbn [cfg_store cfg_active cfg_nba cfg_faults] in *.
  - split; [|split; [exact Hnba|]].
    + intros ev Hin. apply in_app_or in Hin as [Hin|Hin].
      * apply Hcomb. apply in_app_or in Hin as [Hin|Hin]; apply in_or_app; [left; exact Hin | right; right; exact Hin].
      * apply in_map_iff in Hin as [d0 [<- _]]. eauto.
    + left. exists l1, l2, drv, eff. repeat split; assumption.
  - split; [|split; [exact Hnba|]].
    + intros ev Hin. apply Hcomb. apply in_app_or in Hin as [Hin|Hin]; apply in_or_app;
        [left; exact Hin | right; right; exact Hin].
    + right. exists l1, l2, drv. repeat split; try assumption; rewrite H; exact I.
  - split; [|split; [exact Hnba|]].
    + intros ev Hin. apply Hcomb. apply in_app_or in Hin as [Hin|Hin]; apply in_or_app;
        [left; exact Hin | right; right; exact Hin].
    + right. exists l1, l2, drv. repeat split; try assumption; rewrite H; exact I.
  - split; [|split; [exact Hnba|]].
    + intros ev Hin. apply Hcomb. apply in_app_or in Hin as [Hin|Hin]; apply in_or_app;
        [left; exact Hin | right; right; exact Hin].
    + right. exists l1, l2, drv. repeat split; try assumption; rewrite H; exact I.
  - exfalso. destruct (Hcomb (EvEdge e) ltac:(apply in_or_app; right; now left)) as [? ?].
    discriminate.
  - contradiction.
  - exfalso. destruct (Hcomb (EvNBA ev) ltac:(apply in_or_app; right; now left)) as [? ?].
    discriminate.
Qed.

Lemma execSteps_comb_frame_left_nba d clocks h pre nba0 :
  forall c1 c2,
    (forall ev, In ev (cfg_active c1) -> exists drv, ev = EvComb drv) ->
    cfg_nba c1 = [] ->
    ExecSteps d clocks h c1 c2 ->
    (forall ev, In ev (cfg_active c2) -> exists drv, ev = EvComb drv) /\
    cfg_nba c2 = [] /\
    ExecSteps d clocks h
      (mkEventConfig (cfg_store c1) (pre ++ cfg_active c1) nba0 (cfg_faults c1))
      (mkEventConfig (cfg_store c2) (pre ++ cfg_active c2) nba0 (cfg_faults c2)).
Proof.
  intros c1 c2 Hc Hn Hsteps.
  revert Hc Hn.
  induction Hsteps as [c | c1 c2 c3 H12 H23 IH] using execSteps_ind_left; intros Hc Hn.
  - repeat split; [exact Hc | exact Hn | apply execSteps_refl].
  - destruct (execStep_comb_only_step d clocks h c1 c2 Hc Hn H12)
      as [Hc2 [Hn2 Hcases]].
    destruct (IH Hc2 Hn2) as [Hc3 [Hn3 Hsteps23]].
    repeat split; [exact Hc3 | exact Hn3|].
    eapply execSteps_trans; [|exact Hsteps23].
    apply execSteps_step.
    destruct Hcases as [(l1 & l2 & drv & eff & Ha & Hr & He & Ha' & Hf') |
                        (l1 & l2 & drv & Ha & Hr & Hs' & Ha' & Hf')].
    + rewrite Ha, Ha', Hf', app_assoc.
      replace (pre ++ (l1 ++ l2) ++ map EvComb (triggeredComb d clocks (cfg_store c1) (cfg_store c2)))
        with (((pre ++ l1) ++ l2) ++ map EvComb (triggeredComb d clocks (cfg_store c1) (cfg_store c2)))
        by (rewrite !app_assoc; reflexivity).
      exact (StepCombDone d clocks h (cfg_store c1) (pre ++ l1) l2 drv nba0 (cfg_faults c1) eff (cfg_store c2) Hr He).
    + rewrite Ha, Ha', Hf', Hs', app_assoc.
      replace (pre ++ l1 ++ l2) with ((pre ++ l1) ++ l2) by (rewrite app_assoc; reflexivity).
      destruct (runDriver d clocks emptyComb h drv (fullOf (cfg_store c1))) eqn:Hres; try contradiction.
      * exact (StepCombMissing d clocks h (cfg_store c1) (pre ++ l1) l2 drv nba0 (cfg_faults c1) Hres).
      * exact (StepCombUnsafe d clocks h (cfg_store c1) (pre ++ l1) l2 drv nba0 (cfg_faults c1) Hres).
      * exact (StepCombExhausted d clocks h (cfg_store c1) (pre ++ l1) l2 drv nba0 (cfg_faults c1) Hres).
Qed.

Lemma execSteps_lift_nba d clocks h nba0 :
  forall c1 c2,
    (forall ev, In ev (cfg_active c1) -> exists drv, ev = EvComb drv) ->
    cfg_nba c1 = [] ->
    ExecSteps d clocks h c1 c2 ->
    ExecSteps d clocks h
      (mkEventConfig (cfg_store c1) (cfg_active c1) nba0 (cfg_faults c1))
      (mkEventConfig (cfg_store c2) (cfg_active c2) nba0 (cfg_faults c2)).
Proof.
  intros c1 c2 Hc Hn Hsteps.
  destruct (execSteps_comb_frame_left_nba d clocks h [] nba0 c1 c2 Hc Hn Hsteps) as [_ [_ H]].
  exact H.
Qed.

(* ========================================================================= *)
(* 3. Universal Lane-Transfer Semantics & Write Disjointness                 *)
(* ========================================================================= *)

Definition partialBitObs (e : PartialEnv) (sym : SymbolId) (bit : N) : option bool :=
  match lookup (partialData e) (InstanceSlot sym) with
  | None => None
  | Some v =>
      if N.ltb bit (linearWidth v) && N.testbit (maskAt e (InstanceSlot sym)) bit
      then Some (N.testbit (linearValue v) bit)
      else None
  end.

Lemma partialBitObs_fullEnv env sym bit :
  partialBitObs (fullEnv env) sym bit = slotBitObs env sym bit.
Proof.
  unfold partialBitObs, slotBitObs. cbn [partialData fullEnv].
  destruct (lookup env (InstanceSlot sym)) as [v|] eqn:Lk; [|reflexivity].
  rewrite (fullEnv_mask env (InstanceSlot sym) v Lk).
  destruct (N.ltb bit (linearWidth v)) eqn:Lt; [|reflexivity].
  apply N.ltb_lt in Lt. unfold fullMask.
  rewrite N.ones_spec_low by (rewrite valueWidth_eq_linearWidth; exact Lt).
  rewrite Bool.andb_true_r. reflexivity.
Qed.

Lemma partialBitObs_freshPartial e sym bit :
  partialBitObs (freshPartial e) sym bit = partialBitObs e sym bit.
Proof. reflexivity. Qed.

Lemma partialBitObs_partialNode snap path ep sym bit :
  partialNode path snap = Done ep ->
  partialBitObs ep sym bit = laneObservation snap path (symbolKey sym) bit.
Proof.
  intro Hpn. unfold partialNode in Hpn.
  destruct (descend path (treeData snap)) as [node|] eqn:Dn; cbn [require next] in Hpn; [|discriminate].
  injection Hpn as <-.
  unfold partialBitObs, laneObservation, maskAt, maskEntry.
  cbn [lookup partialData partialMasks enter own].
  rewrite Dn.
  destruct (PositiveMap.find (symbolKey sym) (variables node)) as [v|] eqn:Fv; [|reflexivity].
  unfold PositiveMap.map. rewrite PositiveMap.gmapi.
  destruct (descend path (treeMasks snap)) as [ms|];
    [destruct (PositiveMap.find (symbolKey sym) (variables ms)) as [m|] | rewrite PositiveMap.gempty];
    cbn [option_map]; try reflexivity;
    unfold fullMask; rewrite valueWidth_eq_linearWidth; reflexivity.
Qed.

Lemma envFits_slot_layout_unique d (W : WF d) owner e sym v decl l :
  EnvFits d owner e ->
  lookup e (InstanceSlot sym) = Some v ->
  table_lookup symbol_id_eq_dec sym (symbol_table d) = Some decl ->
  shapeOf d (symbol_type decl) = Some l ->
  conforms l v = true.
Proof.
  intros Env Lk Td Sh.
  exact (envFits_lookup_layout d owner e sym v decl l W Env Lk Td Sh).
Qed.

Lemma partialBitObs_eq_observePartial d (W : WF d) owner e sym decl l pos bi bit :
  EnvFits d owner (partialData e) ->
  table_lookup symbol_id_eq_dec sym (symbol_table d) = Some decl ->
  shapeOf d (symbol_type decl) = Some l ->
  laneOffset l pos bi = Some (Z.of_N bit) ->
  partialBitObs e sym bit = observePartial e (Build_LeafAddr (InstanceSlot sym) pos) bi.
Proof.
  intros Env Td Sh Hlo.
  unfold partialBitObs, observePartial. cbn [slot positions].
  destruct (lookup (partialData e) (InstanceSlot sym)) as [v|] eqn:Lk; [|reflexivity].
  pose proof (envFits_slot_layout_unique d W owner (partialData e) sym v decl l Env Lk Td Sh) as Cf.
  pose proof (laneOffset_bounds l pos bi (Z.of_N bit) Hlo) as Hbnd.
  destruct (laneOffset_eq_pathOffset l v pos bi (Z.of_N bit) Cf Hlo)
    as [off [x [Hpo [Hla [Hbi [Heq Hbit]]]]]].
  assert (Hsum : (off + Z.to_N bi = bit)%N) by lia.
  rewrite Hpo, Hla, Hsum.
  rewrite (linearWidth_conforms_eq l v Cf).
  assert (Hlt : N.ltb bit (sizeOf l) = true) by (apply N.ltb_lt; lia).
  rewrite Hlt, Bool.andb_true_l.
  rewrite (proj2 (Z.leb_le 0 bi) ltac:(lia)), (proj2 (Z.ltb_lt bi (Z.pos (szWidth x))) ltac:(lia)).
  cbn [andb].
  destruct (N.testbit (maskAt e (InstanceSlot sym)) bit); [|reflexivity].
  f_equal. rewrite <- Hsum. exact Hbit.
Qed.

(* SameShape helpers for state-independent depositOne success *)

Lemma sameShape_pathOffset pos :
  forall v1 v2, SameShape v1 v2 -> pathOffset pos v1 = pathOffset pos v2.
Proof.
  induction pos as [|j rest IH]; intros [x1|xs1] [x2|xs2] H;
    cbn [SameShape pathOffset] in H |- *; try contradiction; try reflexivity.
  apply sameShape_array_iff in H.
  assert (Hnth : forall n a b,
    Forall2 SameShape a b ->
    (match nth_error a n with
     | Some x => option_map (fun k => (fold_right (fun v0 m => (valueWidth v0 + m)%N) 0%N (firstn n a) + k)%N)
                   (pathOffset rest x)
     | None => None end) =
    (match nth_error b n with
     | Some x => option_map (fun k => (fold_right (fun v0 m => (valueWidth v0 + m)%N) 0%N (firstn n b) + k)%N)
                   (pathOffset rest x)
     | None => None end)).
  { clear -IH. intros n a b Hf. revert n.
    induction Hf as [|u1 u2 t1 t2 Hu Ht IHt]; intros [|n]; cbn [nth_error firstn fold_right];
      try reflexivity.
    - rewrite (IH u1 u2 Hu). reflexivity.
    - pose proof (sameShape_valueWidth u1 u2 Hu) as Wu.
      pose proof (IHt n) as Hn.
      destruct (nth_error t1 n) as [z1|], (nth_error t2 n) as [z2|];
        [| destruct (pathOffset rest z1); cbn [option_map] in Hn |- *; try reflexivity; discriminate
         | destruct (pathOffset rest z2); cbn [option_map] in Hn |- *; try reflexivity; discriminate
         | reflexivity].
      destruct (pathOffset rest z1) as [k1|], (pathOffset rest z2) as [k2|];
        cbn [option_map] in Hn |- *; try discriminate; try reflexivity.
      injection Hn as Hn. f_equal. lia. }
  exact (Hnth j xs1 xs2 H).
Qed.

Lemma sameShape_leafAt pos :
  forall v1 v2 x1,
    SameShape v1 v2 ->
    leafAt pos v1 = Some x1 ->
    exists x2, leafAt pos v2 = Some x2 /\ szWidth x1 = szWidth x2.
Proof.
  induction pos as [|j rest IH]; intros [y1|xs1] [y2|xs2] x1 H Hla;
    unfold leafAt in Hla |- *; cbn [SameShape valueAt] in H, Hla |- *;
    try contradiction; try discriminate.
  - injection Hla as <-. exists y2. auto.
  - apply sameShape_array_iff in H.
    destruct (nth_error xs1 j) as [u1|] eqn:E1; [|discriminate].
    assert (Hex : exists u2, nth_error xs2 j = Some u2 /\ SameShape u1 u2).
    { clear -H E1. revert j E1. induction H as [|a1 a2 t1 t2 Ha Ht IHt]; intros [|j] E1;
        cbn [nth_error] in E1 |- *; try discriminate.
      - injection E1 as <-. exists a2. auto.
      - exact (IHt j E1). }
    destruct Hex as [u2 [E2 Hu]]. rewrite E2.
    exact (IH u1 u2 x1 Hu Hla).
Qed.

Lemma sameShape_replaceLeaf pos :
  forall y1 y2 v1 v2 v1',
    SameShape v1 v2 ->
    szWidth y1 = szWidth y2 ->
    replaceLeaf pos y1 v1 = Some v1' ->
    exists v2', replaceLeaf pos y2 v2 = Some v2'.
Proof.
  induction pos as [|j rest IH]; intros y1 y2 [x1|xs1] [x2|xs2] v1' H Hw Hr;
    cbn [SameShape replaceLeaf] in H, Hr |- *; try contradiction; try discriminate.
  - destruct (Pos.eq_dec (szWidth x1) (szWidth y1)) as [E1|]; [|discriminate].
    destruct (Pos.eq_dec (szWidth x2) (szWidth y2)) as [E2|Ne]; [eauto | congruence].
  - apply sameShape_array_iff in H.
    destruct (nth_error xs1 j) as [u1|] eqn:E1; [|discriminate].
    destruct (replaceLeaf rest y1 u1) as [u1'|] eqn:Ru1; [|discriminate].
    assert (Hex : exists u2, nth_error xs2 j = Some u2 /\ SameShape u1 u2).
    { clear -H E1. revert j E1. induction H as [|a1 a2 t1 t2 Ha Ht IHt]; intros [|j] E1;
        cbn [nth_error] in E1 |- *; try discriminate.
      - injection E1 as <-. exists a2. auto.
      - exact (IHt j E1). }
    destruct Hex as [u2 [E2 Hu]]. rewrite E2.
    destruct (IH y1 y2 u1 u2 u1' Hu Hw Ru1) as [u2' Ru2]. rewrite Ru2. cbn [option_map]. eauto.
Qed.

Lemma depositOne_transfer_success d (W : WF d) owner e1 e2 w pe1 l_w :
  EnvFits d owner (partialData e1) ->
  EnvFits d owner (partialData e2) ->
  AllDeclaredAt d owner (partialData e1) ->
  AllDeclaredAt d owner (partialData e2) ->
  (forall i,
    lookup (partialData e1) (LocalSlot i) = lookup (partialData e2) (LocalSlot i) /\
    maskAt e1 (LocalSlot i) = maskAt e2 (LocalSlot i)) ->
  SlotLayout d owner (slot (leaf (region w))) l_w ->
  depositOne d e1 w = Done pe1 ->
  exists pe2,
    depositOne d e2 w = Done pe2 /\
    (forall i,
      lookup (partialData pe1) (LocalSlot i) = lookup (partialData pe2) (LocalSlot i) /\
      maskAt pe1 (LocalSlot i) = maskAt pe2 (LocalSlot i)).
Proof.
  intros Env1 Env2 Decl1 Decl2 LocEq SLw D1.
  apply depositOne_lane_exact in D1 as (st1 & old1 & off1 & raw1 & v1 & A1 & O1 & P1 & Dep1 & Vr1 & _ & E1).
  cbn zeta in E1. subst pe1.
  destruct (slot (leaf (region w))) as [symW|symW] eqn:Hsl.
  - (* InstanceSlot symW *)
    destruct (slotLayout_declared_static d W owner symW l_w SLw) as [declW [HdsW ShW]].
    destruct (Decl1 symW declW l_w HdsW ShW) as [u1 Lu1].
    destruct (Decl2 symW declW l_w HdsW ShW) as [u2 Lu2].
    assert (Hst1 : st1 = e1) by (unfold allocateSlot in A1; rewrite Lu1 in A1; congruence).
    subst st1. assert (old1 = u1) by congruence. subst old1.
    destruct HdsW as [TdW _].
    pose proof (envFits_slot_layout_unique d W owner (partialData e1) symW u1 declW l_w Env1 Lu1 TdW ShW) as C1.
    pose proof (envFits_slot_layout_unique d W owner (partialData e2) symW u2 declW l_w Env2 Lu2 TdW ShW) as C2.
    pose proof (sameShape_of_conforms l_w u1 u2 C1 C2) as Hsh.
    pose proof (proj1 (deposited _ _ _) Dep1) as (x1 & Lx1 & Wlen & Bnds & Usub & Rwl1).
    unfold readLeaf in Lx1. rewrite Hsl, Lu1 in Lx1.
    destruct (sameShape_leafAt (positions (leaf (region w))) u1 u2 x1 Hsh Lx1) as [x2 [Lx2 Hwx]].
    unfold writeLeaf in Rwl1. rewrite Hsl, Lu1 in Rwl1.
    destruct (replaceLeaf (positions (leaf (region w)))
      (insertBits x1 (startBit (region w)) (payload w)) u1) as [nw1|] eqn:Rnw1;
      cbn [option_map] in Rwl1; [|discriminate].
    assert (HinsW : szWidth (insertBits x1 (startBit (region w)) (payload w)) =
                    szWidth (insertBits x2 (startBit (region w)) (payload w))) by exact Hwx.
    destruct (sameShape_replaceLeaf (positions (leaf (region w))) _ _ u1 u2 nw1 Hsh HinsW Rnw1)
      as [nw2 Rnw2].
    assert (P2 : pathOffset (positions (leaf (region w))) u2 = Some off1)
      by (rewrite <- (sameShape_pathOffset _ u1 u2 Hsh); exact P1).
    assert (Dep2 : Prepare.depositOne (partialData e2) w = Done (bind (partialData e2) (InstanceSlot symW) nw2)).
    { unfold Prepare.depositOne, readLeaf, writeLeaf. rewrite Hsl, Lu2, Lx2. cbn [fetch next].
      rewrite <- Hwx.
      assert (Hc1 : Pos.eqb (szWidth (payload w)) (spanWidth (region w)) = true)
        by (apply Pos.eqb_eq; exact Wlen).
      assert (Hc2 : (0 <=? startBit (region w))%Z = true) by (apply Z.leb_le; exact Bnds).
      assert (Hc3 : (bitLimit (region w) <=? Z.pos (szWidth x1))%Z = true) by (apply Z.leb_le; exact Usub).
      rewrite Hc1, Hc2, Hc3. cbn [andb]. rewrite Rnw2. reflexivity. }
    set (written := N.shiftl (N.ones (N.pos (spanWidth (region w)))) (off1 + Z.to_N (startBit (region w)))).
    set (m2 := N.lor (maskAt e2 (InstanceSlot symW)) written).
    exists (bindPartial e2 (InstanceSlot symW) (canonicalValue nw2 m2) m2).
    split.
    + unfold depositOne. rewrite Hsl. unfold allocateSlot. rewrite Lu2. cbn [next].
      rewrite Lu2. cbn [fetch next]. rewrite P2. cbn [require next].
      rewrite Dep2. cbn [next]. rewrite lookup_bind. cbn [fetch next]. reflexivity.
    + intro i. rewrite !bindPartial_data, !lookup_other, !maskAt_bind_other by congruence.
      exact (LocEq i).
  - (* LocalSlot symW *)
    assert (Halloc : exists st2,
      allocateSlot d e2 (LocalSlot symW) = Done st2 /\
      forall i,
        lookup (partialData st1) (LocalSlot i) = lookup (partialData st2) (LocalSlot i) /\
        maskAt st1 (LocalSlot i) = maskAt st2 (LocalSlot i)).
    { unfold allocateSlot in A1 |- *. rewrite <- (proj1 (LocEq symW)).
      destruct (lookup (partialData e1) (LocalSlot symW)) as [u|]; cbn [next] in A1 |- *.
      - injection A1 as <-. exists e2. auto.
      - cbn [slotSymbol] in A1 |- *.
        destruct (table_lookup symbol_id_eq_dec symW (symbol_table d)); cbn [require next] in A1 |- *; [|discriminate].
        destruct (shapeOf d (symbol_type s)); cbn [require next] in A1 |- *; [|discriminate].
        injection A1 as <-. eexists. split; [reflexivity|].
        intro i.
        destruct (symbol_id_eq_dec symW i) as [->|Ne].
        + unfold bindPartial, maskAt, maskEntry. cbn [lookup partialData own locals partialMasks localMasks bind].
          rewrite !PositiveMap.gss. auto.
        + unfold bindPartial, maskAt, maskEntry. cbn [lookup partialData own locals partialMasks localMasks bind].
          rewrite !PositiveMap.gso by (intro E; apply Ne; now apply symbolKey_inj).
          exact (LocEq i). }
    destruct Halloc as [st2 [A2 LocSt]].
    assert (O2 : lookup (partialData st2) (LocalSlot symW) = Some old1)
      by (rewrite <- (proj1 (LocSt symW)); exact O1).
    pose proof (proj1 (deposited _ _ _) Dep1) as (x1 & Lx1 & Wlen & Bnds & Usub & Rwl1).
    unfold readLeaf in Lx1. rewrite Hsl in Lx1.
    unfold writeLeaf in Rwl1. rewrite Hsl in Rwl1.
    rewrite O1 in Lx1, Rwl1.
    destruct (replaceLeaf (positions (leaf (region w)))
      (insertBits x1 (startBit (region w)) (payload w)) old1) as [nw1|] eqn:Rnw1;
      cbn [option_map] in Rwl1; [|discriminate].
    injection Rwl1 as <-. cbn [lookup own locals] in Vr1. rewrite PositiveMap.gss in Vr1. injection Vr1 as <-.
    assert (Dep2 : Prepare.depositOne (partialData st2) w = Done (bind (partialData st2) (LocalSlot symW) nw1)).
    { unfold Prepare.depositOne, readLeaf, writeLeaf. rewrite Hsl, O2, Lx1. cbn [fetch next].
      assert (Hc1 : Pos.eqb (szWidth (payload w)) (spanWidth (region w)) = true)
        by (apply Pos.eqb_eq; exact Wlen).
      assert (Hc2 : (0 <=? startBit (region w))%Z = true) by (apply Z.leb_le; exact Bnds).
      assert (Hc3 : (bitLimit (region w) <=? Z.pos (szWidth x1))%Z = true) by (apply Z.leb_le; exact Usub).
      rewrite Hc1, Hc2, Hc3. cbn [andb]. rewrite Rnw1. reflexivity. }
    set (written := N.shiftl (N.ones (N.pos (spanWidth (region w)))) (off1 + Z.to_N (startBit (region w)))).
    set (m2 := N.lor (maskAt st2 (LocalSlot symW)) written).
    exists (bindPartial st2 (LocalSlot symW) (canonicalValue nw1 m2) m2).
    split.
    + unfold depositOne. rewrite Hsl, A2. cbn [next]. rewrite O2. cbn [fetch next].
      rewrite P1. cbn [require next]. rewrite Dep2. cbn [next].
      rewrite lookup_bind. cbn [fetch next]. reflexivity.
    + intro i. rewrite !bindPartial_data.
      destruct (symbol_id_eq_dec symW i) as [->|Ne].
      * rewrite !lookup_bind, !maskAt_bind_same.
        unfold m2, written. rewrite (proj2 (LocSt i)). auto.
      * rewrite !lookup_other, !maskAt_bind_other by congruence. exact (LocSt i).
Qed.

Lemma depositOne_preserves_allDeclaredAt d owner e w pe :
  AllDeclaredAt d owner (partialData e) ->
  depositOne d e w = Done pe ->
  AllDeclaredAt d owner (partialData pe).
Proof.
  intros Decl D sym decl l Hds Sh. destruct (Decl sym decl l Hds Sh) as [v Fv].
  apply depositOne_lane_exact in D as (st & _ & off & _ & v0 & A & _ & _ & _ & _ & _ & Epe).
  cbn zeta in Epe. subst pe. rewrite bindPartial_data.
  destruct (lane_slot_dec (slot (leaf (region w))) (InstanceSlot sym)) as [Heq|Ne].
  - rewrite Heq, lookup_bind. eauto.
  - rewrite lookup_other by exact Ne.
    unfold allocateSlot in A. destruct (lookup (partialData e) _); cbn [next] in A.
    + injection A as <-. eauto.
    + destruct (table_lookup _ _ _); cbn [require next] in A; [|discriminate].
      destruct (shapeOf _ _); cbn [require next] in A; [|discriminate].
      injection A as <-. rewrite bindPartial_data, lookup_other by exact Ne. eauto.
Qed.

Lemma deposit_transfer_success d (W : WF d) owner ws :
  forall e1 e2 pe1,
    EnvFits d owner (partialData e1) ->
    EnvFits d owner (partialData e2) ->
    AllDeclaredAt d owner (partialData e1) ->
    AllDeclaredAt d owner (partialData e2) ->
    (forall i,
      lookup (partialData e1) (LocalSlot i) = lookup (partialData e2) (LocalSlot i) /\
      maskAt e1 (LocalSlot i) = maskAt e2 (LocalSlot i)) ->
    (forall w, In w ws -> exists l_w, SlotLayout d owner (slot (leaf (region w))) l_w) ->
    deposit d e1 ws = Done pe1 ->
    exists pe2,
      deposit d e2 ws = Done pe2 /\
      (forall i,
        lookup (partialData pe1) (LocalSlot i) = lookup (partialData pe2) (LocalSlot i) /\
        maskAt pe1 (LocalSlot i) = maskAt pe2 (LocalSlot i)).
Proof.
  induction ws as [|w rest IH]; intros e1 e2 pe1 Env1 Env2 Decl1 Decl2 LocEq Hsl D1;
    cbn [deposit] in D1.
  - injection D1 as <-. exists e2. auto.
  - apply next_done in D1 as [mid1 [Dw1 Drest1]].
    destruct (Hsl w (or_introl eq_refl)) as [l_w SLw].
    destruct (depositOne_transfer_success d W owner e1 e2 w mid1 l_w
      Env1 Env2 Decl1 Decl2 LocEq SLw Dw1) as [mid2 [Dw2 LocMid]].
    assert (Emid1 : EnvFits d owner (partialData mid1))
      by exact (depositOne_preserves_envFits d owner e1 w mid1 Env1 (ex_intro _ l_w SLw) Dw1).
    assert (Emid2 : EnvFits d owner (partialData mid2))
      by exact (depositOne_preserves_envFits d owner e2 w mid2 Env2 (ex_intro _ l_w SLw) Dw2).
    assert (Dmid1 : AllDeclaredAt d owner (partialData mid1))
      by exact (depositOne_preserves_allDeclaredAt d owner e1 w mid1 Decl1 Dw1).
    assert (Dmid2 : AllDeclaredAt d owner (partialData mid2))
      by exact (depositOne_preserves_allDeclaredAt d owner e2 w mid2 Decl2 Dw2).
    destruct (IH mid1 mid2 pe1 Emid1 Emid2 Dmid1 Dmid2 LocMid
      (fun u Hu => Hsl u (or_intror Hu)) Drest1) as [pe2 [Drest2 LocPe]].
    exists pe2. split; [cbn [deposit]; rewrite Dw2; exact Drest2 | exact LocPe].
Qed.

Lemma store_transfer_success d (W : WF d) owner e1 e2 a v pe1 :
  EnvFits d owner (partialData e1) ->
  EnvFits d owner (partialData e2) ->
  AllDeclaredAt d owner (partialData e1) ->
  AllDeclaredAt d owner (partialData e2) ->
  (forall i,
    lookup (partialData e1) (LocalSlot i) = lookup (partialData e2) (LocalSlot i) /\
    maskAt e1 (LocalSlot i) = maskAt e2 (LocalSlot i)) ->
  WriteTargetsFit d owner a v ->
  store d e1 a v = Done pe1 ->
  exists pe2,
    store d e2 a v = Done pe2 /\
    (forall i,
      lookup (partialData pe1) (LocalSlot i) = lookup (partialData pe2) (LocalSlot i) /\
      maskAt pe1 (LocalSlot i) = maskAt pe2 (LocalSlot i)).
Proof.
  intros Env1 Env2 Decl1 Decl2 LocEq Wtf St1.
  destruct a as [l k|l b u|l bs]; cbn [store] in St1 |- *.
  - apply next_done in St1 as [x [Hchk [= <-]]].
    rewrite Hchk. cbn [next]. exists (bindFull e2 k x). split; [reflexivity|].
    intro i. unfold bindFull. rewrite !bindPartial_data.
    destruct (lane_slot_dec k (LocalSlot i)) as [<-|Ne].
    + rewrite !lookup_bind, !maskAt_bind_same. auto.
    + rewrite !lookup_other, !maskAt_bind_other by exact Ne. exact (LocEq i).
  - apply next_done in St1 as [ws [Hprep Hdep1]].
    rewrite Hprep. cbn [next].
    exact (deposit_transfer_success d W owner ws e1 e2 pe1 Env1 Env2 Decl1 Decl2 LocEq (Wtf ws Hprep) Hdep1).
  - apply next_done in St1 as [ws [Hprep Hdep1]].
    rewrite Hprep. cbn [next].
    exact (deposit_transfer_success d W owner ws e1 e2 pe1 Env1 Env2 Decl1 Decl2 LocEq (Wtf ws Hprep) Hdep1).
Qed.

Lemma commitWrites_transfer_success d (W : WF d) owner ws :
  forall e1 e2 pe1,
    EnvFits d owner (partialData e1) ->
    EnvFits d owner (partialData e2) ->
    AllDeclaredAt d owner (partialData e1) ->
    AllDeclaredAt d owner (partialData e2) ->
    (forall i,
      lookup (partialData e1) (LocalSlot i) = lookup (partialData e2) (LocalSlot i) /\
      maskAt e1 (LocalSlot i) = maskAt e2 (LocalSlot i)) ->
    (forall a v, In (a, v) ws -> WriteTargetsFit d owner a v) ->
    commitWrites d e1 ws = Done pe1 ->
    exists pe2, commitWrites d e2 ws = Done pe2.
Proof.
  induction ws as [|[a v] rest IH]; intros e1 e2 pe1 Env1 Env2 Decl1 Decl2 LocEq Wtf C1;
    cbn [commitWrites] in C1.
  - injection C1 as <-. exists e2. reflexivity.
  - apply next_done in C1 as [mid1 [St1 Crest1]].
    destruct (store_transfer_success d W owner e1 e2 a v mid1 Env1 Env2 Decl1 Decl2 LocEq
      (Wtf a v (or_introl eq_refl)) St1) as [mid2 [St2 LocMid]].
    assert (Emid1 : EnvFits d owner (partialData mid1))
      by exact (store_preserves_envFits d owner e1 a v mid1 Env1 (Wtf a v (or_introl eq_refl)) St1).
    assert (Emid2 : EnvFits d owner (partialData mid2))
      by exact (store_preserves_envFits d owner e2 a v mid2 Env2 (Wtf a v (or_introl eq_refl)) St2).
    assert (Dmid1 : AllDeclaredAt d owner (partialData mid1)).
    { intros sym decl l Hds Sh. destruct (Decl1 sym decl l Hds Sh) as [x Fx].
      exact (store_preserves_present d e1 a v mid1 (InstanceSlot sym) x St1 Fx). }
    assert (Dmid2 : AllDeclaredAt d owner (partialData mid2)).
    { intros sym decl l Hds Sh. destruct (Decl2 sym decl l Hds Sh) as [x Fx].
      exact (store_preserves_present d e2 a v mid2 (InstanceSlot sym) x St2 Fx). }
    destruct (IH mid1 mid2 pe1 Emid1 Emid2 Dmid1 Dmid2 LocMid
      (fun b x Hbx => Wtf b x (or_intror Hbx)) Crest1) as [pe2 Crest2].
    exists pe2. cbn [commitWrites]. rewrite St2. exact Crest2.
Qed.

(* Exact bit-level transfer on PartialEnv (works for BOTH PartialEnv and fullEnv!) *)

Definition pieceCoversBit (d : TypedDesign) (w : Piece) (sym : SymbolId) (bit : N) : Prop :=
  exists pos bi,
    Covers (region w) (Build_LeafAddr (InstanceSlot sym) pos) bi /\
    laneCoordinate d (Build_LeafAddr (InstanceSlot sym) pos) bi = Some (Z.of_N bit).

Lemma allocateSlot_preserves_envFits d owner e k st l_k :
  EnvFits d owner (partialData e) ->
  SlotLayout d owner k l_k ->
  allocateSlot d e k = Done st ->
  EnvFits d owner (partialData st).
Proof.
  intros Env SL A. unfold allocateSlot in A.
  destruct (lookup (partialData e) k); cbn [next] in A; [injection A as <-; exact Env|].
  destruct (table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d)) as [decl|] eqn:Td;
    cbn [require next] in A; [|discriminate].
  destruct (shapeOf d (symbol_type decl)) as [l0|] eqn:Sh;
    cbn [require next] in A; [|discriminate].
  injection A as <-.
  intros a val Lk. rewrite bindPartial_data in Lk.
  destruct (lane_slot_dec k a) as [<-|Ne].
  - rewrite lookup_bind in Lk. injection Lk as <-.
    exists l0. split.
    + destruct SL as [s0 [d0 [Td0 [So0 _]]]].
      pose proof (slotOf_slotSymbol owner s0 d0 k So0) as Hs0. subst s0.
      assert (d0 = decl) by congruence. subst d0.
      exists (slotSymbol k), decl. split; [exact Td | split; [exact So0|]].
      exists (List.length (type_table d)). exact (layoutOf_sound d _ _ _ Sh).
    + exact (zeroValue_valueFits l0).
  - rewrite lookup_other in Lk by exact Ne. exact (Env a val Lk).
Qed.

Lemma depositOne_partialBitObs d (W : WF d) owner e w pe l_w :
  EnvFits d owner (partialData e) ->
  SlotLayout d owner (slot (leaf (region w))) l_w ->
  depositOne d e w = Done pe ->
  forall sym bit,
    (forall pos bi,
      Covers (region w) (Build_LeafAddr (InstanceSlot sym) pos) bi ->
      laneCoordinate d (Build_LeafAddr (InstanceSlot sym) pos) bi = Some (Z.of_N bit) ->
      partialBitObs pe sym bit = Some (lane (szValue (payload w)) (bi - startBit (region w)))) /\
    (~ pieceCoversBit d w sym bit ->
      partialBitObs pe sym bit = partialBitObs e sym bit).
Proof.
  intros Env SLw D sym bit.
  pose proof (depositOne_preserves_envFits d owner e w pe Env (ex_intro _ l_w SLw) D) as Env'.
  split.
  - intros pos bi Hcov Hcoord.
    pose proof Hcoord as Hcoord'. unfold laneCoordinate in Hcoord'.
    cbn [slot positions] in Hcoord'.
    destruct (table_lookup symbol_id_eq_dec sym (symbol_table d)) as [decl|] eqn:Td; [|discriminate].
    destruct (shapeOf d (symbol_type decl)) as [l|] eqn:Sh; [|discriminate].
    rewrite (partialBitObs_eq_observePartial d W owner pe sym decl l pos bi bit Env' Td Sh Hcoord').
    destruct Hcov as [Hleaf Hbnd].
    rewrite <- Hleaf.
    apply (depositOne_assigned_known d e w pe D bi).
    split; [reflexivity | exact Hbnd].
  - intros Hncov.
    destruct (lane_slot_dec (slot (leaf (region w))) (InstanceSlot sym)) as [Hsl|Hne].
    2: { destruct (depositOne_other d e w pe (InstanceSlot sym) D Hne) as [HL HM].
         unfold partialBitObs. rewrite HL, HM. reflexivity. }
    pose proof D as D0.
    apply depositOne_lane_exact in D as (st & old & off & raw & v & A & O & P & Dep & Vr & Eff & E).
    cbn zeta in E.
    rewrite Hsl in SLw.
    destruct (slotLayout_declared_static d W owner sym l_w SLw) as [declW [HdsW ShW]].
    destruct HdsW as [TdW _].
    pose proof (allocateSlot_preserves_envFits d owner e (slot (leaf (region w))) st l_w
      Env ltac:(rewrite Hsl; exact SLw) A) as EnvSt.
    rewrite Hsl in O, Vr.
    pose proof (envFits_slot_layout_unique d W owner (partialData st) sym old declW l_w EnvSt O TdW ShW) as Cold.
    pose proof (proj1 (deposited _ _ _) Dep) as (x_w & Lx_w & Wlen & Bnds & Usub & Rwl).
    unfold readLeaf in Lx_w. rewrite Hsl, O in Lx_w.
    set (written := N.shiftl (N.ones (N.pos (spanWidth (region w)))) (off + Z.to_N (startBit (region w)))).
    set (m := N.lor (maskAt st (InstanceSlot sym)) written).
    assert (Hwn : N.testbit written bit = false).
    { destruct (N.testbit written bit) eqn:Htb; [|reflexivity].
      exfalso. apply Hncov.
      unfold written in Htb.
      destruct (N.lt_ge_cases bit (off + Z.to_N (startBit (region w)))) as [Hlt|Hge].
      - rewrite N.shiftl_spec_low in Htb by exact Hlt. discriminate.
      - rewrite N.shiftl_spec_high' in Htb by exact Hge.
        destruct (N.lt_ge_cases (bit - (off + Z.to_N (startBit (region w)))) (N.pos (spanWidth (region w)))) as [Hlt2|Hge2].
        2: { rewrite N.ones_spec_high in Htb by exact Hge2. discriminate. }
        exists (positions (leaf (region w))), (Z.of_N (bit - off)).
        assert (HbiW : (startBit (region w) <= Z.of_N (bit - off) < bitLimit (region w))%Z)
          by (unfold bitLimit; lia).
        split.
        + split; [destruct (leaf (region w)); cbn in Hsl |- *; congruence | exact HbiW].
        + unfold laneCoordinate. cbn [slot positions]. rewrite TdW, ShW.
          replace (Z.of_N bit) with (Z.of_N (off + Z.to_N (Z.of_N (bit - off)))) by lia.
          exact (leafAt_pathOffset_laneOffset l_w old (positions (leaf (region w))) x_w off
            (Z.of_N (bit - off)) Cold Lx_w P ltac:(lia)). }
    assert (HmBit : N.testbit m bit = N.testbit (maskAt st (InstanceSlot sym)) bit).
    { unfold m. rewrite N.lor_spec, Hwn, Bool.orb_false_r. reflexivity. }
    destruct (N.lt_ge_cases bit (sizeOf l_w)) as [Hlt|Hge].
    2: { unfold partialBitObs.
         destruct (lookup (partialData pe) (InstanceSlot sym)) as [vpe|] eqn:Fpe.
         - pose proof (envFits_slot_layout_unique d W owner (partialData pe) sym vpe declW l_w Env' Fpe TdW ShW) as Cpe.
           rewrite (linearWidth_conforms_eq l_w vpe Cpe).
           rewrite (proj2 (N.ltb_ge bit (sizeOf l_w)) Hge). cbn [andb].
           destruct (lookup (partialData e) (InstanceSlot sym)) as [ve|] eqn:Fe; [|reflexivity].
           pose proof (envFits_slot_layout_unique d W owner (partialData e) sym ve declW l_w Env Fe TdW ShW) as Ce.
           rewrite (linearWidth_conforms_eq l_w ve Ce).
           rewrite (proj2 (N.ltb_ge bit (sizeOf l_w)) Hge). reflexivity.
         - destruct (lookup (partialData e) (InstanceSlot sym)) as [ve|] eqn:Fe; [|reflexivity].
           pose proof (envFits_slot_layout_unique d W owner (partialData e) sym ve declW l_w Env Fe TdW ShW) as Ce.
           rewrite (linearWidth_conforms_eq l_w ve Ce).
           rewrite (proj2 (N.ltb_ge bit (sizeOf l_w)) Hge). reflexivity. }
    destruct (lookup (partialData e) (InstanceSlot sym)) as [old0|] eqn:Fe.
    + (* Already present in e: st = e *)
      assert (HstEq : st = e) by (unfold allocateSlot in A; rewrite Hsl, Fe in A; congruence).
      subst st. assert (old0 = old) by congruence. subst old0.
      destruct (laneOffset_exists_for_bit l_w bit Hlt) as [pos [bi Hlo]].
      assert (Hcoord : laneCoordinate d (Build_LeafAddr (InstanceSlot sym) pos) bi = Some (Z.of_N bit))
        by (unfold laneCoordinate; cbn [slot positions]; rewrite TdW, ShW; exact Hlo).
      assert (HnC : ~ Covers (region w) (Build_LeafAddr (InstanceSlot sym) pos) bi)
        by (intro Hc; apply Hncov; exists pos, bi; exact (conj Hc Hcoord)).
      rewrite (partialBitObs_eq_observePartial d W owner pe sym declW l_w pos bi bit Env' TdW ShW Hlo).
      rewrite (partialBitObs_eq_observePartial d W owner e sym declW l_w pos bi bit Env TdW ShW Hlo).
      unfold observePartial. cbn [slot positions].
      subst pe. rewrite Hsl, bindPartial_data, lookup_bind, maskAt_bind_same, Fe.
      fold written m.
      assert (Cnw : conforms l_w v = true).
      { unfold writeLeaf in Rwl. rewrite Hsl, Fe in Rwl.
        destruct (replaceLeaf _ _ old) as [nw|] eqn:Rnw; cbn [option_map] in Rwl; [|discriminate].
        injection Rwl as <-. cbn [lookup own locals] in Vr. rewrite PositiveMap.gss in Vr. injection Vr as <-.
        exact (replaceLeaf_conforms l_w _ _ old nw Cold Rnw). }
      pose proof (canonicalValue_conforms l_w v m Cnw) as Cvc.
      destruct (laneOffset_eq_pathOffset l_w old pos bi (Z.of_N bit) Cold Hlo)
        as [offo [xo [Po [Lo [Hbio [Heqo _]]]]]].
      destruct (laneOffset_eq_pathOffset l_w v pos bi (Z.of_N bit) Cnw Hlo)
        as [offv [xv [Pv [Lv [Hbiv [Heqv _]]]]]].
      destruct (laneOffset_eq_pathOffset l_w (canonicalValue v m) pos bi (Z.of_N bit) Cvc Hlo)
        as [offc [xc [Pc [Lc [Hbic [Heqc _]]]]]].
      assert (Hbo : (offo + Z.to_N bi = bit)%N) by lia.
      assert (Hbv : (offv + Z.to_N bi = bit)%N) by lia.
      assert (Hbc : (offc + Z.to_N bi = bit)%N) by lia.
      rewrite Pc, Lc, Po, Lo, Hbc, Hbo, HmBit.
      rewrite (proj2 (Z.leb_le 0 bi) ltac:(lia)),
              (proj2 (Z.ltb_lt bi (Z.pos (szWidth xc))) ltac:(lia)),
              (proj2 (Z.ltb_lt bi (Z.pos (szWidth xo))) ltac:(lia)).
      cbn [andb].
      destruct (N.testbit (maskAt e (InstanceSlot sym)) bit) eqn:Hme; [|reflexivity].
      f_equal.
      destruct (canonicalValue_leaf pos v xv m offv Lv Pv) as [yc [Lyc [Wyc Hyc]]].
      assert (yc = xc) by congruence. subst yc.
      rewrite (Hyc bi Hbiv), Hbv, HmBit, Bool.andb_true_r.
      pose proof (proj2 Eff (Build_LeafAddr (InstanceSlot sym) pos) bi
        ltac:(intros u [<-|[]]; exact HnC)) as Hkeep.
      unfold readLane, readLeaf in Hkeep. cbn [slot positions] in Hkeep.
      rewrite Vr, Lv, Fe, Lo in Hkeep.
      rewrite (proj2 (Z.leb_le 0 bi) ltac:(lia)),
              (proj2 (Z.ltb_lt bi (Z.pos (szWidth xv))) ltac:(lia)),
              (proj2 (Z.ltb_lt bi (Z.pos (szWidth xo))) ltac:(lia)) in Hkeep.
      injection Hkeep as Hk. exact Hk.
    + (* Absent in e: allocateSlot sets mask to 0 *)
      assert (Hms0 : maskAt st (InstanceSlot sym) = 0%N).
      { unfold allocateSlot in A. rewrite Hsl, Fe in A. cbn [slotSymbol] in A.
        rewrite TdW in A. cbn [require next] in A. rewrite ShW in A. cbn [require next] in A.
        injection A as <-. unfold maskAt, maskEntry. cbn [lookup partialData own partialMasks].
        rewrite !PositiveMap.gss. reflexivity. }
      rewrite Hms0, N.bits_0 in HmBit.
      unfold partialBitObs. subst pe. rewrite Hsl, bindPartial_data, lookup_bind, maskAt_bind_same, Fe.
      fold written m. rewrite HmBit, Bool.andb_false_r. reflexivity.
Qed.

Lemma deposit_partialBitObs d (W : WF d) owner ws :
  forall e1 e2 pe1 pe2,
    EnvFits d owner (partialData e1) ->
    EnvFits d owner (partialData e2) ->
    (forall w, In w ws -> exists l_w, SlotLayout d owner (slot (leaf (region w))) l_w) ->
    deposit d e1 ws = Done pe1 ->
    deposit d e2 ws = Done pe2 ->
    forall sym bit,
      ((exists b, partialBitObs pe1 sym bit = Some b /\ partialBitObs pe2 sym bit = Some b) /\
       exists w, In w ws /\ pieceCoversBit d w sym bit) \/
      (partialBitObs pe1 sym bit = partialBitObs e1 sym bit /\
       partialBitObs pe2 sym bit = partialBitObs e2 sym bit).
Proof.
  induction ws as [|w rest IH]; intros e1 e2 pe1 pe2 Env1 Env2 Hsl D1 D2 sym bit;
    cbn [deposit] in D1, D2.
  - injection D1 as <-. injection D2 as <-. right. auto.
  - apply next_done in D1 as [mid1 [Dw1 Dr1]].
    apply next_done in D2 as [mid2 [Dw2 Dr2]].
    destruct (Hsl w (or_introl eq_refl)) as [l_w SLw].
    pose proof (depositOne_preserves_envFits d owner e1 w mid1 Env1 (ex_intro _ l_w SLw) Dw1) as Emid1.
    pose proof (depositOne_preserves_envFits d owner e2 w mid2 Env2 (ex_intro _ l_w SLw) Dw2) as Emid2.
    destruct (IH mid1 mid2 pe1 pe2 Emid1 Emid2
      (fun u Hu => Hsl u (or_intror Hu)) Dr1 Dr2 sym bit)
      as [[[b [Ob1 Ob2]] [u [InU CovU]]] | [Eq1 Eq2]].
    + left. split; [exists b; auto | exists u; exact (conj (or_intror InU) CovU)].
    + destruct (depositOne_partialBitObs d W owner e1 w mid1 l_w Env1 SLw Dw1 sym bit) as [Hit1 Keep1].
      destruct (depositOne_partialBitObs d W owner e2 w mid2 l_w Env2 SLw Dw2 sym bit) as [Hit2 Keep2].
      assert (Hdec : pieceCoversBit d w sym bit \/ ~ pieceCoversBit d w sym bit).
      { unfold pieceCoversBit.
        destruct (lane_slot_dec (slot (leaf (region w))) (InstanceSlot sym)) as [Hsl'|Hne].
        - destruct (table_lookup symbol_id_eq_dec sym (symbol_table d)) as [decl|] eqn:Td;
            [|right; intros [pos [bi [_ Hc]]]; unfold laneCoordinate in Hc; cbn in Hc; rewrite Td in Hc; discriminate].
          destruct (shapeOf d (symbol_type decl)) as [l|] eqn:Sh;
            [|right; intros [pos [bi [_ Hc]]]; unfold laneCoordinate in Hc; cbn in Hc; rewrite Td, Sh in Hc; discriminate].
          destruct (N.lt_ge_cases bit (sizeOf l)) as [Hlt|Hge].
          + destruct (laneOffset_exists_for_bit l bit Hlt) as [pos [bi Hlo]].
            destruct (covers_dec (region w) (Build_LeafAddr (InstanceSlot sym) pos) bi) as [Hc|Hnc].
            * left. exists pos, bi. split; [exact Hc|].
              unfold laneCoordinate. cbn [slot positions]. rewrite Td, Sh. exact Hlo.
            * right. intros [pos2 [bi2 [Hc2 Hcoord2]]].
              unfold laneCoordinate in Hcoord2. cbn [slot positions] in Hcoord2.
              rewrite Td, Sh in Hcoord2.
              destruct (laneOffset_inj l pos pos2 bi bi2 (Z.of_N bit) Hlo Hcoord2) as [<- <-].
              exact (Hnc Hc2).
          + right. intros [pos [bi [_ Hcoord]]].
            unfold laneCoordinate in Hcoord. cbn [slot positions] in Hcoord.
            rewrite Td, Sh in Hcoord.
            pose proof (laneOffset_bounds l pos bi (Z.of_N bit) Hcoord). lia.
        - right. intros [pos [bi [[Hleaf _] _]]]. apply Hne. rewrite Hleaf. reflexivity. }
      destruct Hdec as [[pos [bi [Hc Hcoord]]] | Hnc].
      * left. split.
        -- exists (lane (szValue (payload w)) (bi - startBit (region w))).
           rewrite Eq1, Eq2, (Hit1 pos bi Hc Hcoord), (Hit2 pos bi Hc Hcoord). auto.
        -- exists w. split; [now left | exists pos, bi; exact (conj Hc Hcoord)].
      * right. rewrite Eq1, Eq2, (Keep1 Hnc), (Keep2 Hnc). auto.
Qed.

Lemma store_partialBitObs d (W : WF d) owner e1 e2 a v pe1 pe2 :
  EnvFits d owner (partialData e1) ->
  EnvFits d owner (partialData e2) ->
  WriteTargetsFit d owner a v ->
  store d e1 a v = Done pe1 ->
  store d e2 a v = Done pe2 ->
  forall sym bit,
    ((exists b, partialBitObs pe1 sym bit = Some b /\ partialBitObs pe2 sym bit = Some b) /\
     exists pos bi,
       WriteTarget (a, v) (Build_LeafAddr (InstanceSlot sym) pos) bi /\
       laneCoordinate d (Build_LeafAddr (InstanceSlot sym) pos) bi = Some (Z.of_N bit)) \/
    (partialBitObs pe1 sym bit = partialBitObs e1 sym bit /\
     partialBitObs pe2 sym bit = partialBitObs e2 sym bit).
Proof.
  intros Env1 Env2 Wtf St1 St2 sym bit.
  destruct a as [l k|l b u|l bs]; cbn [store] in St1, St2.
  - apply next_done in St1 as [x1 [Hchk1 [= <-]]].
    apply next_done in St2 as [x2 [Hchk2 [= <-]]].
    apply checked_done in Hchk1 as [<- Vf].
    apply checked_done in Hchk2 as [<- _].
    destruct (lane_slot_dec k (InstanceSlot sym)) as [->|Hne].
    + cbn [WriteTargetsFit] in Wtf.
      destruct (slotLayout_declared_static d W owner sym l Wtf) as [declW [[TdW _] ShW]].
      pose proof (proj2 (conforms_exact l v) Vf) as Cv.
      pose proof (linearWidth_conforms_eq l v Cv) as Hlw.
      destruct (N.lt_ge_cases bit (sizeOf l)) as [Hlt|Hge].
      * left. split.
        -- exists (N.testbit (linearValue v) bit).
           unfold partialBitObs, bindFull. rewrite !bindPartial_data, !lookup_bind, !maskAt_bind_same.
           rewrite Hlw. rewrite (proj2 (N.ltb_lt bit (sizeOf l)) Hlt).
           unfold fullMask. rewrite (valueWidth_conforms l v Cv), (N.ones_spec_low (sizeOf l) bit Hlt).
           auto.
        -- destruct (laneOffset_exists_for_bit l bit Hlt) as [pos [bi Hlo]].
           exists pos, bi. split.
           ++ cbn [WriteTarget fst snd slot positions]. split; [reflexivity | exists (Z.of_N bit); exact Hlo].
           ++ unfold laneCoordinate. cbn [slot positions]. rewrite TdW, ShW. exact Hlo.
      * right.
        assert (Hobs : forall e,
          EnvFits d owner (partialData e) ->
          partialBitObs e sym bit = None).
        { intros e Env. unfold partialBitObs.
          destruct (lookup (partialData e) (InstanceSlot sym)) as [ve|] eqn:Fe; [|reflexivity].
          pose proof (envFits_slot_layout_unique d W owner (partialData e) sym ve declW l Env Fe TdW ShW) as Cve.
          rewrite (linearWidth_conforms_eq l ve Cve), (proj2 (N.ltb_ge bit (sizeOf l)) Hge). reflexivity. }
        assert (Hbf : forall e, partialBitObs (bindFull e (InstanceSlot sym) v) sym bit = None).
        { intro e. unfold partialBitObs, bindFull. rewrite bindPartial_data, lookup_bind, Hlw.
          rewrite (proj2 (N.ltb_ge bit (sizeOf l)) Hge). reflexivity. }
        rewrite !Hbf, (Hobs e1 Env1), (Hobs e2 Env2). auto.
    + right. unfold partialBitObs, bindFull.
      rewrite !bindPartial_data, !lookup_other, !maskAt_bind_other by exact Hne. auto.
  - apply next_done in St1 as [ws1 [Hp1 Hd1]].
    apply next_done in St2 as [ws2 [Hp2 Hd2]].
    assert (ws2 = ws1) by congruence. subst ws2.
    destruct (deposit_partialBitObs d W owner ws1 e1 e2 pe1 pe2 Env1 Env2
      (Wtf ws1 Hp1) Hd1 Hd2 sym bit)
      as [[Hob [w [InW [pos [bi [Hcov Hcoord]]]]]] | Hkeep].
    + left. split; [exact Hob|]. exists pos, bi.
      split; [cbn [WriteTarget fst snd]; exists ws1, w; exact (conj Hp1 (conj InW Hcov)) | exact Hcoord].
    + right. exact Hkeep.
  - apply next_done in St1 as [ws1 [Hp1 Hd1]].
    apply next_done in St2 as [ws2 [Hp2 Hd2]].
    assert (ws2 = ws1) by congruence. subst ws2.
    destruct (deposit_partialBitObs d W owner ws1 e1 e2 pe1 pe2 Env1 Env2
      (Wtf ws1 Hp1) Hd1 Hd2 sym bit)
      as [[Hob [w [InW [pos [bi [Hcov Hcoord]]]]]] | Hkeep].
    + left. split; [exact Hob|]. exists pos, bi.
      split; [cbn [WriteTarget fst snd]; exists ws1, w; exact (conj Hp1 (conj InW Hcov)) | exact Hcoord].
    + right. exact Hkeep.
Qed.

Lemma commitWrites_partialBitObs d (W : WF d) owner ws :
  forall e1 e2 pe1 pe2,
    EnvFits d owner (partialData e1) ->
    EnvFits d owner (partialData e2) ->
    (forall a v, In (a, v) ws -> WriteTargetsFit d owner a v) ->
    commitWrites d e1 ws = Done pe1 ->
    commitWrites d e2 ws = Done pe2 ->
    forall sym bit,
      ((exists b, partialBitObs pe1 sym bit = Some b /\ partialBitObs pe2 sym bit = Some b) /\
       exists a v pos bi,
         In (a, v) ws /\
         WriteTarget (a, v) (Build_LeafAddr (InstanceSlot sym) pos) bi /\
         laneCoordinate d (Build_LeafAddr (InstanceSlot sym) pos) bi = Some (Z.of_N bit)) \/
      (partialBitObs pe1 sym bit = partialBitObs e1 sym bit /\
       partialBitObs pe2 sym bit = partialBitObs e2 sym bit).
Proof.
  induction ws as [|[a v] rest IH]; intros e1 e2 pe1 pe2 Env1 Env2 Wtf C1 C2 sym bit;
    cbn [commitWrites] in C1, C2.
  - injection C1 as <-. injection C2 as <-. right. auto.
  - apply next_done in C1 as [mid1 [St1 Cr1]].
    apply next_done in C2 as [mid2 [St2 Cr2]].
    pose proof (store_preserves_envFits d owner e1 a v mid1 Env1 (Wtf a v (or_introl eq_refl)) St1) as Emid1.
    pose proof (store_preserves_envFits d owner e2 a v mid2 Env2 (Wtf a v (or_introl eq_refl)) St2) as Emid2.
    destruct (IH mid1 mid2 pe1 pe2 Emid1 Emid2
      (fun b x H => Wtf b x (or_intror H)) Cr1 Cr2 sym bit)
      as [[Hob [a0 [v0 [pos [bi [InR [Hwt Hc]]]]]]] | [Eq1 Eq2]].
    + left. split; [exact Hob | exists a0, v0, pos, bi; exact (conj (or_intror InR) (conj Hwt Hc))].
    + destruct (store_partialBitObs d W owner e1 e2 a v mid1 mid2 Env1 Env2
        (Wtf a v (or_introl eq_refl)) St1 St2 sym bit)
        as [[[b [Ob1 Ob2]] [pos [bi [Hwt Hc]]]] | [K1 K2]].
      * left. split; [exists b; rewrite Eq1, Eq2; auto | exists a, v, pos, bi; exact (conj (or_introl eq_refl) (conj Hwt Hc))].
      * right. rewrite Eq1, Eq2, K1, K2. auto.
Qed.

(* EventState-level transfer for applyWriteEvent, applyEffectEvent, applyWritesAtPath *)

Lemma updateAt_save_exists path (f : Env) s n :
  descend path s = Some n ->
  exists s', updateAt path (fun node => Done (save node f)) s = Done s'.
Proof.
  revert s. induction path as [|j rest IH]; intros s D; cbn [descend updateAt] in D |- *.
  - eauto.
  - destruct (child s j) as [sub|] eqn:Cj; [|discriminate].
    destruct (IH sub D) as [sub' Hsub'].
    cbn [require next]. rewrite Hsub'. cbn [next]. eauto.
Qed.

Lemma partialBitObs_of_fullInstanceMasks e sym bit :
  FullInstanceMasks e ->
  partialBitObs e sym bit = slotBitObs (partialData e) sym bit.
Proof.
  intro Fm. unfold partialBitObs, slotBitObs.
  destruct (lookup (partialData e) (InstanceSlot sym)) as [v|] eqn:Lk; [|reflexivity].
  destruct (N.ltb bit (linearWidth v)) eqn:Lt; [|reflexivity].
  apply N.ltb_lt in Lt.
  rewrite (Fm sym v bit Lk ltac:(rewrite valueWidth_eq_linearWidth; exact Lt)).
  reflexivity.
Qed.

Lemma depositOne_preserves_fullInstanceMasks d (W : WF d) owner e w pe l_w :
  EnvFits d owner (partialData e) ->
  FullInstanceMasks e ->
  AllDeclaredAt d owner (partialData e) ->
  SlotLayout d owner (slot (leaf (region w))) l_w ->
  depositOne d e w = Done pe ->
  FullInstanceMasks pe.
Proof.
  intros Env Fm Decl SLw D.
  exact (proj1 (proj2 (depositOne_changed_lane d W owner e w pe l_w Env Fm Decl SLw D))).
Qed.

Lemma deposit_preserves_fullInstanceMasks d (W : WF d) owner ws :
  forall e pe,
    EnvFits d owner (partialData e) ->
    FullInstanceMasks e ->
    AllDeclaredAt d owner (partialData e) ->
    (forall w, In w ws -> exists l_w, SlotLayout d owner (slot (leaf (region w))) l_w) ->
    deposit d e ws = Done pe ->
    FullInstanceMasks pe.
Proof.
  intros e pe Env Fm Decl Hsl D.
  exact (proj1 (proj2 (deposit_changed_lane d W owner ws e pe Env Fm Decl Hsl D))).
Qed.

Lemma store_preserves_fullInstanceMasks d (W : WF d) owner e a v pe :
  EnvFits d owner (partialData e) ->
  FullInstanceMasks e ->
  AllDeclaredAt d owner (partialData e) ->
  WriteTargetsFit d owner a v ->
  store d e a v = Done pe ->
  FullInstanceMasks pe.
Proof.
  intros Env Fm Decl Wtf St.
  destruct a as [l k|l b u|l bs]; cbn [store] in St.
  - apply next_done in St as [x [Hchk [= <-]]].
    intros sym val b Lk Hb. unfold bindFull in Lk |- *. rewrite bindPartial_data in Lk.
    destruct (lane_slot_dec k (InstanceSlot sym)) as [->|Ne].
    + rewrite lookup_bind in Lk. injection Lk as <-.
      rewrite maskAt_bind_same. unfold fullMask. exact (N.ones_spec_low _ b Hb).
    + rewrite lookup_other in Lk by exact Ne.
      rewrite maskAt_bind_other by exact Ne. exact (Fm sym val b Lk Hb).
  - apply next_done in St as [ws [Hp Hd]].
    exact (deposit_preserves_fullInstanceMasks d W owner ws e pe Env Fm Decl (Wtf ws Hp) Hd).
  - apply next_done in St as [ws [Hp Hd]].
    exact (deposit_preserves_fullInstanceMasks d W owner ws e pe Env Fm Decl (Wtf ws Hp) Hd).
Qed.

Lemma commitWrites_preserves_fullInstanceMasks d (W : WF d) owner ws :
  forall e pe,
    EnvFits d owner (partialData e) ->
    FullInstanceMasks e ->
    AllDeclaredAt d owner (partialData e) ->
    (forall a v, In (a, v) ws -> WriteTargetsFit d owner a v) ->
    commitWrites d e ws = Done pe ->
    FullInstanceMasks pe.
Proof.
  induction ws as [|[a v] rest IH]; intros e pe Env Fm Decl Wtf C; cbn [commitWrites] in C.
  - injection C as <-. exact Fm.
  - apply next_done in C as [mid [St Cr]].
    assert (Em : EnvFits d owner (partialData mid))
      by exact (store_preserves_envFits d owner e a v mid Env (Wtf a v (or_introl eq_refl)) St).
    assert (Fm' : FullInstanceMasks mid)
      by exact (store_preserves_fullInstanceMasks d W owner e a v mid Env Fm Decl
                  (Wtf a v (or_introl eq_refl)) St).
    assert (Dm : AllDeclaredAt d owner (partialData mid)).
    { intros sym decl l Hds Sh. destruct (Decl sym decl l Hds Sh) as [x Fx].
      exact (store_preserves_present d e a v mid (InstanceSlot sym) x St Fx). }
    exact (IH mid pe Em Fm' Dm (fun b x H => Wtf b x (or_intror H)) Cr).
Qed.

Lemma applyWriteEvent_transfer d (W : WF d) s1 s2 w s1' :
  EventStateFit d s1 ->
  EventStateFit d s2 ->
  AllDeclaredPresent d s1 ->
  AllDeclaredPresent d s2 ->
  (forall owner, PathOwner d (write_path w) owner ->
    WriteTargetsFit d owner (write_address w) (write_value w)) ->
  applyWriteEvent d s1 w = Done s1' ->
  exists s2',
    applyWriteEvent d s2 w = Done s2' /\
    forall q sym bit,
      ((q = write_path w /\
        exists b,
          laneObservation (fullOf s1') q (symbolKey sym) bit = Some b /\
          laneObservation (fullOf s2') q (symbolKey sym) bit = Some b) /\
       exists pos bi,
         WriteTarget (write_address w, write_value w) (Build_LeafAddr (InstanceSlot sym) pos) bi /\
         laneCoordinate d (Build_LeafAddr (InstanceSlot sym) pos) bi = Some (Z.of_N bit)) \/
      (laneObservation (fullOf s1') q (symbolKey sym) bit =
       laneObservation (fullOf s1) q (symbolKey sym) bit /\
       laneObservation (fullOf s2') q (symbolKey sym) bit =
       laneObservation (fullOf s2) q (symbolKey sym) bit).
Proof.
  intros Fit1 Fit2 Decl1 Decl2 Wtf H1.
  pose proof (eventStateFit_sameSkeleton d s1 s2 Fit1 Fit2) as Sk12.
  unfold applyWriteEvent in H1.
  destruct (descend (write_path w) s1) as [n1|] eqn:D1; cbn [require next] in H1; [|discriminate].
  destruct (store d (fullEnv (enter n1)) (write_address w) (write_value w)) as [aft1| | | |] eqn:St1;
    cbn [next] in H1; try discriminate.
  destruct (proj1 (Sk12 (write_path w)) (ex_intro _ n1 D1)) as [n2 D2].
  destruct (eventStateFit_descend_owner d s1 (write_path w) n1 Fit1 D1) as [o1 [Po1 Env1]].
  destruct (eventStateFit_descend_owner d s2 (write_path w) n2 Fit2 D2) as [o2 [Po2 Env2]].
  assert (o2 = o1) by exact (pathOwner_det d (write_path w) o2 o1 Po2 Po1). subst o2.
  assert (LocEq : forall i,
    lookup (partialData (fullEnv (enter n1))) (LocalSlot i) =
    lookup (partialData (fullEnv (enter n2))) (LocalSlot i) /\
    maskAt (fullEnv (enter n1)) (LocalSlot i) =
    maskAt (fullEnv (enter n2)) (LocalSlot i)).
  { intro i.
    assert (L1 : lookup (partialData (fullEnv (enter n1))) (LocalSlot i) = None)
      by (cbn; apply PositiveMap.gempty).
    assert (L2 : lookup (partialData (fullEnv (enter n2))) (LocalSlot i) = None)
      by (cbn; apply PositiveMap.gempty).
    rewrite L1, L2, (absent_data_unknown _ _ L1), (absent_data_unknown _ _ L2). auto. }
  destruct (store_transfer_success d W o1 (fullEnv (enter n1)) (fullEnv (enter n2))
    (write_address w) (write_value w) aft1 Env1 Env2
    (allDeclaredAt_enter d s1 (write_path w) o1 n1 Decl1 Po1 D1)
    (allDeclaredAt_enter d s2 (write_path w) o1 n2 Decl2 Po2 D2)
    LocEq (Wtf o1 Po1) St1) as [aft2 [St2 _]].
  destruct (updateAt_save_exists (write_path w) (partialData aft2) s2 n2 D2) as [s2' U2].
  assert (H2 : applyWriteEvent d s2 w = Done s2').
  { unfold applyWriteEvent. rewrite D2. cbn [require next]. rewrite St2. cbn [next]. exact U2. }
  exists s2'. split; [exact H2|].
  intros q sym bit.
  destruct (list_eq_dec instance_id_eq_dec q (write_path w)) as [->|Ne].
  - destruct (updateAt_descend_same (write_path w) (fun n => save n (partialData aft1))
      s1 n1 s1' H1 D1) as [n1' [<- D1']].
    destruct (updateAt_descend_same (write_path w) (fun n => save n (partialData aft2))
      s2 n2 s2' U2 D2) as [n2' [<- D2']].
    rewrite (slotBitObs_enter s1 (write_path w) n1 sym bit D1),
            (slotBitObs_enter s1' (write_path w) _ sym bit D1'),
            (slotBitObs_enter s2 (write_path w) n2 sym bit D2),
            (slotBitObs_enter s2' (write_path w) _ sym bit D2'),
            !slotBitObs_enter_save.
    pose proof (store_preserves_fullInstanceMasks d W o1 (fullEnv (enter n1))
      (write_address w) (write_value w) aft1 Env1 (fullInstanceMasks_fullEnv _)
      (allDeclaredAt_enter d s1 (write_path w) o1 n1 Decl1 Po1 D1) (Wtf o1 Po1) St1) as Fm1.
    pose proof (store_preserves_fullInstanceMasks d W o1 (fullEnv (enter n2))
      (write_address w) (write_value w) aft2 Env2 (fullInstanceMasks_fullEnv _)
      (allDeclaredAt_enter d s2 (write_path w) o1 n2 Decl2 Po2 D2) (Wtf o1 Po1) St2) as Fm2.
    rewrite <- (partialBitObs_fullEnv (enter n1)), <- (partialBitObs_fullEnv (enter n2)),
            <- (partialBitObs_of_fullInstanceMasks aft1 sym bit Fm1),
            <- (partialBitObs_of_fullInstanceMasks aft2 sym bit Fm2).
    destruct (store_partialBitObs d W o1 (fullEnv (enter n1)) (fullEnv (enter n2))
      (write_address w) (write_value w) aft1 aft2 Env1 Env2 (Wtf o1 Po1) St1 St2 sym bit)
      as [[Hob Hwt] | Hkeep].
    + left. exact (conj (conj eq_refl Hob) Hwt).
    + right. exact Hkeep.
  - right.
    assert (H1full : applyWriteEvent d s1 w = Done s1').
    { unfold applyWriteEvent. rewrite D1. cbn [require next]. rewrite St1. cbn [next]. exact H1. }
    pose proof (applyWriteEvent_skeleton d s1 w s1' H1full) as Sk1.
    pose proof (applyWriteEvent_skeleton d s2 w s2' H2) as Sk2.
    rewrite !laneObservation_fullOf_lookup. unfold lookupEventValue. split.
    + destruct (descend q s1) as [m1|] eqn:Dm1; destruct (descend q s1') as [m1'|] eqn:Dm1';
        try reflexivity;
        try (exfalso; destruct (proj1 (Sk1 q) (ex_intro _ m1 Dm1)); congruence);
        try (exfalso; destruct (proj2 (Sk1 q) (ex_intro _ m1' Dm1')); congruence).
      rewrite (applyWriteEvent_other_vars d s1 w s1' q m1 m1' H1full Ne Dm1 Dm1'). reflexivity.
    + destruct (descend q s2) as [m2|] eqn:Dm2; destruct (descend q s2') as [m2'|] eqn:Dm2';
        try reflexivity;
        try (exfalso; destruct (proj1 (Sk2 q) (ex_intro _ m2 Dm2)); congruence);
        try (exfalso; destruct (proj2 (Sk2 q) (ex_intro _ m2' Dm2')); congruence).
      rewrite (applyWriteEvent_other_vars d s2 w s2' q m2 m2' H2 Ne Dm2 Dm2'). reflexivity.
Qed.

Lemma applyEffectEvent_transfer d (W : WF d) eff :
  forall s1 s2 s1',
    EventStateFit d s1 ->
    EventStateFit d s2 ->
    AllDeclaredPresent d s1 ->
    AllDeclaredPresent d s2 ->
    (forall w owner, In w eff -> PathOwner d (write_path w) owner ->
      WriteTargetsFit d owner (write_address w) (write_value w)) ->
    applyEffectEvent d s1 eff = Done s1' ->
    exists s2',
      applyEffectEvent d s2 eff = Done s2' /\
      forall q sym bit,
        ((exists b,
            laneObservation (fullOf s1') q (symbolKey sym) bit = Some b /\
            laneObservation (fullOf s2') q (symbolKey sym) bit = Some b) /\
         exists w pos bi,
           In w eff /\
           q = write_path w /\
           WriteTarget (write_address w, write_value w) (Build_LeafAddr (InstanceSlot sym) pos) bi /\
           laneCoordinate d (Build_LeafAddr (InstanceSlot sym) pos) bi = Some (Z.of_N bit)) \/
        (laneObservation (fullOf s1') q (symbolKey sym) bit =
         laneObservation (fullOf s1) q (symbolKey sym) bit /\
         laneObservation (fullOf s2') q (symbolKey sym) bit =
         laneObservation (fullOf s2) q (symbolKey sym) bit).
Proof.
  induction eff as [|w rest IH]; intros s1 s2 s1' Fit1 Fit2 Decl1 Decl2 Wtf H1;
    cbn [applyEffectEvent] in H1.
  - injection H1 as <-. exists s2. split; [reflexivity | intros; right; auto].
  - apply next_done in H1 as [m1 [Hw1 Hr1]].
    destruct (applyWriteEvent_transfer d W s1 s2 w m1 Fit1 Fit2 Decl1 Decl2
      (fun o Ho => Wtf w o (or_introl eq_refl) Ho) Hw1) as [m2 [Hw2 HtrW]].
    pose proof (applyWriteEvent_preserves_fit d s1 w m1 Fit1
      (fun o Ho => Wtf w o (or_introl eq_refl) Ho) Hw1) as Fm1.
    pose proof (applyWriteEvent_preserves_fit d s2 w m2 Fit2
      (fun o Ho => Wtf w o (or_introl eq_refl) Ho) Hw2) as Fm2.
    pose proof (applyWriteEvent_preserves_allDeclared d s1 w m1 Decl1 Hw1) as Dm1.
    pose proof (applyWriteEvent_preserves_allDeclared d s2 w m2 Decl2 Hw2) as Dm2.
    destruct (IH m1 m2 s1' Fm1 Fm2 Dm1 Dm2 (fun u o Hu Ho => Wtf u o (or_intror Hu) Ho) Hr1)
      as [s2' [Hr2 HtrR]].
    exists s2'. split; [cbn [applyEffectEvent]; rewrite Hw2; exact Hr2|].
    intros q sym bit.
    destruct (HtrR q sym bit) as [[Hob [u [pos [bi [InU [Hq [Hwt Hc]]]]]]] | [Eq1 Eq2]].
    + left. split; [exact Hob | exists u, pos, bi; exact (conj (or_intror InU) (conj Hq (conj Hwt Hc)))].
    + destruct (HtrW q sym bit) as [[[Hq Hob] [pos [bi [Hwt Hc]]]] | [K1 K2]].
      * left. rewrite Eq1, Eq2. split; [exact Hob | exists w, pos, bi; exact (conj (or_introl eq_refl) (conj Hq (conj Hwt Hc)))].
      * right. rewrite Eq1, Eq2, K1, K2. auto.
Qed.

Lemma store_same_keys d (W : WF d) owner e a v pe :
  AllDeclaredAt d owner (partialData e) ->
  WriteTargetsFit d owner a v ->
  store d e a v = Done pe ->
  forall k,
    PositiveMap.find k (own (partialData e)) = None <->
    PositiveMap.find k (own (partialData pe)) = None.
Proof.
  intros Decl Wtf St k.
  split.
  - intro Hnone.
    destruct (PositiveMap.find k (own (partialData pe))) as [v'|] eqn:Fpe; [|reflexivity].
    exfalso.
    assert (HdepOne : forall e0 w e1,
      AllDeclaredAt d owner (partialData e0) ->
      (exists l_w, SlotLayout d owner (slot (leaf (region w))) l_w) ->
      depositOne d e0 w = Done e1 ->
      forall j, PositiveMap.find j (own (partialData e0)) = None ->
                PositiveMap.find j (own (partialData e1)) = None).
    { clear -W. intros e0 w e1 Decl0 [l_w SLw] D j Hj.
      apply depositOne_lane_exact in D as (st & _ & off & _ & v0 & A & _ & _ & _ & _ & _ & Ee1).
      cbn zeta in Ee1. subst e1.
      destruct (slot (leaf (region w))) as [symW|symW] eqn:Hsl.
      - destruct (slotLayout_declared_static d W owner symW l_w SLw) as [declW [HdsW ShW]].
        destruct (Decl0 symW declW l_w HdsW ShW) as [u Lu].
        assert (Hst : st = e0) by (unfold allocateSlot in A; rewrite Lu in A; congruence).
        subst st.
        destruct (Pos.eq_dec (symbolKey symW) j) as [Heq|Hne].
        + subst j. change (PositiveMap.find (symbolKey symW) (own (partialData e0)) = Some u) in Lu.
          congruence.
        + rewrite bindPartial_data. cbn [own bind].
          rewrite PositiveMap.gso by congruence. exact Hj.
      - assert (HownSt : own (partialData st) = own (partialData e0)).
        { unfold allocateSlot in A.
          destruct (lookup (partialData e0) (LocalSlot symW)); cbn [next] in A; [injection A as <-; reflexivity|].
          destruct (table_lookup _ _ _); cbn [require next] in A; [|discriminate].
          destruct (shapeOf _ _); cbn [require next] in A; [|discriminate].
          injection A as <-. reflexivity. }
        rewrite bindPartial_data. cbn [own bind]. rewrite HownSt. exact Hj. }
    assert (Hdep : forall ws e0 e1,
      AllDeclaredAt d owner (partialData e0) ->
      (forall w, In w ws -> exists l_w, SlotLayout d owner (slot (leaf (region w))) l_w) ->
      deposit d e0 ws = Done e1 ->
      forall j, PositiveMap.find j (own (partialData e0)) = None ->
                PositiveMap.find j (own (partialData e1)) = None).
    { clear -HdepOne. induction ws as [|w rest IH]; intros e0 e1 Decl0 Hsl D j Hj; cbn [deposit] in D.
      - injection D as <-. exact Hj.
      - apply next_done in D as [mid [Dw Dr]].
        assert (Dmid : AllDeclaredAt d owner (partialData mid))
          by exact (depositOne_preserves_allDeclaredAt d owner e0 w mid Decl0 Dw).
        exact (IH mid e1 Dmid (fun u Hu => Hsl u (or_intror Hu)) Dr j
          (HdepOne e0 w mid Decl0 (Hsl w (or_introl eq_refl)) Dw j Hj)). }
    destruct a as [l sl|l b u|l bs]; cbn [store] in St.
    + apply next_done in St as [x [_ [= <-]]].
      destruct sl as [symW|symW].
      * cbn [WriteTargetsFit] in Wtf.
        destruct (slotLayout_declared_static d W owner symW l Wtf) as [declW [HdsW ShW]].
        destruct (Decl symW declW l HdsW ShW) as [u Lu].
        unfold bindFull in Fpe. rewrite bindPartial_data in Fpe. cbn [own bind] in Fpe.
        destruct (Pos.eq_dec (symbolKey symW) k) as [Heq|Hne].
        -- subst k. change (PositiveMap.find (symbolKey symW) (own (partialData e)) = Some u) in Lu.
           congruence.
        -- rewrite PositiveMap.gso in Fpe by congruence. congruence.
      * unfold bindFull in Fpe. rewrite bindPartial_data in Fpe. cbn [own bind] in Fpe. congruence.
    + apply next_done in St as [ws [Hp Hd]].
      pose proof (Hdep ws e pe Decl (Wtf ws Hp) Hd k Hnone). congruence.
    + apply next_done in St as [ws [Hp Hd]].
      pose proof (Hdep ws e pe Decl (Wtf ws Hp) Hd k Hnone). congruence.
  - intro Hnone.
    destruct (PositiveMap.find k (own (partialData e))) as [v0|] eqn:Fe; [|reflexivity].
    exfalso.
    assert (Lk : lookup (partialData e) (InstanceSlot (symbolOfKey k)) = Some v0)
      by (cbn [lookup]; now rewrite symbolOfKey_inverse).
    destruct (store_preserves_present d e a v pe (InstanceSlot (symbolOfKey k)) v0 St Lk) as [v1 F1].
    cbn [lookup] in F1. rewrite symbolOfKey_inverse in F1. congruence.
Qed.

Lemma applyWriteEvent_same_keys d (W : WF d) s w s' :
  EventStateFit d s ->
  AllDeclaredPresent d s ->
  (forall owner, PathOwner d (write_path w) owner ->
    WriteTargetsFit d owner (write_address w) (write_value w)) ->
  applyWriteEvent d s w = Done s' ->
  forall path n1 n2 k,
    descend path s = Some n1 ->
    descend path s' = Some n2 ->
    PositiveMap.find k (variables n1) = None <->
    PositiveMap.find k (variables n2) = None.
Proof.
  intros Fit Decl Wtf Happ path n1 n2 k D1 D2.
  destruct (list_eq_dec instance_id_eq_dec path (write_path w)) as [->|Ne].
  - unfold applyWriteEvent in Happ. rewrite D1 in Happ. cbn [require next] in Happ.
    destruct (store d (fullEnv (enter n1)) (write_address w) (write_value w))
      as [aft| | | |] eqn:St; cbn [next] in Happ; try discriminate.
    destruct (updateAt_descend_same (write_path w) (fun n => save n (partialData aft))
      s n1 s' Happ D1) as [out [<- Dout]].
    rewrite D2 in Dout. injection Dout as ->.
    destruct (eventStateFit_descend_owner d s (write_path w) n1 Fit D1) as [owner [Po _]].
    destruct n1. cbn [save variables].
    exact (store_same_keys d W owner (fullEnv (enter _)) (write_address w) (write_value w) aft
      (allDeclaredAt_enter d s (write_path w) owner _ Decl Po D1) (Wtf owner Po) St k).
  - rewrite (applyWriteEvent_other_vars d s w s' path n1 n2 Happ Ne D1 D2). tauto.
Qed.

Lemma applyEffectEvent_same_keys d (W : WF d) eff :
  forall s s',
    EventStateFit d s ->
    AllDeclaredPresent d s ->
    (forall w owner, In w eff -> PathOwner d (write_path w) owner ->
      WriteTargetsFit d owner (write_address w) (write_value w)) ->
    applyEffectEvent d s eff = Done s' ->
    forall path n1 n2 k,
      descend path s = Some n1 ->
      descend path s' = Some n2 ->
      PositiveMap.find k (variables n1) = None <->
      PositiveMap.find k (variables n2) = None.
Proof.
  induction eff as [|w rest IH]; intros s s' Fit Decl Wtf Happ path n1 n2 k D1 D2;
    cbn [applyEffectEvent] in Happ.
  - injection Happ as <-. rewrite D1 in D2. injection D2 as <-. tauto.
  - apply next_done in Happ as [mid [Hw Hr]].
    pose proof (applyWriteEvent_skeleton d s w mid Hw) as Sk.
    destruct (proj1 (Sk path) (ex_intro _ n1 D1)) as [nm Dm].
    pose proof (applyWriteEvent_same_keys d W s w mid Fit Decl
      (fun o Ho => Wtf w o (or_introl eq_refl) Ho) Hw path n1 nm k D1 Dm) as H1.
    pose proof (IH mid s'
      (applyWriteEvent_preserves_fit d s w mid Fit (fun o Ho => Wtf w o (or_introl eq_refl) Ho) Hw)
      (applyWriteEvent_preserves_allDeclared d s w mid Decl Hw)
      (fun u o Hu Ho => Wtf u o (or_intror Hu) Ho) Hr path nm n2 k Dm D2) as H2.
    tauto.
Qed.

Lemma commitWrites_same_keys d (W : WF d) owner ws :
  forall e pe,
    AllDeclaredAt d owner (partialData e) ->
    (forall a v, In (a, v) ws -> WriteTargetsFit d owner a v) ->
    commitWrites d e ws = Done pe ->
    forall k,
      PositiveMap.find k (own (partialData e)) = None <->
      PositiveMap.find k (own (partialData pe)) = None.
Proof.
  induction ws as [|[a v] rest IH]; intros e pe Decl Wtf C k; cbn [commitWrites] in C.
  - injection C as <-. tauto.
  - apply next_done in C as [mid [St Cr]].
    pose proof (store_same_keys d W owner e a v mid Decl (Wtf a v (or_introl eq_refl)) St k) as H1.
    assert (Dmid : AllDeclaredAt d owner (partialData mid)).
    { intros sym decl l Hds Sh. destruct (Decl sym decl l Hds Sh) as [x Fx].
      exact (store_preserves_present d e a v mid (InstanceSlot sym) x St Fx). }
    pose proof (IH mid pe Dmid (fun b x H => Wtf b x (or_intror H)) Cr k) as H2.
    tauto.
Qed.

Lemma applyWritesAtPath_same_keys d (W : WF d) path0 s ws s' :
  EventStateFit d s ->
  AllDeclaredPresent d s ->
  (forall owner a v, PathOwner d path0 owner -> In (a, v) ws -> WriteTargetsFit d owner a v) ->
  applyWritesAtPath d path0 s ws = Done s' ->
  forall path n1 n2 k,
    descend path s = Some n1 ->
    descend path s' = Some n2 ->
    PositiveMap.find k (variables n1) = None <->
    PositiveMap.find k (variables n2) = None.
Proof.
  intros Fit Decl Wtf Happ path n1 n2 k D1 D2.
  destruct (list_eq_dec instance_id_eq_dec path path0) as [->|Ne].
  - unfold applyWritesAtPath in Happ. rewrite D1 in Happ. cbn [require next] in Happ.
    destruct (commitWrites d (fullEnv (enter n1)) ws) as [aft| | | |] eqn:Cm;
      cbn [next] in Happ; try discriminate.
    destruct (updateAt_descend_same path0 (fun n => save n (partialData aft)) s n1 s' Happ D1)
      as [out [<- Dout]].
    rewrite D2 in Dout. injection Dout as ->.
    destruct (eventStateFit_descend_owner d s path0 n1 Fit D1) as [owner [Po _]].
    destruct n1. cbn [save variables].
    exact (commitWrites_same_keys d W owner ws (fullEnv (enter _)) aft
      (allDeclaredAt_enter d s path0 owner _ Decl Po D1)
      (fun a v H => Wtf owner a v Po H) Cm k).
  - rewrite (applyWritesAtPath_other_vars d path0 s ws s' path n1 n2 Happ Ne D1 D2). tauto.
Qed.

(* General transfer of deposit/store success across arbitrary well-typed partial environments *)

Lemma slotLayout_env_conforms d (W : WF d) owner e k l_k v :
  EnvFits d owner e ->
  lookup e k = Some v ->
  SlotLayout d owner k l_k ->
  conforms l_k v = true.
Proof.
  intros Env Lk SL.
  destruct (Env k v Lk) as [l0 [SL0 Vf0]].
  destruct SL as [s1 [d1 [Td1 [So1 [h1 L1]]]]].
  destruct SL0 as [s0 [d0 [Td0 [So0 [h0 L0]]]]].
  pose proof (slotOf_slotSymbol owner s1 d1 k So1) as Hs1.
  pose proof (slotOf_slotSymbol owner s0 d0 k So0) as Hs0.
  assert (s0 = s1) by congruence. subst s0.
  assert (d0 = d1) by congruence. subst d0.
  destruct W as [[TU [FU _]] _].
  assert (l0 = l_k) by exact (layout_unique d TU FU _ _ _ _ _ L0 L1). subst l0.
  exact (proj2 (conforms_exact l_k v) Vf0).
Qed.

Lemma depositOne_transfer_any d (W : WF d) owner e1 e2 w pe1 l_w :
  EnvFits d owner (partialData e1) ->
  EnvFits d owner (partialData e2) ->
  SlotLayout d owner (slot (leaf (region w))) l_w ->
  depositOne d e1 w = Done pe1 ->
  exists pe2, depositOne d e2 w = Done pe2.
Proof.
  intros Env1 Env2 SLw D1.
  set (k := slot (leaf (region w))) in *.
  apply depositOne_lane_exact in D1 as (st1 & old1 & off1 & raw1 & v1 & A1 & O1 & P1 & Dep1 & Vr1 & _ & _).
  assert (EnvSt1 : EnvFits d owner (partialData st1))
    by exact (allocateSlot_preserves_envFits d owner e1 k st1 l_w Env1 SLw A1).
  assert (C1 : conforms l_w old1 = true)
    by exact (slotLayout_env_conforms d W owner (partialData st1) k l_w old1 EnvSt1 O1 SLw).
  assert (Halloc2 : exists st2 old2,
    allocateSlot d e2 k = Done st2 /\
    lookup (partialData st2) k = Some old2 /\
    conforms l_w old2 = true).
  { unfold allocateSlot.
    destruct (lookup (partialData e2) k) as [u2|] eqn:Lu2.
    - exists e2, u2. split; [reflexivity | split; [exact Lu2|]].
      exact (slotLayout_env_conforms d W owner (partialData e2) k l_w u2 Env2 Lu2 SLw).
    - destruct SLw as [s1 [d1 [Td1 [So1 At1]]]].
      pose proof (slotOf_slotSymbol owner s1 d1 k So1) as Hs1.
      rewrite Hs1, Td1. cbn [require next].
      rewrite (shape_complete d (symbol_type d1) l_w W At1). cbn [require next].
      eexists _, (zeroValue l_w). split; [reflexivity | split].
      + rewrite bindPartial_data, lookup_bind. reflexivity.
      + exact (zeroValue_conforms l_w). }
  destruct Halloc2 as [st2 [old2 [A2 [O2 C2]]]].
  pose proof (sameShape_of_conforms l_w old1 old2 C1 C2) as Hsh.
  pose proof (proj1 (deposited _ _ _) Dep1) as (x1 & Lx1 & Wlen & Bnds & Usub & Rwl1).
  unfold readLeaf in Lx1. rewrite O1 in Lx1.
  destruct (sameShape_leafAt (positions (leaf (region w))) old1 old2 x1 Hsh Lx1) as [x2 [Lx2 Hwx]].
  unfold writeLeaf in Rwl1. rewrite O1 in Rwl1.
  destruct (replaceLeaf (positions (leaf (region w)))
    (insertBits x1 (startBit (region w)) (payload w)) old1) as [nw1|] eqn:Rnw1;
    cbn [option_map] in Rwl1; [|discriminate].
  assert (HinsW : szWidth (insertBits x1 (startBit (region w)) (payload w)) =
                  szWidth (insertBits x2 (startBit (region w)) (payload w))) by exact Hwx.
  destruct (sameShape_replaceLeaf (positions (leaf (region w))) _ _ old1 old2 nw1 Hsh HinsW Rnw1)
    as [nw2 Rnw2].
  assert (P2 : pathOffset (positions (leaf (region w))) old2 = Some off1)
    by (rewrite <- (sameShape_pathOffset _ old1 old2 Hsh); exact P1).
  assert (Dep2 : Prepare.depositOne (partialData st2) w = Done (bind (partialData st2) k nw2)).
  { unfold Prepare.depositOne, readLeaf, writeLeaf.
    fold k. rewrite O2, Lx2. cbn [fetch next].
    rewrite <- Hwx.
    rewrite (proj2 (Pos.eqb_eq _ _) Wlen), (proj2 (Z.leb_le _ _) Bnds), (proj2 (Z.leb_le _ _) Usub).
    cbn [andb]. rewrite Rnw2. reflexivity. }
  unfold depositOne. fold k. rewrite A2. cbn [next]. rewrite O2. cbn [fetch next].
  rewrite P2. cbn [require next]. rewrite Dep2. cbn [next].
  rewrite lookup_bind. cbn [fetch next]. eauto.
Qed.

Lemma deposit_transfer_any d (W : WF d) owner ws :
  forall e1 e2 pe1,
    EnvFits d owner (partialData e1) ->
    EnvFits d owner (partialData e2) ->
    (forall w, In w ws -> exists l_w, SlotLayout d owner (slot (leaf (region w))) l_w) ->
    deposit d e1 ws = Done pe1 ->
    exists pe2, deposit d e2 ws = Done pe2.
Proof.
  induction ws as [|w rest IH]; intros e1 e2 pe1 Env1 Env2 Hsl D1; cbn [deposit] in D1.
  - injection D1 as <-. exists e2. reflexivity.
  - apply next_done in D1 as [mid1 [Dw1 Drest1]].
    destruct (Hsl w (or_introl eq_refl)) as [l_w SLw].
    destruct (depositOne_transfer_any d W owner e1 e2 w mid1 l_w Env1 Env2 SLw Dw1) as [mid2 Dw2].
    assert (Em1 : EnvFits d owner (partialData mid1))
      by exact (depositOne_preserves_envFits d owner e1 w mid1 Env1 (ex_intro _ l_w SLw) Dw1).
    assert (Em2 : EnvFits d owner (partialData mid2))
      by exact (depositOne_preserves_envFits d owner e2 w mid2 Env2 (ex_intro _ l_w SLw) Dw2).
    destruct (IH mid1 mid2 pe1 Em1 Em2 (fun u Hu => Hsl u (or_intror Hu)) Drest1) as [pe2 Drest2].
    exists pe2. cbn [deposit]. rewrite Dw2. exact Drest2.
Qed.

Lemma store_transfer_any d (W : WF d) owner e1 e2 a v pe1 :
  EnvFits d owner (partialData e1) ->
  EnvFits d owner (partialData e2) ->
  WriteTargetsFit d owner a v ->
  store d e1 a v = Done pe1 ->
  exists pe2, store d e2 a v = Done pe2.
Proof.
  intros Env1 Env2 Wtf St1.
  destruct a as [l k|l b u|l bs]; cbn [store] in St1 |- *.
  - apply next_done in St1 as [x [Hchk [= <-]]]. rewrite Hchk. cbn [next]. eauto.
  - apply next_done in St1 as [ws [Hp Hd]]. rewrite Hp. cbn [next].
    exact (deposit_transfer_any d W owner ws e1 e2 pe1 Env1 Env2 (Wtf ws Hp) Hd).
  - apply next_done in St1 as [ws [Hp Hd]]. rewrite Hp. cbn [next].
    exact (deposit_transfer_any d W owner ws e1 e2 pe1 Env1 Env2 (Wtf ws Hp) Hd).
Qed.

Lemma forgetPartial_preserves_envFits d owner e i :
  EnvFits d owner (partialData e) ->
  EnvFits d owner (partialData (forgetPartial e i)).
Proof.
  intros Env [s|s] v Lk; [exact (Env (InstanceSlot s) v Lk)|].
  cbn [forgetPartial partialData lookup forgetLocal locals] in Lk.
  destruct (Pos.eq_dec (symbolKey i) (symbolKey s)) as [Heq|Hne].
  - rewrite <- Heq, PositiveMap.grs in Lk. discriminate.
  - rewrite PositiveMap.gro in Lk by congruence. exact (Env (LocalSlot s) v Lk).
Qed.

Lemma evalDemand_valueFits d owner body e x v :
  evalDemand d owner body e x = Done v ->
  exists l, shapeOf d (exprType x) = Some l /\ ValueFits l v.
Proof.
  unfold evalDemand. intro H.
  apply next_done in H as [pv [Hp Hd]].
  apply demand_sound in Hd as [_ ->].
  destruct x; cbn [evalPartial] in Hp;
    apply next_done in Hp as [l [Hl Hp]]; apply require_done in Hl;
    apply next_done in Hp as [pv0 [_ Hp]];
    apply next_done in Hp as [x0 [Hchk [= <-]]];
    apply checked_done in Hchk as [_ Vf];
    exists l; exact (conj Hl Vf).
Qed.

Lemma wf_symbol_declared d (W : WF d) i s :
  table_lookup symbol_id_eq_dec i (symbol_table d) = Some s ->
  Declared d i s.
Proof.
  intro Td.
  destruct W as [_ [_ [_ [_ [_ [_ [Hdecl _]]]]]]].
  rewrite Forall_forall in Hdecl.
  exact (Hdecl (i, s) (lookup_in _ _ _ _ Td)).
Qed.

Lemma declareLocal_preserves_envFits d (W : WF d) owner run sc i init e after :
  LocalDecl d (InstanceOwner owner) sc i init ->
  EnvFits d owner (partialData e) ->
  declareLocal d owner run e i init = Done after ->
  EnvFits d owner (partialData after).
Proof.
  intros Hld Env Hdl. unfold declareLocal in Hdl.
  apply next_done in Hdl as [s [Ts Hdl]]. apply require_done in Ts.
  destruct (symbol_lifetime s) eqn:Hlt.
  - destruct init; [discriminate|]. injection Hdl as <-. exact Env.
  - destruct init as [x|].
    + apply next_done in Hdl as [v [Hev [= <-]]].
      destruct (evalDemand_valueFits d owner run _ x v Hev) as [l [Sh Vf]].
      destruct Hld as [s0 [InS0 [Hown [_ [_ [Hrole [_ [[h1 [h2 [l0 [Hl1 Hl2]]]] _]]]]]]]].
      pose proof (proj2 (lookup_spec symbol_id_eq_dec _ _ _ (proj1 (proj2 (proj2 (proj1 W))))) InS0) as Ts0.
      assert (s0 = s) by congruence. subst s0.
      assert (HroleLoc : value_role s = LocalAutomatic).
      { destruct Hrole as [Hmut|Hloc]; [|exact Hloc].
        pose proof (proj1 (proj2 (wf_symbol_declared d W i s Ts))) as Hst.
        unfold Storage in Hst. rewrite Hmut in Hst. destruct Hst as [_ [_ Hstat]]. congruence. }
      assert (Hslot : slotOf owner i s = Some (LocalSlot i)).
      { unfold slotOf. rewrite HroleLoc, Hown.
        destruct (instance_id_eq_dec owner owner); [reflexivity | contradiction]. }
      assert (HlEq : l0 = l).
      { pose proof (layoutOf_sound d _ _ _ Sh) as HlX.
        destruct W as [[TU [FU _]] _].
        exact (layout_unique d TU FU _ _ _ _ _ Hl2 HlX). }
      subst l0.
      apply (bind_fits d owner (partialData (forgetPartial e i)) (LocalSlot i) v l);
        [exact (forgetPartial_preserves_envFits d owner e i Env) | | exact Vf].
      exists i, s. split; [exact Ts | split; [exact Hslot | exists h1; exact Hl1]].
    + injection Hdl as <-. exact (forgetPartial_preserves_envFits d owner e i Env).
Qed.

Lemma visitPartial_preserves_envFits d (W : WF d) owner sc dims :
  forall ty j e mid,
    Dimensions d (InstanceOwner owner) sc ty dims ->
    EnvFits d owner (partialData e) ->
    visitPartial d dims j e = Some mid ->
    EnvFits d owner (partialData mid).
Proof.
  induction dims as [|dim rest IH]; intros ty j e mid Hdims Env Hv; cbn [visitPartial] in Hv.
  - injection Hv as <-. exact Env.
  - destruct Hdims as [_ [Hit [id [ty' [_ Hrest]]]]].
    assert (HdimsRest : exists ty_next, Dimensions d (InstanceOwner owner) sc ty_next rest).
    { destruct ty'; try contradiction; destruct Hrest as [_ Hr]; eauto. }
    destruct HdimsRest as [ty_next Hdr].
    destruct (iterator_symbol dim) as [i|] eqn:Hi.
    + destruct (table_lookup symbol_id_eq_dec i (symbol_table d)) as [s|] eqn:Ts; [|discriminate].
      destruct (packedAtb d (symbol_type s)) as [p|] eqn:Hp; [|discriminate].
      destruct Hit as [[s0 [InS0 [Hown _]]] [s1 [InS1 [Hrole _]]]].
      pose proof (proj2 (lookup_spec symbol_id_eq_dec _ _ _ (proj1 (proj2 (proj2 (proj1 W))))) InS0) as Ts0.
      pose proof (proj2 (lookup_spec symbol_id_eq_dec _ _ _ (proj1 (proj2 (proj2 (proj1 W))))) InS1) as Ts1.
      assert (s0 = s) by congruence. subst s0.
      assert (s1 = s) by congruence. subst s1.
      assert (Hslot : slotOf owner i s = Some (LocalSlot i)).
      { unfold slotOf. rewrite Hrole, Hown.
        destruct (instance_id_eq_dec owner owner); [reflexivity | contradiction]. }
      assert (SL : SlotLayout d owner (LocalSlot i) (Packed p)).
      { exists i, s. split; [exact Ts | split; [exact Hslot|]].
        pose proof (packedAtb_sound d (symbol_type s) p Hp) as [h0 Hl0].
        exists h0. exact Hl0. }
      assert (Env1 : EnvFits d owner (partialData (bindFull e (LocalSlot i)
        (VBits (number (packed_width p) (indexAt (foreach_range dim) (j / visits rest))))))).
      { apply (bind_fits d owner (partialData e) (LocalSlot i)
          (VBits (number (packed_width p) (indexAt (foreach_range dim) (j / visits rest)))) (Packed p));
          [exact Env | exact SL | reflexivity]. }
      exact (IH ty_next (j mod visits rest)%N _ mid Hdr Env1 Hv).
    + exact (IH ty_next j e mid Hdr Env Hv).
Qed.

Lemma runStmtPartial_envFits_and_stores d (W : WF d) owner h :
  forall s scope e ex bs ns,
    WFStmt d (InstanceOwner owner) scope s ->
    EnvFits d owner (partialData e) ->
    runStmtPartial d owner h s e = Done (ex, (bs, ns)) ->
    (match ex with PFellThrough e' => EnvFits d owner (partialData e') | PReturned _ => True end) /\
    Forall (fun w => exists e0 pe0, EnvFits d owner (partialData e0) /\ store d e0 (fst w) (snd w) = Done pe0) bs.
Proof.
  induction h as [|n IH]; intros s scope e ex bs ns Hwf Env Hrun; [discriminate|].
  assert (Hfollowed : forall (a b : Command) e0 ex0 bs0 ns0,
    EnvFits d owner (partialData e0) ->
    (forall ex1 bs1 ns1,
      EnvFits d owner (partialData e0) ->
      a e0 = Done (ex1, (bs1, ns1)) ->
      (match ex1 with PFellThrough m => EnvFits d owner (partialData m) | PReturned _ => True end) /\
      Forall (fun w => exists ea pea, EnvFits d owner (partialData ea) /\ store d ea (fst w) (snd w) = Done pea) bs1) ->
    (forall m1 bs1 ns1 ex2 bs2 ns2,
      EnvFits d owner (partialData m1) ->
      a e0 = Done (PFellThrough m1, (bs1, ns1)) ->
      b m1 = Done (ex2, (bs2, ns2)) ->
      (match ex2 with PFellThrough m => EnvFits d owner (partialData m) | PReturned _ => True end) /\
      Forall (fun w => exists eb peb, EnvFits d owner (partialData eb) /\ store d eb (fst w) (snd w) = Done peb) bs2) ->
    followedBy a b e0 = Done (ex0, (bs0, ns0)) ->
    (match ex0 with PFellThrough m => EnvFits d owner (partialData m) | PReturned _ => True end) /\
    Forall (fun w => exists ec pec, EnvFits d owner (partialData ec) /\ store d ec (fst w) (snd w) = Done pec) bs0).
  { intros a b e0 ex0 bs0 ns0 Env0 Ha Hb Hf. unfold followedBy in Hf.
    apply next_done in Hf as [[ex1 [bs1 ns1]] [Ra Hf]]. cbn [fst snd] in Hf.
    destruct ex1 as [v1|m1].
    - injection Hf as <- <- <-. exact (Ha _ _ _ Env0 Ra).
    - apply next_done in Hf as [[ex2 [bs2 ns2]] [Rb [= <- <- <-]]].
      destruct (Ha _ _ _ Env0 Ra) as [Em1 Fb1].
      destruct (Hb m1 bs1 ns1 ex2 bs2 ns2 Em1 Ra Rb) as [Em2 Fb2].
      split; [exact Em2 | apply Forall_app; auto]. }
  assert (Hseq : forall xs sc hdr e0 ex0 bs0 ns0,
    WFSeq d (InstanceOwner owner) sc hdr xs ->
    EnvFits d owner (partialData e0) ->
    runSeq (runStmtPartial d owner n) xs e0 = Done (ex0, (bs0, ns0)) ->
    (match ex0 with PFellThrough m => EnvFits d owner (partialData m) | PReturned _ => True end) /\
    Forall (fun w => exists ec pec, EnvFits d owner (partialData ec) /\ store d ec (fst w) (snd w) = Done pec) bs0).
  { induction xs as [|hd tl IHxs]; intros sc hdr e0 ex0 bs0 ns0 Wxs Env0 Rxs; cbn [runSeq skip] in Rxs.
    - injection Rxs as <- <- <-. split; [exact Env0 | constructor].
    - destruct Wxs as [_ [Whd Wtl]].
      eapply Hfollowed; [exact Env0 | | | exact Rxs].
      + intros ex1 bs1 ns1 E0 Rhd. exact (IH hd sc e0 ex1 bs1 ns1 Whd E0 Rhd).
      + intros m1 bs1 ns1 ex2 bs2 ns2 Em1 _ Rtl. exact (IHxs sc hdr m1 ex2 bs2 ns2 Wtl Em1 Rtl). }
  assert (Hiter : forall (test : Probe) (body : Command) k j e0 ex0 bs0 ns0,
    (forall j0 cur st, EnvFits d owner (partialData cur) -> test j0 cur = Done (Some st) -> EnvFits d owner (partialData st)) ->
    (forall st ex1 bs1 ns1,
      EnvFits d owner (partialData st) ->
      body st = Done (ex1, (bs1, ns1)) ->
      (match ex1 with PFellThrough m => EnvFits d owner (partialData m) | PReturned _ => True end) /\
      Forall (fun w => exists eb peb, EnvFits d owner (partialData eb) /\ store d eb (fst w) (snd w) = Done peb) bs1) ->
    EnvFits d owner (partialData e0) ->
    iterate test body k j e0 = Done (ex0, (bs0, ns0)) ->
    (match ex0 with PFellThrough m => EnvFits d owner (partialData m) | PReturned _ => True end) /\
    Forall (fun w => exists ec pec, EnvFits d owner (partialData ec) /\ store d ec (fst w) (snd w) = Done pec) bs0).
  { intros test body k. induction k as [|k' IHk]; intros j e0 ex0 bs0 ns0 Htest Hbody Env0 R; cbn [iterate] in R;
      apply next_done in R as [[st|] [Ht R]]; cbn [skip] in R; try discriminate.
    - injection R as <- <- <-. split; [exact Env0 | constructor].
    - pose proof (Htest j e0 st Env0 Ht) as Est.
      eapply Hfollowed; [exact Est | | | exact R].
      + intros ex1 bs1 ns1 Est' Rb. exact (Hbody st ex1 bs1 ns1 Est' Rb).
      + intros m1 bs1 ns1 ex2 bs2 ns2 Em1 _ Rrec. exact (IHk (N.succ j) m1 ex2 bs2 ns2 Htest Hbody Em1 Rrec).
    - injection R as <- <- <-. split; [exact Env0 | constructor]. }
  assert (Hbranch : forall sel q cs sc e0 ex0 bs0 ns0,
    Forall (fun ts => WFStmt d (InstanceOwner owner) sc (snd ts)) (fst cs) ->
    (match snd cs with Some z => WFStmt d (InstanceOwner owner) sc z | None => True end) ->
    EnvFits d owner (partialData e0) ->
    branch d owner (statementBody (runStmtPartial d owner n)) (runStmtPartial d owner n) sel q cs e0 = Done (ex0, (bs0, ns0)) ->
    (match ex0 with PFellThrough m => EnvFits d owner (partialData m) | PReturned _ => True end) /\
    Forall (fun w => exists ec pec, EnvFits d owner (partialData ec) /\ store d ec (fst w) (snd w) = Done pec) bs0).
  { intros sel q cs sc e0 ex0 bs0 ns0 Harms Hfb Env0 Rb. unfold branch in Rb.
    apply next_done in Rb as [[ch|] [Hch Rb]]; cbn [skip] in Rb.
    - assert (Hmem : snd cs = Some ch \/ exists t, In (t, ch) (fst cs)).
      { clear -Hch.
        assert (K : forall xs fb found,
          choosePartial d owner (statementBody (runStmtPartial d owner n)) e0 sel q xs fb found = Done (Some ch) ->
          found = Some ch \/ fb = Some ch \/ exists t, In (t, ch) xs).
        { induction xs as [|[t0 s0] rest IHc]; intros fb found H; cbn [choosePartial] in H.
          - destruct found; [left; congruence|]. destruct fb; [right; left; congruence|].
            destruct (totalChoice q); discriminate.
          - apply next_done in H as [b [_ H]].
            destruct b.
            + destruct (exclusive q).
              * destruct found; [discriminate|].
                destruct (IHc fb (Some s0) H) as [E|[E|[t' It]]];
                  [injection E as <-; right; right; exists t0; now left
                  |right; left; exact E
                  |right; right; exists t'; now right].
              * injection H as <-. right; right. exists t0. now left.
            + destruct (IHc fb found H) as [E|[E|[t' It]]];
                [left; exact E | right; left; exact E | right; right; exists t'; now right]. }
        destruct (K (fst cs) (snd cs) None Hch) as [Bad|Rest]; [discriminate | exact Rest]. }
      destruct Hmem as [HfbEq | [t InT]].
      + rewrite HfbEq in Hfb. exact (IH ch sc e0 ex0 bs0 ns0 Hfb Env0 Rb).
      + rewrite Forall_forall in Harms. exact (IH ch sc e0 ex0 bs0 ns0 (Harms (t, ch) InT) Env0 Rb).
    - injection Rb as <- <- <-. split; [exact Env0 | constructor]. }
  destruct s as [ann | ann sc nm xs | ann sym init | a | ann target op form conv
    | ann q x yes no | ann mode q x arms
    | ann sc init stop steps loop | ann sc arr dims loop | ann x loop | ann value];
    cbn [WFStmt] in Hwf; cbn [runStmtPartial execute] in Hrun.
  - cbn [skip] in Hrun. injection Hrun as <- <- <-. split; [exact Env | constructor].
  - destruct Hwf as [_ Wxs]. exact (Hseq xs sc None e ex bs ns Wxs Env Hrun).
  - apply next_done in Hrun as [m [Hdl [= <- <- <-]]].
    split; [exact (declareLocal_preserves_envFits d W owner _ scope sym init e m Hwf Env Hdl) | constructor].
  - destruct Hwf as [_ [_ [l [Htgt _]]]].
    destruct (rhsFormb a); [|discriminate].
    unfold issueWrite in Hrun.
    apply next_done in Hrun as [[addr val] [Hcap Hrun]].
    cbn [capturePartialWrite] in Hcap.
    apply next_done in Hcap as [a0 [Hr Hcap]].
    apply next_done in Hcap as [v0 [_ [= <- <-]]].
    pose proof (resolved_writeTargetsFit d W owner _ e (assignment_target a) l a0 v0 Htgt Hr) as Wtf.
    destruct (assignment_kind a).
    + apply next_done in Hrun as [aft [Hst [= <- <- <-]]].
      split; [exact (store_preserves_envFits d owner e a0 v0 aft Env Wtf Hst)|].
      destruct (sharedAddress a0); [constructor; [exists e, aft; exact (conj Env Hst) | constructor] | constructor].
    + injection Hrun as <- <- <-. split; [exact Env | constructor].
  - destruct Hwf as [_ [_ [_ [_ [_ [_ [l [Htgt _]]]]]]]].
    unfold issueWrite in Hrun.
    apply next_done in Hrun as [[addr val] [Hcap Hrun]].
    cbn [capturePartialWrite] in Hcap.
    apply next_done in Hcap as [a0 [Hr Hcap]].
    apply next_done in Hcap as [v0 [_ [= <- <-]]].
    pose proof (resolved_writeTargetsFit d W owner _ e target l a0 v0 Htgt Hr) as Wtf.
    apply next_done in Hrun as [aft [Hst [= <- <- <-]]].
    split; [exact (store_preserves_envFits d owner e a0 v0 aft Env Wtf Hst)|].
    destruct (sharedAddress a0); [constructor; [exists e, aft; exact (conj Env Hst) | constructor] | constructor].
  - destruct Hwf as [_ [Hyes Hno]].
    destruct (branches_wf d (InstanceOwner owner) scope x yes no Hyes Hno) as [Ha Hf].
    exact (Hbranch None q (branches x yes no) scope e ex bs ns Ha Hf Env Hrun).
  - destruct Hwf as [_ Warms].
    apply next_done in Hrun as [v [_ Hrun]].
    apply next_done in Hrun as [bits [_ Hrun]].
    destruct (cases_wf d (InstanceOwner owner) scope arms Warms) as [Ha Hf].
    exact (Hbranch (Some (mode, bits)) q (cases arms) scope e ex bs ns Ha Hf Env Hrun).
  - destruct Hwf as [_ [Winit [_ [Wsteps Wloop]]]].
    eapply Hfollowed; [exact Env | | | exact Hrun].
    + intros ex1 bs1 ns1 E0 Ri. exact (Hseq init sc (Some true) e ex1 bs1 ns1 Winit E0 Ri).
    + intros m1 bs1 ns1 ex2 bs2 ns2 Em1 _ Rl.
      eapply Hiter; [| | exact Em1 | exact Rl].
      * intros j0 cur st Ecur Hft. unfold forTest in Hft.
        destruct stop as [sx|]; [|injection Hft as <-; exact Ecur].
        apply next_done in Hft as [v [_ Hft]].
        apply next_done in Hft as [bits [_ Hft]].
        destruct (nonzero bits); [injection Hft as <-; exact Ecur | discriminate].
      * intros st ex3 bs3 ns3 Est Rb.
        eapply Hfollowed; [exact Est | | | exact Rb].
        -- intros ex4 bs4 ns4 Est' Rloop. exact (IH loop sc st ex4 bs4 ns4 Wloop Est' Rloop).
        -- intros m4 bs4 ns4 ex5 bs5 ns5 Em4 _ Rst. exact (Hseq steps sc (Some false) m4 ex5 bs5 ns5 Wsteps Em4 Rst).
  - destruct Hwf as [_ [_ [_ [Hdims Wloop]]]].
    eapply Hiter; [| | exact Env | exact Hrun].
    + intros j0 cur st Ecur Het. unfold eachTest in Het.
      destruct (N.ltb j0 (visits dims)); [|discriminate].
      apply next_done in Het as [mid [Hv [= <-]]]. apply require_done in Hv.
      exact (visitPartial_preserves_envFits d W owner sc dims (exprType arr) j0 cur mid Hdims Ecur Hv).
    + intros st ex1 bs1 ns1 Est Rloop. exact (IH loop sc st ex1 bs1 ns1 Wloop Est Rloop).
  - destruct Hwf as [_ Wloop].
    apply next_done in Hrun as [v [_ Hrun]].
    apply next_done in Hrun as [cnt [_ Hrun]].
    eapply Hiter; [| | exact Env | exact Hrun].
    + intros j0 cur st Ecur Hrt. unfold repeatTest in Hrt.
      destruct (N.ltb j0 (Z.to_N cnt)); [injection Hrt as <-; exact Ecur | discriminate].
    + intros st ex1 bs1 ns1 Est Rloop. exact (IH loop scope st ex1 bs1 ns1 Wloop Est Rloop).
  - destruct value; cbn [ReturnOK] in Hwf; contradiction.
Qed.

Lemma treeFits_selected_descend d root path owner m :
  TreeFits d root m ->
  Selected d root path owner ->
  exists n, descend path m = Some n.
Proof.
  intros Fit Hsel. revert m Fit.
  induction Hsel as [i | i occ j rest k Ei Hj Hsel' IH]; intros m Fit; cbn [descend].
  - eauto.
  - inversion Fit as [e0 Ee0 _ Hch Hsub]; subst.
    assert (e0 = occ) by congruence. subst e0.
    destruct (proj1 (Hch j) Hj) as [sub Csub].
    rewrite Csub. exact (IH sub (Hsub j sub Csub)).
Qed.

Theorem runDriver_applyEffectEvent_done d clocks h drv s eff :
  StaticValid d ->
  EventStateFit d s ->
  AllDeclaredPresent d s ->
  In drv (enumerateDrivers d clocks (fun _ => false)) ->
  runDriver d clocks emptyComb h drv (fullOf s) = Done eff ->
  exists s', applyEffectEvent d s eff = Done s'.
Proof.
  intros Valid Fit _ InDrv Hrun.
  pose proof (proj1 Valid) as W.
  pose proof (enumerateDrivers_static_origin d Valid clocks (fun _ => false) drv InDrv) as Orig.
  unfold runDriver in Hrun.
  apply next_done in Hrun as [env [Hpn Hrun]].
  rewrite partialNode_fullOf in Hpn.
  destruct (descend (driver_path drv) s) as [n|] eqn:Dn; [|discriminate].
  injection Hpn as <-.
  destruct (driver_body drv) as [own c|id|parent child id binding|parent child id binding|parent child] eqn:Hbody;
    cbn [StaticDriverOrigin] in Orig.
  - (* ContinuousDriver *)
    apply next_done in Hrun as [a [_ Hrun]].
    apply next_done in Hrun as [v [_ Hrun]].
    apply next_done in Hrun as [ign [Hst [= <-]]].
    destruct (updateAt_save_exists (driver_path drv) (partialData ign) s n Dn) as [s' Hu].
    exists s'. cbn [applyEffectEvent]. unfold applyWriteEvent. cbn [scoped write_path write_address write_value].
    rewrite Dn. cbn [require next]. rewrite Hst. cbn [next]. rewrite Hu. reflexivity.
  - (* ProcessDriver *)
    destruct Orig as [p [InProc [Hown _]]].
    pose proof (proj2 (lookup_spec process_id_eq_dec (process_table d) id p
      (origin_process_unique d Valid)) InProc) as Tp.
    rewrite Tp in Hrun. cbn [require next] in Hrun.
    unfold processEffect in Hrun.
    apply next_done in Hrun as [[[aft bs] ns] [Hact Heff]].
    destruct ns; [|discriminate]. injection Heff as <-.
    destruct (eventStateFit_descend_owner d s (driver_path drv) n Fit Dn) as [o0 [Po0 Env0]].
    pose proof (pathOwner_last d (driver_path drv) o0 Po0) as Hl0.
    assert (HoEq : o0 = process_owner p) by congruence. rewrite HoEq in Po0, Env0.
    apply activation_checked_log_footprints in Hact as [Hact _].
    pose proof (activate_writeTargetsFit d W id h p (fullEnv (enter n)) aft bs [] InProc Hact) as [Hwtf _].
    unfold activate in Hact.
    apply next_done in Hact as [[[v|a] [bs0 ns0]] [Hstmt Hres]]; cbn [fst snd] in Hres; [discriminate|].
    injection Hres as <- -> ->.
    assert (EnvFresh : EnvFits d (process_owner p) (partialData (freshPartial (fullEnv (enter n)))))
      by exact (fresh_fits d (process_owner p) (enter n) Env0).
    destruct (runStmtPartial_envFits_and_stores d W (process_owner p) h (process_body p)
      (process_scope p) (freshPartial (fullEnv (enter n))) (PFellThrough a) bs []
      (wf_process_stmt d id p W InProc) EnvFresh Hstmt) as [_ Hstores].
    clear Hstmt EnvFresh Env0 n Dn.
    revert s Fit.
    induction bs as [|[aw vw] rest IH]; intros cur FitCur; cbn [map applyEffectEvent].
    + exists cur. reflexivity.
    + inversion Hwtf as [|? ? Wtf1 WtfRest]; subst.
      inversion Hstores as [|? ? [e0 [pe0 [Env0 St0]]] StRest]; subst.
      cbn [fst snd] in Wtf1, St0.
      destruct (treeFits_selected_descend d (rootInstance d) (driver_path drv) (process_owner p) cur FitCur Po0)
        as [nc Dnc].
      destruct (eventStateFit_descend_owner d cur (driver_path drv) nc FitCur Dnc) as [oc [Poc Envc]].
      assert (oc = process_owner p) by exact (pathOwner_det d (driver_path drv) oc (process_owner p) Poc Po0).
      subst oc.
      destruct (store_transfer_any d W (process_owner p) e0 (fullEnv (enter nc)) aw vw pe0 Env0 Envc Wtf1 St0)
        as [aft1 St1].
      destruct (updateAt_save_exists (driver_path drv) (partialData aft1) cur nc Dnc) as [mid Hu].
      assert (Hw1 : applyWriteEvent d cur (scoped (driver_path drv) aw vw) = Done mid).
      { unfold applyWriteEvent. cbn [scoped write_path write_address write_value].
        rewrite Dnc. cbn [require next]. rewrite St1. cbn [next]. exact Hu. }
      assert (FitMid : EventStateFit d mid).
      { apply (applyWriteEvent_preserves_fit d cur (scoped (driver_path drv) aw vw) mid FitCur); [|exact Hw1].
        intros o1 Po1. cbn [scoped write_path write_address write_value] in Po1 |- *.
        assert (o1 = process_owner p) by exact (pathOwner_det d (driver_path drv) o1 (process_owner p) Po1 Po0).
        subst o1. exact Wtf1. }
      destruct (IH WtfRest StRest mid FitMid) as [s' Hs'].
      exists s'. cbn [fst snd]. rewrite Hw1. exact Hs'.
  - (* InputDriver *)
    destruct Orig as [_ [_ [sub [a_assoc [p_orig [Esub [Hpar _]]]]]]].
    apply next_done in Hrun as [p [_ Hrun]].
    apply next_done in Hrun as [l [_ Hrun]].
    apply next_done in Hrun as [val [_ Hrun]].
    apply next_done in Hrun as [v [Hchk [= <-]]].
    apply checked_done in Hchk as [_ Vf].
    destruct (eventStateFit_descend_owner d s (driver_path drv) n Fit Dn) as [o0 [Po0 _]].
    pose proof (pathOwner_last d (driver_path drv) o0 Po0) as Hl0.
    assert (Hch : exists eo, entry d o0 = Some eo /\ In child (selected_children eo)).
    { assert (Uinst : UniqueKeys (instance_table d)) by (unfold WF, WFTables in W; tauto).
      destruct W as [_ [_ [[_ [_ [Hinsts _]]] _]]].
      rewrite Forall_forall in Hinsts.
      destruct (Hinsts (child, sub) (lookup_in _ _ _ _ Esub)) as [_ [HparOk _]].
      cbn [fst snd] in HparOk. rewrite Hpar in HparOk.
      destruct HparOk as [eo [InEo Hmem]].
      exists eo. split; [|exact Hmem].
      rewrite <- Hl0. exact (proj2 (lookup_spec instance_id_eq_dec _ _ _ Uinst) InEo). }
    destruct Hch as [eo [Eeo Hch]].
    assert (HselChild : Selected d (rootInstance d) (driver_path drv ++ [child]) child).
    { exact (selected_app d (rootInstance d) (driver_path drv) o0
        [child] child Po0 (Below d o0 eo child [] child Eeo Hch (Here d child))). }
    destruct (treeFits_selected_descend d (rootInstance d) (driver_path drv ++ [child]) child s Fit HselChild)
      as [nsub Dsub].
    assert (Hchkv : checked l v = Done v) by exact (proj2 (checked_done l v v) (conj eq_refl Vf)).
    destruct (updateAt_save_exists (driver_path drv ++ [child])
      (partialData (bindFull (fullEnv (enter nsub)) (InstanceSlot (port_internal p)) v)) s nsub Dsub)
      as [s' Hu].
    exists s'. cbn [applyEffectEvent]. unfold applyWriteEvent. cbn [scoped write_path write_address write_value store].
    rewrite Dsub. cbn [require next]. rewrite Hchkv. cbn [next]. rewrite Hu. reflexivity.
  - (* OutputDriver *)
    apply next_done in Hrun as [p [_ Hrun]].
    apply next_done in Hrun as [sub [_ Hrun]].
    apply next_done in Hrun as [val [_ Hrun]].
    apply next_done in Hrun as [w [Hcap [= <-]]].
    destruct w as [[a v]|].
    + destruct binding as [| |tgt ctxOut| |]; cbn [captureOutput] in Hcap; try discriminate.
      apply next_done in Hcap as [a0 [_ Hcap]].
      apply next_done in Hcap as [v0 [_ Hcap]].
      apply next_done in Hcap as [ign [Hst [= <- <-]]].
      destruct (updateAt_save_exists (driver_path drv) (partialData ign) s n Dn) as [s' Hu].
      exists s'. cbn [applyEffectEvent]. unfold applyWriteEvent. cbn [scoped write_path write_address write_value].
      rewrite Dn. cbn [require next]. rewrite Hst. cbn [next]. rewrite Hu. reflexivity.
    + exists s. reflexivity.
  - (* ExternalDriver *)
    destruct Orig as [_ [Hext _]]. discriminate.
Qed.

Lemma eventStateEq_of_bitObs d (W : WF d) s1 s2 :
  EventStateFit d s1 ->
  EventStateFit d s2 ->
  (forall path n1 n2 k,
    descend path s1 = Some n1 -> descend path s2 = Some n2 ->
    PositiveMap.find k (variables n1) = None <-> PositiveMap.find k (variables n2) = None) ->
  (forall path sym bit,
    laneObservation (fullOf s1) path (symbolKey sym) bit =
    laneObservation (fullOf s2) path (symbolKey sym) bit) ->
  EventStateEq s1 s2.
Proof.
  intros Fit1 Fit2 SameDom SameObs.
  split; [exact (eventStateFit_sameSkeleton d s1 s2 Fit1 Fit2)|].
  intros path n1 n2 k D1 D2.
  destruct (PositiveMap.find k (variables n1)) as [v1|] eqn:F1;
  destruct (PositiveMap.find k (variables n2)) as [v2|] eqn:F2;
    try reflexivity;
    try (exfalso; pose proof (proj1 (SameDom path n1 n2 k D1 D2) F1); congruence);
    try (exfalso; pose proof (proj2 (SameDom path n1 n2 k D1 D2) F2); congruence).
  f_equal.
  destruct (eventStateFit_descend_owner d s1 path n1 Fit1 D1) as [o1 [Po1 Env1]].
  destruct (eventStateFit_descend_owner d s2 path n2 Fit2 D2) as [o2 [Po2 Env2]].
  assert (o2 = o1) by exact (pathOwner_det d path o2 o1 Po2 Po1). subst o2.
  destruct (Env1 (InstanceSlot (symbolOfKey k)) v1
    ltac:(cbn [lookup enter own]; now rewrite symbolOfKey_inverse, F1)) as [l1 [SL1 Vf1]].
  destruct (Env2 (InstanceSlot (symbolOfKey k)) v2
    ltac:(cbn [lookup enter own]; now rewrite symbolOfKey_inverse, F2)) as [l2 [SL2 Vf2]].
  destruct SL1 as [s_1 [d1 [Td1 [So1 [h1 H1]]]]].
  destruct SL2 as [s_2 [d2 [Td2 [So2 [h2 H2]]]]].
  pose proof (slotOf_instance_slot o1 s_1 d1 (symbolOfKey k) So1) as <-.
  pose proof (slotOf_instance_slot o1 s_2 d2 (symbolOfKey k) So2) as <-.
  assert (d2 = d1) by congruence. subst d2.
  destruct W as [[TU [FU _]] _].
  assert (l2 = l1) by exact (layout_unique d TU FU _ _ _ _ _ H2 H1). subst l2.
  pose proof (proj2 (conforms_exact l1 v1) Vf1) as C1.
  pose proof (proj2 (conforms_exact l1 v2) Vf2) as C2.
  apply (sameShape_eq_of_linear_bits v1 v2 (sameShape_of_conforms l1 v1 v2 C1 C2)).
  intros bit Bit.
  pose proof (SameObs path (symbolOfKey k) bit) as Hobs.
  rewrite symbolOfKey_inverse in Hobs.
  rewrite (laneObservation_fullOf_present s1 path k bit n1 v1 D1 F1
    ltac:(rewrite <- valueWidth_eq_linearWidth; exact Bit)) in Hobs.
  rewrite (laneObservation_fullOf_present s2 path k bit n2 v2 D2 F2
    ltac:(rewrite (linearWidth_conforms_eq l1 v2 C2), <- (valueWidth_conforms l1 v1 C1); exact Bit)) in Hobs.
  injection Hobs as Hobs. exact Hobs.
Qed.

(* Unconditional idempotence of applyEffectEvent! *)
Lemma applyEffectEvent_idempotent d (W : WF d) s eff s' :
  EventStateFit d s ->
  AllDeclaredPresent d s ->
  (forall w owner, In w eff -> PathOwner d (write_path w) owner ->
    WriteTargetsFit d owner (write_address w) (write_value w)) ->
  applyEffectEvent d s eff = Done s' ->
  exists s'', applyEffectEvent d s' eff = Done s'' /\ EventStateEq s' s''.
Proof.
  intros Fit Decl Wtf Happ.
  pose proof (applyEffectEvent_preserves_fit d s eff s' Fit Wtf Happ) as Fit'.
  pose proof (applyEffectEvent_preserves_allDeclared d s eff s' Decl Happ) as Decl'.
  destruct (applyEffectEvent_transfer d W eff s s' s' Fit Fit' Decl Decl' Wtf Happ)
    as [s'' [Happ' Htr]].
  exists s''. split; [exact Happ'|].
  pose proof (applyEffectEvent_preserves_fit d s' eff s'' Fit' Wtf Happ') as Fit''.
  apply (eventStateEq_of_bitObs d W s' s'' Fit' Fit'').
  - exact (applyEffectEvent_same_keys d W eff s' s'' Fit' Decl' Wtf Happ').
  - intros q sym bit.
    destruct (Htr q sym bit) as [[[b [Ob1 Ob2]] _] | [K1 K2]]; congruence.
Qed.

(* Disjointness between combinational drivers and edge processes *)
Theorem comb_edge_write_disjoint d clocks drv id p :
  StaticValid d ->
  In drv (enumerateDrivers d clocks (fun _ => false)) ->
  In (id, p) (edgeRows d) ->
  forall path q sym bit,
    DriverWriteLane d drv q sym bit ->
    ~ EdgeWriteLane d path p q sym bit.
Proof.
  intros Valid InDrv InEdge path q sym bit Hw [_ [sp_e [InSpE HcovE]]].
  pose proof (proj1 Valid) as W.
  assert (Hexcl : ExclusiveDrivers d) by (destruct Valid as [_ [_ [_ [_ [Ex _]]]]]; exact Ex).
  pose proof InEdge as InEdge'. unfold edgeRows in InEdge'.
  apply filter_In in InEdge' as [InProcE HedgeP]. cbn [snd] in HedgeP.
  assert (InDrvE : In (ProcRow id, bodyWrites d false p) (drivers d)).
  { unfold drivers. apply in_or_app. left. apply in_map_iff. exists (id, p). auto. }
  destruct (driver_write_entity_or_input d clocks drv q sym bit Valid InDrv Hw) as [E | I].
  - destruct E as [ent [sp1 [xs [InD [InS [Cov1 [_ Hent]]]]]]].
    pose proof (spanCoversLane_overlaps sp1 sp_e sym bit Cov1 HcovE) as Hov.
    assert (HneEnt : ent <> ProcRow id).
    { pose proof (enumerateDrivers_static_origin d Valid clocks (fun _ => false) drv InDrv) as Orig.
      destruct (driver_body drv) as [own c|id_c| | |]; try contradiction.
      - destruct Hent as [? [? [_ [_ ->]]]]. discriminate.
      - subst ent. intro Heq. injection Heq as ->.
        destruct Orig as [p_c [InProcC [_ HcombC]]].
        pose proof (proj2 (lookup_spec process_id_eq_dec _ _ _ (origin_process_unique d Valid)) InProcC) as Tc.
        pose proof (proj2 (lookup_spec process_id_eq_dec _ _ _ (origin_process_unique d Valid)) InProcE) as Te.
        assert (p_c = p) by congruence. subst p.
        rewrite (combProcess_edgeProcess_false p_c HcombC) in HedgeP. discriminate.
      - subst ent. discriminate. }
    exact (Hexcl ent (ProcRow id) xs (bodyWrites d false p) InD InDrvE HneEnt sp1 sp_e InS InSpE Hov).
  - destruct I as (_ & _ & _ & _ & _ & _ & _ & decl1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & InS1 & Hrole).
    destruct (comb_body_writable d id p sp_e W InProcE InSpE) as [decl2 [InS2 Hwr]].
    destruct HcovE as [HstE _]. rewrite HstE in InS2.
    pose proof (proj2 (lookup_spec symbol_id_eq_dec _ _ _ (proj1 (proj2 (proj2 (proj1 W))))) InS1) as T1.
    pose proof (proj2 (lookup_spec symbol_id_eq_dec _ _ _ (proj1 (proj2 (proj2 (proj1 W))))) InS2) as T2.
    assert (decl1 = decl2) by congruence. subst decl2.
    rewrite Hrole in Hwr. inversion Hwr.
Qed.

(* Write-target-to-DriverWriteLane helper for runDriver *)
Lemma runDriver_writeTarget_in_writeLane d clocks h drv s eff :
  StaticValid d ->
  In drv (enumerateDrivers d clocks (fun _ => false)) ->
  runDriver d clocks emptyComb h drv (fullOf s) = Done eff ->
  forall w sym pos bi bit,
    In w eff ->
    WriteTarget (write_address w, write_value w) (Build_LeafAddr (InstanceSlot sym) pos) bi ->
    laneCoordinate d (Build_LeafAddr (InstanceSlot sym) pos) bi = Some (Z.of_N bit) ->
    DriverWriteLane d drv (write_path w) sym bit.
Proof.
  intros Valid InDrv Hrun w sym pos bi bit InW Hwt Hcoord.
  pose proof (proj1 Valid) as W.
  pose proof (enumerateDrivers_static_origin d Valid clocks (fun _ => false) drv InDrv) as Orig.
  unfold runDriver in Hrun.
  apply next_done in Hrun as [env [_ Hrun]].
  destruct (driver_body drv) as [own c|id|parent child id binding|parent child id binding|parent child] eqn:Hbody;
    cbn [StaticDriverOrigin] in Orig.
  - destruct Orig as [-> [_ [[ltgt Htgt] _]]].
    unfold resolveTarget, runExpr in Hrun.
    apply next_done in Hrun as [a [Hr Hrun]].
    apply next_done in Hrun as [v [_ Hrun]].
    apply next_done in Hrun as [_ [_ [= <-]]].
    destruct InW as [<-|[]]. cbn [write_path write_address write_value] in Hwt |- *.
    destruct (masked_resolved_target_covered d W (last (driver_path drv) (rootInstance d))
      h env (continuous_target c) ltgt a v (Build_LeafAddr (InstanceSlot sym) pos) bi Htgt Hr Hwt)
      as [[i [decl [Hk _]]]|Cov]; [cbn [slot] in Hk; discriminate|].
    destruct (spanLane_to_laneInSpans d (writes d (continuous_target c)) sym pos bi bit Cov Hcoord)
      as [sp [InSp Hc]].
    unfold DriverWriteLane, DriverWriteSpans. rewrite Hbody.
    exists sp. split; [apply in_map; exact InSp | exact Hc].
  - destruct Orig as [p [InProc _]].
    pose proof (proj2 (lookup_spec process_id_eq_dec (process_table d) id p
      (origin_process_unique d Valid)) InProc) as Tp.
    rewrite Tp in Hrun. cbn [require next] in Hrun.
    unfold processEffect in Hrun.
    apply next_done in Hrun as [[[aft bs] ns] [Hact Heff]].
    destruct ns; [|discriminate]. injection Heff as <-.
    destruct (activation_checked_log_footprints d h p env aft bs [] Hact) as [_ [CovB _]].
    apply in_map_iff in InW as [[a v] [<- Hin]]. cbn [write_path write_address write_value] in Hwt |- *.
    destruct (CovB _ _ (ex_intro _ (a, v) (conj Hin Hwt))) as [sp [InSp Sl]].
    destruct (spanLane_to_laneInSpans d (bodyWrites d false p) sym pos bi bit
      (ex_intro _ sp (conj (bodyWrites_blocking_incl_all d p sp InSp) Sl)) Hcoord)
      as [sp0 [InSp0 Hc]].
    unfold DriverWriteLane, DriverWriteSpans. rewrite Hbody, Tp.
    exists sp0. split; [apply in_map; exact InSp0 | exact Hc].
  - destruct Orig as [-> [_ [sub [a [p [_ [_ [_ [_ [_ [Tp [_ [_ [HwfP _]]]]]]]]]]]]]].
    rewrite Tp in Hrun. cbn [require next] in Hrun.
    apply next_done in Hrun as [l [Hl Hrun]]. apply require_done in Hl.
    apply next_done in Hrun as [val [Hval Hrun]].
    apply next_done in Hrun as [v [_ [= <-]]].
    destruct InW as [<-|[]]. cbn [write_path write_address write_value] in Hwt |- *.
    destruct HwfP as [_ [decl [InSym [_ [_ [h1 [h2 [l' [AtP AtS]]]]]]]]].
    pose proof (proj2 (lookup_spec symbol_id_eq_dec (symbol_table d) (port_internal p) decl
      (proj1 (proj2 (proj2 (proj1 W))))) InSym) as Td.
    pose proof (shape_complete d (port_type p) l' W (ex_intro _ h1 AtP)) as ShP.
    pose proof (shape_complete d (symbol_type decl) l' W (ex_intro _ h2 AtS)) as ShS.
    assert (l' = l) by congruence. subst l'.
    pose proof (whole_root_target_covered d (port_internal p) decl l (port_type p) v _ bi
      Td ShS ShP Hwt) as Sl.
    destruct (spanLane_to_laneInSpans d [portSpan d p] sym pos bi bit
      (ex_intro _ (portSpan d p) (conj (or_introl eq_refl) Sl)) Hcoord) as [sp0 [[<-|[]] Hc]].
    unfold DriverWriteLane, DriverWriteSpans. rewrite Hbody, Tp.
    destruct binding; try discriminate;
      (exists (portSpan d p); split; [now left | exact Hc]).
  - destruct Orig as [-> [_ [sub [a [p [_ [_ [_ [_ [_ [Tp [_ [_ [_ [_ [_ HtgtEx]]]]]]]]]]]]]]]].
    rewrite Tp in Hrun. cbn [require next] in Hrun.
    apply next_done in Hrun as [subEnv [_ Hrun]].
    apply next_done in Hrun as [val [Hval Hrun]].
    apply next_done in Hrun as [wo [Hcap [= <-]]].
    destruct binding as [| |tgt ctxOut| |]; cbn [captureOutput] in Hcap;
      try discriminate; [|injection Hcap as <-; contradiction].
    destruct (HtgtEx tgt ctxOut eq_refl) as [ltgt Htgt].
    unfold resolveTarget in Hcap.
    apply next_done in Hcap as [addr [Hr Hcap]].
    apply next_done in Hcap as [vo [_ Hcap]].
    apply next_done in Hcap as [_ [_ [= <-]]].
    destruct InW as [<-|[]]. cbn [write_path write_address write_value] in Hwt |- *.
    destruct (masked_resolved_target_covered d W (last (driver_path drv) (rootInstance d))
      h env tgt ltgt addr vo (Build_LeafAddr (InstanceSlot sym) pos) bi Htgt Hr Hwt)
      as [[i [decl [Hk _]]]|Cov]; [cbn [slot] in Hk; discriminate|].
    destruct (spanLane_to_laneInSpans d (writes d tgt) sym pos bi bit Cov Hcoord) as [sp [InSp Hc]].
    unfold DriverWriteLane, DriverWriteSpans. rewrite Hbody.
    exists sp. split; [apply in_map; exact InSp | exact Hc].
  - destruct Orig as [_ [Hext _]]. discriminate.
Qed.

Lemma eventStateEq_same_obs s1 s2 q sym bit :
  EventStateEq s1 s2 ->
  laneObservation (fullOf s1) q (symbolKey sym) bit =
  laneObservation (fullOf s2) q (symbolKey sym) bit.
Proof.
  intros [Sk Eq]. rewrite !laneObservation_fullOf_lookup. unfold lookupEventValue.
  destruct (descend q s1) as [n1|] eqn:D1; destruct (descend q s2) as [n2|] eqn:D2;
    try reflexivity;
    try (exfalso; destruct (proj1 (Sk q) (ex_intro _ n1 D1)); congruence);
    try (exfalso; destruct (proj2 (Sk q) (ex_intro _ n2 D2)); congruence).
  rewrite (Eq q n1 n2 (symbolKey sym) D1 D2). reflexivity.
Qed.

(* Preservation of DriverConsistent under disjoint state changes *)
Lemma driverConsistent_of_disjoint_change d clocks h drv s1 s2 :
  StaticValid d ->
  In drv (enumerateDrivers d clocks (fun _ => false)) ->
  EventStateFit d s1 ->
  EventStateFit d s2 ->
  AllDeclaredPresent d s1 ->
  AllDeclaredPresent d s2 ->
  DriverConsistent d clocks h s1 drv ->
  (forall q sym bit, DriverReadLane d drv q sym bit -> ~ ChangedLane s1 s2 q sym bit) ->
  (forall q sym bit, DriverWriteLane d drv q sym bit -> ~ ChangedLane s1 s2 q sym bit) ->
  DriverConsistent d clocks h s2 drv.
Proof.
  intros Valid InDrv Fit1 Fit2 Decl1 Decl2 [eff [s1' [Hrun1 [Happ1 Heq1]]]] HnoR HnoW.
  pose proof (proj1 Valid) as W.
  pose proof (runDriver_read_locality d clocks h drv s1 s2 Valid InDrv Fit1 Fit2 HnoR) as Hloc.
  rewrite Hrun1 in Hloc. symmetry in Hloc.
  pose proof (runDriver_writeTargetsFit d clocks h drv s1 eff Valid InDrv Hrun1) as Wtf.
  destruct (applyEffectEvent_transfer d W eff s1 s2 s1' Fit1 Fit2 Decl1 Decl2 Wtf Happ1)
    as [s2' [Happ2 Htr]].
  exists eff, s2'. split; [exact Hloc | split; [exact Happ2|]].
  pose proof (applyEffectEvent_preserves_fit d s2 eff s2' Fit2 Wtf Happ2) as Fit2'.
  apply (eventStateEq_of_bitObs d W s2 s2' Fit2 Fit2').
  - exact (applyEffectEvent_same_keys d W eff s2 s2' Fit2 Decl2 Wtf Happ2).
  - intros q sym bit.
    destruct (Htr q sym bit) as [[[b [Ob1 Ob2]] [w [pos [bi [InW [Hq [Hwt Hc]]]]]]] | [_ K2]].
    + subst q.
      pose proof (runDriver_writeTarget_in_writeLane d clocks h drv s1 eff Valid InDrv Hrun1
        w sym pos bi bit InW Hwt Hc) as Hwl.
      pose proof (HnoW (write_path w) sym bit Hwl) as Hnch.
      unfold ChangedLane in Hnch.
      assert (Heq12 : laneObservation (fullOf s1) (write_path w) (symbolKey sym) bit =
                      laneObservation (fullOf s2) (write_path w) (symbolKey sym) bit).
      { destruct (option_eq_dec_local Bool.bool_dec
          (laneObservation (fullOf s1) (write_path w) (symbolKey sym) bit)
          (laneObservation (fullOf s2) (write_path w) (symbolKey sym) bit)); [assumption | contradiction]. }
      pose proof (eventStateEq_same_obs s1 s1' (write_path w) sym bit Heq1) as Heq1'.
      congruence.
    + symmetry. exact K2.
Qed.

(* ========================================================================= *)
(* 4. SchedulerInv Preservation and Frame Properties                         *)
(* ========================================================================= *)

Lemma execStep_preserves_fit d clocks h c c' :
  StaticValid d ->
  SchedulerInv d clocks h c ->
  ExecStep d clocks h c c' ->
  EventStateFit d (cfg_store c').
Proof.
  intros Valid (Fit & Decl & HcAct & HeAct & HnAct & HnQ & Hf & _ & _) Hstep.
  inversion Hstep; subst; cbn [cfg_store cfg_active cfg_nba cfg_faults] in *; try exact Fit.
  - assert (InDrv : In drv (enumerateDrivers d clocks (fun _ => false)))
      by (apply HcAct; apply in_or_app; right; now left).
    exact (applyEffectEvent_preserves_fit d s eff s' Fit
      (runDriver_writeTargetsFit d clocks h drv s eff Valid InDrv H) H0).
  - assert (InE : In e (enumerateEdges d))
      by (apply HeAct; apply in_or_app; right; now left).
    destruct (enumerateEdges_props d e InE) as [Hpo [_ [InP _]]].
    destruct (isolatedEdge_writeTargetsFit d (proj1 Valid) (edge_proc_id e) h
      (edge_proc e) (edge_path e) (fullEnv (enter n)) bs ns InP Hpo H0) as [WtfB _].
    exact (applyWritesAtPath_preserves_fit d (edge_path e) s bs s' Fit WtfB H1).
  - assert (Hwf : NbaEventWellFormed d ev)
      by (apply HnAct; apply in_or_app; right; now left).
    destruct Hwf as [e [_ [_ [WtfN _]]]].
    exact (applyWritesAtPath_preserves_fit d (nba_path ev) s (nba_writes ev) s' Fit WtfN H).
Qed.

Lemma execStep_preserves_allDeclared d clocks h c c' :
  SchedulerInv d clocks h c ->
  ExecStep d clocks h c c' ->
  AllDeclaredPresent d (cfg_store c').
Proof.
  intros (_ & Decl & _) Hstep.
  inversion Hstep; subst; cbn [cfg_store] in *; try exact Decl.
  - exact (applyEffectEvent_preserves_allDeclared d s eff s' Decl H0).
  - exact (applyWritesAtPath_preserves_allDeclared d (edge_path e) s bs s' Decl H1).
  - exact (applyWritesAtPath_preserves_allDeclared d (nba_path ev) s (nba_writes ev) s' Decl H).
Qed.

Lemma execStep_changedLane_in_write d clocks h c c' :
  StaticValid d ->
  SchedulerInv d clocks h c ->
  ExecStep d clocks h c c' ->
  forall q sym bit,
    ChangedLane (cfg_store c) (cfg_store c') q sym bit ->
    (exists drv, In (EvComb drv) (cfg_active c) /\
                 In drv (enumerateDrivers d clocks (fun _ => false)) /\
                 DriverWriteLane d drv q sym bit) \/
    (exists e, In (EvEdge e) (cfg_active c) /\
               In e (enumerateEdges d) /\
               EdgeBlockLane d (edge_path e) (edge_proc e) q sym bit) \/
    (exists ev e, In (EvNBA ev) (cfg_active c) /\
                  In e (enumerateEdges d) /\
                  nba_path ev = edge_path e /\
                  EdgeWriteLane d (edge_path e) (edge_proc e) q sym bit).
Proof.
  intros Valid (Fit & Decl & HcAct & HeAct & HnAct & _) Hstep q sym bit Hch.
  inversion Hstep; subst; cbn [cfg_store cfg_active] in *.
  - left.
    assert (InAct : In (EvComb drv) (l1 ++ EvComb drv :: l2)) by (apply in_or_app; right; now left).
    pose proof (HcAct drv InAct) as InDrv.
    exists drv. repeat split; [exact InAct | exact InDrv|].
    exact (runDriver_write_footprint d clocks h drv s eff s' Valid InDrv Fit Decl H H0 q sym bit Hch).
  - exfalso. exact (Hch eq_refl).
  - exfalso. exact (Hch eq_refl).
  - exfalso. exact (Hch eq_refl).
  - right. left.
    assert (InAct : In (EvEdge e) (l1 ++ EvEdge e :: l2)) by (apply in_or_app; right; now left).
    pose proof (HeAct e InAct) as InE.
    destruct (enumerateEdges_props d e InE) as [Hpo [_ [InP _]]].
    exists e. split; [exact InAct | split; [exact InE|]].
    exact (isolatedEdge_block_footprint d (proj1 Valid) (edge_proc_id e) h (edge_proc e)
      (edge_path e) (fullEnv (enter n)) s s' bs ns InP Hpo Fit Decl H0 H1 q sym bit Hch).
  - exfalso. exact (Hch eq_refl).
  - right. right.
    assert (InAct : In (EvNBA ev) (l1 ++ EvNBA ev :: l2)) by (apply in_or_app; right; now left).
    destruct (HnAct ev InAct) as [e [InE [Hpath [WtfN HcovN]]]].
    exists ev, e. split; [exact InAct | split; [exact InE | split; [exact Hpath|]]].
    rewrite <- Hpath.
    exact (applyWritesAtPath_changed_lane d (proj1 Valid) (nba_path ev) (bodyWrites d false (edge_proc e))
      s (nba_writes ev) s' Fit Decl WtfN HcovN H q sym bit Hch).
Qed.

Theorem schedulerInv_step d clocks h c c' :
  StaticValid d ->
  uniqueInputTargets d = true ->
  SchedulerInv d clocks h c ->
  ExecStep d clocks h c c' ->
  SchedulerInv d clocks h c'.
Proof.
  intros Valid Huniq Inv Hstep.
  pose proof (execStep_preserves_fit d clocks h c c' Valid Inv Hstep) as Fit'.
  pose proof (execStep_preserves_allDeclared d clocks h c c' Inv Hstep) as Decl'.
  destruct Inv as (Fit & Decl & HcAct & HeAct & HnAct & HnQ & Hf & Hcons & Hfault).
  assert (HnoTrig : forall s1 s2 drv,
    In drv (enumerateDrivers d clocks (fun _ => false)) ->
    ~ In (EvComb drv) (map EvComb (triggeredComb d clocks s1 s2)) ->
    forall q sym bit, DriverReadLane d drv q sym bit -> ~ ChangedLane s1 s2 q sym bit).
  { intros s1 s2 drv InDrv Hni q sym bit Hrl Hch. apply Hni.
    apply in_map. apply in_triggeredComb. split; [exact InDrv|].
    exists q, sym, bit. exact (conj Hch Hrl). }
  inversion Hstep; subst; unfold SchedulerInv; cbn [cfg_store cfg_active cfg_nba cfg_faults] in *.
  - (* StepCombDone *)
    assert (InDrv : In drv (enumerateDrivers d clocks (fun _ => false)))
      by (apply HcAct; apply in_or_app; right; now left).
    repeat split; try assumption.
    + intros d0 Hin. apply in_app_or in Hin as [Hin|Hin].
      * apply HcAct. apply in_app_or in Hin as [Hin|Hin]; apply in_or_app;
          [left; exact Hin | right; right; exact Hin].
      * apply in_map_iff in Hin as [d1 [Heq Htr]]. injection Heq as <-.
        apply in_triggeredComb in Htr as [Htr0 _]. exact Htr0.
    + intros e Hin. apply in_app_or in Hin as [Hin|Hin].
      * apply HeAct. apply in_app_or in Hin as [Hin|Hin]; apply in_or_app;
          [left; exact Hin | right; right; exact Hin].
      * apply in_map_iff in Hin as [? [Heq _]]. discriminate.
    + intros ev Hin. apply in_app_or in Hin as [Hin|Hin].
      * apply HnAct. apply in_app_or in Hin as [Hin|Hin]; apply in_or_app;
          [left; exact Hin | right; right; exact Hin].
      * apply in_map_iff in Hin as [? [Heq _]]. discriminate.
    + intros d0 Hin. apply in_removeDriver in Hin as [Hin _]. exact (Hf d0 Hin).
    + intros d0 InD0 Hna' Hnf'.
      assert (Hnt : ~ In (EvComb d0) (map EvComb (triggeredComb d clocks s s')))
        by (intro Hx; apply Hna'; apply in_or_app; now right).
      pose proof (HnoTrig s s' d0 InD0 Hnt) as HnoR.
      destruct (LocatedDriver_eq_dec d0 drv) as [->|Hne].
      * (* Self-consistency of drv via idempotence! *)
        pose proof (runDriver_read_locality d clocks h drv s s' Valid InDrv Fit Fit' HnoR) as Hloc.
        rewrite H in Hloc. symmetry in Hloc.
        destruct (applyEffectEvent_idempotent d (proj1 Valid) s eff s' Fit Decl
          (runDriver_writeTargetsFit d clocks h drv s eff Valid InDrv H) H0) as [s'' [Happ' Heq']].
        exists eff, s''. split; [exact Hloc | split; [exact Happ' | exact Heq']].
      * (* Other driver d0 <> drv *)
        assert (Hna : ~ In (EvComb d0) (l1 ++ EvComb drv :: l2)).
        { intro Hin. apply in_app_or in Hin as [Hin|[Heq|Hin]].
          - apply Hna'. apply in_or_app; left; apply in_or_app; now left.
          - injection Heq as Heq. exact (Hne (eq_sym Heq)).
          - apply Hna'. apply in_or_app; left; apply in_or_app; now right. }
        assert (Hnf : ~ In d0 faults)
          by (intro Hin; apply Hnf'; apply in_removeDriver; exact (conj Hin Hne)).
        apply (driverConsistent_of_disjoint_change d clocks h d0 s s' Valid InD0
          Fit Fit' Decl Decl' (Hcons d0 InD0 Hna Hnf) HnoR).
        intros q sym bit Hwl Hch.
        pose proof (runDriver_write_footprint d clocks h drv s eff s' Valid InDrv Fit Decl H H0 q sym bit Hch) as HwlDrv.
        exact (comb_drivers_write_disjoint d clocks drv d0 Valid Huniq InDrv InD0
          (fun E => Hne (eq_sym E)) q sym bit HwlDrv Hwl).
    + intros d0 InF' Hna'.
      apply in_removeDriver in InF' as [InF Hne].
      assert (Hna : ~ In (EvComb d0) (l1 ++ EvComb drv :: l2)).
      { intro Hin. apply in_app_or in Hin as [Hin|[Heq|Hin]].
        - apply Hna'. apply in_or_app; left; apply in_or_app; now left.
        - injection Heq as Heq. exact (Hne (eq_sym Heq)).
        - apply Hna'. apply in_or_app; left; apply in_or_app; now right. }
      assert (Hnt : ~ In (EvComb d0) (map EvComb (triggeredComb d clocks s s')))
        by (intro Hx; apply Hna'; apply in_or_app; now right).
      pose proof (HnoTrig s s' d0 (Hf d0 InF) Hnt) as HnoR.
      rewrite <- (runDriver_read_locality d clocks h d0 s s' Valid (Hf d0 InF) Fit Fit' HnoR).
      exact (Hfault d0 InF Hna).
  - (* StepCombUnsafe *)
    assert (InDrv : In drv (enumerateDrivers d clocks (fun _ => false)))
      by (apply HcAct; apply in_or_app; right; now left).
    repeat split; try assumption.
    + intros d0 Hin. apply HcAct.
      apply in_app_or in Hin as [Hin|Hin]; apply in_or_app; [left; exact Hin | right; right; exact Hin].
    + intros e Hin. apply HeAct.
      apply in_app_or in Hin as [Hin|Hin]; apply in_or_app; [left; exact Hin | right; right; exact Hin].
    + intros ev Hin. apply HnAct.
      apply in_app_or in Hin as [Hin|Hin]; apply in_or_app; [left; exact Hin | right; right; exact Hin].
    + intros d0 Hin. apply in_addDriver in Hin as [->|Hin]; [exact InDrv | exact (Hf d0 Hin)].
    + intros d0 InD0 Hna' Hnf'.
      assert (Hne : d0 <> drv) by (intro E; apply Hnf'; apply in_addDriver; now left).
      assert (Hna : ~ In (EvComb d0) (l1 ++ EvComb drv :: l2)).
      { intro Hin. apply in_app_or in Hin as [Hin|[Heq|Hin]].
        - apply Hna'. apply in_or_app; now left.
        - injection Heq as Heq. exact (Hne (eq_sym Heq)).
        - apply Hna'. apply in_or_app; now right. }
      assert (Hnf : ~ In d0 faults) by (intro Hin; apply Hnf'; apply in_addDriver; now right).
      exact (Hcons d0 InD0 Hna Hnf).
    + intros d0 InF' Hna'.
      apply in_addDriver in InF' as [->|InF]; [rewrite H; exact I|].
      destruct (LocatedDriver_eq_dec d0 drv) as [->|Hne]; [rewrite H; exact I|].
      assert (Hna : ~ In (EvComb d0) (l1 ++ EvComb drv :: l2)).
      { intro Hin. apply in_app_or in Hin as [Hin|[Heq|Hin]].
        - apply Hna'. apply in_or_app; now left.
        - injection Heq as Heq. exact (Hne (eq_sym Heq)).
        - apply Hna'. apply in_or_app; now right. }
      exact (Hfault d0 InF Hna).
  - (* StepCombMissing *)
    assert (InDrv : In drv (enumerateDrivers d clocks (fun _ => false)))
      by (apply HcAct; apply in_or_app; right; now left).
    repeat split; try assumption.
    + intros d0 Hin. apply HcAct.
      apply in_app_or in Hin as [Hin|Hin]; apply in_or_app; [left; exact Hin | right; right; exact Hin].
    + intros e Hin. apply HeAct.
      apply in_app_or in Hin as [Hin|Hin]; apply in_or_app; [left; exact Hin | right; right; exact Hin].
    + intros ev Hin. apply HnAct.
      apply in_app_or in Hin as [Hin|Hin]; apply in_or_app; [left; exact Hin | right; right; exact Hin].
    + intros d0 Hin. apply in_addDriver in Hin as [->|Hin]; [exact InDrv | exact (Hf d0 Hin)].
    + intros d0 InD0 Hna' Hnf'.
      assert (Hne : d0 <> drv) by (intro E; apply Hnf'; apply in_addDriver; now left).
      assert (Hna : ~ In (EvComb d0) (l1 ++ EvComb drv :: l2)).
      { intro Hin. apply in_app_or in Hin as [Hin|[Heq|Hin]].
        - apply Hna'. apply in_or_app; now left.
        - injection Heq as Heq. exact (Hne (eq_sym Heq)).
        - apply Hna'. apply in_or_app; now right. }
      assert (Hnf : ~ In d0 faults) by (intro Hin; apply Hnf'; apply in_addDriver; now right).
      exact (Hcons d0 InD0 Hna Hnf).
    + intros d0 InF' Hna'.
      apply in_addDriver in InF' as [->|InF]; [rewrite H; exact I|].
      destruct (LocatedDriver_eq_dec d0 drv) as [->|Hne]; [rewrite H; exact I|].
      assert (Hna : ~ In (EvComb d0) (l1 ++ EvComb drv :: l2)).
      { intro Hin. apply in_app_or in Hin as [Hin|[Heq|Hin]].
        - apply Hna'. apply in_or_app; now left.
        - injection Heq as Heq. exact (Hne (eq_sym Heq)).
        - apply Hna'. apply in_or_app; now right. }
      exact (Hfault d0 InF Hna).
  - (* StepCombExhausted *)
    assert (InDrv : In drv (enumerateDrivers d clocks (fun _ => false)))
      by (apply HcAct; apply in_or_app; right; now left).
    repeat split; try assumption.
    + intros d0 Hin. apply HcAct.
      apply in_app_or in Hin as [Hin|Hin]; apply in_or_app; [left; exact Hin | right; right; exact Hin].
    + intros e Hin. apply HeAct.
      apply in_app_or in Hin as [Hin|Hin]; apply in_or_app; [left; exact Hin | right; right; exact Hin].
    + intros ev Hin. apply HnAct.
      apply in_app_or in Hin as [Hin|Hin]; apply in_or_app; [left; exact Hin | right; right; exact Hin].
    + intros d0 Hin. apply in_addDriver in Hin as [->|Hin]; [exact InDrv | exact (Hf d0 Hin)].
    + intros d0 InD0 Hna' Hnf'.
      assert (Hne : d0 <> drv) by (intro E; apply Hnf'; apply in_addDriver; now left).
      assert (Hna : ~ In (EvComb d0) (l1 ++ EvComb drv :: l2)).
      { intro Hin. apply in_app_or in Hin as [Hin|[Heq|Hin]].
        - apply Hna'. apply in_or_app; now left.
        - injection Heq as Heq. exact (Hne (eq_sym Heq)).
        - apply Hna'. apply in_or_app; now right. }
      assert (Hnf : ~ In d0 faults) by (intro Hin; apply Hnf'; apply in_addDriver; now right).
      exact (Hcons d0 InD0 Hna Hnf).
    + intros d0 InF' Hna'.
      apply in_addDriver in InF' as [->|InF]; [rewrite H; exact I|].
      destruct (LocatedDriver_eq_dec d0 drv) as [->|Hne]; [rewrite H; exact I|].
      assert (Hna : ~ In (EvComb d0) (l1 ++ EvComb drv :: l2)).
      { intro Hin. apply in_app_or in Hin as [Hin|[Heq|Hin]].
        - apply Hna'. apply in_or_app; now left.
        - injection Heq as Heq. exact (Hne (eq_sym Heq)).
        - apply Hna'. apply in_or_app; now right. }
      exact (Hfault d0 InF Hna).
  - (* StepEdge *)
    assert (InE : In e (enumerateEdges d)) by (apply HeAct; apply in_or_app; right; now left).
    destruct (enumerateEdges_props d e InE) as [Hpo [InRow [InProc _]]].
    repeat split; try assumption.
    + intros d0 Hin. apply in_app_or in Hin as [Hin|Hin].
      * apply HcAct. apply in_app_or in Hin as [Hin|Hin]; apply in_or_app;
          [left; exact Hin | right; right; exact Hin].
      * apply in_map_iff in Hin as [d1 [Heq Htr]]. injection Heq as <-.
        apply in_triggeredComb in Htr as [H2 _]. exact H2.
    + intros e0 Hin. apply in_app_or in Hin as [Hin|Hin].
      * apply HeAct. apply in_app_or in Hin as [Hin|Hin]; apply in_or_app;
          [left; exact Hin | right; right; exact Hin].
      * apply in_map_iff in Hin as [? [Heq _]]. discriminate.
    + intros ev Hin. apply in_app_or in Hin as [Hin|Hin].
      * apply HnAct. apply in_app_or in Hin as [Hin|Hin]; apply in_or_app;
          [left; exact Hin | right; right; exact Hin].
      * apply in_map_iff in Hin as [? [Heq _]]. discriminate.
    + intros ev Hin. apply in_app_or in Hin as [Hin|Hin]; [exact (HnQ ev Hin)|].
      destruct ns as [|w0 ws0]; [contradiction|].
      destruct Hin as [<-|[]].
      destruct (isolatedEdge_writeTargetsFit d (proj1 Valid) (edge_proc_id e) h
        (edge_proc e) (edge_path e) (fullEnv (enter n)) bs (w0 :: ws0) InProc Hpo H0) as [_ WtfN].
      unfold isolatedEdge in H0. apply next_done in H0 as [[[aft bs0] ns0] [Hact [= -> ->]]].
      destruct (activation_checked_log_footprints d h (edge_proc e) (fullEnv (enter n))
        aft bs (w0 :: ws0) Hact) as [_ [_ CovN]].
      exists e. repeat split; assumption.
    + intros d0 InD0 Hna' Hnf'.
      assert (Hna : ~ In (EvComb d0) (l1 ++ EvEdge e :: l2)).
      { intro Hin. apply in_app_or in Hin as [Hin|[Heq|Hin]]; try discriminate.
        - apply Hna'. apply in_or_app; left; apply in_or_app; now left.
        - apply Hna'. apply in_or_app; left; apply in_or_app; now right. }
      assert (Hnt : ~ In (EvComb d0) (map EvComb (triggeredComb d clocks s s')))
        by (intro Hx; apply Hna'; apply in_or_app; now right).
      pose proof (HnoTrig s s' d0 InD0 Hnt) as HnoR.
      apply (driverConsistent_of_disjoint_change d clocks h d0 s s' Valid InD0
        Fit Fit' Decl Decl' (Hcons d0 InD0 Hna Hnf') HnoR).
      intros q sym bit Hwl Hch.
      pose proof (isolatedEdge_block_footprint d (proj1 Valid) (edge_proc_id e) h
        (edge_proc e) (edge_path e) (fullEnv (enter n)) s s' bs ns InProc Hpo Fit Decl H0 H1 q sym bit Hch) as Hbl.
      exact (comb_edge_write_disjoint d clocks d0 (edge_proc_id e) (edge_proc e) Valid InD0 InRow
        (edge_path e) q sym bit Hwl (edgeBlockLane_incl_edgeWriteLane d _ _ _ _ _ Hbl)).
    + intros d0 InF Hna'.
      assert (Hna : ~ In (EvComb d0) (l1 ++ EvEdge e :: l2)).
      { intro Hin. apply in_app_or in Hin as [Hin|[Heq|Hin]]; try discriminate.
        - apply Hna'. apply in_or_app; left; apply in_or_app; now left.
        - apply Hna'. apply in_or_app; left; apply in_or_app; now right. }
      assert (Hnt : ~ In (EvComb d0) (map EvComb (triggeredComb d clocks s s')))
        by (intro Hx; apply Hna'; apply in_or_app; now right).
      pose proof (HnoTrig s s' d0 (Hf d0 InF) Hnt) as HnoR.
      rewrite <- (runDriver_read_locality d clocks h d0 s s' Valid (Hf d0 InF) Fit Fit' HnoR).
      exact (Hfault d0 InF Hna).
  - (* ExecMoveNBA *)
    repeat split; try assumption; try (intros ? []).
    + intros d0 Hin. apply in_map_iff in Hin as [? [Heq _]]. discriminate.
    + intros e Hin. apply in_map_iff in Hin as [? [Heq _]]. discriminate.
    + intros ev Hin. apply in_map_iff in Hin as [ev0 [Heq Hin0]]. injection Heq as <-. exact (HnQ ev0 Hin0).
    + intros d0 InD0 _ Hnf. exact (Hcons d0 InD0 (fun Hx => Hx) Hnf).
    + intros d0 InF _. exact (Hfault d0 InF (fun Hx => Hx)).
  - (* StepNBA *)
    assert (Hwf : NbaEventWellFormed d ev) by (apply HnAct; apply in_or_app; right; now left).
    destruct Hwf as [e [InE [Hpath [WtfN HcovN]]]].
    destruct (enumerateEdges_props d e InE) as [_ [InRow _]].
    repeat split; try assumption.
    + intros d0 Hin. apply in_app_or in Hin as [Hin|Hin].
      * apply HcAct. apply in_app_or in Hin as [Hin|Hin]; apply in_or_app;
          [left; exact Hin | right; right; exact Hin].
      * apply in_map_iff in Hin as [d1 [Heq Htr]]. injection Heq as <-.
        apply in_triggeredComb in Htr as [H0 _]. exact H0.
    + intros e0 Hin. apply in_app_or in Hin as [Hin|Hin].
      * apply HeAct. apply in_app_or in Hin as [Hin|Hin]; apply in_or_app;
          [left; exact Hin | right; right; exact Hin].
      * apply in_map_iff in Hin as [? [Heq _]]. discriminate.
    + intros ev0 Hin. apply in_app_or in Hin as [Hin|Hin].
      * apply HnAct. apply in_app_or in Hin as [Hin|Hin]; apply in_or_app;
          [left; exact Hin | right; right; exact Hin].
      * apply in_map_iff in Hin as [? [Heq _]]. discriminate.
    + intros d0 InD0 Hna' Hnf'.
      assert (Hna : ~ In (EvComb d0) (l1 ++ EvNBA ev :: l2)).
      { intro Hin. apply in_app_or in Hin as [Hin|[Heq|Hin]]; try discriminate.
        - apply Hna'. apply in_or_app; left; apply in_or_app; now left.
        - apply Hna'. apply in_or_app; left; apply in_or_app; now right. }
      assert (Hnt : ~ In (EvComb d0) (map EvComb (triggeredComb d clocks s s')))
        by (intro Hx; apply Hna'; apply in_or_app; now right).
      pose proof (HnoTrig s s' d0 InD0 Hnt) as HnoR.
      apply (driverConsistent_of_disjoint_change d clocks h d0 s s' Valid InD0
        Fit Fit' Decl Decl' (Hcons d0 InD0 Hna Hnf') HnoR).
      intros q sym bit Hwl Hch.
      pose proof (applyWritesAtPath_changed_lane d (proj1 Valid) (nba_path ev) (bodyWrites d false (edge_proc e))
        s (nba_writes ev) s' Fit Decl WtfN HcovN H q sym bit Hch) as Hew.
      exact (comb_edge_write_disjoint d clocks d0 (edge_proc_id e) (edge_proc e) Valid InD0 InRow (nba_path ev) q sym bit Hwl Hew).
    + intros d0 InF Hna'.
      assert (Hna : ~ In (EvComb d0) (l1 ++ EvNBA ev :: l2)).
      { intro Hin. apply in_app_or in Hin as [Hin|[Heq|Hin]]; try discriminate.
        - apply Hna'. apply in_or_app; left; apply in_or_app; now left.
        - apply Hna'. apply in_or_app; left; apply in_or_app; now right. }
      assert (Hnt : ~ In (EvComb d0) (map EvComb (triggeredComb d clocks s s')))
        by (intro Hx; apply Hna'; apply in_or_app; now right).
      pose proof (HnoTrig s s' d0 (Hf d0 InF) Hnt) as HnoR.
      rewrite <- (runDriver_read_locality d clocks h d0 s s' Valid (Hf d0 InF) Fit Fit' HnoR).
      exact (Hfault d0 InF Hna).
Qed.

Theorem schedulerInv_steps d clocks h c c' :
  StaticValid d ->
  uniqueInputTargets d = true ->
  SchedulerInv d clocks h c ->
  ExecSteps d clocks h c c' ->
  SchedulerInv d clocks h c'.
Proof.
  intros Valid Huniq Inv Hsteps.
  induction Hsteps as [c0 | c1 c2 c3 H12 H23 IH] using execSteps_ind_left; [exact Inv|].
  exact (IH (schedulerInv_step d clocks h c1 c2 Valid Huniq Inv H12)).
Qed.

Theorem schedulerInv_quiescent_consistent d clocks h c :
  SchedulerInv d clocks h c ->
  Quiescent c ->
  AllCombConsistent d clocks h (cfg_store c).
Proof.
  intros (_ & _ & _ & _ & _ & _ & _ & Hcons & _) [Ha [_ Hf]] drv InDrv.
  apply (Hcons drv InDrv); [rewrite Ha; intros [] | rewrite Hf; intros []].
Qed.

Lemma schedulerInv_init d clocks h s0 :
  EventStateFit d s0 ->
  AllDeclaredPresent d s0 ->
  SchedulerInv d clocks h
    (mkEventConfig s0 (map EvComb (enumerateDrivers d clocks (fun _ => false))) [] []).
Proof.
  intros Fit Decl. repeat split; cbn [cfg_store cfg_active cfg_nba cfg_faults];
    try assumption; try (intros ? []).
  - intros drv Hin. apply in_map_iff in Hin as [d0 [Heq In0]]. congruence.
  - intros e Hin. apply in_map_iff in Hin as [? [Heq _]]. discriminate.
  - intros ev Hin. apply in_map_iff in Hin as [? [Heq _]]. discriminate.
  - intros drv InDrv Hna _. exfalso. apply Hna. apply in_map. exact InDrv.
Qed.

Lemma writeRootInputs_changedLane_inputKey d clocks s_prev i s0 :
  EventStateFit d s_prev ->
  writeRootInputs d clocks s_prev i = Done s0 ->
  forall q sym bit,
    ChangedLane s_prev s0 q sym bit ->
    q = [] /\ InputKey d clocks (rootInstance d) sym.
Proof.
  intros Fit Hw q sym bit Hch.
  destruct (writeRootInputs_sound d clocks s_prev i s0 Fit Hw)
    as [Fit0 [_ [[_ [Hkw _]] [Sk [Hnone Hnonempty]]]]].
  destruct q as [|j rest].
  - split; [reflexivity|].
    destruct (PositiveMap.find (symbolKey sym) (variables i)) as [vi|] eqn:Fi.
    + destruct (Hkw (symbolKey sym) vi Fi) as [s' [Hk Ik]].
      apply symbolKey_inj in Hk. subst s'. exact Ik.
    + exfalso. apply Hch.
      rewrite !laneObservation_fullOf_lookup. unfold lookupEventValue.
      cbn [descend]. rewrite (Hnone (symbolKey sym) Fi). reflexivity.
  - exfalso. apply Hch.
    rewrite !laneObservation_fullOf_lookup. unfold lookupEventValue.
    destruct (descend (j :: rest) s_prev) as [n1|] eqn:D1;
    destruct (descend (j :: rest) s0) as [n2|] eqn:D2;
      try reflexivity;
      try (exfalso; destruct (proj1 (Sk (j :: rest)) (ex_intro _ n1 D1)); congruence);
      try (exfalso; destruct (proj2 (Sk (j :: rest)) (ex_intro _ n2 D2)); congruence).
    rewrite (Hnonempty (j :: rest) n1 n2 (symbolKey sym) ltac:(discriminate) D1 D2). reflexivity.
Qed.

Lemma schedulerInv_trsI_start d clocks h s_prev i s0 :
  StaticValid d ->
  EventStateFit d s_prev ->
  AllDeclaredPresent d s_prev ->
  AllCombConsistent d clocks h s_prev ->
  writeRootInputs d clocks s_prev i = Done s0 ->
  SchedulerInv d clocks h
    (mkEventConfig s0 (map EvComb (triggeredComb d clocks s_prev s0)) [] []).
Proof.
  intros Valid Fit Decl Cons Hw.
  destruct (writeRootInputs_sound d clocks s_prev i s0 Fit Hw) as [Fit0 _].
  pose proof (writeRootInputs_preserves_allDeclared d clocks s_prev i s0 Decl Hw) as Decl0.
  repeat split; cbn [cfg_store cfg_active cfg_nba cfg_faults];
    try assumption; try (intros ? []).
  - intros drv Hin. apply in_map_iff in Hin as [d0 [Heq In0]]. injection Heq as <-.
    apply in_triggeredComb in In0 as [H _]. exact H.
  - intros e Hin. apply in_map_iff in Hin as [? [Heq _]]. discriminate.
  - intros ev Hin. apply in_map_iff in Hin as [? [Heq _]]. discriminate.
  - intros drv InDrv Hna _.
    apply (driverConsistent_of_disjoint_change d clocks h drv s_prev s0 Valid InDrv
      Fit Fit0 Decl Decl0 (Cons drv InDrv)).
    + intros q sym bit Hrl Hch. apply Hna. apply in_map. apply in_triggeredComb.
      split; [exact InDrv | exists q, sym, bit; exact (conj Hch Hrl)].
    + intros q sym bit Hwl Hch.
      destruct (writeRootInputs_changedLane_inputKey d clocks s_prev i s0 Fit Hw q sym bit Hch)
        as [-> Hik].
      exact (comb_write_disjoint_root_inputs d clocks drv sym bit Valid InDrv Hwl Hik).
Qed.

Lemma schedulerInv_trsC_start d clocks h s_mid :
  EventStateFit d s_mid ->
  AllDeclaredPresent d s_mid ->
  AllCombConsistent d clocks h s_mid ->
  SchedulerInv d clocks h
    (mkEventConfig s_mid (map EvEdge (enumerateEdges d)) [] []).
Proof.
  intros Fit Decl Cons.
  repeat split; cbn [cfg_store cfg_active cfg_nba cfg_faults];
    try assumption; try (intros ? []).
  - intros drv Hin. apply in_map_iff in Hin as [? [Heq _]]. discriminate.
  - intros e Hin. apply in_map_iff in Hin as [e0 [Heq In0]]. congruence.
  - intros ev Hin. apply in_map_iff in Hin as [? [Heq _]]. discriminate.
  - intros drv InDrv _ _. exact (Cons drv InDrv).
Qed.

Lemma value_eq_of_no_changed_lanes d (W : WF d) s1 s2 path n1 n2 k v1 v2 :
  EventStateFit d s1 ->
  EventStateFit d s2 ->
  descend path s1 = Some n1 ->
  descend path s2 = Some n2 ->
  PositiveMap.find k (variables n1) = Some v1 ->
  PositiveMap.find k (variables n2) = Some v2 ->
  (forall bit, ~ ChangedLane s1 s2 path (symbolOfKey k) bit) ->
  v1 = v2.
Proof.
  intros Fit1 Fit2 D1 D2 F1 F2 Hno.
  destruct (eventStateFit_descend_owner d s1 path n1 Fit1 D1) as [o1 [Po1 Env1]].
  destruct (eventStateFit_descend_owner d s2 path n2 Fit2 D2) as [o2 [Po2 Env2]].
  assert (o2 = o1) by exact (pathOwner_det d path o2 o1 Po2 Po1). subst o2.
  destruct (Env1 (InstanceSlot (symbolOfKey k)) v1
    ltac:(cbn [lookup enter own]; now rewrite symbolOfKey_inverse, F1)) as [l1 [SL1 Vf1]].
  destruct (Env2 (InstanceSlot (symbolOfKey k)) v2
    ltac:(cbn [lookup enter own]; now rewrite symbolOfKey_inverse, F2)) as [l2 [SL2 Vf2]].
  destruct SL1 as [s_1 [d1 [Td1 [So1 [h1 H1]]]]].
  destruct SL2 as [s_2 [d2 [Td2 [So2 [h2 H2]]]]].
  pose proof (slotOf_instance_slot o1 s_1 d1 (symbolOfKey k) So1) as <-.
  pose proof (slotOf_instance_slot o1 s_2 d2 (symbolOfKey k) So2) as <-.
  assert (d2 = d1) by congruence. subst d2.
  destruct W as [[TU [FU _]] _].
  assert (l2 = l1) by exact (layout_unique d TU FU _ _ _ _ _ H2 H1). subst l2.
  pose proof (proj2 (conforms_exact l1 v1) Vf1) as C1.
  pose proof (proj2 (conforms_exact l1 v2) Vf2) as C2.
  apply (sameShape_eq_of_linear_bits v1 v2 (sameShape_of_conforms l1 v1 v2 C1 C2)).
  intros bit Bit.
  pose proof (Hno bit) as Hnch. unfold ChangedLane in Hnch.
  rewrite symbolOfKey_inverse in Hnch.
  rewrite (laneObservation_fullOf_present s1 path k bit n1 v1 D1 F1
    ltac:(rewrite <- valueWidth_eq_linearWidth; exact Bit)) in Hnch.
  rewrite (laneObservation_fullOf_present s2 path k bit n2 v2 D2 F2
    ltac:(rewrite (linearWidth_conforms_eq l1 v2 C2), <- (valueWidth_conforms l1 v1 C1); exact Bit)) in Hnch.
  destruct (N.testbit (linearValue v1) bit), (N.testbit (linearValue v2) bit);
    try reflexivity; exfalso; apply Hnch; discriminate.
Qed.

Lemma execStep_preserves_inputsMatch d clocks h i c c' :
  StaticValid d ->
  InputsFit d clocks i ->
  SchedulerInv d clocks h c ->
  InputsMatch d clocks (cfg_store c) i ->
  ExecStep d clocks h c c' ->
  InputsMatch d clocks (cfg_store c') i.
Proof.
  intros Valid [_ [Hkw _]] Inv Im Hstep k v Fk.
  pose proof (execStep_preserves_fit d clocks h c c' Valid Inv Hstep) as Fit'.
  pose proof (proj1 Inv) as Fit.
  pose proof (Im k v Fk) as Fs.
  destruct (Hkw k v Fk) as [sym [Hk Hik]]. subst k.
  assert (Hno : forall bit, ~ ChangedLane (cfg_store c) (cfg_store c') [] sym bit).
  { intros bit Hch.
    destruct (execStep_changedLane_in_write d clocks h c c' Valid Inv Hstep [] sym bit Hch)
      as [(drv & _ & InDrv & Hwl) | [(e & _ & InE & Hbl) | (ev & e & _ & InE & _ & Hew)]].
    - exact (comb_write_disjoint_root_inputs d clocks drv sym bit Valid InDrv Hwl Hik).
    - destruct (enumerateEdges_props d e InE) as [_ [InRow _]].
      exact (edge_write_disjoint_root_inputs d clocks (edge_proc_id e) (edge_proc e)
        (edge_path e) [] sym bit Valid InRow (edgeBlockLane_incl_edgeWriteLane d _ _ _ _ _ Hbl) Hik).
    - destruct (enumerateEdges_props d e InE) as [_ [InRow _]].
      exact (edge_write_disjoint_root_inputs d clocks (edge_proc_id e) (edge_proc e)
        (edge_path e) [] sym bit Valid InRow Hew Hik). }
  (* Presence at root is preserved because store_preserves_present *)
  assert (Hpres : exists v', PositiveMap.find (symbolKey sym) (variables (cfg_store c')) = Some v').
  { destruct (PositiveMap.find (symbolKey sym) (variables (cfg_store c'))) as [v'|] eqn:F'; [eauto|].
    exfalso.
    destruct (Hkw (symbolKey sym) v Fk) as [s0 [Hs0 _]]. apply symbolKey_inj in Hs0. subst s0.
    pose proof (Hno 0%N) as Hn0. apply Hn0.
    unfold ChangedLane.
    assert (Hpos : (0 < linearWidth v)%N).
    { destruct (eventStateFit_descend_owner d (cfg_store c) [] (cfg_store c) Fit eq_refl) as [o [_ Env]].
      destruct (Env (InstanceSlot sym) v Fs) as [l [_ Vf]].
      rewrite (linearWidth_conforms_eq l v (proj2 (conforms_exact l v) Vf)).
      assert (Hpos : (0 < sizeOf l)%N).
      { clear. induction l as [p|r el IH]; cbn [sizeOf]; [unfold width; lia | unfold extent; nia]. }
      lia. }
    rewrite (laneObservation_fullOf_present (cfg_store c) [] (symbolKey sym) 0%N (cfg_store c) v eq_refl Fs Hpos).
    rewrite (laneObservation_fullOf_absent (cfg_store c') [] (symbolKey sym) 0%N
      (or_intror (ex_intro _ (cfg_store c') (conj eq_refl F')))).
    discriminate. }
  destruct Hpres as [v' F'].
  rewrite F'. f_equal. symmetry.
  apply (value_eq_of_no_changed_lanes d (proj1 Valid) (cfg_store c) (cfg_store c')
    [] (cfg_store c) (cfg_store c') (symbolKey sym) v v' Fit Fit' eq_refl eq_refl Fs F').
  intro bit. rewrite symbolOfKey_symbolKey. exact (Hno bit).
Qed.

Lemma execSteps_preserves_inputsMatch d clocks h i c c' :
  StaticValid d ->
  uniqueInputTargets d = true ->
  InputsFit d clocks i ->
  SchedulerInv d clocks h c ->
  InputsMatch d clocks (cfg_store c) i ->
  ExecSteps d clocks h c c' ->
  InputsMatch d clocks (cfg_store c') i.
Proof.
  intros Valid Huniq Ifit Inv Im Hsteps.
  revert Inv Im.
  induction Hsteps as [c0 | c1 c2 c3 H12 H23 IH] using execSteps_ind_left; intros Inv Im; [exact Im|].
  exact (IH (schedulerInv_step d clocks h c1 c2 Valid Huniq Inv H12)
            (execStep_preserves_inputsMatch d clocks h i c1 c2 Valid Ifit Inv Im H12)).
Qed.

(* Bit-level characterization of maskValue / canonicalize for FlopsMatch preservation *)

Lemma valueBits_eq_valueWidth v : valueBits v = valueWidth v.
Proof.
  revert v. fix IH 1. intros [b|xs]; [reflexivity|].
  cbn [valueBits valueWidth].
  induction xs as [|x xs IHx]; cbn [fold_right]; [reflexivity|].
  rewrite (IH x), IHx. reflexivity.
Qed.

Lemma maskValue_sameShape m v : SameShape v (maskValue m v).
Proof.
  revert v m. fix IH 1. intros [b|xs] m; cbn [maskValue SameShape]; [reflexivity|].
  revert m. induction xs as [|x xs IHx]; intro m; cbn [SameShape]; [exact I|].
  exact (conj (IH x m) (IHx (N.shiftr m (valueBits x)))).
Qed.

Lemma maskValue_linear_bit m v bit :
  (bit < valueWidth v)%N ->
  N.testbit (linearValue (maskValue m v)) bit = (N.testbit (linearValue v) bit && N.testbit m bit)%bool.
Proof.
  revert v m bit. fix IH 1. intros [b|xs] m bit Hbit; cbn [maskValue valueWidth] in Hbit |- *.
  - cbn [linearValue szValue szWidth].
    rewrite bits.unsigned_and, bits.unsigned_of_Z.
    pose proof (bits.unsigned_range (szValue b) ltac:(lia)) as Rb.
    pose proof (Z.land_nonneg (Zmod.unsigned (szValue b)) (Z.of_N m mod 2 ^ Z.pos (szWidth b))) as Hnn.
    assert (Hge0 : (0 <= Z.land (Zmod.unsigned (szValue b)) (Z.of_N m mod 2 ^ Z.pos (szWidth b)))%Z).
    { apply Hnn. left. exact (proj1 Rb). }
    rewrite <- (Z.testbit_of_N _ bit), Z2N.id by exact Hge0.
    rewrite <- (Z.testbit_of_N (Z.to_N (Zmod.unsigned (szValue b))) bit), Z2N.id by exact (proj1 Rb).
    rewrite Z.land_spec, Z.mod_pow2_bits_low by lia.
    rewrite Z.testbit_of_N. reflexivity.
  - revert m bit Hbit. induction xs as [|x xs IHx]; intros m bit Hbit;
      cbn [fold_right] in Hbit; [lia|].
    cbn [linearValue fold_right].
    pose proof (sameShape_valueWidth x (maskValue m x) (maskValue_sameShape m x)) as Wx.
    rewrite !N.lor_spec, <- (valueWidth_eq_linearWidth (maskValue m x)),
            <- (valueWidth_eq_linearWidth x), <- Wx.
    destruct (N.lt_ge_cases bit (valueWidth x)) as [Hlt|Hge].
    + rewrite !N.shiftl_spec_low by exact Hlt.
      rewrite !Bool.orb_false_r. exact (IH x m bit Hlt).
    + rewrite (linearValue_high_zero (maskValue m x) bit) by (rewrite <- valueWidth_eq_linearWidth, <- Wx; exact Hge).
      rewrite (linearValue_high_zero x bit) by (rewrite <- valueWidth_eq_linearWidth; exact Hge).
      rewrite !Bool.orb_false_l, !N.shiftl_spec_high' by exact Hge.
      cbn [linearValue] in IHx.
      rewrite (IHx (N.shiftr m (valueBits x)) (bit - valueWidth x)%N ltac:(lia)).
      rewrite N.shiftr_spec'.
      f_equal. f_equal. pose proof (valueBits_eq_valueWidth x). lia.
Qed.

Lemma canonicalize_eq_of_persistent_bits d owner sym decl l v1 v2 :
  table_lookup symbol_id_eq_dec sym (symbol_table d) = Some decl ->
  shapeOf d (symbol_type decl) = Some l ->
  conforms l v1 = true ->
  conforms l v2 = true ->
  (forall bit, (bit < sizeOf l)%N ->
    N.testbit (persistentMask d owner sym) bit = true ->
    N.testbit (linearValue v1) bit = N.testbit (linearValue v2) bit) ->
  canonicalize d owner sym v1 = canonicalize d owner sym v2.
Proof.
  intros Td Sh C1 C2 Hbits.
  assert (Hshape : SameShape v1 v2) by exact (sameShape_of_conforms l v1 v2 C1 C2).
  assert (W1 : valueWidth v1 = sizeOf l) by exact (valueWidth_conforms l v1 C1).
  assert (W2 : valueWidth v2 = sizeOf l) by exact (valueWidth_conforms l v2 C2).
  unfold canonicalize.
  destruct (flopsKeyb d owner sym) eqn:Hfk.
  - apply (sameShape_eq_of_linear_bits v1 v2 Hshape).
    intros bit Bit. apply Hbits; [lia|].
    rewrite (persistentMask_pure d owner sym Hfk).
    unfold symbolFullMask, lowOnes, bitsIn. rewrite Td, Sh.
    apply N.ones_spec_low. lia.
  - assert (HshM : SameShape (maskValue (persistentMask d owner sym) v1)
                             (maskValue (persistentMask d owner sym) v2)).
    { apply (sameShape_of_conforms l).
      - rewrite <- (sameShape_conforms_eq l v1 _ (maskValue_sameShape _ v1)). exact C1.
      - rewrite <- (sameShape_conforms_eq l v2 _ (maskValue_sameShape _ v2)). exact C2. }
    apply (sameShape_eq_of_linear_bits _ _ HshM).
    intros bit Bit.
    rewrite <- (sameShape_valueWidth v1 _ (maskValue_sameShape _ v1)) in Bit.
    rewrite (maskValue_linear_bit _ v1 bit Bit), (maskValue_linear_bit _ v2 bit ltac:(lia)).
    destruct (N.testbit (persistentMask d owner sym) bit) eqn:Hp;
      [rewrite !Bool.andb_true_r; exact (Hbits bit ltac:(lia) Hp)
      |rewrite !Bool.andb_false_r; reflexivity].
Qed.

Lemma flopsMatch_of_persistent_step d (W : WF d) s1 s2 r :
  EventStateFit d s1 ->
  EventStateFit d s2 ->
  AllDeclaredPresent d s2 ->
  FlopsMatch d s1 r ->
  (forall q owner sym bit,
    PathOwner d q owner ->
    ChangedLane s1 s2 q sym bit ->
    N.testbit (persistentMask d owner sym) bit = false) ->
  FlopsMatch d s2 r.
Proof.
  intros Fit1 Fit2 Decl2 [Sk1 Fm1] Hnp.
  pose proof (eventStateFit_sameSkeleton d s1 s2 Fit1 Fit2) as Sk12.
  split; [eapply sameSkeleton_trans; [intro p; symmetry; apply Sk12 | exact Sk1]|].
  intros path owner nr ns2 Po Dr Ds2 k v Fr.
  destruct (proj2 (Sk12 path) (ex_intro _ ns2 Ds2)) as [ns1 Ds1].
  destruct (Fm1 path owner nr ns1 Po Dr Ds1 k v Fr) as [vs1 [Fs1 Canon1]].
  destruct (eventStateFit_descend_owner d s1 path ns1 Fit1 Ds1) as [o1 [Po1 Env1]].
  assert (o1 = owner) by exact (pathOwner_det d path o1 owner Po1 Po). subst o1.
  destruct (Env1 (InstanceSlot (symbolOfKey k)) vs1
    ltac:(cbn [lookup enter own]; now rewrite symbolOfKey_inverse, Fs1)) as [l [SL Vf1]].
  destruct SL as [sym [decl [Td [So At]]]].
  pose proof (slotOf_instance_slot owner sym decl (symbolOfKey k) So) as Hsym.
  assert (Hkey : k = symbolKey sym) by (rewrite <- Hsym; symmetry; apply symbolOfKey_inverse).
  subst k. rewrite symbolOfKey_symbolKey in Canon1, So |- *.
  pose proof (shape_complete d (symbol_type decl) l W At) as Sh.
  pose proof (proj2 (conforms_exact l vs1) Vf1) as C1.
  assert (SLsym : SlotLayout d owner (InstanceSlot sym) l)
    by (exists sym, decl; repeat split; assumption).
  destruct (slotLayout_declared_static d W owner sym l SLsym) as [decl0 [Hds0 Sh0]].
  destruct (Decl2 path owner ns2 sym decl0 l Po Ds2 Hds0 Sh0) as [vs2 Fs2].
  exists vs2. split; [exact Fs2|].
  rewrite <- Canon1.
  destruct (eventStateFit_descend_owner d s2 path ns2 Fit2 Ds2) as [o2 [Po2 Env2]].
  assert (o2 = owner) by exact (pathOwner_det d path o2 owner Po2 Po). subst o2.
  pose proof (envFits_slot_layout_unique d W owner (enter ns2) sym vs2 decl l Env2 Fs2 Td Sh) as C2.
  symmetry.
  apply (canonicalize_eq_of_persistent_bits d owner sym decl l vs1 vs2 Td Sh C1 C2).
  intros bit Bit Hp.
  destruct (ChangedLane_dec s1 s2 path sym bit) as [Hch|Hnch].
  - exfalso. pose proof (Hnp path owner sym bit Po Hch). congruence.
  - unfold ChangedLane in Hnch.
    rewrite (laneObservation_fullOf_present s1 path (symbolKey sym) bit ns1 vs1 Ds1 Fs1
      ltac:(rewrite (linearWidth_conforms_eq l vs1 C1); exact Bit)) in Hnch.
    rewrite (laneObservation_fullOf_present s2 path (symbolKey sym) bit ns2 vs2 Ds2 Fs2
      ltac:(rewrite (linearWidth_conforms_eq l vs2 C2); exact Bit)) in Hnch.
    destruct (N.testbit (linearValue vs1) bit), (N.testbit (linearValue vs2) bit);
      try reflexivity; exfalso; apply Hnch; discriminate.
Qed.

Lemma execStep_comb_nonpersist d clocks h c c' :
  StaticValid d ->
  SchedulerInv d clocks h c ->
  (forall ev, In ev (cfg_active c) -> exists drv, ev = EvComb drv) ->
  cfg_nba c = [] ->
  ExecStep d clocks h c c' ->
  forall q owner sym bit,
    PathOwner d q owner ->
    ChangedLane (cfg_store c) (cfg_store c') q sym bit ->
    N.testbit (persistentMask d owner sym) bit = false.
Proof.
  intros Valid Inv Hcomb Hnba Hstep q owner sym bit Po Hch.
  destruct (execStep_comb_only_step d clocks h c c' Hcomb Hnba Hstep)
    as [_ [_ [(l1 & l2 & drv & eff & Ha & Hr & He & _ & _) | (_ & _ & _ & _ & _ & Hs' & _)]]].
  - assert (InAct : In (EvComb drv) (cfg_active c)) by (rewrite Ha; apply in_or_app; right; now left).
    destruct Inv as (Fit & Decl & HcAct & _).
    pose proof (HcAct drv InAct) as InDrv.
    pose proof (runDriver_write_footprint d clocks h drv (cfg_store c) eff (cfg_store c')
      Valid InDrv Fit Decl Hr He q sym bit Hch) as Hwl.
    exact (comb_write_disjoint_persistent d clocks drv q owner sym bit Valid InDrv Hwl).
  - exfalso. rewrite Hs' in Hch. exact (Hch eq_refl).
Qed.

Lemma execSteps_comb_only_nonpersist d clocks h c c' :
  StaticValid d ->
  uniqueInputTargets d = true ->
  SchedulerInv d clocks h c ->
  (forall ev, In ev (cfg_active c) -> exists drv, ev = EvComb drv) ->
  cfg_nba c = [] ->
  ExecSteps d clocks h c c' ->
  forall q owner sym bit,
    PathOwner d q owner ->
    ChangedLane (cfg_store c) (cfg_store c') q sym bit ->
    N.testbit (persistentMask d owner sym) bit = false.
Proof.
  intros Valid Huniq Inv Hcomb Hnba Hsteps.
  revert Inv Hcomb Hnba.
  induction Hsteps as [c0 | c1 c2 c3 H12 H23 IH] using execSteps_ind_left;
    intros Inv Hcomb Hnba q owner sym bit Po Hch.
  - exfalso. exact (Hch eq_refl).
  - destruct (execStep_comb_only_step d clocks h c1 c2 Hcomb Hnba H12) as [Hc2 [Hn2 _]].
    destruct (ChangedLane_dec (cfg_store c1) (cfg_store c2) q sym bit) as [Hch12 | Hnch12].
    + exact (execStep_comb_nonpersist d clocks h c1 c2 Valid Inv Hcomb Hnba H12 q owner sym bit Po Hch12).
    + apply (IH (schedulerInv_step d clocks h c1 c2 Valid Huniq Inv H12) Hc2 Hn2 q owner sym bit Po).
      unfold ChangedLane in Hch, Hnch12 |- *.
      destruct (option_eq_dec_local Bool.bool_dec
        (laneObservation (fullOf (cfg_store c1)) q (symbolKey sym) bit)
        (laneObservation (fullOf (cfg_store c2)) q (symbolKey sym) bit)) as [Heq|Hne];
        [congruence | contradiction].
Qed.

Lemma execSteps_comb_only_preserves_flopsMatch d clocks h r c c' :
  StaticValid d ->
  uniqueInputTargets d = true ->
  SchedulerInv d clocks h c ->
  (forall ev, In ev (cfg_active c) -> exists drv, ev = EvComb drv) ->
  cfg_nba c = [] ->
  FlopsMatch d (cfg_store c) r ->
  ExecSteps d clocks h c c' ->
  FlopsMatch d (cfg_store c') r.
Proof.
  intros Valid Huniq Inv Hcomb Hnba Fm Hsteps.
  pose proof (schedulerInv_steps d clocks h c c' Valid Huniq Inv Hsteps) as Inv'.
  apply (flopsMatch_of_persistent_step d (proj1 Valid) (cfg_store c) (cfg_store c') r
    (proj1 Inv) (proj1 Inv') (proj1 (proj2 Inv')) Fm).
  exact (execSteps_comb_only_nonpersist d clocks h c c' Valid Huniq Inv Hcomb Hnba Hsteps).
Qed.

Lemma execSteps_comb_only_preserves_nba_eq d clocks h c c' :
  (forall ev, In ev (cfg_active c) -> exists drv, ev = EvComb drv) ->
  cfg_nba c' = cfg_nba c ->
  ExecSteps d clocks h c c' ->
  (forall ev, In ev (cfg_active c') -> exists drv, ev = EvComb drv) /\
  ExecSteps d clocks h
    (mkEventConfig (cfg_store c) (cfg_active c) [] (cfg_faults c))
    (mkEventConfig (cfg_store c') (cfg_active c') [] (cfg_faults c')).
Proof.
  intros Hcomb HnbaEq Hsteps.
  assert (Hgen : forall c1 c2,
    ExecSteps d clocks h c1 c2 ->
    (forall ev, In ev (cfg_active c1) -> exists drv, ev = EvComb drv) ->
    (cfg_nba c2 = [] \/ cfg_nba c2 = cfg_nba c1) /\
    (cfg_nba c2 = cfg_nba c1 ->
      (forall ev, In ev (cfg_active c2) -> exists drv, ev = EvComb drv) /\
      ExecSteps d clocks h
        (mkEventConfig (cfg_store c1) (cfg_active c1) [] (cfg_faults c1))
        (mkEventConfig (cfg_store c2) (cfg_active c2) [] (cfg_faults c2)))).
  { intros c1 c2 Hs.
    induction Hs as [c0 | c1 c2 c3 H12 H23 IH] using execSteps_ind_left; intro Hc1.
    - split; [right; reflexivity | intros _; split; [exact Hc1 | apply execSteps_refl]].
    - assert (HnoEdge : forall c0 c0',
        ExecSteps d clocks h c0 c0' ->
        (forall e, ~ In (EvEdge e) (cfg_active c0)) ->
        cfg_nba c0 = [] ->
        cfg_nba c0' = []).
      { intros a b Hab. induction Hab as [x | x y z Hxy Hyz IHz] using execSteps_ind_left;
          intros Hne Hn0; [exact Hn0|].
        inversion Hxy; subst; cbn [cfg_active cfg_nba] in *; try contradiction.
        - apply IHz; [|exact Hn0]. intros e Hin. apply in_app_or in Hin as [Hin|Hin].
          + apply (Hne e). apply in_app_or in Hin as [Hin|Hin]; apply in_or_app;
              [left; exact Hin | right; right; exact Hin].
          + apply in_map_iff in Hin as [? [Heq _]]. discriminate.
        - apply IHz; [|exact Hn0]. intros e Hin. apply (Hne e).
          apply in_app_or in Hin as [Hin|Hin]; apply in_or_app;
            [left; exact Hin | right; right; exact Hin].
        - apply IHz; [|exact Hn0]. intros e Hin. apply (Hne e).
          apply in_app_or in Hin as [Hin|Hin]; apply in_or_app;
            [left; exact Hin | right; right; exact Hin].
        - apply IHz; [|exact Hn0]. intros e Hin. apply (Hne e).
          apply in_app_or in Hin as [Hin|Hin]; apply in_or_app;
            [left; exact Hin | right; right; exact Hin].
        - exfalso. apply (Hne e). apply in_or_app; right; now left.
        - apply IHz; [|exact Hn0]. intros e Hin. apply in_app_or in Hin as [Hin|Hin].
          + apply (Hne e). apply in_app_or in Hin as [Hin|Hin]; apply in_or_app;
              [left; exact Hin | right; right; exact Hin].
          + apply in_map_iff in Hin as [? [Heq _]]. discriminate. }
      inversion H12; subst; cbn [cfg_store cfg_active cfg_nba cfg_faults] in *.
      + (* StepCombDone *)
        assert (Hc2 : forall ev, In ev ((l1 ++ l2) ++ map EvComb (triggeredComb d clocks s s')) ->
          exists drv0, ev = EvComb drv0).
        { intros ev Hin. apply in_app_or in Hin as [Hin|Hin].
          - apply Hc1. apply in_app_or in Hin as [Hin|Hin]; apply in_or_app;
              [left; exact Hin | right; right; exact Hin].
          - apply in_map_iff in Hin as [d0 [<- _]]. eauto. }
        destruct (IH Hc2) as [Hdisj Himp]. split; [exact Hdisj|].
        intro Heq. destruct (Himp Heq) as [Hc3 Hst23]. split; [exact Hc3|].
        eapply execSteps_trans; [|exact Hst23]. apply execSteps_step.
        exact (StepCombDone d clocks h s l1 l2 drv [] faults eff s' H H0).
      + (* StepCombUnsafe *)
        assert (Hc2 : forall ev, In ev (l1 ++ l2) -> exists drv0, ev = EvComb drv0).
        { intros ev Hin. apply Hc1. apply in_app_or in Hin as [Hin|Hin]; apply in_or_app;
            [left; exact Hin | right; right; exact Hin]. }
        destruct (IH Hc2) as [Hdisj Himp]. split; [exact Hdisj|].
        intro Heq. destruct (Himp Heq) as [Hc3 Hst23]. split; [exact Hc3|].
        eapply execSteps_trans; [|exact Hst23]. apply execSteps_step.
        exact (StepCombUnsafe d clocks h s l1 l2 drv [] faults H).
      + (* StepCombMissing *)
        assert (Hc2 : forall ev, In ev (l1 ++ l2) -> exists drv0, ev = EvComb drv0).
        { intros ev Hin. apply Hc1. apply in_app_or in Hin as [Hin|Hin]; apply in_or_app;
            [left; exact Hin | right; right; exact Hin]. }
        destruct (IH Hc2) as [Hdisj Himp]. split; [exact Hdisj|].
        intro Heq. destruct (Himp Heq) as [Hc3 Hst23]. split; [exact Hc3|].
        eapply execSteps_trans; [|exact Hst23]. apply execSteps_step.
        exact (StepCombMissing d clocks h s l1 l2 drv [] faults H).
      + (* StepCombExhausted *)
        assert (Hc2 : forall ev, In ev (l1 ++ l2) -> exists drv0, ev = EvComb drv0).
        { intros ev Hin. apply Hc1. apply in_app_or in Hin as [Hin|Hin]; apply in_or_app;
            [left; exact Hin | right; right; exact Hin]. }
        destruct (IH Hc2) as [Hdisj Himp]. split; [exact Hdisj|].
        intro Heq. destruct (Himp Heq) as [Hc3 Hst23]. split; [exact Hc3|].
        eapply execSteps_trans; [|exact Hst23]. apply execSteps_step.
        exact (StepCombExhausted d clocks h s l1 l2 drv [] faults H).
      + (* StepEdge: impossible *)
        exfalso. destruct (Hc1 (EvEdge e) ltac:(apply in_or_app; right; now left)) as [? ?]. discriminate.
      + (* ExecMoveNBA *)
        assert (Hn3 : cfg_nba c3 = []).
        { apply (HnoEdge _ _ H23); [|reflexivity].
          intros e Hin. apply in_map_iff in Hin as [? [Heq _]]. discriminate. }
        split; [left; exact Hn3|]. intro Heq. exfalso. congruence.
      + (* StepNBA: impossible *)
        exfalso. destruct (Hc1 (EvNBA ev) ltac:(apply in_or_app; right; now left)) as [? ?]. discriminate. }
  exact (proj2 (Hgen c c' Hsteps Hcomb) HnbaEq).
Qed.

(* ========================================================================= *)
(* 4b. DrivenLane, Key-Domain Preservation & Non-Driven Lane Preservation    *)
(* ========================================================================= *)

Definition DrivenLane (d : TypedDesign) (clocks : list SymbolId)
    (path : list InstanceId) (sym : SymbolId) (bit : N) : Prop :=
  (path = [] /\ inputKeyb d clocks (rootInstance d) sym = true) \/
  (exists drv, In drv (enumerateDrivers d clocks (fun _ => false)) /\
               DriverWriteLane d drv path sym bit) \/
  (exists e, In e (enumerateEdges d) /\
             (EdgeBlockLane d (edge_path e) (edge_proc e) path sym bit \/
              EdgeWriteLane d (edge_path e) (edge_proc e) path sym bit)).

Lemma execStep_preserves_keys d clocks h c c' :
  StaticValid d ->
  SchedulerInv d clocks h c ->
  ExecStep d clocks h c c' ->
  forall path n1 n2 k,
    descend path (cfg_store c) = Some n1 ->
    descend path (cfg_store c') = Some n2 ->
    PositiveMap.find k (variables n1) = None <->
    PositiveMap.find k (variables n2) = None.
Proof.
  intros Valid (Fit & Decl & HcAct & HeAct & HnAct & _) Hstep path n1 n2 k D1 D2.
  pose proof (proj1 Valid) as W.
  inversion Hstep; subst; cbn [cfg_store cfg_active] in *.
  - assert (InDrv : In drv (enumerateDrivers d clocks (fun _ => false)))
      by (apply HcAct; apply in_or_app; right; now left).
    exact (applyEffectEvent_same_keys d W eff s s' Fit Decl
      (runDriver_writeTargetsFit d clocks h drv s eff Valid InDrv H) H0 path n1 n2 k D1 D2).
  - rewrite D1 in D2. injection D2 as <-. tauto.
  - rewrite D1 in D2. injection D2 as <-. tauto.
  - rewrite D1 in D2. injection D2 as <-. tauto.
  - assert (InE : In e (enumerateEdges d))
      by (apply HeAct; apply in_or_app; right; now left).
    destruct (enumerateEdges_props d e InE) as [Hpo [_ [InP _]]].
    destruct (isolatedEdge_writeTargetsFit d W (edge_proc_id e) h
      (edge_proc e) (edge_path e) (fullEnv (enter n)) bs ns InP Hpo H0) as [WtfB _].
    exact (applyWritesAtPath_same_keys d W (edge_path e) s bs s' Fit Decl WtfB H1 path n1 n2 k D1 D2).
  - rewrite D1 in D2. injection D2 as <-. tauto.
  - assert (Hwf : NbaEventWellFormed d ev)
      by (apply HnAct; apply in_or_app; right; now left).
    destruct Hwf as [e [_ [_ [WtfN _]]]].
    exact (applyWritesAtPath_same_keys d W (nba_path ev) s (nba_writes ev) s' Fit Decl WtfN H path n1 n2 k D1 D2).
Qed.

Lemma execSteps_preserves_keys d clocks h c c' :
  StaticValid d ->
  uniqueInputTargets d = true ->
  SchedulerInv d clocks h c ->
  ExecSteps d clocks h c c' ->
  forall path n1 n2 k,
    descend path (cfg_store c) = Some n1 ->
    descend path (cfg_store c') = Some n2 ->
    PositiveMap.find k (variables n1) = None <->
    PositiveMap.find k (variables n2) = None.
Proof.
  intros Valid Huniq Inv Hsteps. revert Inv.
  induction Hsteps as [c0 | c1 c2 c3 H12 H23 IH] using execSteps_ind_left;
    intros Inv path n1 n2 k D1 D2.
  - rewrite D1 in D2. injection D2 as <-. tauto.
  - pose proof (schedulerInv_step d clocks h c1 c2 Valid Huniq Inv H12) as Inv2.
    pose proof (eventStateFit_sameSkeleton d (cfg_store c1) (cfg_store c2) (proj1 Inv) (proj1 Inv2)) as Sk12.
    destruct (proj1 (Sk12 path) (ex_intro _ n1 D1)) as [nm Dm].
    pose proof (execStep_preserves_keys d clocks h c1 c2 Valid Inv H12 path n1 nm k D1 Dm) as Hk1.
    pose proof (IH Inv2 path nm n2 k Dm D2) as Hk2.
    tauto.
Qed.

Lemma execStep_preserves_nondriven d clocks h c c' :
  StaticValid d ->
  SchedulerInv d clocks h c ->
  ExecStep d clocks h c c' ->
  forall path sym bit,
    ~ DrivenLane d clocks path sym bit ->
    laneObservation (fullOf (cfg_store c')) path (symbolKey sym) bit =
    laneObservation (fullOf (cfg_store c)) path (symbolKey sym) bit.
Proof.
  intros Valid Inv Hstep path sym bit Hnd.
  destruct (ChangedLane_dec (cfg_store c) (cfg_store c') path sym bit) as [Hch|Hnch].
  - exfalso. apply Hnd.
    destruct (execStep_changedLane_in_write d clocks h c c' Valid Inv Hstep path sym bit Hch)
      as [(drv & _ & InDrv & Hwl) | [(e & _ & InE & Hbl) | (ev & e & _ & InE & _ & Hew)]].
    + right. left. exists drv. exact (conj InDrv Hwl).
    + right. right. exists e. split; [exact InE | left; exact Hbl].
    + right. right. exists e. split; [exact InE | right; exact Hew].
  - unfold ChangedLane in Hnch.
    destruct (option_eq_dec_local Bool.bool_dec
      (laneObservation (fullOf (cfg_store c)) path (symbolKey sym) bit)
      (laneObservation (fullOf (cfg_store c')) path (symbolKey sym) bit)) as [Heq|Hne];
      [symmetry; exact Heq | contradiction].
Qed.

Lemma execSteps_preserves_nondriven d clocks h c c' :
  StaticValid d ->
  uniqueInputTargets d = true ->
  SchedulerInv d clocks h c ->
  ExecSteps d clocks h c c' ->
  forall path sym bit,
    ~ DrivenLane d clocks path sym bit ->
    laneObservation (fullOf (cfg_store c')) path (symbolKey sym) bit =
    laneObservation (fullOf (cfg_store c)) path (symbolKey sym) bit.
Proof.
  intros Valid Huniq Inv Hsteps. revert Inv.
  induction Hsteps as [c0 | c1 c2 c3 H12 H23 IH] using execSteps_ind_left;
    intros Inv path sym bit Hnd; [reflexivity|].
  pose proof (schedulerInv_step d clocks h c1 c2 Valid Huniq Inv H12) as Inv2.
  transitivity (laneObservation (fullOf (cfg_store c2)) path (symbolKey sym) bit).
  - exact (IH Inv2 path sym bit Hnd).
  - exact (execStep_preserves_nondriven d clocks h c1 c2 Valid Inv H12 path sym bit Hnd).
Qed.

Lemma writeRootInputs_preserves_keys_and_nondriven d clocks s_prev i s0 :
  WF d ->
  EventStateFit d s_prev ->
  AllDeclaredPresent d s_prev ->
  writeRootInputs d clocks s_prev i = Done s0 ->
  (forall path n1 n2 k,
     descend path s_prev = Some n1 ->
     descend path s0 = Some n2 ->
     PositiveMap.find k (variables n1) = None <->
     PositiveMap.find k (variables n2) = None) /\
  (forall path sym bit,
     ~ DrivenLane d clocks path sym bit ->
     laneObservation (fullOf s0) path (symbolKey sym) bit =
     laneObservation (fullOf s_prev) path (symbolKey sym) bit).
Proof.
  intros W Fit Decl Hw.
  destruct (writeRootInputs_sound d clocks s_prev i s0 Fit Hw)
    as [_ [_ [[EnvI _] [Sk [Hnone Hnonempty]]]]].
  pose proof Hw as Hw0.
  unfold writeRootInputs in Hw0.
  destruct (localCheck d (rootInstance d) (inputKeyb d clocks (rootInstance d)) i && noChildren i)
    eqn:Hchk; [|discriminate].
  apply andb_true_iff in Hchk as [Hloc _].
  injection Hw0 as Hs0.
  split.
  - intros path n1 n2 k D1 D2.
    destruct path as [|j rest].
    + cbn [descend] in D1, D2. injection D1 as <-. injection D2 as <-.
      rewrite <- Hs0. destruct s_prev as [vs cs]. cbn [save variables own].
      rewrite overlayValues_find.
      destruct (PositiveMap.find k (variables i)) as [vi|] eqn:Fi; [|tauto].
      split; [intro Hn|discriminate].
      exfalso.
      destruct (EnvI (InstanceSlot (symbolOfKey k)) vi
        ltac:(cbn [lookup enter own]; now rewrite symbolOfKey_inverse, Fi)) as [l [SL _]].
      destruct (slotLayout_declared_static d W (rootInstance d) (symbolOfKey k) l SL)
        as [decl [Hds Sh]].
      destruct (Decl [] (rootInstance d) (Node vs cs) (symbolOfKey k) decl l
        (Here d (rootInstance d)) eq_refl Hds Sh) as [v0 Fv0].
      cbn [variables] in Fv0. rewrite symbolOfKey_inverse in Fv0. congruence.
    + rewrite (Hnonempty (j :: rest) n1 n2 k ltac:(discriminate) D1 D2). tauto.
  - intros path sym bit Hnd.
    destruct path as [|j rest].
    + destruct (PositiveMap.find (symbolKey sym) (variables i)) as [vi|] eqn:Fi.
      * exfalso. apply Hnd. left. split; [reflexivity|].
        unfold localCheck in Hloc. rewrite forallb_forall in Hloc.
        specialize (Hloc (symbolKey sym, vi) (PositiveMap.elements_correct _ _ Fi)).
        cbn [fst snd] in Hloc. rewrite symbolOfKey_symbolKey in Hloc.
        apply andb_true_iff in Hloc as [Hkey _]. exact Hkey.
      * rewrite !laneObservation_fullOf_lookup. unfold lookupEventValue.
        cbn [descend]. rewrite (Hnone (symbolKey sym) Fi). reflexivity.
    + rewrite !laneObservation_fullOf_lookup. unfold lookupEventValue.
      destruct (descend (j :: rest) s_prev) as [n1|] eqn:D1;
      destruct (descend (j :: rest) s0) as [n2|] eqn:D2;
        try reflexivity;
        try (exfalso; destruct (proj1 (Sk (j :: rest)) (ex_intro _ n1 D1)); congruence);
        try (exfalso; destruct (proj2 (Sk (j :: rest)) (ex_intro _ n2 D2)); congruence).
      rewrite (Hnonempty (j :: rest) n1 n2 (symbolKey sym) ltac:(discriminate) D1 D2). reflexivity.
Qed.

Theorem trsI_preserves_keys_and_nondriven d clocks h i s_prev s_mid :
  StaticValid d ->
  uniqueInputTargets d = true ->
  EventStateFit d s_prev ->
  AllDeclaredPresent d s_prev ->
  AllCombConsistent d clocks h s_prev ->
  TrsI d clocks h i s_prev s_mid ->
  (forall path n1 n2 k,
     descend path s_prev = Some n1 ->
     descend path s_mid = Some n2 ->
     PositiveMap.find k (variables n1) = None <->
     PositiveMap.find k (variables n2) = None) /\
  (forall path sym bit,
     ~ DrivenLane d clocks path sym bit ->
     laneObservation (fullOf s_mid) path (symbolKey sym) bit =
     laneObservation (fullOf s_prev) path (symbolKey sym) bit).
Proof.
  intros Valid Huniq Fit Decl Cons [s0 [c1 [Hw [[Hsteps _] Hstore]]]].
  subst s_mid.
  destruct (writeRootInputs_preserves_keys_and_nondriven d clocks s_prev i s0
    (proj1 Valid) Fit Decl Hw) as [Hkw Hndw].
  pose proof (schedulerInv_trsI_start d clocks h s_prev i s0 Valid Fit Decl Cons Hw) as Inv0.
  pose proof (writeRootInputs_sound d clocks s_prev i s0 Fit Hw) as [Fit0 _].
  pose proof (eventStateFit_sameSkeleton d s_prev s0 Fit Fit0) as Sk0.
  split.
  - intros path n1 n2 k D1 D2.
    destruct (proj1 (Sk0 path) (ex_intro _ n1 D1)) as [n0 D0].
    pose proof (Hkw path n1 n0 k D1 D0) as H1.
    pose proof (execSteps_preserves_keys d clocks h _ c1 Valid Huniq Inv0 Hsteps path n0 n2 k D0 D2) as H2.
    tauto.
  - intros path sym bit Hnd.
    transitivity (laneObservation (fullOf s0) path (symbolKey sym) bit).
    + exact (execSteps_preserves_nondriven d clocks h _ c1 Valid Huniq Inv0 Hsteps path sym bit Hnd).
    + exact (Hndw path sym bit Hnd).
Qed.

Theorem trsC_preserves_keys_and_nondriven d clocks h s_mid s_next :
  StaticValid d ->
  uniqueInputTargets d = true ->
  EventStateFit d s_mid ->
  AllDeclaredPresent d s_mid ->
  AllCombConsistent d clocks h s_mid ->
  TrsC d clocks h s_mid s_next ->
  (forall path n1 n2 k,
     descend path s_mid = Some n1 ->
     descend path s_next = Some n2 ->
     PositiveMap.find k (variables n1) = None <->
     PositiveMap.find k (variables n2) = None) /\
  (forall path sym bit,
     ~ DrivenLane d clocks path sym bit ->
     laneObservation (fullOf s_next) path (symbolKey sym) bit =
     laneObservation (fullOf s_mid) path (symbolKey sym) bit).
Proof.
  intros Valid Huniq Fit Decl Cons [c1 [[Hsteps _] Hstore]].
  subst s_next.
  pose proof (schedulerInv_trsC_start d clocks h s_mid Fit Decl Cons) as Inv0.
  split.
  - exact (execSteps_preserves_keys d clocks h _ c1 Valid Huniq Inv0 Hsteps).
  - exact (execSteps_preserves_nondriven d clocks h _ c1 Valid Huniq Inv0 Hsteps).
Qed.





(* ========================================================================= *)
(* 5. Blocker-Cone Draining & Computable Acyclicity Discharge                *)
(* ========================================================================= *)

Definition all_blockers (d : TypedDesign) : list Span :=
  flat_map snd (blockers d).

Definition BlockerLane (d : TypedDesign) (sym : SymbolId) (bit : N) : Prop :=
  exists sp, Influences (combFlows d) (all_blockers d) sp /\ SpanCoversLane sp sym bit.

Definition InBlockerCone (d : TypedDesign) (clocks : list SymbolId)
    (drv : LocatedDriver) : Prop :=
  In drv (enumerateDrivers d clocks (fun _ => false)) /\
  exists q sym bit, BlockerLane d sym bit /\ DriverReadLane d drv q sym bit.

Definition CombStepEnabled (d : TypedDesign) (clocks : list SymbolId) (h : nat)
    (s : EventState) (drv : LocatedDriver) : Prop :=
  runDriver d clocks emptyComb h drv (fullOf s) <> Invalid.

Definition ActiveDrainsAfterBlockers (d : TypedDesign) (clocks : list SymbolId)
    (h : nat) : Prop :=
  forall c,
    SchedulerInv d clocks h c ->
    (forall ev, In ev (cfg_active c) ->
      exists drv, ev = EvComb drv /\ InBlockerCone d clocks drv) ->
    exists c',
      ExecSteps d clocks h c c' /\
      cfg_active c' = [] /\
      cfg_nba c' = cfg_nba c /\
      (forall q sym bit, ChangedLane (cfg_store c) (cfg_store c') q sym bit -> BlockerLane d sym bit).

Definition DriverFeeds (d : TypedDesign) (drv1 drv2 : LocatedDriver) : Prop :=
  exists path sym bit,
    DriverWriteLane d drv1 path sym bit /\ DriverReadLane d drv2 path sym bit.

Inductive TopoOrdered (d : TypedDesign) : list LocatedDriver -> Prop :=
| TopoNil : TopoOrdered d []
| TopoCons : forall drv rest,
    ~ DriverFeeds d drv drv ->
    (forall d2, In d2 rest -> ~ DriverFeeds d d2 drv) ->
    TopoOrdered d rest ->
    TopoOrdered d (drv :: rest).

Definition BlockerConeOrder (d : TypedDesign) (clocks : list SymbolId)
    (topo : list LocatedDriver) : Prop :=
  (forall drv, InBlockerCone d clocks drv -> In drv topo) /\
  TopoOrdered d topo.

Lemma all_blockers_nil_of_edgeRows d :
  (forall id p, In (id, p) (edgeRows d) -> bodyWrites d true p = []) ->
  all_blockers d = [].
Proof.
  intro H. unfold all_blockers, blockers.
  induction (edgeRows d) as [|[id p] rest IH]; cbn [map flat_map snd]; [reflexivity|].
  rewrite (H id p (or_introl eq_refl)). cbn [app].
  exact (IH (fun id0 p0 Hin => H id0 p0 (or_intror Hin))).
Qed.

Lemma influences_nil flows sp : ~ Influences flows [] sp.
Proof.
  intro H. induction H as [s Hs | s f x y _ IH _ _ _ _]; [exact Hs | exact IH].
Qed.

Theorem activeDrains_of_no_blocking_writes d clocks h :
  all_blockers d = [] ->
  ActiveDrainsAfterBlockers d clocks h.
Proof.
  intros Hnil c _ Hact.
  destruct (cfg_active c) as [|ev rest] eqn:Ha.
  - exists c. split; [apply execSteps_refl | split; [exact Ha | split; [reflexivity | intros ? ? ? Hch; exfalso; exact (Hch eq_refl)]]].
  - exfalso. destruct (Hact ev (or_introl eq_refl)) as [drv [_ [_ [q [sym [bit [[sp [Hinf _]] _]]]]]]].
    rewrite Hnil in Hinf. exact (influences_nil (combFlows d) sp Hinf).
Qed.

Lemma comb_driver_read_in_combFlows d clocks drv q sp_r :
  StaticValid d ->
  In drv (enumerateDrivers d clocks (fun _ => false)) ->
  In (q, sp_r) (DriverReadSpans d drv) ->
  exists f, In f (combFlows d) /\ In sp_r (sources f).
Proof.
  intros Valid InDrv HinR.
  pose proof (enumerateDrivers_static_origin d Valid clocks (fun _ => false) drv InDrv) as Orig.
  unfold DriverReadSpans in HinR.
  destruct (driver_body drv) as [own c|id|parent child id binding|parent child id binding|parent child] eqn:Hbody;
    cbn [StaticDriverOrigin] in Orig.
  - destruct Orig as [_ [[row InCont] _]].
    apply in_map_iff in HinR as [sp [Heq InSp]]. injection Heq as _ <-.
    exists (Flow (reads d (continuous_value c) ++ indices d (continuous_target c))
                 (writes d (continuous_target c))).
    split; [|exact InSp].
    unfold combFlows. apply in_or_app; right; apply in_or_app; left.
    apply in_map_iff. exists (row, c). auto.
  - destruct Orig as [p [InProc [_ Hcomb]]].
    pose proof (proj2 (lookup_spec process_id_eq_dec (process_table d) id p
      (origin_process_unique d Valid)) InProc) as Tp.
    rewrite Tp in HinR. apply in_map_iff in HinR as [sp [Heq InSp]]. injection Heq as _ <-.
    exists (Flow (bodyReads d p) (bodyWrites d false p)).
    split; [|exact InSp].
    unfold combFlows. apply in_or_app; left.
    apply in_flat_map. exists (id, p). split; [exact InProc|].
    cbn [snd]. rewrite (combProcess_edgeProcess_false p Hcomb). now left.
  - destruct Orig as [_ [_ [sub [a [p [_ [_ [_ [_ [_ [Tp [_ [_ [_ [_ InConn]]]]]]]]]]]]]]].
    destruct binding as [x|x| | |]; try contradiction;
      apply in_map_iff in HinR as [sp [Heq InSp]]; injection Heq as _ <-;
      exists (Flow (reads d x) [portSpan d p]); (split; [|exact InSp]);
      unfold combFlows; apply in_or_app; right; apply in_or_app; right;
      apply in_flat_map; eexists; (split; [exact InConn | now left]).
  - destruct (enumerateDrivers_origin d clocks (fun _ => false) drv InDrv) as [eo [_ [_ Eb]]].
    assert (Hov : exists tgt ctxOut, binding = OutputValue tgt ctxOut).
    { rewrite Hbody in Eb.
      inversion Eb as [| | child0 sub0 a0 b0 _ _ _ _ Hass0 |]; subst.
      unfold associationDriver in Hass0.
      destruct (table_lookup port_id_eq_dec (associated_port a0) (port_table d)) as [p0|]; [|contradiction].
      destruct (port_direction p0), (association_binding a0); try contradiction;
        try (destruct (memberb symbol_id_eq_dec (port_internal p0) clocks); [contradiction|]);
        destruct Hass0 as [Heq|[]]; try discriminate.
      injection Heq as _ _ _ <-. eauto. }
    destruct Hov as [tgt [ctxOut ->]].
    destruct Orig as [_ [_ [sub [a [p [_ [_ [_ [_ [_ [Tp [_ [_ [_ [_ [InConn _]]]]]]]]]]]]]]]].
    rewrite Tp in HinR.
    exists (Flow (portSpan d p :: indices d tgt) (writes d tgt)).
    split.
    + unfold combFlows. apply in_or_app; right; apply in_or_app; right.
      apply in_flat_map. exists (id, p, OutputValue tgt ctxOut). split; [exact InConn | now left].
    + destruct HinR as [Heq|HinR]; [injection Heq as _ <-; now left|].
      apply in_map_iff in HinR as [sp [Heq InSp]]. injection Heq as _ <-. right. exact InSp.
  - destruct Orig as [_ [Hext _]]. discriminate.
Qed.

Theorem activeDrains_of_blockers_disjoint_comb_reads d clocks h :
  StaticValid d ->
  (forall sp_b f x,
    In sp_b (all_blockers d) ->
    In f (combFlows d) ->
    In x (sources f) ->
    ~ Overlaps sp_b x) ->
  ActiveDrainsAfterBlockers d clocks h.
Proof.
  intros Valid Hdisj c _ Hact.
  assert (Hdirect : forall sp, Influences (combFlows d) (all_blockers d) sp -> In sp (all_blockers d)).
  { intros sp Hinf. induction Hinf as [s Hs | s f x y _ IHs Hf Hx Hov _]; [exact Hs|].
    exfalso. exact (Hdisj s f x IHs Hf Hx Hov). }
  destruct (cfg_active c) as [|ev rest] eqn:Ha.
  - exists c. split; [apply execSteps_refl | split; [exact Ha | split; [reflexivity | intros ? ? ? Hch; exfalso; exact (Hch eq_refl)]]].
  - exfalso.
    destruct (Hact ev (or_introl eq_refl))
      as [drv [_ [InDrv [q [sym [bit [[sp_b [Hinf HcovB]] [sp_r [HinR HcovR]]]]]]]]].
    apply Hdirect in Hinf.
    destruct (comb_driver_read_in_combFlows d clocks drv q sp_r Valid InDrv HinR) as [f [InF InSrc]].
    exact (Hdisj sp_b f sp_r Hinf InF InSrc (spanCoversLane_overlaps sp_b sp_r sym bit HcovB HcovR)).
Qed.

(* Topological drain proof for acyclic blocker cone *)

Lemma topoOrdered_app_split d prefix drv rest :
  TopoOrdered d (prefix ++ drv :: rest) ->
  ~ DriverFeeds d drv drv /\
  (forall d0, In d0 prefix -> ~ DriverFeeds d drv d0) /\
  (forall d2, In d2 rest -> ~ DriverFeeds d d2 drv).
Proof.
  induction prefix as [|hd tl IH]; intro H; cbn [app] in H.
  - inversion H; subst. repeat split; [assumption | intros ? [] | assumption].
  - inversion H as [|? ? Hns Htail Hrest]; subst.
    destruct (IH Hrest) as [Hself [Hpre Hpost]].
    repeat split; [exact Hself | | exact Hpost].
    intros d0 [<-|Hd0]; [|exact (Hpre d0 Hd0)].
    apply Htail. apply in_or_app; right; now left.
Qed.

Lemma topoOrdered_triggered_in_rest d clocks full_topo prefix drv rest drv' :
  BlockerConeOrder d clocks full_topo ->
  full_topo = prefix ++ drv :: rest ->
  InBlockerCone d clocks drv' ->
  DriverFeeds d drv drv' ->
  In drv' rest /\ drv' <> drv.
Proof.
  intros [Hcov Hord] Heq Hcone' Hfeeds.
  subst full_topo.
  destruct (topoOrdered_app_split d prefix drv rest Hord) as [Hself [Hpre _]].
  pose proof (Hcov drv' Hcone') as Hin.
  apply in_app_or in Hin as [Hin | [<- | Hin]].
  - exfalso. exact (Hpre drv' Hin Hfeeds).
  - exfalso. exact (Hself Hfeeds).
  - split; [exact Hin | intro E; subst drv'; exact (Hself Hfeeds)].
Qed.

Definition countComb (drv : LocatedDriver) (q : list ActiveEvent) : nat :=
  List.length (filter (fun ev =>
    match ev with
    | EvComb d0 => if LocatedDriver_eq_dec d0 drv then true else false
    | _ => false
    end) q).

Lemma countComb_app drv l1 l2 :
  countComb drv (l1 ++ l2) = countComb drv l1 + countComb drv l2.
Proof.
  unfold countComb. rewrite filter_app, length_app. reflexivity.
Qed.

Lemma countComb_zero_iff drv q :
  countComb drv q = 0 <-> ~ In (EvComb drv) q.
Proof.
  induction q as [|ev rest IH]; cbn [countComb filter List.length In].
  - split; [intros _ [] | intros _; reflexivity].
  - destruct ev as [d0|e|ev]; cbn [filter List.length].
    + destruct (LocatedDriver_eq_dec d0 drv) as [->|Ne]; cbn [List.length].
      * split; [discriminate | intro H; exfalso; apply H; now left].
      * rewrite IH. split; [intros H [Heq|Hin]; [congruence | exact (H Hin)]
                           | intros H Hin; apply H; now right].
    + rewrite IH. split; [intros H [Heq|Hin]; [discriminate | exact (H Hin)]
                         | intros H Hin; apply H; now right].
    + rewrite IH. split; [intros H [Heq|Hin]; [discriminate | exact (H Hin)]
                         | intros H Hin; apply H; now right].
Qed.

Lemma countComb_pos_split drv q n :
  countComb drv q = S n ->
  exists l1 l2, q = l1 ++ EvComb drv :: l2 /\ countComb drv (l1 ++ l2) = n.
Proof.
  revert n. induction q as [|ev rest IH]; intros n H; cbn [countComb filter List.length] in H; [discriminate|].
  destruct ev as [d0|e|ev].
  - destruct (LocatedDriver_eq_dec d0 drv) as [->|Ne]; cbn [List.length] in H.
    + injection H as <-. exists [], rest. split; [reflexivity | exact eq_refl].
    + destruct (IH n H) as [l1 [l2 [-> Hc]]].
      exists (EvComb d0 :: l1), l2. split; [reflexivity|].
      cbn [app]. unfold countComb in Hc |- *. cbn [filter].
      destruct (LocatedDriver_eq_dec d0 drv); [contradiction | exact Hc].
  - destruct (IH n H) as [l1 [l2 [-> Hc]]].
    exists (EvEdge e :: l1), l2. split; [reflexivity | exact Hc].
  - destruct (IH n H) as [l1 [l2 [-> Hc]]].
    exists (EvNBA ev :: l1), l2. split; [reflexivity | exact Hc].
Qed.

Lemma countComb_map_none drv ds :
  (forall d0, In d0 ds -> d0 <> drv) ->
  countComb drv (map EvComb ds) = 0.
Proof.
  intro Hne. apply countComb_zero_iff. intro Hin.
  apply in_map_iff in Hin as [d0 [Heq In0]]. injection Heq as ->.
  exact (Hne drv In0 eq_refl).
Qed.

Theorem activeDrains_of_acyclic_blocker_cone d clocks h topo :
  StaticValid d ->
  uniqueInputTargets d = true ->
  BlockerConeOrder d clocks topo ->
  (forall s drv,
    EventStateFit d s ->
    AllDeclaredPresent d s ->
    InBlockerCone d clocks drv ->
    CombStepEnabled d clocks h s drv) ->
  ActiveDrainsAfterBlockers d clocks h.
Proof.
  intros Valid Huniq Hord Henabled.
  assert (Hdrain_suffix : forall suffix prefix,
    topo = prefix ++ suffix ->
    forall c,
      SchedulerInv d clocks h c ->
      (forall ev, In ev (cfg_active c) ->
        exists drv, ev = EvComb drv /\ InBlockerCone d clocks drv /\ In drv suffix) ->
      exists c',
        ExecSteps d clocks h c c' /\
        cfg_active c' = [] /\
        cfg_nba c' = cfg_nba c /\
        (forall q sym bit, ChangedLane (cfg_store c) (cfg_store c') q sym bit -> BlockerLane d sym bit)).
  { induction suffix as [|drv rest IH]; intros prefix Heq c Inv Hact.
    - destruct (cfg_active c) as [|ev tl] eqn:Ha.
      + exists c. split; [apply execSteps_refl | split; [exact Ha | split; [reflexivity | intros ? ? ? Hch; exfalso; exact (Hch eq_refl)]]].
      + exfalso. destruct (Hact ev (or_introl eq_refl)) as [? [_ [_ []]]].
    - (* First drain all occurrences of EvComb drv from cfg_active c *)
      assert (Hpop_drv : forall k c0,
        countComb drv (cfg_active c0) = k ->
        SchedulerInv d clocks h c0 ->
        (forall ev, In ev (cfg_active c0) ->
          exists d0, ev = EvComb d0 /\ InBlockerCone d clocks d0 /\ In d0 (drv :: rest)) ->
        exists c1,
          ExecSteps d clocks h c0 c1 /\
          SchedulerInv d clocks h c1 /\
          cfg_nba c1 = cfg_nba c0 /\
          (forall ev, In ev (cfg_active c1) ->
            exists d0, ev = EvComb d0 /\ InBlockerCone d clocks d0 /\ In d0 rest) /\
          (forall q sym bit, ChangedLane (cfg_store c0) (cfg_store c1) q sym bit -> BlockerLane d sym bit)).
      { induction k as [|k IHk]; intros c0 Hcnt Inv0 Hact0.
        - exists c0. split; [apply execSteps_refl | split; [exact Inv0 | split; [reflexivity | split; [|intros ? ? ? Hch; exfalso; exact (Hch eq_refl)]]]].
          intros ev Hin. destruct (Hact0 ev Hin) as [d0 [-> [Hcone [<-|Hrest]]]].
          + exfalso. exact (proj1 (countComb_zero_iff drv (cfg_active c0)) Hcnt Hin).
          + exists d0. auto.
        - destruct (countComb_pos_split drv (cfg_active c0) k Hcnt) as [l1 [l2 [Hqa Hcnt']]].
          assert (InActDrv : In (EvComb drv) (cfg_active c0))
            by (rewrite Hqa; apply in_or_app; right; now left).
          destruct (Hact0 (EvComb drv) InActDrv) as [d' [HeqD [HconeDrv _]]].
          injection HeqD as <-.
          pose proof (Henabled (cfg_store c0) drv (proj1 Inv0) (proj1 (proj2 Inv0)) HconeDrv) as HnotInv.
          destruct (runDriver d clocks emptyComb h drv (fullOf (cfg_store c0))) as [eff| | | |] eqn:Hrun.
          + (* StepCombDone *)
            destruct (runDriver_applyEffectEvent_done d clocks h drv (cfg_store c0) eff
              Valid (proj1 Inv0) (proj1 (proj2 Inv0)) (proj1 HconeDrv) Hrun) as [s1 Happ].
            set (c_mid := mkEventConfig s1
              ((l1 ++ l2) ++ map EvComb (triggeredComb d clocks (cfg_store c0) s1))
              (cfg_nba c0) (removeDriver drv (cfg_faults c0))).
            assert (Hstep : ExecStep d clocks h c0 c_mid).
            { destruct c0; cbn [cfg_store cfg_active cfg_nba cfg_faults] in Hqa, Hrun, Happ |- *.
              rewrite Hqa. exact (StepCombDone d clocks h cfg_store0 l1 l2 drv cfg_nba0 cfg_faults0 eff s1 Hrun Happ). }
            pose proof (schedulerInv_step d clocks h c0 c_mid Valid Huniq Inv0 Hstep) as InvMid.
            assert (HblStep : forall q sym bit, ChangedLane (cfg_store c0) s1 q sym bit -> BlockerLane d sym bit).
            { intros q sym bit Hch.
              destruct HconeDrv as [InDrv [qr [symr [bitr [[sp_in [Hinf HcovIn]] Hrl]]]]].
              pose proof (runDriver_write_footprint d clocks h drv (cfg_store c0) eff s1
                Valid InDrv (proj1 Inv0) (proj1 (proj2 Inv0)) Hrun Happ q sym bit Hch) as Hwl.
              exact (comb_driver_influences_step d clocks drv (all_blockers d) sp_in
                qr symr bitr q sym bit Valid InDrv Hinf Hrl HcovIn Hwl). }
            assert (HtrigProps : forall d2, In d2 (triggeredComb d clocks (cfg_store c0) s1) ->
              InBlockerCone d clocks d2 /\ In d2 rest /\ d2 <> drv).
            { intros d2 HinT. apply in_triggeredComb in HinT as [InD2 [q [sym [bit [Hch Hrl2]]]]].
              assert (Hcone2 : InBlockerCone d clocks d2)
                by (split; [exact InD2 | exists q, sym, bit; exact (conj (HblStep q sym bit Hch) Hrl2)]).
              assert (Hfeeds : DriverFeeds d drv d2).
              { exists q, sym, bit. split; [|exact Hrl2].
                exact (runDriver_write_footprint d clocks h drv (cfg_store c0) eff s1
                  Valid (proj1 HconeDrv) (proj1 Inv0) (proj1 (proj2 Inv0)) Hrun Happ q sym bit Hch). }
              destruct (topoOrdered_triggered_in_rest d clocks topo prefix drv rest d2
                Hord Heq Hcone2 Hfeeds) as [InR Hne].
              auto. }
            assert (HcntMid : countComb drv (cfg_active c_mid) = k).
            { unfold c_mid. cbn [cfg_active]. rewrite countComb_app, Hcnt'.
              rewrite (countComb_map_none drv _ (fun d2 H2 => proj2 (proj2 (HtrigProps d2 H2)))). lia. }
            assert (HactMid : forall ev, In ev (cfg_active c_mid) ->
              exists d0, ev = EvComb d0 /\ InBlockerCone d clocks d0 /\ In d0 (drv :: rest)).
            { intros ev Hin. unfold c_mid in Hin. cbn [cfg_active] in Hin. apply in_app_or in Hin as [Hin|Hin].
              - apply Hact0. rewrite Hqa. apply in_app_or in Hin as [Hin|Hin]; apply in_or_app;
                  [left; exact Hin | right; right; exact Hin].
              - apply in_map_iff in Hin as [d2 [<- Hin2]].
                destruct (HtrigProps d2 Hin2) as [Hc2 [Hr2 _]].
                exists d2. split; [reflexivity | split; [exact Hc2 | right; exact Hr2]]. }
            destruct (IHk c_mid HcntMid InvMid HactMid) as [c1 [Hst1 [Inv1 [Hnba1 [Hact1 Hbl1]]]]].
            exists c1. split; [eapply execSteps_trans; [apply execSteps_step; exact Hstep | exact Hst1]
                              |split; [exact Inv1 | split; [exact Hnba1 | split; [exact Hact1 |]]]].
            intros q sym bit Hch.
            destruct (ChangedLane_dec (cfg_store c0) s1 q sym bit) as [Hch1|Hnch1]; [exact (HblStep q sym bit Hch1)|].
            apply (Hbl1 q sym bit). unfold ChangedLane in Hch, Hnch1 |- *.
            destruct (option_eq_dec_local Bool.bool_dec
              (laneObservation (fullOf (cfg_store c0)) q (symbolKey sym) bit)
              (laneObservation (fullOf s1) q (symbolKey sym) bit)) as [HeqO|HneO];
              [unfold c_mid; cbn [cfg_store]; congruence | contradiction].
          + (* StepCombMissing *)
            set (c_mid := mkEventConfig (cfg_store c0) (l1 ++ l2) (cfg_nba c0)
              (addDriver drv (cfg_faults c0))).
            assert (Hstep : ExecStep d clocks h c0 c_mid).
            { destruct c0; cbn [cfg_store cfg_active cfg_nba cfg_faults] in Hqa, Hrun |- *.
              rewrite Hqa. exact (StepCombMissing d clocks h cfg_store0 l1 l2 drv cfg_nba0 cfg_faults0 Hrun). }
            pose proof (schedulerInv_step d clocks h c0 c_mid Valid Huniq Inv0 Hstep) as InvMid.
            assert (HactMid : forall ev, In ev (cfg_active c_mid) ->
              exists d0, ev = EvComb d0 /\ InBlockerCone d clocks d0 /\ In d0 (drv :: rest)).
            { intros ev Hin. unfold c_mid in Hin. cbn [cfg_active] in Hin. apply Hact0. rewrite Hqa.
              apply in_app_or in Hin as [Hin|Hin]; apply in_or_app; [left; exact Hin | right; right; exact Hin]. }
            destruct (IHk c_mid Hcnt' InvMid HactMid) as [c1 [Hst1 [Inv1 [Hnba1 [Hact1 Hbl1]]]]].
            exists c1. split; [eapply execSteps_trans; [apply execSteps_step; exact Hstep | exact Hst1]
                              |split; [exact Inv1 | split; [exact Hnba1 | split; [exact Hact1 | exact Hbl1]]]].
          + (* Invalid: impossible *)
            exfalso. exact (HnotInv Hrun).
          + (* StepCombUnsafe *)
            set (c_mid := mkEventConfig (cfg_store c0) (l1 ++ l2) (cfg_nba c0)
              (addDriver drv (cfg_faults c0))).
            assert (Hstep : ExecStep d clocks h c0 c_mid).
            { destruct c0; cbn [cfg_store cfg_active cfg_nba cfg_faults] in Hqa, Hrun |- *.
              rewrite Hqa. exact (StepCombUnsafe d clocks h cfg_store0 l1 l2 drv cfg_nba0 cfg_faults0 Hrun). }
            pose proof (schedulerInv_step d clocks h c0 c_mid Valid Huniq Inv0 Hstep) as InvMid.
            assert (HactMid : forall ev, In ev (cfg_active c_mid) ->
              exists d0, ev = EvComb d0 /\ InBlockerCone d clocks d0 /\ In d0 (drv :: rest)).
            { intros ev Hin. unfold c_mid in Hin. cbn [cfg_active] in Hin. apply Hact0. rewrite Hqa.
              apply in_app_or in Hin as [Hin|Hin]; apply in_or_app; [left; exact Hin | right; right; exact Hin]. }
            destruct (IHk c_mid Hcnt' InvMid HactMid) as [c1 [Hst1 [Inv1 [Hnba1 [Hact1 Hbl1]]]]].
            exists c1. split; [eapply execSteps_trans; [apply execSteps_step; exact Hstep | exact Hst1]
                              |split; [exact Inv1 | split; [exact Hnba1 | split; [exact Hact1 | exact Hbl1]]]].
          + (* StepCombExhausted *)
            set (c_mid := mkEventConfig (cfg_store c0) (l1 ++ l2) (cfg_nba c0)
              (addDriver drv (cfg_faults c0))).
            assert (Hstep : ExecStep d clocks h c0 c_mid).
            { destruct c0; cbn [cfg_store cfg_active cfg_nba cfg_faults] in Hqa, Hrun |- *.
              rewrite Hqa. exact (StepCombExhausted d clocks h cfg_store0 l1 l2 drv cfg_nba0 cfg_faults0 Hrun). }
            pose proof (schedulerInv_step d clocks h c0 c_mid Valid Huniq Inv0 Hstep) as InvMid.
            assert (HactMid : forall ev, In ev (cfg_active c_mid) ->
              exists d0, ev = EvComb d0 /\ InBlockerCone d clocks d0 /\ In d0 (drv :: rest)).
            { intros ev Hin. unfold c_mid in Hin. cbn [cfg_active] in Hin. apply Hact0. rewrite Hqa.
              apply in_app_or in Hin as [Hin|Hin]; apply in_or_app; [left; exact Hin | right; right; exact Hin]. }
            destruct (IHk c_mid Hcnt' InvMid HactMid) as [c1 [Hst1 [Inv1 [Hnba1 [Hact1 Hbl1]]]]].
            exists c1. split; [eapply execSteps_trans; [apply execSteps_step; exact Hstep | exact Hst1]
                              |split; [exact Inv1 | split; [exact Hnba1 | split; [exact Hact1 | exact Hbl1]]]]. }
      destruct (Hpop_drv (countComb drv (cfg_active c)) c eq_refl Inv Hact)
        as [c1 [Hst1 [Inv1 [Hnba1 [Hact1 Hbl1]]]]].
      assert (Heq' : topo = (prefix ++ [drv]) ++ rest) by (rewrite <- app_assoc; exact Heq).
      destruct (IH (prefix ++ [drv]) Heq' c1 Inv1 Hact1) as [c2 [Hst2 [Ha2 [Hnba2 Hbl2]]]].
      exists c2. split;
        [exact (execSteps_trans d clocks h c c1 c2 Hst1 Hst2)
        |split; [exact Ha2 | split; [congruence |]]].
      intros q sym bit Hch.
      destruct (ChangedLane_dec (cfg_store c) (cfg_store c1) q sym bit) as [Hch1|Hnch1]; [exact (Hbl1 q sym bit Hch1)|].
      apply (Hbl2 q sym bit). unfold ChangedLane in Hch, Hnch1 |- *.
      destruct (option_eq_dec_local Bool.bool_dec
        (laneObservation (fullOf (cfg_store c)) q (symbolKey sym) bit)
        (laneObservation (fullOf (cfg_store c1)) q (symbolKey sym) bit)) as [HeqO|HneO];
        [congruence | contradiction]. }
  intros c Inv Hact.
  apply (Hdrain_suffix topo [] eq_refl c Inv).
  intros ev Hin. destruct (Hact ev Hin) as [drv [-> Hcone]].
  exists drv. split; [reflexivity | split; [exact Hcone | exact (proj1 Hord drv Hcone)]].
Qed.

(* Computable blocker-cone topological sort (Kahn's algorithm) *)

Definition driverInSpans (d : TypedDesign) (m : SpanMap) (drv : LocatedDriver) : bool :=
  existsb (fun ps =>
    match PositiveMap.find (tblSymbolKey (storage (snd ps))) m with
    | None => false
    | Some ys => existsb (fun a => overlaps a (snd ps)) ys
    end) (DriverReadSpans d drv).

Definition driverFeedsb (d : TypedDesign) (drv1 drv2 : LocatedDriver) : bool :=
  existsb (fun p1 =>
    existsb (fun p2 =>
      (if list_eq_dec instance_id_eq_dec (fst p1) (fst p2) then true else false) &&
      overlaps (snd p1) (snd p2))
      (DriverReadSpans d drv2))
    (DriverWriteSpans d drv1).

Definition hasNoIncoming (d : TypedDesign) (remaining : list LocatedDriver)
    (drv : LocatedDriver) : bool :=
  negb (existsb (fun other => driverFeedsb d other drv) remaining).

Fixpoint kahnTopo (d : TypedDesign) (fuel : nat) (remaining : list LocatedDriver)
    : option (list LocatedDriver) :=
  match remaining with
  | [] => Some []
  | _ =>
      match fuel with
      | O => None
      | S n =>
          let '(ready, rest) := partition (hasNoIncoming d remaining) remaining in
          match ready with
          | [] => None
          | _ =>
              match kahnTopo d n rest with
              | None => None
              | Some tail => Some (ready ++ tail)
              end
          end
      end
  end.

Definition blockerConeTopo (d : TypedDesign) (clocks : list SymbolId)
    : option (list LocatedDriver) :=
  let seed := all_blockers d in
  let '(initC, initF, initFM) :=
    addFreshSpans (PositiveMap.empty _) [] (PositiveMap.empty _) seed in
  let fs := combFlows d in
  let closure := propagateFast (List.length fs) initC initF initFM fs in
  let cone := filter (driverInSpans d closure) (enumerateDrivers d clocks (fun _ => false)) in
  kahnTopo d (List.length cone) cone.

Definition blockerConeAcyclicb (d : TypedDesign) (clocks : list SymbolId) : bool :=
  match blockerConeTopo d clocks with
  | Some _ => true
  | None => false
  end.

Lemma driverFeedsb_sound d drv1 drv2 :
  DriverFeeds d drv1 drv2 -> driverFeedsb d drv1 drv2 = true.
Proof.
  intros [path [sym [bit [[sp1 [Hin1 Cov1]] [sp2 [Hin2 Cov2]]]]]].
  unfold driverFeedsb. apply existsb_exists. exists (path, sp1). split; [exact Hin1|].
  apply existsb_exists. exists (path, sp2). split; [exact Hin2|].
  cbn [fst snd].
  destruct (list_eq_dec instance_id_eq_dec path path); [|contradiction].
  cbn [andb]. apply overlaps_spec.
  exact (spanCoversLane_overlaps sp1 sp2 sym bit Cov1 Cov2).
Qed.

Lemma hasNoIncoming_sound d remaining drv :
  hasNoIncoming d remaining drv = true ->
  forall other, In other remaining -> ~ DriverFeeds d other drv.
Proof.
  unfold hasNoIncoming. intros H other Hin Hf.
  apply negb_true_iff in H.
  assert (Hex : existsb (fun o => driverFeedsb d o drv) remaining = true).
  { apply existsb_exists. exists other. split; [exact Hin | exact (driverFeedsb_sound d other drv Hf)]. }
  congruence.
Qed.

Lemma partition_in_yes {A : Type} (p : A -> bool) xs yes no x :
  partition p xs = (yes, no) -> In x yes -> In x xs /\ p x = true.
Proof.
  revert yes no. induction xs as [|a xs IH]; intros yes no Hp Hin; cbn [partition] in Hp.
  - injection Hp as <- <-. contradiction.
  - destruct (partition p xs) as [u v].
    destruct (p a) eqn:Pa; injection Hp as <- <-.
    + destruct Hin as [<-|Hin]; [exact (conj (or_introl eq_refl) Pa)|].
      destruct (IH u v eq_refl Hin) as [H1 H2]. exact (conj (or_intror H1) H2).
    + destruct (IH u v eq_refl Hin) as [H1 H2]. exact (conj (or_intror H1) H2).
Qed.

Lemma partition_in_iff {A : Type} (p : A -> bool) xs yes no x :
  partition p xs = (yes, no) -> (In x xs <-> In x yes \/ In x no).
Proof.
  revert yes no. induction xs as [|a xs IH]; intros yes no Hp; cbn [partition] in Hp.
  - injection Hp as <- <-. cbn [In]. tauto.
  - destruct (partition p xs) as [u v].
    specialize (IH u v eq_refl).
    destruct (p a); injection Hp as <- <-; cbn [In]; tauto.
Qed.

Lemma kahnTopo_sound d fuel :
  forall remaining topo,
    kahnTopo d fuel remaining = Some topo ->
    (forall x, In x remaining <-> In x topo) /\
    TopoOrdered d topo.
Proof.
  induction fuel as [|n IH]; intros remaining topo H.
  - destruct remaining; cbn [kahnTopo] in H; [injection H as <-; split; [tauto | constructor] | discriminate].
  - destruct remaining as [|r0 rs]; cbn [kahnTopo] in H.
    + injection H as <-. split; [tauto | constructor].
    + destruct (partition (hasNoIncoming d (r0 :: rs)) (r0 :: rs)) as [ready rest] eqn:Hp.
      destruct ready as [|rd rds]; [discriminate|].
      destruct (kahnTopo d n rest) as [tail|] eqn:Hk; [|discriminate].
      injection H as <-.
      destruct (IH rest tail Hk) as [Hiff HordTail].
      split.
      * intro x. change (rd :: rds ++ tail) with ((rd :: rds) ++ tail).
        rewrite in_app_iff, <- Hiff. exact (partition_in_iff _ _ _ _ x Hp).
      * assert (Hready_noin : forall x, In x (rd :: rds) ->
          forall other, In other (r0 :: rs) -> ~ DriverFeeds d other x).
        { intros x Hin.
          destruct (partition_in_yes _ _ _ _ x Hp Hin) as [_ Hno].
          exact (hasNoIncoming_sound d (r0 :: rs) x Hno). }
        assert (Hready_sub : forall x, In x (rd :: rds) -> In x (r0 :: rs))
          by (intros x Hin; exact (proj1 (partition_in_yes _ _ _ _ x Hp Hin))).
        assert (Htail_sub : forall x, In x tail -> In x (r0 :: rs)).
        { intros x Hin. apply Hiff in Hin.
          exact (proj2 (partition_in_iff _ _ _ _ x Hp) (or_intror Hin)). }
        clear Hp Hk Hiff.
        change (rd :: rds ++ tail) with ((rd :: rds) ++ tail).
        induction (rd :: rds) as [|x xs IHx]; cbn [app]; [exact HordTail|].
        apply TopoCons.
        -- exact (Hready_noin x (or_introl eq_refl) x (Hready_sub x (or_introl eq_refl))).
        -- intros d2 Hd2. apply in_app_or in Hd2 as [Hd2|Hd2].
           ++ exact (Hready_noin x (or_introl eq_refl) d2 (Hready_sub d2 (or_intror Hd2))).
           ++ exact (Hready_noin x (or_introl eq_refl) d2 (Htail_sub d2 Hd2)).
        -- exact (IHx (fun y Hy => Hready_noin y (or_intror Hy)) (fun y Hy => Hready_sub y (or_intror Hy))).
Qed.

Theorem blockerConeTopo_sound d clocks topo :
  blockerConeTopo d clocks = Some topo ->
  BlockerConeOrder d clocks topo.
Proof.
  unfold blockerConeTopo.
  destruct (addFreshSpans (PositiveMap.empty _) [] (PositiveMap.empty _) (all_blockers d))
    as [[initC initF] initFM] eqn:Hinit.
  intro Hk.
  destruct (kahnTopo_sound d _ _ topo Hk) as [Hiff Hord].
  split; [|exact Hord].
  intros drv [InDrv [q [sym [bit [[sp [Hinf HcovB]] [sp_r [HinR HcovR]]]]]]].
  apply Hiff. apply filter_In. split; [exact InDrv|].
  destruct (addFreshSpans_spec (all_blockers d) (PositiveMap.empty _) [] (PositiveMap.empty _)
    initC initF initFM emptySpanMap_wf empty_fmap_iff Hinit)
    as [Wf [Fm [_ [_ [Seed Back]]]]].
  assert (Hcl : InSpanMap (propagateFast (List.length (combFlows d)) initC initF initFM (combFlows d)) sp).
  { apply (propagateFast_sound (List.length (combFlows d)) (combFlows d) (all_blockers d)
      initC initF initFM (combFlows d) Wf Fm Seed (fun _ H => or_introl H)).
    - intros s Hs. left. destruct (Back s Hs) as [[zs [Fz _]] | InF];
        [rewrite PositiveMap.gempty in Fz; discriminate | exact InF].
    - exact Hinf. }
  destruct Hcl as [ys [Fys InSp]].
  unfold driverInSpans. apply existsb_exists. exists (q, sp_r). split; [exact HinR|].
  cbn [snd].
  pose proof (spanCoversLane_overlaps sp sp_r sym bit HcovB HcovR) as Hov.
  destruct Hov as [HeqS [Hb1 Hb2]].
  rewrite <- HeqS, Fys. apply existsb_exists. exists sp. split; [exact InSp|].
  apply overlaps_spec. exact (conj HeqS (conj Hb1 Hb2)).
Qed.

Theorem blockerConeAcyclicb_sound d clocks h :
  StaticValid d ->
  uniqueInputTargets d = true ->
  blockerConeAcyclicb d clocks = true ->
  (forall s drv,
    EventStateFit d s ->
    AllDeclaredPresent d s ->
    InBlockerCone d clocks drv ->
    CombStepEnabled d clocks h s drv) ->
  ActiveDrainsAfterBlockers d clocks h.
Proof.
  intros Valid Huniq Hacyc Henabled.
  unfold blockerConeAcyclicb in Hacyc.
  destruct (blockerConeTopo d clocks) as [topo|] eqn:Htopo; [|discriminate].
  exact (activeDrains_of_acyclic_blocker_cone d clocks h topo Valid Huniq
    (blockerConeTopo_sound d clocks topo Htopo) Henabled).
Qed.

(* ========================================================================= *)
(* 6. Shared Wave 4 Bridge: EdgeReplay & replay_edge_effects_flops_match     *)
(* ========================================================================= *)

Inductive EdgeReplay (d : TypedDesign) (eff_of : LocatedEdge -> Writes * Writes)
    : list LocatedEdge -> list LocatedEdge -> EventState -> EventState -> Prop :=
| ER_refl : forall s,
    EdgeReplay d eff_of [] [] s s
| ER_nonpersist : forall blks nbas s1 s2 s3,
    EventStateFit d s2 ->
    AllDeclaredPresent d s2 ->
    (forall q owner sym bit,
      PathOwner d q owner ->
      ChangedLane s1 s2 q sym bit ->
      N.testbit (persistentMask d owner sym) bit = false) ->
    EdgeReplay d eff_of blks nbas s2 s3 ->
    EdgeReplay d eff_of blks nbas s1 s3
| ER_block : forall e blks nbas s1 s2 s3,
    applyWritesAtPath d (edge_path e) s1 (fst (eff_of e)) = Done s2 ->
    EdgeReplay d eff_of blks nbas s2 s3 ->
    EdgeReplay d eff_of (e :: blks) nbas s1 s3
| ER_nba : forall e nbas s1 s2 s3,
    applyWritesAtPath d (edge_path e) s1 (snd (eff_of e)) = Done s2 ->
    EdgeReplay d eff_of [] nbas s2 s3 ->
    EdgeReplay d eff_of [] (e :: nbas) s1 s3.

Lemma edgeReplay_trans_blocks d eff_of blks1 s1 s2 :
  EdgeReplay d eff_of blks1 [] s1 s2 ->
  forall blks2 nbas s3,
    EdgeReplay d eff_of blks2 nbas s2 s3 ->
    EdgeReplay d eff_of (blks1 ++ blks2) nbas s1 s3.
Proof.
  intro H12.
  remember [] as empty_nbas eqn:Heq.
  induction H12 as [s | blks nbas s1 s2 s3 Fit2 Decl2 Hnp Hrest IH |
                    e blks nbas s1 s2 s3 Happ Hrest IH |
                    e nbas s1 s2 s3 Happ Hrest IH];
    intros blks2 nbas2 s4 H34; subst.
  - exact H34.
  - exact (ER_nonpersist d eff_of (blks ++ blks2) nbas2 s1 s2 s4 Fit2 Decl2 Hnp (IH eq_refl blks2 nbas2 s4 H34)).
  - exact (ER_block d eff_of e (blks ++ blks2) nbas2 s1 s2 s4 Happ (IH eq_refl blks2 nbas2 s4 H34)).
  - discriminate.
Qed.

Lemma edgeReplay_trans_nbas d eff_of nbas1 s1 s2 :
  EdgeReplay d eff_of [] nbas1 s1 s2 ->
  forall nbas2 s3,
    EdgeReplay d eff_of [] nbas2 s2 s3 ->
    EdgeReplay d eff_of [] (nbas1 ++ nbas2) s1 s3.
Proof.
  intro H12.
  remember [] as empty_blks eqn:Heq.
  induction H12 as [s | blks nbas s1 s2 s3 Fit2 Decl2 Hnp Hrest IH |
                    e blks nbas s1 s2 s3 Happ Hrest IH |
                    e nbas s1 s2 s3 Happ Hrest IH];
    intros nbas2 s4 H34; subst.
  - exact H34.
  - exact (ER_nonpersist d eff_of [] (nbas ++ nbas2) s1 s2 s4 Fit2 Decl2 Hnp (IH eq_refl nbas2 s4 H34)).
  - discriminate.
  - exact (ER_nba d eff_of e (nbas ++ nbas2) s1 s2 s4 Happ (IH eq_refl nbas2 s4 H34)).
Qed.

(* WritesCoversBit and exact agreement across PartialEnv and fullEnv *)

Definition WritesCoversBit (d : TypedDesign) (ws : Writes) (sym : SymbolId) (bit : N) : Prop :=
  exists a v pos bi,
    In (a, v) ws /\
    WriteTarget (a, v) (Build_LeafAddr (InstanceSlot sym) pos) bi /\
    laneCoordinate d (Build_LeafAddr (InstanceSlot sym) pos) bi = Some (Z.of_N bit).

Lemma writesCoversBit_in_logCovered d spans ws sym bit :
  LogCovered d spans ws ->
  WritesCoversBit d ws sym bit ->
  LaneInSpans spans sym bit.
Proof.
  intros Hcov [a [v [pos [bi [InW [Hwt Hcoord]]]]]].
  exact (spanLane_to_laneInSpans d spans sym pos bi bit
    (Hcov _ _ (ex_intro _ (a, v) (conj InW Hwt))) Hcoord).
Qed.

Lemma deposit_pieceCovers_eq d (W : WF d) owner ws :
  forall e1 e2 pe1 pe2 sym bit,
    EnvFits d owner (partialData e1) ->
    EnvFits d owner (partialData e2) ->
    (forall w, In w ws -> exists l_w, SlotLayout d owner (slot (leaf (region w))) l_w) ->
    deposit d e1 ws = Done pe1 ->
    deposit d e2 ws = Done pe2 ->
    (exists w, In w ws /\ pieceCoversBit d w sym bit) ->
    exists b, partialBitObs pe1 sym bit = Some b /\ partialBitObs pe2 sym bit = Some b.
Proof.
  induction ws as [|w rest IH]; intros e1 e2 pe1 pe2 sym bit Env1 Env2 Hsl D1 D2 [u [InU CovU]];
    [contradiction|].
  cbn [deposit] in D1, D2.
  apply next_done in D1 as [mid1 [Dw1 Dr1]].
  apply next_done in D2 as [mid2 [Dw2 Dr2]].
  destruct (Hsl w (or_introl eq_refl)) as [l_w SLw].
  pose proof (depositOne_preserves_envFits d owner e1 w mid1 Env1 (ex_intro _ l_w SLw) Dw1) as Em1.
  pose proof (depositOne_preserves_envFits d owner e2 w mid2 Env2 (ex_intro _ l_w SLw) Dw2) as Em2.
  destruct (deposit_partialBitObs d W owner rest mid1 mid2 pe1 pe2 Em1 Em2
    (fun x Hx => Hsl x (or_intror Hx)) Dr1 Dr2 sym bit) as [[Hob _] | [Eq1 Eq2]].
  - exact Hob.
  - destruct InU as [<-|InR].
    + destruct CovU as [pos [bi [Hc Hcoord]]].
      destruct (depositOne_partialBitObs d W owner e1 w mid1 l_w Env1 SLw Dw1 sym bit) as [Hit1 _].
      destruct (depositOne_partialBitObs d W owner e2 w mid2 l_w Env2 SLw Dw2 sym bit) as [Hit2 _].
      exists (lane (szValue (payload w)) (bi - startBit (region w))).
      rewrite Eq1, Eq2, (Hit1 pos bi Hc Hcoord), (Hit2 pos bi Hc Hcoord). auto.
    + exact (IH mid1 mid2 pe1 pe2 sym bit Em1 Em2
        (fun x Hx => Hsl x (or_intror Hx)) Dr1 Dr2 (ex_intro _ u (conj InR CovU))).
Qed.

Lemma store_writeTarget_eq d (W : WF d) owner e1 e2 a v pe1 pe2 sym bit :
  EnvFits d owner (partialData e1) ->
  EnvFits d owner (partialData e2) ->
  WriteTargetsFit d owner a v ->
  store d e1 a v = Done pe1 ->
  store d e2 a v = Done pe2 ->
  (exists pos bi,
    WriteTarget (a, v) (Build_LeafAddr (InstanceSlot sym) pos) bi /\
    laneCoordinate d (Build_LeafAddr (InstanceSlot sym) pos) bi = Some (Z.of_N bit)) ->
  exists b, partialBitObs pe1 sym bit = Some b /\ partialBitObs pe2 sym bit = Some b.
Proof.
  intros Env1 Env2 Wtf St1 St2 [pos [bi [Hwt Hcoord]]].
  destruct a as [l k|l b u|l bs]; cbn [store] in St1, St2.
  - apply next_done in St1 as [x1 [Hc1 [= <-]]].
    apply next_done in St2 as [x2 [Hc2 [= <-]]].
    apply checked_done in Hc1 as [<- Vf].
    apply checked_done in Hc2 as [<- _].
    cbn [WriteTarget fst snd slot positions] in Hwt.
    destruct Hwt as [Hk [n Hlo]]. subst k.
    cbn [WriteTargetsFit] in Wtf.
    destruct (slotLayout_declared_static d W owner sym l Wtf) as [declW [[TdW _] ShW]].
    unfold laneCoordinate in Hcoord. cbn [slot positions] in Hcoord.
    rewrite TdW, ShW in Hcoord.
    pose proof (laneOffset_bounds l pos bi (Z.of_N bit) Hcoord) as Hbnd.
    pose proof (proj2 (conforms_exact l v) Vf) as Cv.
    exists (N.testbit (linearValue v) bit).
    unfold partialBitObs, bindFull. rewrite !bindPartial_data, !lookup_bind, !maskAt_bind_same.
    rewrite (linearWidth_conforms_eq l v Cv).
    rewrite (proj2 (N.ltb_lt bit (sizeOf l)) ltac:(lia)).
    unfold fullMask. rewrite (valueWidth_conforms l v Cv), (N.ones_spec_low (sizeOf l) bit ltac:(lia)).
    auto.
  - apply next_done in St1 as [ws1 [Hp1 Hd1]].
    apply next_done in St2 as [ws2 [Hp2 Hd2]].
    assert (ws2 = ws1) by congruence. subst ws2.
    cbn [WriteTarget fst snd] in Hwt. destruct Hwt as [ws0 [w [Hp0 [InW Hcov]]]].
    assert (ws0 = ws1) by congruence. subst ws0.
    apply (deposit_pieceCovers_eq d W owner ws1 e1 e2 pe1 pe2 sym bit Env1 Env2
      (Wtf ws1 Hp1) Hd1 Hd2).
    exists w. split; [exact InW | exists pos, bi; exact (conj Hcov Hcoord)].
  - apply next_done in St1 as [ws1 [Hp1 Hd1]].
    apply next_done in St2 as [ws2 [Hp2 Hd2]].
    assert (ws2 = ws1) by congruence. subst ws2.
    cbn [WriteTarget fst snd] in Hwt. destruct Hwt as [ws0 [w [Hp0 [InW Hcov]]]].
    assert (ws0 = ws1) by congruence. subst ws0.
    apply (deposit_pieceCovers_eq d W owner ws1 e1 e2 pe1 pe2 sym bit Env1 Env2
      (Wtf ws1 Hp1) Hd1 Hd2).
    exists w. split; [exact InW | exists pos, bi; exact (conj Hcov Hcoord)].
Qed.

Lemma commitWrites_writesCoversBit_eq d (W : WF d) owner ws :
  forall e1 e2 pe1 pe2 sym bit,
    EnvFits d owner (partialData e1) ->
    EnvFits d owner (partialData e2) ->
    (forall a v, In (a, v) ws -> WriteTargetsFit d owner a v) ->
    commitWrites d e1 ws = Done pe1 ->
    commitWrites d e2 ws = Done pe2 ->
    WritesCoversBit d ws sym bit ->
    exists b, partialBitObs pe1 sym bit = Some b /\ partialBitObs pe2 sym bit = Some b.
Proof.
  induction ws as [|[a v] rest IH]; intros e1 e2 pe1 pe2 sym bit Env1 Env2 Wtf C1 C2
    [a0 [v0 [pos [bi [Hin [Hwt Hcoord]]]]]]; [contradiction|].
  cbn [commitWrites] in C1, C2.
  apply next_done in C1 as [m1 [St1 Cr1]].
  apply next_done in C2 as [m2 [St2 Cr2]].
  pose proof (store_preserves_envFits d owner e1 a v m1 Env1 (Wtf a v (or_introl eq_refl)) St1) as Em1.
  pose proof (store_preserves_envFits d owner e2 a v m2 Env2 (Wtf a v (or_introl eq_refl)) St2) as Em2.
  destruct (commitWrites_partialBitObs d W owner rest m1 m2 pe1 pe2 Em1 Em2
    (fun b x H => Wtf b x (or_intror H)) Cr1 Cr2 sym bit) as [[Hob _] | [Eq1 Eq2]].
  - exact Hob.
  - destruct Hin as [Heq|InR].
    + injection Heq as -> ->.
      destruct (store_writeTarget_eq d W owner e1 e2 a0 v0 m1 m2 sym bit Env1 Env2
        (Wtf a0 v0 (or_introl eq_refl)) St1 St2 (ex_intro _ pos (ex_intro _ bi (conj Hwt Hcoord))))
        as [b [Ob1 Ob2]].
      exists b. rewrite Eq1, Eq2. auto.
    + exact (IH m1 m2 pe1 pe2 sym bit Em1 Em2
        (fun b x H => Wtf b x (or_intror H)) Cr1 Cr2
        (ex_intro _ a0 (ex_intro _ v0 (ex_intro _ pos (ex_intro _ bi (conj InR (conj Hwt Hcoord))))))).
Qed.

Lemma commitWrites_not_covered_preserves d (W : WF d) owner spans ws e pe sym bit :
  EnvFits d owner (partialData e) ->
  (forall a v, In (a, v) ws -> WriteTargetsFit d owner a v) ->
  LogCovered d spans ws ->
  ~ LaneInSpans spans sym bit ->
  commitWrites d e ws = Done pe ->
  partialBitObs pe sym bit = partialBitObs e sym bit.
Proof.
  intros Env Wtf Hcov Hnot C.
  destruct (commitWrites_partialBitObs d W owner ws e e pe pe Env Env Wtf C C sym bit)
    as [[_ Hwcb] | [Eq _]].
  - exfalso. exact (Hnot (writesCoversBit_in_logCovered d spans ws sym bit Hcov Hwcb)).
  - exact Eq.
Qed.

(* Permutation lifting for map *)

Lemma permutation_map_inv {A B : Type} (f : A -> B) (xs : list A) (ys : list B) :
  Permutation (map f xs) ys ->
  exists zs, Permutation xs zs /\ ys = map f zs.
Proof.
  intro Hp.
  remember (map f xs) as mxs eqn:Hmxs.
  revert xs Hmxs.
  induction Hp as [| y l1 l2 Hrest IH | y1 y2 l | l1 l2 l3 H12 IH12 H23 IH23]; intros xs Hmxs.
  - destruct xs; cbn [map] in Hmxs; [exists []; auto | discriminate].
  - destruct xs as [|x xs]; cbn [map] in Hmxs; [discriminate|].
    injection Hmxs as -> Hl1.
    destruct (IH xs Hl1) as [zs [Hzs ->]].
    exists (x :: zs). split; [constructor; exact Hzs | reflexivity].
  - destruct xs as [|x1 [|x2 xs]]; cbn [map] in Hmxs; try discriminate.
    injection Hmxs as -> -> ->.
    exists (x2 :: x1 :: xs). split; [constructor | reflexivity].
  - destruct (IH12 xs Hmxs) as [zs1 [Hz1 E1]].
    destruct (IH23 zs1 E1) as [zs2 [Hz2 E2]].
    exists zs2. split; [eapply perm_trans; eassumption | exact E2].
Qed.

(* ReplayBlocking / ReplayNBA bit-level characterization *)

Lemma replayBlocking_env_props d owner (eff_of : LocatedEdge -> Writes * Writes) (es : list LocatedEdge) :
  forall e pe,
    EnvFits d owner (partialData e) ->
    (forall e0 a v, In e0 es -> In (a, v) (fst (eff_of e0)) -> WriteTargetsFit d owner a v) ->
    replayBlocking d e (map eff_of es) = Done pe ->
    EnvFits d owner (partialData pe).
Proof.
  induction es as [|e0 rest IH]; intros e pe Env Wtf Hr; cbn [map replayBlocking] in Hr.
  - injection Hr as <-. exact Env.
  - apply next_done in Hr as [mid [Hc Hrest]].
    exact (IH mid pe
      (commitWrites_preserves_envFits d owner e (fst (eff_of e0)) mid Env
        (fun a v H => Wtf e0 a v (or_introl eq_refl) H) Hc)
      (fun e1 a v H => Wtf e1 a v (or_intror H)) Hrest).
Qed.

Lemma replayNBA_env_props d owner (eff_of : LocatedEdge -> Writes * Writes) (es : list LocatedEdge) :
  forall e pe,
    EnvFits d owner (partialData e) ->
    (forall e0 a v, In e0 es -> In (a, v) (snd (eff_of e0)) -> WriteTargetsFit d owner a v) ->
    replayNBA d e (map eff_of es) = Done pe ->
    EnvFits d owner (partialData pe).
Proof.
  induction es as [|e0 rest IH]; intros e pe Env Wtf Hr; cbn [map replayNBA] in Hr.
  - injection Hr as <-. exact Env.
  - apply next_done in Hr as [mid [Hc Hrest]].
    exact (IH mid pe
      (commitWrites_preserves_envFits d owner e (snd (eff_of e0)) mid Env
        (fun a v H => Wtf e0 a v (or_introl eq_refl) H) Hc)
      (fun e1 a v H => Wtf e1 a v (or_intror H)) Hrest).
Qed.

Lemma pieceCoversBit_dec d w sym bit :
  pieceCoversBit d w sym bit \/ ~ pieceCoversBit d w sym bit.
Proof.
  unfold pieceCoversBit.
  destruct (lane_slot_dec (slot (leaf (region w))) (InstanceSlot sym)) as [Hsl'|Hne].
  - destruct (table_lookup symbol_id_eq_dec sym (symbol_table d)) as [decl|] eqn:Td;
      [|right; intros [pos [bi [_ Hc]]]; unfold laneCoordinate in Hc; cbn in Hc; rewrite Td in Hc; discriminate].
    destruct (shapeOf d (symbol_type decl)) as [l|] eqn:Sh;
      [|right; intros [pos [bi [_ Hc]]]; unfold laneCoordinate in Hc; cbn in Hc; rewrite Td, Sh in Hc; discriminate].
    destruct (N.lt_ge_cases bit (sizeOf l)) as [Hlt|Hge].
    + destruct (laneOffset_exists_for_bit l bit Hlt) as [pos [bi Hlo]].
      destruct (covers_dec (region w) (Build_LeafAddr (InstanceSlot sym) pos) bi) as [Hc|Hnc].
      * left. exists pos, bi. split; [exact Hc|].
        unfold laneCoordinate. cbn [slot positions]. rewrite Td, Sh. exact Hlo.
      * right. intros [pos2 [bi2 [Hc2 Hcoord2]]].
        unfold laneCoordinate in Hcoord2. cbn [slot positions] in Hcoord2.
        rewrite Td, Sh in Hcoord2.
        destruct (laneOffset_inj l pos pos2 bi bi2 (Z.of_N bit) Hlo Hcoord2) as [<- <-].
        exact (Hnc Hc2).
    + right. intros [pos [bi [_ Hcoord]]].
      unfold laneCoordinate in Hcoord. cbn [slot positions] in Hcoord.
      rewrite Td, Sh in Hcoord.
      pose proof (laneOffset_bounds l pos bi (Z.of_N bit) Hcoord). lia.
  - right. intros [pos [bi [[Hleaf _] _]]]. apply Hne. rewrite Hleaf. reflexivity.
Qed.

Lemma deposit_self_cases d (W : WF d) owner ws :
  forall e pe sym bit,
    EnvFits d owner (partialData e) ->
    (forall w, In w ws -> exists l_w, SlotLayout d owner (slot (leaf (region w))) l_w) ->
    deposit d e ws = Done pe ->
    ((exists b, partialBitObs pe sym bit = Some b) /\
     exists w, In w ws /\ pieceCoversBit d w sym bit) \/
    (partialBitObs pe sym bit = partialBitObs e sym bit /\
     forall w, In w ws -> ~ pieceCoversBit d w sym bit).
Proof.
  induction ws as [|w rest IH]; intros e pe sym bit Env Hsl D; cbn [deposit] in D.
  - injection D as <-. right. split; [reflexivity | intros ? []].
  - apply next_done in D as [mid [Dw Dr]].
    destruct (Hsl w (or_introl eq_refl)) as [l_w SLw].
    pose proof (depositOne_preserves_envFits d owner e w mid Env (ex_intro _ l_w SLw) Dw) as Emid.
    destruct (IH mid pe sym bit Emid (fun u Hu => Hsl u (or_intror Hu)) Dr)
      as [[Hob [u [InU CovU]]] | [EqR HnoR]].
    + left. split; [exact Hob | exists u; exact (conj (or_intror InU) CovU)].
    + destruct (depositOne_partialBitObs d W owner e w mid l_w Env SLw Dw sym bit) as [Hit Keep].
      destruct (pieceCoversBit_dec d w sym bit) as [[pos [bi [Hc Hcoord]]] | Hnc].
      * left. split.
        -- exists (lane (szValue (payload w)) (bi - startBit (region w))).
           rewrite EqR. exact (Hit pos bi Hc Hcoord).
        -- exists w. split; [now left | exists pos, bi; exact (conj Hc Hcoord)].
      * right. split; [rewrite EqR; exact (Keep Hnc)|].
        intros u [<-|InR]; [exact Hnc | exact (HnoR u InR)].
Qed.

Lemma store_self_cases d (W : WF d) owner e a v pe sym bit :
  EnvFits d owner (partialData e) ->
  WriteTargetsFit d owner a v ->
  store d e a v = Done pe ->
  ((exists b, partialBitObs pe sym bit = Some b) /\
   exists pos bi,
     WriteTarget (a, v) (Build_LeafAddr (InstanceSlot sym) pos) bi /\
     laneCoordinate d (Build_LeafAddr (InstanceSlot sym) pos) bi = Some (Z.of_N bit)) \/
  (partialBitObs pe sym bit = partialBitObs e sym bit /\
   ~ exists pos bi,
       WriteTarget (a, v) (Build_LeafAddr (InstanceSlot sym) pos) bi /\
       laneCoordinate d (Build_LeafAddr (InstanceSlot sym) pos) bi = Some (Z.of_N bit)).
Proof.
  intros Env Wtf St.
  destruct a as [l k|l b u|l bs]; cbn [store] in St.
  - apply next_done in St as [x [Hchk [= <-]]].
    apply checked_done in Hchk as [<- Vf].
    destruct (lane_slot_dec k (InstanceSlot sym)) as [->|Hne].
    + cbn [WriteTargetsFit] in Wtf.
      destruct (slotLayout_declared_static d W owner sym l Wtf) as [declW [[TdW _] ShW]].
      pose proof (proj2 (conforms_exact l v) Vf) as Cv.
      pose proof (linearWidth_conforms_eq l v Cv) as Hlw.
      destruct (N.lt_ge_cases bit (sizeOf l)) as [Hlt|Hge].
      * left. split.
        -- exists (N.testbit (linearValue v) bit).
           unfold partialBitObs, bindFull. rewrite bindPartial_data, lookup_bind, maskAt_bind_same, Hlw.
           rewrite (proj2 (N.ltb_lt bit (sizeOf l)) Hlt).
           unfold fullMask. rewrite (valueWidth_conforms l v Cv), (N.ones_spec_low (sizeOf l) bit Hlt).
           reflexivity.
        -- destruct (laneOffset_exists_for_bit l bit Hlt) as [pos [bi Hlo]].
           exists pos, bi. split.
           ++ cbn [WriteTarget fst snd slot positions]. split; [reflexivity | exists (Z.of_N bit); exact Hlo].
           ++ unfold laneCoordinate. cbn [slot positions]. rewrite TdW, ShW. exact Hlo.
      * right. split.
        -- unfold partialBitObs, bindFull. rewrite bindPartial_data, lookup_bind, Hlw.
           rewrite (proj2 (N.ltb_ge bit (sizeOf l)) Hge). cbn [andb].
           destruct (lookup (partialData e) (InstanceSlot sym)) as [ve|] eqn:Fe; [|reflexivity].
           pose proof (envFits_slot_layout_unique d W owner (partialData e) sym ve declW l Env Fe TdW ShW) as Cve.
           rewrite (linearWidth_conforms_eq l ve Cve), (proj2 (N.ltb_ge bit (sizeOf l)) Hge). reflexivity.
        -- intros [pos [bi [_ Hcoord]]]. unfold laneCoordinate in Hcoord. cbn [slot positions] in Hcoord.
           rewrite TdW, ShW in Hcoord. pose proof (laneOffset_bounds l pos bi (Z.of_N bit) Hcoord). lia.
    + right. split.
      * unfold partialBitObs, bindFull. rewrite bindPartial_data, lookup_other, maskAt_bind_other by exact Hne. reflexivity.
      * intros [pos [bi [[Hk _] _]]]. cbn [slot] in Hk. exact (Hne (eq_sym Hk)).
  - apply next_done in St as [ws [Hp Hd]].
    destruct (deposit_self_cases d W owner ws e pe sym bit Env (Wtf ws Hp) Hd)
      as [[Hob [w [InW [pos [bi [Hcov Hcoord]]]]]] | [Eq Hno]].
    + left. split; [exact Hob|]. exists pos, bi.
      split; [cbn [WriteTarget fst snd]; exists ws, w; exact (conj Hp (conj InW Hcov)) | exact Hcoord].
    + right. split; [exact Eq|].
      intros [pos [bi [[ws0 [w [Hp0 [InW Hcov]]]] Hcoord]]].
      cbn [fst snd] in Hp0. assert (ws0 = ws) by congruence. subst ws0.
      exact (Hno w InW (ex_intro _ pos (ex_intro _ bi (conj Hcov Hcoord)))).
  - apply next_done in St as [ws [Hp Hd]].
    destruct (deposit_self_cases d W owner ws e pe sym bit Env (Wtf ws Hp) Hd)
      as [[Hob [w [InW [pos [bi [Hcov Hcoord]]]]]] | [Eq Hno]].
    + left. split; [exact Hob|]. exists pos, bi.
      split; [cbn [WriteTarget fst snd]; exists ws, w; exact (conj Hp (conj InW Hcov)) | exact Hcoord].
    + right. split; [exact Eq|].
      intros [pos [bi [[ws0 [w [Hp0 [InW Hcov]]]] Hcoord]]].
      cbn [fst snd] in Hp0. assert (ws0 = ws) by congruence. subst ws0.
      exact (Hno w InW (ex_intro _ pos (ex_intro _ bi (conj Hcov Hcoord)))).
Qed.

Lemma commitWrites_self_cases d (W : WF d) owner ws :
  forall e pe sym bit,
    EnvFits d owner (partialData e) ->
    (forall a v, In (a, v) ws -> WriteTargetsFit d owner a v) ->
    commitWrites d e ws = Done pe ->
    ((exists b, partialBitObs pe sym bit = Some b) /\ WritesCoversBit d ws sym bit) \/
    (partialBitObs pe sym bit = partialBitObs e sym bit /\ ~ WritesCoversBit d ws sym bit).
Proof.
  induction ws as [|[a v] rest IH]; intros e pe sym bit Env Wtf C; cbn [commitWrites] in C.
  - injection C as <-. right. split; [reflexivity | intros [? [? [? [? [[] _]]]]]].
  - apply next_done in C as [mid [St Cr]].
    pose proof (store_preserves_envFits d owner e a v mid Env (Wtf a v (or_introl eq_refl)) St) as Emid.
    destruct (IH mid pe sym bit Emid (fun b x H => Wtf b x (or_intror H)) Cr)
      as [[Hob [a0 [v0 [pos [bi [InR [Hwt Hc]]]]]]] | [EqR HnoR]].
    + left. split; [exact Hob | exists a0, v0, pos, bi; exact (conj (or_intror InR) (conj Hwt Hc))].
    + destruct (store_self_cases d W owner e a v mid sym bit Env
        (Wtf a v (or_introl eq_refl)) St) as [[Hob [pos [bi [Hwt Hc]]]] | [Eq1 Hno1]].
      * left. rewrite EqR. split; [exact Hob | exists a, v, pos, bi; exact (conj (or_introl eq_refl) (conj Hwt Hc))].
      * right. split; [congruence|].
        intros [a0 [v0 [pos [bi [[Heq|InR] [Hwt Hc]]]]]].
        -- injection Heq as -> ->. exact (Hno1 (ex_intro _ pos (ex_intro _ bi (conj Hwt Hc)))).
        -- exact (HnoR (ex_intro _ a0 (ex_intro _ v0 (ex_intro _ pos (ex_intro _ bi (conj InR (conj Hwt Hc))))))).
Qed.

Lemma replayBlocking_partialBitObs d (W : WF d) path owner eff_of es :
  forall e pe sym bit,
    EnvFits d owner (partialData e) ->
    (forall e0 a v, In e0 es -> In (a, v) (fst (eff_of e0)) -> WriteTargetsFit d owner a v) ->
    (forall e0, In e0 es -> LogCovered d (bodyWrites d false (edge_proc e0)) (fst (eff_of e0))) ->
    (forall e1 e2, In e1 es -> In e2 es -> e1 <> e2 ->
      ~ (EdgeWriteLane d path (edge_proc e1) path sym bit /\
         EdgeWriteLane d path (edge_proc e2) path sym bit)) ->
    NoDup es ->
    replayBlocking d e (map eff_of es) = Done pe ->
    (partialBitObs pe sym bit = partialBitObs e sym bit /\
     forall e0, In e0 es -> ~ WritesCoversBit d (fst (eff_of e0)) sym bit) \/
    (exists e0 ep0 ep1 b,
      In e0 es /\
      EnvFits d owner (partialData ep0) /\
      commitWrites d ep0 (fst (eff_of e0)) = Done ep1 /\
      WritesCoversBit d (fst (eff_of e0)) sym bit /\
      EdgeWriteLane d path (edge_proc e0) path sym bit /\
      partialBitObs ep1 sym bit = Some b /\
      partialBitObs pe sym bit = Some b).
Proof.
  induction es as [|e0 rest IH]; intros e pe sym bit Env Wtf Cov Disj Hnd Hr;
    cbn [map replayBlocking] in Hr.
  - injection Hr as <-. left. split; [reflexivity | intros ? []].
  - inversion Hnd as [|? ? Hni Hnd']; subst.
    apply next_done in Hr as [mid [Hc Hrest]].
    pose proof (commitWrites_preserves_envFits d owner e (fst (eff_of e0)) mid Env
      (fun a v H => Wtf e0 a v (or_introl eq_refl) H) Hc) as Emid.
    destruct (commitWrites_self_cases d W owner (fst (eff_of e0)) e mid sym bit Env
      (fun a v H => Wtf e0 a v (or_introl eq_refl) H) Hc) as [[[b Ob] Hwcb] | [Eq0 Hnw0]].
    + assert (Hew0 : EdgeWriteLane d path (edge_proc e0) path sym bit)
        by (split; [reflexivity | exact (writesCoversBit_in_logCovered d _ _ sym bit (Cov e0 (or_introl eq_refl)) Hwcb)]).
      assert (HrestPres : partialBitObs pe sym bit = partialBitObs mid sym bit).
      { clear -W Disj Hni Hew0 Emid Wtf Cov Hrest.
        revert mid Emid Hrest.
        induction rest as [|e1 rs IHr]; intros cur Ecur Hr; cbn [map replayBlocking] in Hr;
          [injection Hr as <-; reflexivity|].
        apply next_done in Hr as [nxt [Hc1 Hr1]].
        assert (Hne : e0 <> e1) by (intro E; subst; exact (Hni (or_introl eq_refl))).
        assert (Hnot1 : ~ LaneInSpans (bodyWrites d false (edge_proc e1)) sym bit).
        { intro H1. apply (Disj e0 e1 (or_introl eq_refl) (or_intror (or_introl eq_refl)) Hne).
          split; [exact Hew0 | split; [reflexivity | exact H1]]. }
        pose proof (commitWrites_not_covered_preserves d W owner _ _ cur nxt sym bit Ecur
          (fun a v H => Wtf e1 a v (or_intror (or_introl eq_refl)) H)
          (Cov e1 (or_intror (or_introl eq_refl))) Hnot1 Hc1) as Heq1.
        rewrite <- Heq1.
        exact (IHr
          (fun x a v H => Wtf x a v match H with or_introl E => or_introl E | or_intror H' => or_intror (or_intror H') end)
          (fun x H => Cov x match H with or_introl E => or_introl E | or_intror H' => or_intror (or_intror H') end)
          (fun x y Hx Hy => Disj x y
            match Hx with or_introl E => or_introl E | or_intror H' => or_intror (or_intror H') end
            match Hy with or_introl E => or_introl E | or_intror H' => or_intror (or_intror H') end)
          (fun H => Hni (or_intror H))
          nxt
          (commitWrites_preserves_envFits d owner cur _ nxt Ecur
            (fun a v H => Wtf e1 a v (or_intror (or_introl eq_refl)) H) Hc1) Hr1). }
      right. exists e0, e, mid, b.
      split; [now left | split; [exact Env | split; [exact Hc | split; [exact Hwcb | split; [exact Hew0 | split; [exact Ob | rewrite HrestPres; exact Ob]]]]]].
    + destruct (IH mid pe sym bit Emid
        (fun x a v H => Wtf x a v (or_intror H))
        (fun x H => Cov x (or_intror H))
        (fun x y Hx Hy => Disj x y (or_intror Hx) (or_intror Hy)) Hnd' Hrest)
        as [[EqR HnoR] | (e1 & ep0 & ep1 & b & In1 & E1 & Hc1 & Hw1 & Hew1 & Ob1 & ObP)].
      * left. split; [congruence | intros e1 [<-|InR]; [exact Hnw0 | exact (HnoR e1 InR)]].
      * right. exists e1, ep0, ep1, b.
        split; [now right | split; [exact E1 | split; [exact Hc1 | split; [exact Hw1 | split; [exact Hew1 | split; [exact Ob1 | exact ObP]]]]]].
Qed.

Lemma replayNBA_partialBitObs d (W : WF d) path owner eff_of es :
  forall e pe sym bit,
    EnvFits d owner (partialData e) ->
    (forall e0 a v, In e0 es -> In (a, v) (snd (eff_of e0)) -> WriteTargetsFit d owner a v) ->
    (forall e0, In e0 es -> LogCovered d (bodyWrites d false (edge_proc e0)) (snd (eff_of e0))) ->
    (forall e1 e2, In e1 es -> In e2 es -> e1 <> e2 ->
      ~ (EdgeWriteLane d path (edge_proc e1) path sym bit /\
         EdgeWriteLane d path (edge_proc e2) path sym bit)) ->
    NoDup es ->
    replayNBA d e (map eff_of es) = Done pe ->
    (partialBitObs pe sym bit = partialBitObs e sym bit /\
     forall e0, In e0 es -> ~ WritesCoversBit d (snd (eff_of e0)) sym bit) \/
    (exists e0 ep0 ep1 b,
      In e0 es /\
      EnvFits d owner (partialData ep0) /\
      commitWrites d ep0 (snd (eff_of e0)) = Done ep1 /\
      WritesCoversBit d (snd (eff_of e0)) sym bit /\
      EdgeWriteLane d path (edge_proc e0) path sym bit /\
      partialBitObs ep1 sym bit = Some b /\
      partialBitObs pe sym bit = Some b).
Proof.
  induction es as [|e0 rest IH]; intros e pe sym bit Env Wtf Cov Disj Hnd Hr;
    cbn [map replayNBA] in Hr.
  - injection Hr as <-. left. split; [reflexivity | intros ? []].
  - inversion Hnd as [|? ? Hni Hnd']; subst.
    apply next_done in Hr as [mid [Hc Hrest]].
    pose proof (commitWrites_preserves_envFits d owner e (snd (eff_of e0)) mid Env
      (fun a v H => Wtf e0 a v (or_introl eq_refl) H) Hc) as Emid.
    destruct (commitWrites_self_cases d W owner (snd (eff_of e0)) e mid sym bit Env
      (fun a v H => Wtf e0 a v (or_introl eq_refl) H) Hc) as [[[b Ob] Hwcb] | [Eq0 Hnw0]].
    + assert (Hew0 : EdgeWriteLane d path (edge_proc e0) path sym bit)
        by (split; [reflexivity | exact (writesCoversBit_in_logCovered d _ _ sym bit (Cov e0 (or_introl eq_refl)) Hwcb)]).
      assert (HrestPres : partialBitObs pe sym bit = partialBitObs mid sym bit).
      { clear -W Disj Hni Hew0 Emid Wtf Cov Hrest.
        revert mid Emid Hrest.
        induction rest as [|e1 rs IHr]; intros cur Ecur Hr; cbn [map replayNBA] in Hr;
          [injection Hr as <-; reflexivity|].
        apply next_done in Hr as [nxt [Hc1 Hr1]].
        assert (Hne : e0 <> e1) by (intro E; subst; exact (Hni (or_introl eq_refl))).
        assert (Hnot1 : ~ LaneInSpans (bodyWrites d false (edge_proc e1)) sym bit).
        { intro H1. apply (Disj e0 e1 (or_introl eq_refl) (or_intror (or_introl eq_refl)) Hne).
          split; [exact Hew0 | split; [reflexivity | exact H1]]. }
        pose proof (commitWrites_not_covered_preserves d W owner _ _ cur nxt sym bit Ecur
          (fun a v H => Wtf e1 a v (or_intror (or_introl eq_refl)) H)
          (Cov e1 (or_intror (or_introl eq_refl))) Hnot1 Hc1) as Heq1.
        rewrite <- Heq1.
        exact (IHr
          (fun x a v H => Wtf x a v match H with or_introl E => or_introl E | or_intror H' => or_intror (or_intror H') end)
          (fun x H => Cov x match H with or_introl E => or_introl E | or_intror H' => or_intror (or_intror H') end)
          (fun x y Hx Hy => Disj x y
            match Hx with or_introl E => or_introl E | or_intror H' => or_intror (or_intror H') end
            match Hy with or_introl E => or_introl E | or_intror H' => or_intror (or_intror H') end)
          (fun H => Hni (or_intror H))
          nxt
          (commitWrites_preserves_envFits d owner cur _ nxt Ecur
            (fun a v H => Wtf e1 a v (or_intror (or_introl eq_refl)) H) Hc1) Hr1). }
      right. exists e0, e, mid, b.
      split; [now left | split; [exact Env | split; [exact Hc | split; [exact Hwcb | split; [exact Hew0 | split; [exact Ob | rewrite HrestPres; exact Ob]]]]]].
    + destruct (IH mid pe sym bit Emid
        (fun x a v H => Wtf x a v (or_intror H))
        (fun x H => Cov x (or_intror H))
        (fun x y Hx Hy => Disj x y (or_intror Hx) (or_intror Hy)) Hnd' Hrest)
        as [[EqR HnoR] | (e1 & ep0 & ep1 & b & In1 & E1 & Hc1 & Hw1 & Hew1 & Ob1 & ObP)].
      * left. split; [congruence | intros e1 [<-|InR]; [exact Hnw0 | exact (HnoR e1 InR)]].
      * right. exists e1, ep0, ep1, b.
        split; [now right | split; [exact E1 | split; [exact Hc1 | split; [exact Hw1 | split; [exact Hew1 | split; [exact Ob1 | exact ObP]]]]]].
Qed.

(* EdgeReplay preservation & bit observation lemmas *)

Lemma edgeReplay_fit_allDeclared d (W : WF d) eff_of blks nbas s1 s2 :
  EventStateFit d s1 ->
  AllDeclaredPresent d s1 ->
  (forall e owner a v, In e blks -> PathOwner d (edge_path e) owner ->
    In (a, v) (fst (eff_of e)) -> WriteTargetsFit d owner a v) ->
  (forall e owner a v, In e nbas -> PathOwner d (edge_path e) owner ->
    In (a, v) (snd (eff_of e)) -> WriteTargetsFit d owner a v) ->
  EdgeReplay d eff_of blks nbas s1 s2 ->
  EventStateFit d s2 /\ AllDeclaredPresent d s2.
Proof.
  intros Fit1 Decl1 WtfB WtfN Hrep.
  induction Hrep as [s | bs ns s1 s2 s3 Fit2 Decl2 _ Hrest IH |
                     e bs ns s1 s2 s3 Happ Hrest IH |
                     e ns s1 s2 s3 Happ Hrest IH].
  - exact (conj Fit1 Decl1).
  - exact (IH Fit2 Decl2 WtfB WtfN).
  - exact (IH
      (applyWritesAtPath_preserves_fit d (edge_path e) s1 (fst (eff_of e)) s2 Fit1
        (fun o a v Ho H => WtfB e o a v (or_introl eq_refl) Ho H) Happ)
      (applyWritesAtPath_preserves_allDeclared d (edge_path e) s1 (fst (eff_of e)) s2 Decl1 Happ)
      (fun e0 o a v H => WtfB e0 o a v (or_intror H)) WtfN).
  - exact (IH
      (applyWritesAtPath_preserves_fit d (edge_path e) s1 (snd (eff_of e)) s2 Fit1
        (fun o a v Ho H => WtfN e o a v (or_introl eq_refl) Ho H) Happ)
      (applyWritesAtPath_preserves_allDeclared d (edge_path e) s1 (snd (eff_of e)) s2 Decl1 Happ)
      WtfB (fun e0 o a v H => WtfN e0 o a v (or_intror H))).
Qed.

Lemma applyWritesAtPath_bitObs_other d path0 s ws s' path sym bit :
  path <> path0 ->
  applyWritesAtPath d path0 s ws = Done s' ->
  laneObservation (fullOf s') path (symbolKey sym) bit =
  laneObservation (fullOf s) path (symbolKey sym) bit.
Proof.
  intros Hne Happ.
  pose proof (applyWritesAtPath_skeleton d path0 s ws s' Happ) as Sk.
  rewrite !laneObservation_fullOf_lookup. unfold lookupEventValue.
  destruct (descend path s) as [n1|] eqn:D1; destruct (descend path s') as [n2|] eqn:D2;
    try reflexivity;
    try (exfalso; destruct (proj1 (Sk path) (ex_intro _ n1 D1)); congruence);
    try (exfalso; destruct (proj2 (Sk path) (ex_intro _ n2 D2)); congruence).
  rewrite (applyWritesAtPath_other_vars d path0 s ws s' path n1 n2 Happ Hne D1 D2). reflexivity.
Qed.

Lemma applyWritesAtPath_bitObs_same d (W : WF d) path owner s ws s' sym bit :
  EventStateFit d s ->
  AllDeclaredPresent d s ->
  PathOwner d path owner ->
  (forall a v, In (a, v) ws -> WriteTargetsFit d owner a v) ->
  applyWritesAtPath d path s ws = Done s' ->
  (forall ep0 ep1 b,
    EnvFits d owner (partialData ep0) ->
    commitWrites d ep0 ws = Done ep1 ->
    WritesCoversBit d ws sym bit ->
    partialBitObs ep1 sym bit = Some b ->
    laneObservation (fullOf s') path (symbolKey sym) bit = Some b) /\
  (~ WritesCoversBit d ws sym bit ->
    laneObservation (fullOf s') path (symbolKey sym) bit =
    laneObservation (fullOf s) path (symbolKey sym) bit).
Proof.
  intros Fit Decl Po Wtf Happ.
  unfold applyWritesAtPath in Happ.
  destruct (descend path s) as [n1|] eqn:D1; cbn [require next] in Happ; [|discriminate].
  destruct (commitWrites d (fullEnv (enter n1)) ws) as [aft| | | |] eqn:Cm;
    cbn [next] in Happ; try discriminate.
  destruct (updateAt_descend_same path (fun n => save n (partialData aft)) s n1 s' Happ D1)
    as [n2 [<- D2]].
  destruct (eventStateFit_descend_owner d s path n1 Fit D1) as [o1 [Po1 Env1]].
  assert (o1 = owner) by exact (pathOwner_det d path o1 owner Po1 Po). subst o1.
  pose proof (commitWrites_preserves_fullInstanceMasks d W owner ws (fullEnv (enter n1)) aft
    Env1 (fullInstanceMasks_fullEnv _) (allDeclaredAt_enter d s path owner n1 Decl Po D1) Wtf Cm) as FmAft.
  rewrite (slotBitObs_enter s path n1 sym bit D1),
          (slotBitObs_enter s' path _ sym bit D2),
          slotBitObs_enter_save,
          <- (partialBitObs_fullEnv (enter n1)),
          <- (partialBitObs_of_fullInstanceMasks aft sym bit FmAft).
  split.
  - intros ep0 ep1 b E0 Cm0 Hwcb Ob1.
    destruct (commitWrites_writesCoversBit_eq d W owner ws ep0 (fullEnv (enter n1)) ep1 aft sym bit
      E0 Env1 Wtf Cm0 Cm Hwcb) as [b' [H1 H2]].
    congruence.
  - intro Hnw.
    destruct (commitWrites_self_cases d W owner ws (fullEnv (enter n1)) aft sym bit
      Env1 Wtf Cm) as [[_ Hwcb] | [Eq _]]; [contradiction | exact Eq].
Qed.

Lemma edgeReplay_preserves_untouched d (W : WF d) path owner eff_of blks nbas s1 s2 sym bit :
  PathOwner d path owner ->
  N.testbit (persistentMask d owner sym) bit = true ->
  EventStateFit d s1 ->
  AllDeclaredPresent d s1 ->
  (forall e owner0 a v, In e blks -> PathOwner d (edge_path e) owner0 ->
    In (a, v) (fst (eff_of e)) -> WriteTargetsFit d owner0 a v) ->
  (forall e owner0 a v, In e nbas -> PathOwner d (edge_path e) owner0 ->
    In (a, v) (snd (eff_of e)) -> WriteTargetsFit d owner0 a v) ->
  (forall e, In e blks -> edge_path e = path -> ~ WritesCoversBit d (fst (eff_of e)) sym bit) ->
  (forall e, In e nbas -> edge_path e = path -> ~ WritesCoversBit d (snd (eff_of e)) sym bit) ->
  EdgeReplay d eff_of blks nbas s1 s2 ->
  laneObservation (fullOf s2) path (symbolKey sym) bit =
  laneObservation (fullOf s1) path (symbolKey sym) bit.
Proof.
  intros Po Hp Fit1 Decl1 WtfB WtfN Hnb Hnn Hrep.
  induction Hrep as [s | bs ns s1 s2 s3 Fit2 Decl2 Hnp Hrest IH |
                     e bs ns s1 s2 s3 Happ Hrest IH |
                     e ns s1 s2 s3 Happ Hrest IH].
  - reflexivity.
  - transitivity (laneObservation (fullOf s2) path (symbolKey sym) bit);
      [exact (IH Fit2 Decl2 WtfB WtfN Hnb Hnn)|].
    destruct (ChangedLane_dec s1 s2 path sym bit) as [Hch|Hnch].
    + exfalso. pose proof (Hnp path owner sym bit Po Hch). congruence.
    + unfold ChangedLane in Hnch.
      destruct (option_eq_dec_local Bool.bool_dec
        (laneObservation (fullOf s1) path (symbolKey sym) bit)
        (laneObservation (fullOf s2) path (symbolKey sym) bit)); [congruence | contradiction].
  - assert (Fit2 : EventStateFit d s2)
      by exact (applyWritesAtPath_preserves_fit d (edge_path e) s1 (fst (eff_of e)) s2 Fit1
                  (fun o a v Ho H => WtfB e o a v (or_introl eq_refl) Ho H) Happ).
    assert (Decl2 : AllDeclaredPresent d s2)
      by exact (applyWritesAtPath_preserves_allDeclared d (edge_path e) s1 (fst (eff_of e)) s2 Decl1 Happ).
    transitivity (laneObservation (fullOf s2) path (symbolKey sym) bit).
    + exact (IH Fit2 Decl2 (fun x o a v H => WtfB x o a v (or_intror H)) WtfN
               (fun x H => Hnb x (or_intror H)) Hnn).
    + destruct (list_eq_dec instance_id_eq_dec path (edge_path e)) as [Heq|Hne].
      * subst path.
        exact (proj2 (applyWritesAtPath_bitObs_same d W (edge_path e) owner s1 (fst (eff_of e)) s2 sym bit
          Fit1 Decl1 Po (fun a v H => WtfB e owner a v (or_introl eq_refl) Po H) Happ)
          (Hnb e (or_introl eq_refl) eq_refl)).
      * exact (applyWritesAtPath_bitObs_other d (edge_path e) s1 (fst (eff_of e)) s2 path sym bit Hne Happ).
  - assert (Fit2 : EventStateFit d s2)
      by exact (applyWritesAtPath_preserves_fit d (edge_path e) s1 (snd (eff_of e)) s2 Fit1
                  (fun o a v Ho H => WtfN e o a v (or_introl eq_refl) Ho H) Happ).
    assert (Decl2 : AllDeclaredPresent d s2)
      by exact (applyWritesAtPath_preserves_allDeclared d (edge_path e) s1 (snd (eff_of e)) s2 Decl1 Happ).
    transitivity (laneObservation (fullOf s2) path (symbolKey sym) bit).
    + exact (IH Fit2 Decl2 WtfB (fun x o a v H => WtfN x o a v (or_intror H))
               Hnb (fun x H => Hnn x (or_intror H))).
    + destruct (list_eq_dec instance_id_eq_dec path (edge_path e)) as [Heq|Hne].
      * subst path.
        exact (proj2 (applyWritesAtPath_bitObs_same d W (edge_path e) owner s1 (snd (eff_of e)) s2 sym bit
          Fit1 Decl1 Po (fun a v H => WtfN e owner a v (or_introl eq_refl) Po H) Happ)
          (Hnn e (or_introl eq_refl) eq_refl)).
      * exact (applyWritesAtPath_bitObs_other d (edge_path e) s1 (snd (eff_of e)) s2 path sym bit Hne Happ).
Qed.

Lemma edgeReplay_hit_nba d (W : WF d) path owner eff_of blks nbas s1 s2 e0 ep0 ep1 b sym bit :
  PathOwner d path owner ->
  N.testbit (persistentMask d owner sym) bit = true ->
  EventStateFit d s1 ->
  AllDeclaredPresent d s1 ->
  (forall e owner0 a v, In e blks -> PathOwner d (edge_path e) owner0 ->
    In (a, v) (fst (eff_of e)) -> WriteTargetsFit d owner0 a v) ->
  (forall e owner0 a v, In e nbas -> PathOwner d (edge_path e) owner0 ->
    In (a, v) (snd (eff_of e)) -> WriteTargetsFit d owner0 a v) ->
  In e0 nbas ->
  edge_path e0 = path ->
  NoDup nbas ->
  (forall e, In e nbas -> edge_path e = path -> e <> e0 -> ~ WritesCoversBit d (snd (eff_of e)) sym bit) ->
  EnvFits d owner (partialData ep0) ->
  commitWrites d ep0 (snd (eff_of e0)) = Done ep1 ->
  WritesCoversBit d (snd (eff_of e0)) sym bit ->
  partialBitObs ep1 sym bit = Some b ->
  EdgeReplay d eff_of blks nbas s1 s2 ->
  laneObservation (fullOf s2) path (symbolKey sym) bit = Some b.
Proof.
  intros Po Hp Fit1 Decl1 WtfB WtfN In0 Hp0 HndN HdisjN E0 Cm0 Hwcb Ob1 Hrep.
  induction Hrep as [s | bs ns s1 s2 s3 Fit2 Decl2 _ Hrest IH |
                     e bs ns s1 s2 s3 Happ Hrest IH |
                     e ns s1 s2 s3 Happ Hrest IH];
    [contradiction| | |].
  - exact (IH Fit2 Decl2 WtfB WtfN In0 HndN HdisjN).
  - exact (IH
      (applyWritesAtPath_preserves_fit d (edge_path e) s1 (fst (eff_of e)) s2 Fit1
        (fun o a v Ho H => WtfB e o a v (or_introl eq_refl) Ho H) Happ)
      (applyWritesAtPath_preserves_allDeclared d (edge_path e) s1 (fst (eff_of e)) s2 Decl1 Happ)
      (fun x o a v H => WtfB x o a v (or_intror H)) WtfN In0 HndN HdisjN).
  - inversion HndN as [|? ? Hni Hnd']; subst.
    assert (Fit2 : EventStateFit d s2)
      by exact (applyWritesAtPath_preserves_fit d (edge_path e) s1 (snd (eff_of e)) s2 Fit1
                  (fun o a v Ho H => WtfN e o a v (or_introl eq_refl) Ho H) Happ).
    assert (Decl2 : AllDeclaredPresent d s2)
      by exact (applyWritesAtPath_preserves_allDeclared d (edge_path e) s1 (snd (eff_of e)) s2 Decl1 Happ).
    destruct In0 as [->|InR].
    + pose proof (proj1 (applyWritesAtPath_bitObs_same d W (edge_path e0) owner s1 (snd (eff_of e0)) s2 sym bit
        Fit1 Decl1 Po (fun a v H => WtfN e0 owner a v (or_introl eq_refl) Po H) Happ)
        ep0 ep1 b E0 Cm0 Hwcb Ob1) as Hs2.
      rewrite <- Hs2.
      apply (edgeReplay_preserves_untouched d W (edge_path e0) owner eff_of [] ns s2 s3 sym bit Po Hp Fit2 Decl2
        (fun _ _ _ _ H => False_rect _ H)
        (fun x o a v H => WtfN x o a v (or_intror H))
        (fun _ H => False_rect _ H)
        (fun x Hx Hpx => HdisjN x (or_intror Hx) Hpx (fun E => Hni ltac:(subst x; exact Hx)))
        Hrest).
    + exact (IH Fit2 Decl2 WtfB (fun x o a v H => WtfN x o a v (or_intror H))
               InR Hnd' (fun x Hx => HdisjN x (or_intror Hx))).
Qed.

Lemma edgeReplay_hit_block d (W : WF d) path owner eff_of blks nbas s1 s2 e0 ep0 ep1 b sym bit :
  PathOwner d path owner ->
  N.testbit (persistentMask d owner sym) bit = true ->
  EventStateFit d s1 ->
  AllDeclaredPresent d s1 ->
  (forall e owner0 a v, In e blks -> PathOwner d (edge_path e) owner0 ->
    In (a, v) (fst (eff_of e)) -> WriteTargetsFit d owner0 a v) ->
  (forall e owner0 a v, In e nbas -> PathOwner d (edge_path e) owner0 ->
    In (a, v) (snd (eff_of e)) -> WriteTargetsFit d owner0 a v) ->
  In e0 blks ->
  edge_path e0 = path ->
  NoDup blks ->
  (forall e, In e blks -> edge_path e = path -> e <> e0 -> ~ WritesCoversBit d (fst (eff_of e)) sym bit) ->
  (forall e, In e nbas -> edge_path e = path -> ~ WritesCoversBit d (snd (eff_of e)) sym bit) ->
  EnvFits d owner (partialData ep0) ->
  commitWrites d ep0 (fst (eff_of e0)) = Done ep1 ->
  WritesCoversBit d (fst (eff_of e0)) sym bit ->
  partialBitObs ep1 sym bit = Some b ->
  EdgeReplay d eff_of blks nbas s1 s2 ->
  laneObservation (fullOf s2) path (symbolKey sym) bit = Some b.
Proof.
  intros Po Hp Fit1 Decl1 WtfB WtfN In0 Hp0 HndB HdisjB HnoN E0 Cm0 Hwcb Ob1 Hrep.
  induction Hrep as [s | bs ns s1 s2 s3 Fit2 Decl2 _ Hrest IH |
                     e bs ns s1 s2 s3 Happ Hrest IH |
                     e ns s1 s2 s3 Happ Hrest IH];
    [contradiction | | | contradiction].
  - exact (IH Fit2 Decl2 WtfB WtfN In0 HndB HdisjB HnoN).
  - inversion HndB as [|? ? Hni Hnd']; subst.
    assert (Fit2 : EventStateFit d s2)
      by exact (applyWritesAtPath_preserves_fit d (edge_path e) s1 (fst (eff_of e)) s2 Fit1
                  (fun o a v Ho H => WtfB e o a v (or_introl eq_refl) Ho H) Happ).
    assert (Decl2 : AllDeclaredPresent d s2)
      by exact (applyWritesAtPath_preserves_allDeclared d (edge_path e) s1 (fst (eff_of e)) s2 Decl1 Happ).
    destruct In0 as [->|InR].
    + pose proof (proj1 (applyWritesAtPath_bitObs_same d W (edge_path e0) owner s1 (fst (eff_of e0)) s2 sym bit
        Fit1 Decl1 Po (fun a v H => WtfB e0 owner a v (or_introl eq_refl) Po H) Happ)
        ep0 ep1 b E0 Cm0 Hwcb Ob1) as Hs2.
      rewrite <- Hs2.
      apply (edgeReplay_preserves_untouched d W (edge_path e0) owner eff_of bs ns s2 s3 sym bit Po Hp Fit2 Decl2
        (fun x o a v H => WtfB x o a v (or_intror H)) WtfN
        (fun x Hx Hpx => HdisjB x (or_intror Hx) Hpx (fun E => Hni ltac:(subst x; exact Hx)))
        HnoN Hrest).
    + exact (IH Fit2 Decl2 (fun x o a v H => WtfB x o a v (or_intror H)) WtfN
               InR Hnd' (fun x Hx => HdisjB x (or_intror Hx)) HnoN).
Qed.

(* projectPersistent and edgeTree node-level specifications *)

Lemma projectPersistentRows_spec d owner after rows :
  forall vs,
    NoDup (map fst rows) ->
    projectPersistentRows d owner after rows = Done vs ->
    (forall k v,
      PositiveMap.find k vs = Some v ->
      exists va,
        In (k, va) rows /\
        maskedFlopsKeyb d owner (symbolOfKey k) = true /\
        N.land (maskAt after (InstanceSlot (symbolOfKey k))) (persistentMask d owner (symbolOfKey k)) =
          persistentMask d owner (symbolOfKey k) /\
        v = canonicalize d owner (symbolOfKey k) va) /\
    (forall k va,
      In (k, va) rows ->
      maskedFlopsKeyb d owner (symbolOfKey k) = true ->
      exists v, PositiveMap.find k vs = Some v).
Proof.
  induction rows as [|[k0 v0] rest IH]; intros vs Hnd H; cbn [projectPersistentRows] in H.
  - injection H as <-. split; [intros k v F; rewrite PositiveMap.gempty in F; discriminate | intros ? ? []].
  - cbn [map fst] in Hnd. inversion Hnd as [|? ? Hni Hnd']; subst.
    apply next_done in H as [tail [Htail Hcur]].
    destruct (IH tail Hnd' Htail) as [Hback Hfwd].
    destruct (maskedFlopsKeyb d owner (symbolOfKey k0)) eqn:Hmk.
    + destruct (N.eqb (N.land (maskAt after (InstanceSlot (symbolOfKey k0)))
                              (persistentMask d owner (symbolOfKey k0)))
                      (persistentMask d owner (symbolOfKey k0))) eqn:Hmask; [|discriminate].
      apply N.eqb_eq in Hmask. injection Hcur as <-.
      split.
      * intros k v F. destruct (Pos.eq_dec k k0) as [->|Hne].
        -- rewrite PositiveMap.gss in F. injection F as <-.
           exists v0. repeat split; [now left | exact Hmk | exact Hmask].
        -- rewrite PositiveMap.gso in F by congruence.
           destruct (Hback k v F) as [va [InR [Hmk' [Hmask' Heq]]]].
           exists va. repeat split; [now right | exact Hmk' | exact Hmask' | exact Heq].
      * intros k va [Heq|InR] Hmk'.
        -- injection Heq as <- <-. exists (canonicalize d owner (symbolOfKey k0) v0).
           apply PositiveMap.gss.
        -- destruct (Pos.eq_dec k k0) as [->|Hne].
           ++ exists (canonicalize d owner (symbolOfKey k0) v0). apply PositiveMap.gss.
           ++ rewrite PositiveMap.gso by congruence. exact (Hfwd k va InR Hmk').
    + injection Hcur as <-. split.
      * intros k v F. destruct (Hback k v F) as [va [InR Props]].
        exists va. split; [now right | exact Props].
      * intros k va [Heq|InR] Hmk'; [injection Heq as <- <-; congruence | exact (Hfwd k va InR Hmk')].
Qed.

Lemma NoDup_map_fst_elements {A : Type} (m : PositiveMap.t A) :
  NoDup (map fst (PositiveMap.elements m)).
Proof.
  pose proof (PositiveMap.elements_3w m) as HndA.
  clear -HndA.
  induction (PositiveMap.elements m) as [|[k v] rest IH]; cbn [map fst]; [constructor|].
  inversion HndA as [|? ? Hni Htl]; subst.
  constructor; [|exact (IH Htl)].
  intro Hin. apply in_map_iff in Hin as [[k' v'] [Hk InR]]. cbn [fst] in Hk. subst k'.
  apply Hni. clear -InR. induction rest as [|[a b] rs IHr]; [contradiction|].
  destruct InR as [Heq|InR]; [injection Heq as <- <-; left; reflexivity | right; exact (IHr InR)].
Qed.

Lemma projectPersistent_spec d owner after u :
  projectPersistent d owner after = Done u ->
  (forall k v,
    PositiveMap.find k (variables u) = Some v ->
    exists va,
      PositiveMap.find k (own (partialData after)) = Some va /\
      maskedFlopsKeyb d owner (symbolOfKey k) = true /\
      N.land (maskAt after (InstanceSlot (symbolOfKey k))) (persistentMask d owner (symbolOfKey k)) =
        persistentMask d owner (symbolOfKey k) /\
      v = canonicalize d owner (symbolOfKey k) va) /\
  (forall k va,
    PositiveMap.find k (own (partialData after)) = Some va ->
    maskedFlopsKeyb d owner (symbolOfKey k) = true ->
    exists v, PositiveMap.find k (variables u) = Some v).
Proof.
  unfold projectPersistent.
  destruct (projectPersistentRows d owner after (PositiveMap.elements (own (partialData after))))
    as [vs| | | |] eqn:Hpr; cbn [next]; try discriminate.
  destruct (localCanonicalCheck d owner (Node vs (PositiveMap.empty HMap))); [|discriminate].
  intros [= <-]. cbn [variables].
  destruct (projectPersistentRows_spec d owner after _ vs (NoDup_map_fst_elements _) Hpr)
    as [Hback Hfwd].
  split.
  - intros k v F. destruct (Hback k v F) as [va [InEl Props]].
    exists va. split; [exact (PositiveMap.elements_complete _ _ _ InEl) | exact Props].
  - intros k va F Hmk. exact (Hfwd k va (PositiveMap.elements_correct _ _ F) Hmk).
Qed.

Lemma edgeInstall_child_in (here : HMap) (children : list (InstanceId * HMap)) j t :
  NoDup (map fst children) ->
  In (j, t) children ->
  child (fold_right (fun pair tree => install tree (fst pair) (snd pair)) here children) j = Some t.
Proof.
  induction children as [|[k v] rest IH]; intros Hnd Hin; [contradiction|].
  cbn [map fst] in Hnd. inversion Hnd as [|? ? Hni Hnd']; subst.
  cbn [fold_right fst snd].
  destruct Hin as [Heq|Hin].
  - injection Heq as -> ->. apply child_install.
  - assert (Hne : k <> j).
    { intro E. subst k. apply Hni. apply in_map_iff. exists (j, t). auto. }
    rewrite sibling by exact Hne. exact (IH Hnd' Hin).
Qed.

Lemma edgeTree_descend_local d (W : WF d) fuel h :
  forall root_path root_owner sub_path target_owner settled root_sub u,
    (fix go (p : list InstanceId) (cur : PartialHMap) {struct p} : Result PartialHMap :=
      match p with
      | [] => Done cur
      | j :: rest => take nxt <- partialChild cur j; go rest nxt
      end) root_path settled = Done root_sub ->
    edgeTree d emptyExternalUpdate fuel h root_owner root_sub = Done u ->
    Selected d root_owner sub_path target_owner ->
    exists sub u_local u_node,
      partialNode (root_path ++ sub_path) settled = Done (partialEnter sub) /\
      edgeLocal d target_owner h sub = Done u_local /\
      descend sub_path u = Some u_node /\
      variables u_node = variables u_local.
Proof.
  induction fuel as [|n IH]; intros root_path root_owner sub_path target_owner settled root_sub u Hsub Htr Hsel.
  - cbn [edgeTree] in Htr. discriminate.
  - destruct (edgeTree_children_decomp d (S n) h root_owner root_sub u Htr)
      as [n' [occ [u_here [children [Hn [Eo [Hloc [Hu Hch]]]]]]]].
    injection Hn as <-.
    inversion Hsel as [i | i occ' j rest k Ei Hj Hsel']; subst.
    + rewrite app_nil_r. exists root_sub, u_here,
        (fold_right (fun pair tree => install tree (fst pair) (snd pair)) u_here children).
      repeat split.
      * exact (partialChild_descend_partialNode root_path settled root_sub Hsub).
      * exact Hloc.
      * exact (edgeInstall_variables u_here children).
    + assert (occ' = occ) by congruence. subst occ'.
      assert (HndCh : NoDup (selected_children occ)).
      { destruct W as [_ [_ [[_ [_ [Insts _]]] _]]].
        rewrite Forall_forall in Insts.
        exact (proj1 (proj2 (proj2 (Insts (root_owner, occ) (lookup_in _ _ _ _ Eo))))). }
      assert (HmapFst : map fst children = selected_children occ).
      { clear -Hch. induction Hch as [|a b la lb [Hf _] _ IHr]; [reflexivity|].
        cbn [map]. f_equal; assumption. }
      assert (HexJ : exists uj sub_j,
        In (j, uj) children /\
        partialChild root_sub j = Done sub_j /\
        edgeTree d emptyExternalUpdate n h j sub_j = Done uj).
      { clear -Hch Hj. induction Hch as [|a [j0 u0] la lb [Hf [sa [Hc Ht]]] _ IHr]; [contradiction|].
        cbn [fst snd] in Hf, Ht. subst j0.
        destruct Hj as [<-|Hj]; [exists u0, sa; split; [now left | auto] | destruct (IHr Hj) as [u1 [s1 [H1 [H2 H3]]]]; exists u1, s1; split; [now right | auto]]. }
      destruct HexJ as [uj [sub_j [InCh [Hc HtrJ]]]].
      assert (HchildU : child (fold_right (fun pair tree => install tree (fst pair) (snd pair)) u_here children) j = Some uj).
      { apply edgeInstall_child_in; [rewrite HmapFst; exact HndCh | exact InCh]. }
      assert (HsubJ :
        (fix go (p : list InstanceId) (cur : PartialHMap) {struct p} : Result PartialHMap :=
          match p with
          | [] => Done cur
          | k0 :: rest0 => take nxt <- partialChild cur k0; go rest0 nxt
          end) (root_path ++ [j]) settled = Done sub_j).
      { clear -Hsub Hc. revert settled Hsub.
        induction root_path as [|a rp IHp]; intros cur Hsub; cbn in Hsub |- *.
        - injection Hsub as <-. rewrite Hc. reflexivity.
        - destruct (partialChild cur a) as [nxt| | | |] eqn:Ca; cbn [next] in Hsub |- *; try discriminate.
          exact (IHp nxt Hsub). }
      replace (root_path ++ j :: rest) with ((root_path ++ [j]) ++ rest) by (rewrite <- app_assoc; reflexivity).
      destruct (IH (root_path ++ [j]) j rest target_owner settled sub_j uj HsubJ HtrJ Hsel')
        as [sub [u_local [u_node [Hpn [Hloc' [Hd Hvars]]]]]].
      exists sub, u_local, u_node.
      repeat split; try assumption.
      cbn [descend]. rewrite HchildU. exact Hd.
Qed.

Lemma trsT_descend_overlay path :
  forall r u nr nu n_res,
    descend path r = Some nr ->
    descend path u = Some nu ->
    descend path (trsT r u) = Some n_res ->
    forall k, PositiveMap.find k (variables n_res) =
      match PositiveMap.find k (variables nu) with
      | Some v => Some v
      | None => PositiveMap.find k (variables nr)
      end.
Proof.
  induction path as [|j rest IH]; intros r u nr nu n_res Dr Du Dres k;
    cbn [descend] in Dr, Du, Dres.
  - injection Dr as <-. injection Du as <-. injection Dres as <-. apply trsT_variables.
  - rewrite trsT_child in Dres.
    destruct (child r j) as [rj|] eqn:Cr; [|discriminate].
    destruct (child u j) as [uj|] eqn:Cu; [|discriminate].
    exact (IH rj uj nr nu n_res Dr Du Dres k).
Qed.

Lemma replayBlocking_preserves_absent d (eff_of : LocatedEdge -> Writes * Writes) (es : list LocatedEdge) :
  forall e pe k,
    replayBlocking d e (map eff_of es) = Done pe ->
    PositiveMap.find k (own (partialData pe)) = None ->
    PositiveMap.find k (own (partialData e)) = None.
Proof.
  induction es as [|e0 rest IH]; intros e pe k Hr Hn; cbn [map replayBlocking] in Hr.
  - injection Hr as <-. exact Hn.
  - apply next_done in Hr as [mid [Hc Hrest]].
    pose proof (IH mid pe k Hrest Hn) as Hmid.
    destruct (PositiveMap.find k (own (partialData e))) as [v0|] eqn:Fe; [|reflexivity].
    exfalso.
    assert (Lk : lookup (partialData e) (InstanceSlot (symbolOfKey k)) = Some v0)
      by (cbn [lookup]; now rewrite symbolOfKey_inverse).
    destruct (commitWrites_preserves_present d e (fst (eff_of e0)) mid (InstanceSlot (symbolOfKey k)) v0 Hc Lk)
      as [v1 F1].
    cbn [lookup] in F1. rewrite symbolOfKey_inverse in F1. congruence.
Qed.

Lemma replayNBA_preserves_absent d (eff_of : LocatedEdge -> Writes * Writes) (es : list LocatedEdge) :
  forall e pe k,
    replayNBA d e (map eff_of es) = Done pe ->
    PositiveMap.find k (own (partialData pe)) = None ->
    PositiveMap.find k (own (partialData e)) = None.
Proof.
  induction es as [|e0 rest IH]; intros e pe k Hr Hn; cbn [map replayNBA] in Hr.
  - injection Hr as <-. exact Hn.
  - apply next_done in Hr as [mid [Hc Hrest]].
    pose proof (IH mid pe k Hrest Hn) as Hmid.
    destruct (PositiveMap.find k (own (partialData e))) as [v0|] eqn:Fe; [|reflexivity].
    exfalso.
    assert (Lk : lookup (partialData e) (InstanceSlot (symbolOfKey k)) = Some v0)
      by (cbn [lookup]; now rewrite symbolOfKey_inverse).
    destruct (commitWrites_preserves_present d e (snd (eff_of e0)) mid (InstanceSlot (symbolOfKey k)) v0 Hc Lk)
      as [v1 F1].
    cbn [lookup] in F1. rewrite symbolOfKey_inverse in F1. congruence.
Qed.

Lemma store_absent_not_writeTarget d (W : WF d) owner e a v pe sym bit :
  EnvFits d owner (partialData e) ->
  WriteTargetsFit d owner a v ->
  store d e a v = Done pe ->
  PositiveMap.find (symbolKey sym) (own (partialData pe)) = None ->
  ~ exists pos bi,
      WriteTarget (a, v) (Build_LeafAddr (InstanceSlot sym) pos) bi /\
      laneCoordinate d (Build_LeafAddr (InstanceSlot sym) pos) bi = Some (Z.of_N bit).
Proof.
  intros Env Wtf St Hnone Hwt.
  destruct (store_writeTarget_eq d W owner e e a v pe pe sym bit Env Env Wtf St St Hwt)
    as [b [Hob _]].
  unfold partialBitObs in Hob. cbn [lookup] in Hob. rewrite Hnone in Hob. discriminate.
Qed.

Lemma commitWrites_absent_not_covers d (W : WF d) owner ws :
  forall e pe sym bit,
    EnvFits d owner (partialData e) ->
    (forall a v, In (a, v) ws -> WriteTargetsFit d owner a v) ->
    commitWrites d e ws = Done pe ->
    PositiveMap.find (symbolKey sym) (own (partialData pe)) = None ->
    ~ WritesCoversBit d ws sym bit.
Proof.
  intros e pe sym bit Env Wtf C Hnone Hwcb.
  destruct (commitWrites_writesCoversBit_eq d W owner ws e e pe pe sym bit Env Env Wtf C C Hwcb)
    as [b [Hob _]].
  unfold partialBitObs in Hob. cbn [lookup] in Hob. rewrite Hnone in Hob. discriminate.
Qed.

(* ========================================================================= *)
(* Main Shared Wave 4 Bridge Theorem: replay_edge_effects_flops_match        *)
(* ========================================================================= *)

Theorem replay_edge_effects_flops_match
    (d : TypedDesign) (h : nat) (settled : PartialHMap)
    (r0 u : FlopsState) (s_before s_after : EventState)
    (eff_of : LocatedEdge -> Writes * Writes)
    (blks nbas : list LocatedEdge) :
  StaticValid d ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  StateMatches d settled s_before ->
  AllDeclaredPresent d s_before ->
  FlopsMatch d s_before r0 ->
  edgeTree d emptyExternalUpdate (List.length (instance_table d)) h (rootInstance d) settled = Done u ->
  (forall e ep,
     In e (enumerateEdges d) ->
     partialNode (edge_path e) settled = Done ep ->
     isolatedEdge d h ep (edge_proc e) = Done (eff_of e)) ->
  Permutation blks (enumerateEdges d) ->
  NoDup nbas ->
  (forall e, In e nbas -> In e (enumerateEdges d)) ->
  (forall e, In e (enumerateEdges d) -> snd (eff_of e) <> [] -> In e nbas) ->
  EdgeReplay d eff_of blks nbas s_before s_after ->
  EventStateFit d s_after /\
  AllDeclaredPresent d s_after /\
  FlopsMatch d s_after (trsT r0 u).
Proof.
  intros Valid FlopsFit0 Matches DeclB FmB Htree Heff HpermB HndN HsubN HcovN Hrep.
  pose proof (proj1 Valid) as W.
  pose proof (proj1 Matches) as FitB.
  pose proof (stateMatches_refines d settled s_before Matches) as Hrefines.
  (* 1. Establish WriteTargetsFit & LogCovered for every e in enumerateEdges d *)
  assert (Hedge_wf : forall e, In e (enumerateEdges d) ->
    (forall owner a v, PathOwner d (edge_path e) owner -> In (a, v) (fst (eff_of e)) -> WriteTargetsFit d owner a v) /\
    (forall owner a v, PathOwner d (edge_path e) owner -> In (a, v) (snd (eff_of e)) -> WriteTargetsFit d owner a v) /\
    LogCovered d (bodyWrites d false (edge_proc e)) (fst (eff_of e)) /\
    LogCovered d (bodyWrites d false (edge_proc e)) (snd (eff_of e))).
  { intros e HinE.
    destruct (edgeTree_isolatedEdge_done d h settled u Htree e HinE) as [ep [bs [ns [Hpn Hie]]]].
    pose proof (Heff e ep HinE Hpn) as Hie'. rewrite Hie in Hie'. injection Hie' as HeffEq.
    destruct (enumerateEdges_props d e HinE) as [Hpo [_ [InP _]]].
    destruct (isolatedEdge_writeTargetsFit d W (edge_proc_id e) h (edge_proc e) (edge_path e) ep
      bs ns InP Hpo Hie) as [WtfB WtfN].
    unfold isolatedEdge in Hie. apply next_done in Hie as [[[aft bs0] ns0] [Hact [= <- <-]]].
    destruct (activation_checked_log_footprints d h (edge_proc e) ep aft bs0 ns0 Hact) as [_ [CovB CovN]].
    rewrite <- HeffEq. cbn [fst snd].
    repeat split; try assumption.
    intros la bi Hwt. destruct (CovB la bi Hwt) as [sp [InSp Sl]].
    exists sp. exact (conj (bodyWrites_blocking_incl_all d (edge_proc e) sp InSp) Sl). }
  (* 2. EventStateFit and AllDeclaredPresent of s_after *)
  assert (WtfBlks : forall e owner a v, In e blks -> PathOwner d (edge_path e) owner ->
    In (a, v) (fst (eff_of e)) -> WriteTargetsFit d owner a v).
  { intros e o a v Hin. exact (proj1 (Hedge_wf e (Permutation_in e HpermB Hin)) o a v). }
  assert (WtfNbas : forall e owner a v, In e nbas -> PathOwner d (edge_path e) owner ->
    In (a, v) (snd (eff_of e)) -> WriteTargetsFit d owner a v).
  { intros e o a v Hin. exact (proj1 (proj2 (Hedge_wf e (HsubN e Hin))) o a v). }
  destruct (edgeReplay_fit_allDeclared d W eff_of blks nbas s_before s_after
    FitB DeclB WtfBlks WtfNbas Hrep) as [FitA DeclA].
  split; [exact FitA | split; [exact DeclA|]].
  (* 3. FlopsFit of (trsT r0 u) and skeleton agreement *)
  assert (Hufit : PatchFits.UpdateFits d emptyEtrs (rootInstance d) u).
  { eapply (edgeTree_updateFits d emptyExternalUpdate emptyEtrs); [intros; reflexivity | intros ? ? ? D; discriminate | exact Htree]. }
  pose proof (PatchFits.trsT_flops_fit d emptyEtrs (rootInstance d) r0 u FlopsFit0 Hufit) as FlopsFit1.
  split.
  - apply (eventStateFit_sameSkeleton d s_after (trsT r0 u) FitA).
    apply TreeFitsEtrs_empty. exact (proj1 FlopsFit1).
  - (* 4. Pointwise FlopsMatch at each (path, owner) *)
    intros path owner n_res ns_after Po Dres Dsa k v Fres.
    destruct (edgeTree_descend_local d W (List.length (instance_table d)) h
      [] (rootInstance d) path owner settled settled u eq_refl Htree Po)
      as [sub [u_local [u_node [Hpn [Hloc [Du HvarsU]]]]]].
    cbn [app] in Hpn.
    (* Unpack edgeLocal d owner h sub = Done u_local *)
    unfold edgeLocal, edgeLocalWith in Hloc.
    destruct (aggregate (map (isolatedEdge d h (partialEnter sub)) (localEdges d owner)))
      as [effects| | | |] eqn:Hagg; cbn [next] in Hloc; try discriminate.
    destruct (replayEffects d (partialEnter sub) effects) as [after| | | |] eqn:Hrepl;
      cbn [next] in Hloc; try discriminate.
    pose proof (projectPersistent_spec d owner after u_local Hloc) as [HppBack HppFwd].
    (* Relate local_edges := filter (path_eqb path) (enumerateEdges d) to effects *)
    set (local_edges := filter (fun e => path_eqb (edge_path e) path) (enumerateEdges d)).
    assert (Hslice : local_edges =
      map (fun row => mkLocatedEdge path (fst row) (snd row))
          (filter (fun row => sameInstance owner (process_owner (snd row))) (edgeRows d)))
      by exact (enumerateEdges_path_slice d W h settled u path owner Htree Po).
    assert (HmapProc : map edge_proc local_edges = localEdges d owner).
    { rewrite Hslice. unfold localEdges. rewrite map_map. reflexivity. }
    assert (Heffects_eq : effects = map eff_of local_edges).
    { apply aggregate_inv in Hagg. rewrite <- HmapProc, map_map in Hagg.
      assert (Hmap_done : map (fun x => isolatedEdge d h (partialEnter sub) (edge_proc x)) local_edges =
                          map (fun x => Done (eff_of x)) local_edges).
      { apply map_ext_in. intros e Hin.
        unfold local_edges in Hin. apply filter_In in Hin as [HinE Hpeq].
        unfold path_eqb in Hpeq. destruct (list_eq_dec instance_id_eq_dec (edge_path e) path) as [Hp|]; [|discriminate].
        apply (Heff e (partialEnter sub) HinE). rewrite Hp. exact Hpn. }
      rewrite Hmap_done, <- map_map in Hagg.
      clear -Hagg. revert effects Hagg.
      induction (map eff_of local_edges) as [|x xs IH]; intros [|y ys] H; cbn [map] in H;
        try discriminate; [reflexivity|].
      injection H as -> H'. f_equal. exact (IH ys H'). }
    unfold replayEffects in Hrepl.
    destruct (effectsDisjoint d (canonicalEdgeEffects effects)) as [[]| | | |] eqn:HdisjEff;
      cbn [next] in Hrepl; try discriminate.
    destruct (replayBlocking d (partialEnter sub) (canonicalEdgeEffects effects))
      as [blocked| | | |] eqn:Hblk; cbn [next] in Hrepl; try discriminate.
    pose proof (canonicalEdgeEffects_permutation effects) as HpermEff.
    rewrite Heffects_eq in Hblk, Hrepl, HpermEff.
    destruct (permutation_map_inv eff_of local_edges (canonicalEdgeEffects (map eff_of local_edges)) HpermEff)
      as [perm_edges [HpermLocal HcanonEq]].
    rewrite HcanonEq in Hblk, Hrepl.
    (* Local properties of perm_edges and (partialEnter sub) *)
    assert (HndLocal : NoDup local_edges)
      by exact (NoDup_filter _ _ (enumerateEdges_NoDup d W)).
    assert (HndPerm : NoDup perm_edges)
      by exact (Permutation_NoDup HpermLocal HndLocal).
    assert (Hperm_inE : forall e, In e perm_edges -> In e (enumerateEdges d) /\ edge_path e = path).
    { intros e Hin. apply (Permutation_in e (Permutation_sym HpermLocal)) in Hin.
      unfold local_edges in Hin. apply filter_In in Hin as [HinE Hpeq].
      unfold path_eqb in Hpeq. destruct (list_eq_dec instance_id_eq_dec (edge_path e) path); [auto | discriminate]. }
    assert (HenvSub : EnvFits d owner (partialData (partialEnter sub))).
    { destruct Matches as [_ [SkS ExtS]].
      pose proof (ExtS path) as HextP.
      rewrite Hpn, partialNode_fullOf in HextP.
      destruct (descend path s_before) as [ns_b|] eqn:Dsb; [|discriminate].
      destruct HextP as [_ Hle].
      destruct (eventStateFit_descend_owner d s_before path ns_b FitB Dsb) as [ob [Pob Envb]].
      assert (ob = owner) by exact (pathOwner_det d path ob owner Pob Po). subst ob.
      intros [sym0|sym0] val0 Lk0;
        [|cbn [lookup partialData partialEnter enter locals] in Lk0; rewrite PositiveMap.gempty in Lk0; discriminate].
      pose proof (Hle (InstanceSlot sym0)) as Hse.
      unfold SlotExtension in Hse. rewrite Lk0 in Hse.
      destruct (lookup (partialData (fullEnv (enter ns_b))) (InstanceSlot sym0)) as [vb|] eqn:Lkb; [|contradiction].
      destruct (Envb (InstanceSlot sym0) vb Lkb) as [l0 [SL0 Vfb]].
      exists l0. split; [exact SL0|].
      apply conforms_exact.
      assert (HsameSh : forall x mx y my, ValueLaneLe x mx y my -> SameShape x y).
      { clear. fix IHs 1. intros [a|as1] mx [b|bs1] my H; cbn [ValueLaneLe SameShape] in H |- *; try contradiction.
        - exact (proj1 H).
        - revert bs1 H. generalize 0%N.
          induction as1 as [|a1 t1 IHt]; intros off [|b1 t2] H; try contradiction; [exact I|].
          destruct H as [Hab Hrest]. exact (conj (IHs a1 _ b1 _ Hab) (IHt _ t2 Hrest)). }
      rewrite (sameShape_conforms_eq l0 val0 vb (HsameSh _ _ _ _ Hse)).
      apply conforms_exact. exact Vfb. }
    assert (HdisjPerm : forall e1 e2 sym0 bit0,
      In e1 perm_edges -> In e2 perm_edges -> e1 <> e2 ->
      ~ (EdgeWriteLane d path (edge_proc e1) path sym0 bit0 /\
         EdgeWriteLane d path (edge_proc e2) path sym0 bit0)).
    { intros e1 e2 sym0 bit0 I1 I2 Hne [W1 W2].
      destruct (Hperm_inE e1 I1) as [InE1 _]. destruct (Hperm_inE e2 I2) as [InE2 _].
      destruct (enumerateEdges_props d e1 InE1) as [_ [InR1 _]].
      destruct (enumerateEdges_props d e2 InE2) as [_ [InR2 _]].
      assert (HidNe : edge_proc_id e1 <> edge_proc_id e2)
        by (intro E; apply Hne; exact (enumerateEdges_id_inj d W e1 e2 InE1 InE2 E)).
      exact (edge_processes_write_disjoint d _ _ _ _ Valid InR1 InR2 HidNe path path path sym0 bit0 W1 W2). }
    assert (HwtfPermB : forall e0 a v0, In e0 perm_edges -> In (a, v0) (fst (eff_of e0)) -> WriteTargetsFit d owner a v0).
    { intros e0 a v0 I0 H. destruct (Hperm_inE e0 I0) as [InE0 Hp0].
      apply (proj1 (Hedge_wf e0 InE0) owner a v0); [rewrite Hp0; exact Po | exact H]. }
    assert (HwtfPermN : forall e0 a v0, In e0 perm_edges -> In (a, v0) (snd (eff_of e0)) -> WriteTargetsFit d owner a v0).
    { intros e0 a v0 I0 H. destruct (Hperm_inE e0 I0) as [InE0 Hp0].
      apply (proj1 (proj2 (Hedge_wf e0 InE0)) owner a v0); [rewrite Hp0; exact Po | exact H]. }
    assert (HcovPermB : forall e0, In e0 perm_edges -> LogCovered d (bodyWrites d false (edge_proc e0)) (fst (eff_of e0)))
      by (intros e0 I0; exact (proj1 (proj2 (proj2 (Hedge_wf e0 (proj1 (Hperm_inE e0 I0))))))).
    assert (HcovPermN : forall e0, In e0 perm_edges -> LogCovered d (bodyWrites d false (edge_proc e0)) (snd (eff_of e0)))
      by (intros e0 I0; exact (proj2 (proj2 (proj2 (Hedge_wf e0 (proj1 (Hperm_inE e0 I0))))))).
    pose proof (replayBlocking_env_props d owner eff_of perm_edges (partialEnter sub) blocked
      HenvSub HwtfPermB Hblk) as HenvBlk.
    assert (HenvBlkF : EnvFits d owner (partialData (freshPartial blocked))).
    { intros [s0|s0] val0 Lk0; [exact (HenvBlk (InstanceSlot s0) val0 Lk0)|].
      cbn [lookup partialData freshPartial freshFrame locals] in Lk0. rewrite PositiveMap.gempty in Lk0. discriminate. }
    pose proof (replayNBA_env_props d owner eff_of perm_edges (freshPartial blocked) after
      HenvBlkF HwtfPermN Hrepl) as HenvAft.
    (* Key persistent-bit agreement lemma between `after` and `s_after`! *)
    assert (Hbit_match : forall sym bit,
      N.testbit (persistentMask d owner sym) bit = true ->
      (forall b, partialBitObs after sym bit = Some b ->
        laneObservation (fullOf s_after) path (symbolKey sym) bit = Some b) /\
      (PositiveMap.find (symbolKey sym) (own (partialData after)) = None ->
        laneObservation (fullOf s_after) path (symbolKey sym) bit =
        laneObservation (fullOf s_before) path (symbolKey sym) bit)).
    { intros sym bit Hpm.
      assert (HdisjAll : forall e1 e2,
        In e1 (enumerateEdges d) -> In e2 (enumerateEdges d) ->
        edge_path e1 = path -> edge_path e2 = path -> e1 <> e2 ->
        ~ (EdgeWriteLane d path (edge_proc e1) path sym bit /\
           EdgeWriteLane d path (edge_proc e2) path sym bit)).
      { intros e1 e2 I1 I2 _ _ Hne [W1 W2].
        destruct (enumerateEdges_props d e1 I1) as [_ [InR1 _]].
        destruct (enumerateEdges_props d e2 I2) as [_ [InR2 _]].
        assert (HidNe : edge_proc_id e1 <> edge_proc_id e2)
          by (intro E; apply Hne; exact (enumerateEdges_id_inj d W e1 e2 I1 I2 E)).
        exact (edge_processes_write_disjoint d _ _ _ _ Valid InR1 InR2 HidNe path path path sym bit W1 W2). }
      split.
      - intros b Hoba.
        destruct (replayNBA_partialBitObs d W path owner eff_of perm_edges (freshPartial blocked) after
          sym bit HenvBlkF HwtfPermN HcovPermN
          (fun e1 e2 I1 I2 Hne => HdisjPerm e1 e2 sym bit I1 I2 Hne) HndPerm Hrepl)
          as [[EqN HnoN] | (e0 & ep0 & ep1 & b0 & In0 & E0 & Cm0 & Hwcb & Hew0 & Ob1 & ObP)].
        + (* No NBA covered (sym, bit): check replayBlocking *)
          rewrite partialBitObs_freshPartial in EqN. rewrite EqN in Hoba.
          destruct (replayBlocking_partialBitObs d W path owner eff_of perm_edges (partialEnter sub) blocked
            sym bit HenvSub HwtfPermB HcovPermB
            (fun e1 e2 I1 I2 Hne => HdisjPerm e1 e2 sym bit I1 I2 Hne) HndPerm Hblk)
            as [[EqB HnoB] | (e0 & ep0 & ep1 & b0 & In0 & E0 & Cm0 & Hwcb & Hew0 & Ob1 & ObP)].
          * (* Neither blocking nor NBA covered (sym, bit) *)
            rewrite EqB in Hoba.
            rewrite (partialBitObs_partialNode settled path (partialEnter sub) sym bit Hpn) in Hoba.
            pose proof (Hrefines path (symbolKey sym) bit b Hoba) as Hsb.
            rewrite <- Hsb.
            apply (edgeReplay_preserves_untouched d W path owner eff_of blks nbas s_before s_after
              sym bit Po Hpm FitB DeclB WtfBlks WtfNbas); [| | exact Hrep].
            -- intros e HinB Hpe.
               assert (HinL : In e perm_edges).
               { apply (Permutation_in e HpermLocal). unfold local_edges. apply filter_In.
                 split; [exact (Permutation_in e HpermB HinB) | unfold path_eqb; rewrite Hpe; destruct (list_eq_dec instance_id_eq_dec path path); [reflexivity | contradiction]]. }
               exact (HnoB e HinL).
            -- intros e HinN Hpe.
               assert (HinL : In e perm_edges).
               { apply (Permutation_in e HpermLocal). unfold local_edges. apply filter_In.
                 split; [exact (HsubN e HinN) | unfold path_eqb; rewrite Hpe; destruct (list_eq_dec instance_id_eq_dec path path); [reflexivity | contradiction]]. }
               exact (HnoN e HinL).
          * (* Blocking of e0 covered (sym, bit), no NBA covered (sym, bit) *)
            assert (b0 = b) by congruence. subst b0.
            destruct (Hperm_inE e0 In0) as [InE0 Hp0].
            apply (edgeReplay_hit_block d W path owner eff_of blks nbas s_before s_after e0 ep0 ep1 b
              sym bit Po Hpm FitB DeclB WtfBlks WtfNbas); try assumption.
            -- exact (Permutation_in e0 (Permutation_sym HpermB) InE0).
            -- exact (Permutation_NoDup (Permutation_sym HpermB) (enumerateEdges_NoDup d W)).
            -- intros e HinB Hpe Hne Hw.
               apply (HdisjAll e0 e InE0 (Permutation_in e HpermB HinB) Hp0 Hpe (fun E => Hne (eq_sym E))).
               split; [exact Hew0|].
               split; [reflexivity | exact (writesCoversBit_in_logCovered d _ _ sym bit (proj1 (proj2 (proj2 (Hedge_wf e (Permutation_in e HpermB HinB))))) Hw)].
            -- intros e HinN Hpe.
               assert (HinL : In e perm_edges).
               { apply (Permutation_in e HpermLocal). unfold local_edges. apply filter_In.
                 split; [exact (HsubN e HinN) | unfold path_eqb; rewrite Hpe; destruct (list_eq_dec instance_id_eq_dec path path); [reflexivity | contradiction]]. }
               exact (HnoN e HinL).
        + (* NBA of e0 covered (sym, bit) *)
          assert (b0 = b) by congruence. subst b0.
          destruct (Hperm_inE e0 In0) as [InE0 Hp0].
          assert (HneNil : snd (eff_of e0) <> []).
          { intro Enil. destruct Hwcb as [a [v0 [pos [bi [Hin _]]]]].
            destruct (eff_of e0) as [bs0 ns0]. cbn [snd] in Enil, Hin. subst ns0. exact Hin. }
          apply (edgeReplay_hit_nba d W path owner eff_of blks nbas s_before s_after e0 ep0 ep1 b
            sym bit Po Hpm FitB DeclB WtfBlks WtfNbas); try assumption.
          * exact (HcovN e0 InE0 HneNil).
          * intros e HinN Hpe Hne Hw.
            apply (HdisjAll e0 e InE0 (HsubN e HinN) Hp0 Hpe (fun E => Hne (eq_sym E))).
            split; [exact Hew0|].
            split; [reflexivity | exact (writesCoversBit_in_logCovered d _ _ sym bit (proj2 (proj2 (proj2 (Hedge_wf e (HsubN e HinN))))) Hw)].
      - (* Absent in after -> no edge wrote it -> s_after agrees with s_before *)
        intro HnoneAft.
        pose proof (replayNBA_preserves_absent d eff_of perm_edges (freshPartial blocked) after
          (symbolKey sym) Hrepl HnoneAft) as HnoneBlk.
        assert (HnoB : forall e, In e blks -> edge_path e = path -> ~ WritesCoversBit d (fst (eff_of e)) sym bit).
        { intros e HinB Hpe.
          assert (HinL : In e perm_edges).
          { apply (Permutation_in e HpermLocal). unfold local_edges. apply filter_In.
            split; [exact (Permutation_in e HpermB HinB) | unfold path_eqb; rewrite Hpe; destruct (list_eq_dec instance_id_eq_dec path path); [reflexivity | contradiction]]. }
          destruct (replayBlocking_partialBitObs d W path owner eff_of perm_edges (partialEnter sub) blocked
            sym bit HenvSub HwtfPermB HcovPermB
            (fun e1 e2 I1 I2 Hne => HdisjPerm e1 e2 sym bit I1 I2 Hne) HndPerm Hblk)
            as [[_ Hno] | (_ & _ & _ & b0 & _ & _ & _ & _ & _ & _ & ObP)].
          - exact (Hno e HinL).
          - unfold partialBitObs in ObP. cbn [lookup] in ObP.
            change (PositiveMap.find (symbolKey sym) (own (partialData blocked)) = None) in HnoneBlk.
            rewrite HnoneBlk in ObP. discriminate. }
        assert (HnoN : forall e, In e nbas -> edge_path e = path -> ~ WritesCoversBit d (snd (eff_of e)) sym bit).
        { intros e HinN Hpe.
          assert (HinL : In e perm_edges).
          { apply (Permutation_in e HpermLocal). unfold local_edges. apply filter_In.
            split; [exact (HsubN e HinN) | unfold path_eqb; rewrite Hpe; destruct (list_eq_dec instance_id_eq_dec path path); [reflexivity | contradiction]]. }
          destruct (replayNBA_partialBitObs d W path owner eff_of perm_edges (freshPartial blocked) after
            sym bit HenvBlkF HwtfPermN HcovPermN
            (fun e1 e2 I1 I2 Hne => HdisjPerm e1 e2 sym bit I1 I2 Hne) HndPerm Hrepl)
            as [[_ Hno] | (_ & _ & _ & b0 & _ & _ & _ & _ & _ & _ & ObP)].
          - exact (Hno e HinL).
          - unfold partialBitObs in ObP. cbn [lookup] in ObP. rewrite HnoneAft in ObP. discriminate. }
        exact (edgeReplay_preserves_untouched d W path owner eff_of blks nbas s_before s_after
          sym bit Po Hpm FitB DeclB WtfBlks WtfNbas HnoB HnoN Hrep). }
    (* 5. Finish FlopsMatch for key k with value v in n_res = descend path (trsT r0 u) *)
    assert (HenvRes : EnvFits d owner (enter n_res)).
    { pose proof (proj1 FlopsFit1) as Tr1. apply TreeFitsEtrs_empty in Tr1.
      destruct (eventStateFit_descend_owner d (trsT r0 u) path n_res Tr1 Dres) as [o1 [Po1 Env1]].
      assert (o1 = owner) by exact (pathOwner_det d path o1 owner Po1 Po). subst o1. exact Env1. }
    destruct (HenvRes (InstanceSlot (symbolOfKey k)) v
      ltac:(cbn [lookup enter own]; now rewrite symbolOfKey_inverse, Fres)) as [l [SL Vf]].
    destruct SL as [sym [decl [Td [So At]]]].
    pose proof (slotOf_instance_slot owner sym decl (symbolOfKey k) So) as Hsym.
    assert (Hkey : k = symbolKey sym) by (rewrite <- Hsym; symmetry; apply symbolOfKey_inverse).
    subst k. rewrite symbolOfKey_symbolKey in So |- *.
    pose proof (shape_complete d (symbol_type decl) l W At) as Sh.
    pose proof (proj2 (conforms_exact l v) Vf) as Cv.
    assert (SLsym : SlotLayout d owner (InstanceSlot sym) l)
      by (exists sym, decl; repeat split; assumption).
    destruct (slotLayout_declared_static d W owner sym l SLsym) as [decl0 [Hds0 Sh0]].
    destruct (DeclA path owner ns_after sym decl0 l Po Dsa Hds0 Sh0) as [vs_a Fsa].
    exists vs_a. split; [exact Fsa|].
    destruct (eventStateFit_descend_owner d s_after path ns_after FitA Dsa) as [oa [Poa Enva]].
    assert (oa = owner) by exact (pathOwner_det d path oa owner Poa Po). subst oa.
    pose proof (envFits_slot_layout_unique d W owner (enter ns_after) sym vs_a decl l Enva Fsa Td Sh) as Csa.
    (* Case split on whether key came from u_local or r0 *)
    destruct (proj1 (proj1 FmB path)
      (proj1 (eventStateFit_sameSkeleton d s_after s_before FitA FitB path)
        (ex_intro _ ns_after Dsa))) as [nr Dr].
    pose proof (trsT_descend_overlay path r0 u nr u_node n_res Dr Du Dres (symbolKey sym)) as HvarsRes.
    rewrite HvarsRes, HvarsU in Fres.
    destruct (PositiveMap.find (symbolKey sym) (variables u_local)) as [vu|] eqn:Fvu.
    + (* Case A: key came from u_local = projectPersistent d owner after *)
      injection Fres as <-.
      destruct (HppBack (symbolKey sym) vu Fvu) as [va [Fva [Hmk [Hmask HeqVu]]]].
      rewrite symbolOfKey_symbolKey in Hmk, Hmask, HeqVu.
      subst vu.
      pose proof (envFits_slot_layout_unique d W owner (partialData after) sym va decl l HenvAft Fva Td Sh) as Cva.
      apply (canonicalize_eq_of_persistent_bits d owner sym decl l vs_a va Td Sh Csa Cva).
      intros bit Bit Hpm.
      assert (HmaBit : N.testbit (maskAt after (InstanceSlot sym)) bit = true).
      { pose proof (f_equal (fun z => N.testbit z bit) Hmask) as Em. cbn beta in Em.
        rewrite N.land_spec, Hpm, Bool.andb_true_r in Em. exact Em. }
      assert (Hoba : partialBitObs after sym bit = Some (N.testbit (linearValue va) bit)).
      { unfold partialBitObs. cbn [lookup]. rewrite Fva, (linearWidth_conforms_eq l va Cva).
        rewrite (proj2 (N.ltb_lt bit (sizeOf l)) Bit), HmaBit. reflexivity. }
      pose proof (proj1 (Hbit_match sym bit Hpm) _ Hoba) as HsaBit.
      rewrite (laneObservation_fullOf_present s_after path (symbolKey sym) bit ns_after vs_a Dsa Fsa
        ltac:(rewrite (linearWidth_conforms_eq l vs_a Csa); exact Bit)) in HsaBit.
      injection HsaBit as HsaBit. exact HsaBit.
    + (* Case B: key came from r0 (absent from u_local) *)
      assert (HmkR0 : maskedFlopsKeyb d owner sym = true).
      { pose proof (proj2 FlopsFit0) as Hfk0.
        assert (HlocFlops : forall root p o m nm,
          PatchFits.FlopsKeys d emptyEtrs root m ->
          Selected d root p o ->
          descend p m = Some nm ->
          LocalFlops d o nm).
        { clear. intros root p. revert root.
          induction p as [|j rest IH]; intros root o m nm Hfk Hsel Hd.
          - inversion Hsel; subst. cbn [descend] in Hd. injection Hd as <-.
            inversion Hfk; subst; [discriminate | assumption].
          - inversion Hsel as [|? ? ? ? ? ? ? Hsel']; subst.
            cbn [descend] in Hd. destruct (child m j) as [sub|] eqn:Cj; [|discriminate].
            inversion Hfk as [|? _ Hch]; subst; [discriminate|].
            exact (IH j o sub nm (proj2 (Hch j sub Cj)) Hsel' Hd). }
        pose proof (HlocFlops (rootInstance d) path owner r0 nr Hfk0 Po Dr (symbolKey sym) v Fres) as [Hm _].
        rewrite symbolOfKey_symbolKey in Hm. exact Hm. }
      assert (HnoneAft : PositiveMap.find (symbolKey sym) (own (partialData after)) = None).
      { destruct (PositiveMap.find (symbolKey sym) (own (partialData after))) as [va|] eqn:Fva; [|reflexivity].
        exfalso. destruct (HppFwd (symbolKey sym) va Fva ltac:(rewrite symbolOfKey_symbolKey; exact HmkR0))
          as [vu' Fvu']. congruence. }
      destruct FmB as [SkB FmB'].
      destruct (proj1 (eventStateFit_sameSkeleton d s_after s_before FitA FitB path)
        (ex_intro _ ns_after Dsa)) as [ns_b Dsb].
      destruct (FmB' path owner nr ns_b Po Dr Dsb (symbolKey sym) v Fres) as [vs_b [Fsb CanonB]].
      rewrite symbolOfKey_symbolKey in CanonB.
      destruct (eventStateFit_descend_owner d s_before path ns_b FitB Dsb) as [ob [Pob Envb]].
      assert (ob = owner) by exact (pathOwner_det d path ob owner Pob Po). subst ob.
      pose proof (envFits_slot_layout_unique d W owner (enter ns_b) sym vs_b decl l Envb Fsb Td Sh) as Csb.
      rewrite <- CanonB.
      apply (canonicalize_eq_of_persistent_bits d owner sym decl l vs_a vs_b Td Sh Csa Csb).
      intros bit Bit Hpm.
      pose proof (proj2 (Hbit_match sym bit Hpm) HnoneAft) as HeqBit.
      rewrite (laneObservation_fullOf_present s_after path (symbolKey sym) bit ns_after vs_a Dsa Fsa
        ltac:(rewrite (linearWidth_conforms_eq l vs_a Csa); exact Bit)) in HeqBit.
      rewrite (laneObservation_fullOf_present s_before path (symbolKey sym) bit ns_b vs_b Dsb Fsb
        ltac:(rewrite (linearWidth_conforms_eq l vs_b Csb); exact Bit)) in HeqBit.
      injection HeqBit as HeqBit. exact HeqBit.
Qed.
