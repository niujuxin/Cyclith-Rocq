From Stdlib Require Import List Bool NArith ZArith FMapPositive Lia
  Sorting.Permutation.
Require Export Cyclith.Runtime.Event.EventState.
Require Export Cyclith.Runtime.Event.DriverFootprints.
Require Export Cyclith.Runtime.Event.Scheduler.
Require Import Cyclith.Check.Core.Layout.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Check.Core.Declarations.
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
Require Import Cyclith.Runtime.Comb.ConcreteComb.
Require Import Cyclith.Runtime.Comb.CombCanonical.
Require Import Cyclith.Runtime.Comb.CombSettling.
Require Import Cyclith.Runtime.Comb.CombOrigin.
Require Import Cyclith.Runtime.Comb.DriverGrowth.
Require Import Cyclith.Runtime.Comb.DriverResult.
Require Import Cyclith.Runtime.Comb.FixedPoint.
Require Import Cyclith.Runtime.Edge.EdgePhaseBase.
Require Import Cyclith.Runtime.Edge.EdgePhase.
Require Import Cyclith.Runtime.Edge.Canonical.
Require Import Cyclith.Runtime.Edge.Preservation.
Require Import Cyclith.Runtime.Cycle.MaskedMTrs.
Require Import Cyclith.Runtime.Trace.LayoutBounds.
Require Import Cyclith.Runtime.Trace.SelectBounds.
Require Import Cyclith.Runtime.Trace.DriverRegions.
Require Import Cyclith.Runtime.Trace.WriteCoverage.
Require Import Cyclith.Runtime.Trace.Footprints.
Import ListNotations.

(* ========================================================================= *)
(* 1. Post-NBA Settling Condition & Masked Settling Unpacking                *)
(* ========================================================================= *)

Definition PostNbaSettled (d : TypedDesign) (clocks : list SymbolId) (h : nat)
    (i : InputsState) (r1 : FlopsState) : Prop :=
  exists n1 settled1,
    maskedSettle d clocks emptyImports n1 h i r1 = Done settled1.

Lemma initialMaskedCycle_inputs_check d clocks i r0 start :
  initialMaskedCycle d clocks (fun _ => None) i r0 = Done start ->
  localCheck d (rootInstance d) (inputKeyb d clocks (rootInstance d)) i = true /\
  noChildren i = true /\
  InputsFit d clocks i.
Proof.
  unfold initialMaskedCycle.
  destruct (routeAEligibleb d (fun _ => None) (List.length (instance_table d)) (rootInstance d)).
  - intro H. apply next_done in H as [st [Hic _]].
    destruct (initialCycle_checks d clocks (fun _ => None) i r0 st Hic)
      as [_ [Iok [Noc _]]].
    split; [exact Iok | split; [exact Noc | exact (checked_inputs_fit d clocks i Iok Noc)]].
  - destruct (localCheck d (rootInstance d) (inputKeyb d clocks (rootInstance d)) i &&
              noChildren i && disjointValues i r0) eqn:Hchk; [|discriminate].
    intros _.
    apply andb_true_iff in Hchk as [Hchk _].
    apply andb_true_iff in Hchk as [Iok Noc].
    split; [exact Iok | split; [exact Noc | exact (checked_inputs_fit d clocks i Iok Noc)]].
Qed.

Lemma maskedSettle_unpack d clocks n h i r0 settled :
  maskedSettle d clocks emptyImports n h i r0 = Done settled ->
  exists start,
    initialMaskedCycle d clocks (fun _ => None) i r0 = Done start /\
    runCapacityDesign d clocks emptyComb n h (Done start) = Done settled /\
    Complete d clocks emptyComb h start settled /\
    localCheck d (rootInstance d) (inputKeyb d clocks (rootInstance d)) i = true /\
    noChildren i = true /\
    InputsFit d clocks i.
Proof.
  unfold maskedSettle.
  assert (Hic : importedComb emptyImports = emptyComb) by reflexivity.
  assert (Hcc : cycleChecks emptyImports = (fun _ => None)) by reflexivity.
  rewrite Hic, Hcc.
  intro H.
  unfold runCapacityDesign in H.
  destruct (uniqueInputTargets d && uniqueActivePortInternals d) eqn:Hu; [|discriminate].
  destruct (initialMaskedCycle d clocks (fun _ => None) i r0) as [start| | | |] eqn:Hinit;
    cbn [next] in H; try discriminate.
  assert (Hrc : runCapacityDesign d clocks emptyComb n h (Done start) = Done settled).
  { unfold runCapacityDesign. rewrite Hu. exact H. }
  destruct (initialMaskedCycle_inputs_check d clocks i r0 start Hinit) as [Iok [Noc Ifit]].
  exists start.
  split; [reflexivity|].
  split; [exact Hrc|].
  split; [exact (capacity_design_complete d clocks emptyComb h n start settled Hrc)|].
  exact (conj Iok (conj Noc Ifit)).
Qed.

Lemma enumerateDrivers_no_external d clocks drv :
  StaticValid d ->
  In drv (enumerateDrivers d clocks (fun _ => false)) ->
  forall parent child, driver_body drv <> ExternalDriver parent child.
Proof.
  intros Valid InDrv parent child Heq.
  pose proof (enumerateDrivers_static_origin d Valid clocks (fun _ => false) drv InDrv) as Orig.
  rewrite Heq in Orig. destruct Orig as [_ [H _]]. discriminate.
Qed.

Lemma inline_driver_growth_stateMatches d clocks h drv p s eff :
  StaticValid d ->
  StateMatches d p s ->
  In drv (enumerateDrivers d clocks (fun _ => false)) ->
  runDriver d clocks emptyComb h drv p = Done eff ->
  runDriver d clocks emptyComb h drv (fullOf s) = Done eff.
Proof.
  intros Valid Hm InDrv Hrun.
  pose proof (inline_driver_growth d clocks emptyComb h drv p (fullOf s)
    (stateMatches_node_growth d p s Hm)
    (enumerateDrivers_no_external d clocks drv Valid InDrv) eff Hrun) as [eff' [Hrun' ->]].
  exact Hrun'.
Qed.

(* ========================================================================= *)
(* 2. PartialHMap EnvFits, savePartialNode Observations, & Transfer          *)
(* ========================================================================= *)

Definition SnapEnvFits (d : TypedDesign) (p : PartialHMap) : Prop :=
  forall path owner ep,
    PathOwner d path owner ->
    partialNode path p = Done ep ->
    EnvFits d owner (partialData ep).

Lemma valueLaneLe_sameShape x mx y my :
  ValueLaneLe x mx y my -> SameShape x y.
Proof.
  revert x mx y my. fix IH 1.
  intros [a|as1] mx [b|bs1] my H; cbn [ValueLaneLe SameShape] in H |- *; try contradiction.
  - exact (proj1 H).
  - revert bs1 H. generalize 0%N.
    induction as1 as [|a1 t1 IHt]; intros off [|b1 t2] H; try contradiction; [exact I|].
    destruct H as [Hab Hrest]. exact (conj (IH a1 _ b1 _ Hab) (IHt _ t2 Hrest)).
Qed.

Lemma snapEnvFits_of_stateMatches d p s :
  StateMatches d p s -> SnapEnvFits d p.
Proof.
  intros [Fit [Sk Ext]] path owner ep Po Hpn.
  pose proof (Ext path) as Hext.
  rewrite Hpn, partialNode_fullOf in Hext.
  destruct (descend path s) as [ns|] eqn:Ds; [|discriminate].
  destruct Hext as [_ Hle].
  destruct (eventStateFit_descend_owner d s path ns Fit Ds) as [o' [Po' Envs]].
  assert (o' = owner) by exact (pathOwner_det d path o' owner Po' Po). subst o'.
  intros [sym|sym] val Lk.
  - pose proof (Hle (InstanceSlot sym)) as Hse.
    unfold SlotExtension in Hse. rewrite Lk in Hse.
    destruct (lookup (partialData (fullEnv (enter ns))) (InstanceSlot sym)) as [vs|] eqn:Lks;
      [|contradiction].
    destruct (Envs (InstanceSlot sym) vs Lks) as [l [SL Vf]].
    exists l. split; [exact SL|].
    apply conforms_exact.
    rewrite (sameShape_conforms_eq l val vs (valueLaneLe_sameShape _ _ _ _ Hse)).
    apply conforms_exact. exact Vf.
  - unfold partialNode in Hpn. destruct (descend path (treeData p)); cbn [require next] in Hpn;
      [|discriminate].
    injection Hpn as <-.
    cbn [lookup partialData enter locals] in Lk.
    rewrite PositiveMap.gempty in Lk. discriminate.
Qed.

Lemma envFits_keysDeclared_partial d owner ep :
  WF d ->
  EnvFits d owner (partialData ep) ->
  KeysDeclared d ep /\ LayoutWellTypedEnv d ep.
Proof.
  intros W Env. split.
  - intros k v Lk. destruct (Env k v Lk) as [l [SL _]].
    destruct SL as [sym [decl [Td [So At]]]].
    rewrite (slotOf_slotSymbol owner sym decl k So).
    exists decl, l. exact (conj Td (shape_complete d (symbol_type decl) l W At)).
  - intros k v decl l Lk Td Sh.
    destruct (Env k v Lk) as [l0 [SL Vf]].
    destruct SL as [sym [decl0 [Td0 [So At]]]].
    rewrite (slotOf_slotSymbol owner sym decl0 k So) in Td.
    assert (decl0 = decl) by congruence. subst decl0.
    destruct W as [[TU [FU _]] _].
    destruct At as [h Hh]. apply layoutOf_sound in Sh.
    assert (l0 = l) by exact (layout_unique d TU FU _ _ _ _ _ Hh Sh).
    subst l0. apply conforms_exact. exact Vf.
Qed.

Lemma stateMatches_of_snapEnvFits_refines d p s :
  WF d ->
  EventStateFit d s ->
  AllDeclaredPresent d s ->
  sameSkeleton (treeData p) s ->
  SnapEnvFits d p ->
  SnapshotRefines p (fullOf s) ->
  StateMatches d p s.
Proof.
  intros W Fit Decl Sk Sfit Ref.
  apply (stateMatches_of_refines_all_declared d p s W Fit Decl Sk); [| |exact Ref].
  - intros path ep Hpn.
    assert (Hdp : exists np, descend path (treeData p) = Some np).
    { unfold partialNode in Hpn. destruct (descend path (treeData p)) as [np|];
        [eauto | cbn [require next] in Hpn; discriminate]. }
    destruct (proj1 (Sk path) Hdp) as [ns Ds].
    destruct (eventStateFit_descend_owner d s path ns Fit Ds) as [owner [Po _]].
    exact (envFits_keysDeclared_partial d owner ep W (Sfit path owner ep Po Hpn)).
  - intros path owner np k v Po Dp Fk.
    assert (Hpn : partialNode path p = Done (mkPartialEnv (enter np)
      (PositiveMap.map linearValue
        (match descend path (treeMasks p) with Some m => variables m | None => PositiveMap.empty Value end))
      (PositiveMap.empty N))) by (unfold partialNode; now rewrite Dp).
    pose proof (Sfit path owner _ Po Hpn) as Env.
    destruct (Env (InstanceSlot (symbolOfKey k)) v
      ltac:(cbn [lookup partialData enter own]; now rewrite symbolOfKey_inverse, Fk)) as [l [SL _]].
    destruct (slotLayout_declared_static d W owner (symbolOfKey k) l SL) as [decl [Hds _]].
    exists decl. exact Hds.
Qed.

Lemma positiveMap_fold_add_find {A B : Type} (f : positive -> A -> B) (m : PositiveMap.t A) :
  forall k,
    PositiveMap.find k (PositiveMap.fold (fun j v acc => PositiveMap.add j (f j v) acc)
                          m (PositiveMap.empty B)) =
    option_map (f k) (PositiveMap.find k m).
Proof.
  intro k. rewrite PositiveMap.fold_1.
  assert (Hgen : forall (rows : list (positive * A)) (acc : PositiveMap.t B),
    NoDup (map fst rows) ->
    (forall a, In (k, a) rows ->
      PositiveMap.find k (fold_left (fun acc0 p => PositiveMap.add (fst p) (f (fst p) (snd p)) acc0) rows acc) =
      Some (f k a)) /\
    ((forall a, ~ In (k, a) rows) ->
      PositiveMap.find k (fold_left (fun acc0 p => PositiveMap.add (fst p) (f (fst p) (snd p)) acc0) rows acc) =
      PositiveMap.find k acc)).
  { intros rows. induction rows as [|[j u] rest IH]; intros acc Hnd; cbn [fold_left map fst snd] in *.
    - split; [intros ? [] | intros _; reflexivity].
    - inversion Hnd as [|? ? Hni Hnd']; subst.
      destruct (IH (PositiveMap.add j (f j u) acc) Hnd') as [Hhit Hmiss].
      split.
      + intros a [Heq|InR].
        * injection Heq as -> ->.
          rewrite Hmiss.
          -- apply PositiveMap.gss.
          -- intros b Hb. apply Hni. apply in_map_iff. exists (k, b). auto.
        * exact (Hhit a InR).
      + intro Hno. rewrite Hmiss by (intros b Hb; exact (Hno b (or_intror Hb))).
        apply PositiveMap.gso. intro E. subst j. exact (Hno u (or_introl eq_refl)). }
  destruct (Hgen (PositiveMap.elements m) (PositiveMap.empty B) (NoDup_map_fst_elements m))
    as [Hhit Hmiss].
  destruct (PositiveMap.find k m) as [a|] eqn:Fk; cbn [option_map].
  - exact (Hhit a (PositiveMap.elements_correct m k Fk)).
  - rewrite Hmiss.
    + apply PositiveMap.gempty.
    + intros a Ha. apply PositiveMap.elements_complete in Ha. congruence.
Qed.

Lemma savePartialNode_preserves_snapEnvFits d p path owner after p' :
  SnapEnvFits d p ->
  PathOwner d path owner ->
  EnvFits d owner (partialData after) ->
  savePartialNode path p after = Done p' ->
  SnapEnvFits d p'.
Proof.
  intros Sfit Po EnvA Hsave q q_owner ep Pq Hpn.
  unfold savePartialNode in Hsave.
  destruct (updateAt path (fun n => Done (save n (partialData after))) (treeData p))
    as [data'| | | |] eqn:Hu; cbn [next] in Hsave; try discriminate.
  injection Hsave as <-.
  unfold partialNode in Hpn. cbn [treeData] in Hpn.
  destruct (descend q data') as [nq'|] eqn:Dq'; cbn [require next] in Hpn; [|discriminate].
  injection Hpn as <-.
  pose proof (updateAt_save_skeleton path (treeData p) (partialData after) data' Hu) as Sk.
  destruct (proj2 (Sk q) (ex_intro _ nq' Dq')) as [nq Dq].
  destruct (list_eq_dec instance_id_eq_dec q path) as [->|Hne].
  - assert (q_owner = owner) by exact (pathOwner_det d path q_owner owner Pq Po). subst q_owner.
    destruct (updateAt_descend_same path (fun n => save n (partialData after))
      (treeData p) nq data' Hu Dq) as [out [<- Dout]].
    rewrite Dq' in Dout. injection Dout as ->.
    intros [sym|sym] v Lk;
      [|cbn [lookup partialData enter locals] in Lk; rewrite PositiveMap.gempty in Lk; discriminate].
    apply (EnvA (InstanceSlot sym) v).
    destruct nq. exact Lk.
  - pose proof (updateAt_descend_other_vars path (fun _ => partialData after)
      (treeData p) data' q nq nq' Hu Hne Dq Dq') as Hvars.
    assert (Hpn0 : partialNode q p = Done (mkPartialEnv (enter nq)
      (PositiveMap.map linearValue
        (match descend q (treeMasks p) with Some m => variables m | None => PositiveMap.empty Value end))
      (PositiveMap.empty N))) by (unfold partialNode; now rewrite Dq).
    pose proof (Sfit q q_owner _ Pq Hpn0) as EnvQ.
    intros [sym|sym] v Lk;
      [|cbn [lookup partialData enter locals] in Lk; rewrite PositiveMap.gempty in Lk; discriminate].
    apply (EnvQ (InstanceSlot sym) v).
    cbn [lookup partialData enter own] in Lk |- *. rewrite <- Hvars. exact Lk.
Qed.

Lemma saveMasks_descend_same (e : PartialEnv) :
  forall path data masks n,
    descend path data = Some n ->
    exists cs,
      descend path
        ((fix saveMasks p0 d0 m0 :=
            match p0 with
            | [] => Node (PositiveMap.fold (fun k v acc =>
                  let m := match PositiveMap.find k (partialMasks e) with
                    | Some m => m | None => N.ones (linearWidth v) end in
                  PositiveMap.add k (buildMaskValue v m) acc)
                (own (partialData e)) (PositiveMap.empty Value))
                (let 'Node _ cs := m0 in cs)
            | i :: rest => match child d0 i with
              | None => m0
              | Some sub => let old := match child m0 i with
                  | Some t => t | None => emptyTree end in
                install m0 i (saveMasks rest sub old) end
            end) path data masks) =
      Some (Node (PositiveMap.fold (fun k v acc =>
              let m := match PositiveMap.find k (partialMasks e) with
                | Some m => m | None => N.ones (linearWidth v) end in
              PositiveMap.add k (buildMaskValue v m) acc)
            (own (partialData e)) (PositiveMap.empty Value)) cs).
Proof.
  induction path as [|j rest IH]; intros data masks n D; cbn [descend] in D |- *.
  - destruct masks as [mv mc]. exists mc. reflexivity.
  - destruct (child data j) as [sub|] eqn:Cj; [|discriminate].
    rewrite child_install_same.
    exact (IH sub _ n D).
Qed.

Lemma saveMasks_descend_other (e : PartialEnv) :
  forall path data masks q key,
    q <> path ->
    (match descend q
        ((fix saveMasks p0 d0 m0 :=
            match p0 with
            | [] => Node (PositiveMap.fold (fun k v acc =>
                  let m := match PositiveMap.find k (partialMasks e) with
                    | Some m => m | None => N.ones (linearWidth v) end in
                  PositiveMap.add k (buildMaskValue v m) acc)
                (own (partialData e)) (PositiveMap.empty Value))
                (let 'Node _ cs := m0 in cs)
            | i :: rest => match child d0 i with
              | None => m0
              | Some sub => let old := match child m0 i with
                  | Some t => t | None => emptyTree end in
                install m0 i (saveMasks rest sub old) end
            end) path data masks) with
     | None => None
     | Some ms => PositiveMap.find key (variables ms)
     end) =
    (match descend q masks with
     | None => None
     | Some ms => PositiveMap.find key (variables ms)
     end).
Proof.
  induction path as [|j rest IH]; intros data masks q key Hne.
  - destruct q as [|j0 r0]; [contradiction|].
    destruct masks as [mv mc]. reflexivity.
  - destruct (child data j) as [sub|] eqn:Cj; [|reflexivity].
    destruct q as [|j0 r0].
    + destruct masks as [mv mc]. reflexivity.
    + cbn [descend].
      destruct (instance_id_eq_dec j j0) as [->|Hnej].
      * rewrite child_install_same.
        assert (HneR : r0 <> rest) by (intro E; apply Hne; now subst).
        rewrite (IH sub _ r0 key HneR).
        destruct (child masks j0) as [t|]; [reflexivity|].
        destruct r0; cbn [descend]; [apply PositiveMap.gempty | rewrite child_empty; reflexivity].
      * rewrite child_install_other by exact Hnej. reflexivity.
Qed.

Lemma savePartialNode_laneObservation_same path p after p' sym bit :
  savePartialNode path p after = Done p' ->
  laneObservation p' path (symbolKey sym) bit = partialBitObs after sym bit.
Proof.
  intro Hsave. unfold savePartialNode in Hsave.
  destruct (updateAt path (fun n => Done (save n (partialData after))) (treeData p))
    as [data'| | | |] eqn:Hu; cbn [next] in Hsave; try discriminate.
  injection Hsave as <-.
  assert (Hdp : exists n, descend path (treeData p) = Some n).
  { clear -Hu. revert p data' Hu.
    assert (Hgo : forall pa t t', updateAt pa (fun n => Done (save n (partialData after))) t = Done t' ->
      exists n, descend pa t = Some n).
    { induction pa as [|j rest IH]; intros t t' U; cbn [updateAt descend] in U |- *; [eauto|].
      destruct (child t j) as [sub|] eqn:Cj; cbn [require next] in U; [|discriminate].
      destruct (updateAt rest _ sub) as [sub'| | | |] eqn:Us; cbn [next] in U; try discriminate.
      exact (IH sub sub' Us). }
    intros p0 d' U. exact (Hgo path (treeData p0) d' U). }
  destruct Hdp as [n Dn].
  destruct (updateAt_descend_same path (fun m => save m (partialData after))
    (treeData p) n data' Hu Dn) as [n' [<- Dn']].
  destruct (saveMasks_descend_same after path data' (treeMasks p) (save n (partialData after)) Dn')
    as [cs Dms].
  unfold laneObservation, partialBitObs. cbn zeta in Dms |- *. cbn [treeData treeMasks].
  rewrite Dn'.
  destruct n as [nv nc]. cbn [save variables lookup].
  destruct (PositiveMap.find (symbolKey sym) (own (partialData after))) as [v|] eqn:Fv; [|reflexivity].
  rewrite Dms. cbn [variables].
  rewrite positiveMap_fold_add_find, Fv. cbn [option_map].
  destruct (N.ltb bit (linearWidth v)) eqn:Hlt; [|reflexivity].
  apply N.ltb_lt in Hlt.
  rewrite (buildMaskValue_linearValue_bit v _ bit Hlt).
  unfold maskAt, maskEntry. cbn [lookup]. rewrite Fv.
  destruct (PositiveMap.find (symbolKey sym) (partialMasks after)) as [m|]; [reflexivity|].
  unfold fullMask. rewrite ?valueWidth_eq_linearWidth. reflexivity.
Qed.

Lemma savePartialNode_laneObservation_other path p after p' q sym bit :
  q <> path ->
  savePartialNode path p after = Done p' ->
  laneObservation p' q (symbolKey sym) bit = laneObservation p q (symbolKey sym) bit.
Proof.
  intros Hne Hsave. unfold savePartialNode in Hsave.
  destruct (updateAt path (fun n => Done (save n (partialData after))) (treeData p))
    as [data'| | | |] eqn:Hu; cbn [next] in Hsave; try discriminate.
  injection Hsave as <-.
  pose proof (updateAt_save_skeleton path (treeData p) (partialData after) data' Hu) as Sk.
  unfold laneObservation. cbn zeta. cbn [treeData treeMasks].
  destruct (descend q data') as [nq'|] eqn:Dq'; destruct (descend q (treeData p)) as [nq|] eqn:Dq;
    try reflexivity;
    try (exfalso; destruct (proj2 (Sk q) (ex_intro _ nq' Dq')); congruence);
    try (exfalso; destruct (proj1 (Sk q) (ex_intro _ nq Dq)); congruence).
  rewrite (updateAt_descend_other_vars path (fun _ => partialData after)
    (treeData p) data' q nq nq' Hu Hne Dq Dq').
  destruct (PositiveMap.find (symbolKey sym) (variables nq)) as [v|]; [|reflexivity].
  pose proof (saveMasks_descend_other after path data' (treeMasks p) q (symbolKey sym) Hne) as Hm.
  cbn zeta in Hm.
  match type of Hm with
  | match descend q ?t1 with _ => _ end = match descend q ?t2 with _ => _ end =>
      destruct (descend q t1) as [ms'|]; destruct (descend q t2) as [ms|]
  end.
  - rewrite Hm. reflexivity.
  - rewrite Hm. reflexivity.
  - rewrite <- Hm. reflexivity.
  - reflexivity.
Qed.

Lemma applyWrite_preserves_snapEnvFits d p w p' :
  SnapEnvFits d p ->
  (forall owner, PathOwner d (write_path w) owner ->
    WriteTargetsFit d owner (write_address w) (write_value w)) ->
  Publication.applyWrite d p w = Done p' ->
  SnapEnvFits d p'.
Proof.
  intros Sfit Wtf Hw.
  unfold Publication.applyWrite in Hw.
  apply next_done in Hw as [ep [Hpn Hw]].
  apply next_done in Hw as [after [Hst Hsave]].
  (* Recover PathOwner d (write_path w) owner? Wait: we only need it when PathOwner holds! *)
  intros q q_owner eq Pq Hpn'.
  unfold savePartialNode in Hsave.
  destruct (updateAt (write_path w) (fun n => Done (save n (partialData after))) (treeData p))
    as [data'| | | |] eqn:Hu; cbn [next] in Hsave; try discriminate.
  injection Hsave as <-.
  unfold partialNode in Hpn'. cbn [treeData] in Hpn'.
  destruct (descend q data') as [nq'|] eqn:Dq'; cbn [require next] in Hpn'; [|discriminate].
  injection Hpn' as <-.
  pose proof (updateAt_save_skeleton (write_path w) (treeData p) (partialData after) data' Hu) as Sk.
  destruct (proj2 (Sk q) (ex_intro _ nq' Dq')) as [nq Dq].
  destruct (list_eq_dec instance_id_eq_dec q (write_path w)) as [->|Hne].
  - destruct (updateAt_descend_same (write_path w) (fun n => save n (partialData after))
      (treeData p) nq data' Hu Dq) as [out [<- Dout]].
    rewrite Dq' in Dout. injection Dout as ->.
    pose proof (Sfit (write_path w) q_owner ep Pq Hpn) as EnvEp.
    pose proof (store_preserves_envFits d q_owner ep (write_address w) (write_value w) after
      EnvEp (Wtf q_owner Pq) Hst) as EnvAft.
    intros [sym|sym] v Lk;
      [|cbn [lookup partialData enter locals] in Lk; rewrite PositiveMap.gempty in Lk; discriminate].
    apply (EnvAft (InstanceSlot sym) v). destruct nq. exact Lk.
  - pose proof (updateAt_descend_other_vars (write_path w) (fun _ => partialData after)
      (treeData p) data' q nq nq' Hu Hne Dq Dq') as Hvars.
    assert (Hpn0 : partialNode q p = Done (mkPartialEnv (enter nq)
      (PositiveMap.map linearValue
        (match descend q (treeMasks p) with Some m => variables m | None => PositiveMap.empty Value end))
      (PositiveMap.empty N))) by (unfold partialNode; now rewrite Dq).
    pose proof (Sfit q q_owner _ Pq Hpn0) as EnvQ.
    intros [sym|sym] v Lk;
      [|cbn [lookup partialData enter locals] in Lk; rewrite PositiveMap.gempty in Lk; discriminate].
    apply (EnvQ (InstanceSlot sym) v).
    cbn [lookup partialData enter own] in Lk |- *. rewrite <- Hvars. exact Lk.
Qed.

Lemma applyEffect_preserves_snapEnvFits d ws :
  forall p p',
    SnapEnvFits d p ->
    (forall w owner, In w ws -> PathOwner d (write_path w) owner ->
      WriteTargetsFit d owner (write_address w) (write_value w)) ->
    Publication.applyEffect d p ws = Done p' ->
    SnapEnvFits d p'.
Proof.
  induction ws as [|w rest IH]; intros p p' Sfit Wtf H; cbn [Publication.applyEffect] in H.
  - injection H as <-. exact Sfit.
  - apply next_done in H as [mid [Hw Hr]].
    exact (IH mid p'
      (applyWrite_preserves_snapEnvFits d p w mid Sfit
        (fun o Ho => Wtf w o (or_introl eq_refl) Ho) Hw)
      (fun u o Hu Ho => Wtf u o (or_intror Hu) Ho) Hr).
Qed.

Lemma applyEffect_app d ws1 ws2 :
  forall p p',
    Publication.applyEffect d p (ws1 ++ ws2) = Done p' <->
    exists mid,
      Publication.applyEffect d p ws1 = Done mid /\
      Publication.applyEffect d mid ws2 = Done p'.
Proof.
  induction ws1 as [|w rest IH]; intros p p'; cbn [app Publication.applyEffect].
  - split; [intro H; exists p; auto | intros [mid [[= <-] H]]; exact H].
  - split.
    + intro H. apply next_done in H as [m [Hw Hr]].
      apply IH in Hr as [mid [H1 H2]].
      exists mid. split; [rewrite Hw; exact H1 | exact H2].
    + intros [mid [H1 H2]]. apply next_done in H1 as [m [Hw Hr]].
      rewrite Hw. cbn [next]. apply IH. eauto.
Qed.

(* Transfer of store / commitWrites / applyWrite / applyEffect to fullEnv (without Decl1) *)

Lemma depositOne_to_fullEnv_success d (W : WF d) owner e1 e2 w pe1 l_w :
  EnvFits d owner (partialData e1) ->
  EnvFits d owner (partialData e2) ->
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
  intros Env1 Env2 Decl2 LocEq SLw D1.
  apply depositOne_lane_exact in D1 as (st1 & old1 & off1 & raw1 & v1 & A1 & O1 & P1 & Dep1 & Vr1 & _ & E1).
  cbn zeta in E1. subst pe1.
  destruct (slot (leaf (region w))) as [symW|symW] eqn:Hsl.
  - pose proof (allocateSlot_preserves_envFits d owner e1 (InstanceSlot symW) st1 l_w Env1 SLw A1) as EnvSt1.
    destruct (slotLayout_declared_static d W owner symW l_w SLw) as [declW [HdsW ShW]].
    destruct (Decl2 symW declW l_w HdsW ShW) as [u2 Lu2].
    destruct HdsW as [TdW _].
    pose proof (envFits_slot_layout_unique d W owner (partialData st1) symW old1 declW l_w EnvSt1 O1 TdW ShW) as C1.
    pose proof (envFits_slot_layout_unique d W owner (partialData e2) symW u2 declW l_w Env2 Lu2 TdW ShW) as C2.
    pose proof (sameShape_of_conforms l_w old1 u2 C1 C2) as Hsh.
    pose proof (proj1 (deposited _ _ _) Dep1) as (x1 & Lx1 & Wlen & Bnds & Usub & Rwl1).
    unfold readLeaf in Lx1. rewrite Hsl, O1 in Lx1.
    destruct (sameShape_leafAt (positions (leaf (region w))) old1 u2 x1 Hsh Lx1) as [x2 [Lx2 Hwx]].
    unfold writeLeaf in Rwl1. rewrite Hsl, O1 in Rwl1.
    destruct (replaceLeaf (positions (leaf (region w)))
      (insertBits x1 (startBit (region w)) (payload w)) old1) as [nw1|] eqn:Rnw1;
      cbn [option_map] in Rwl1; [|discriminate].
    assert (HinsW : szWidth (insertBits x1 (startBit (region w)) (payload w)) =
                    szWidth (insertBits x2 (startBit (region w)) (payload w))) by exact Hwx.
    destruct (sameShape_replaceLeaf (positions (leaf (region w))) _ _ old1 u2 nw1 Hsh HinsW Rnw1)
      as [nw2 Rnw2].
    assert (P2 : pathOffset (positions (leaf (region w))) u2 = Some off1)
      by (rewrite <- (sameShape_pathOffset _ old1 u2 Hsh); exact P1).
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
      assert (HstLoc : lookup (partialData st1) (LocalSlot i) = lookup (partialData e1) (LocalSlot i) /\
                       maskAt st1 (LocalSlot i) = maskAt e1 (LocalSlot i)).
      { unfold allocateSlot in A1.
        destruct (lookup (partialData e1) (InstanceSlot symW)); cbn [next] in A1;
          [injection A1 as <-; auto|].
        destruct (table_lookup _ _ _); cbn [require next] in A1; [|discriminate].
        destruct (shapeOf _ _); cbn [require next] in A1; [|discriminate].
        injection A1 as <-.
        unfold bindPartial, maskAt, maskEntry.
        cbn [lookup partialData own locals partialMasks localMasks bind].
        auto. }
      destruct HstLoc as [H1 H2]. rewrite H1, H2. exact (LocEq i).
  - assert (Halloc : exists st2,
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

Lemma deposit_to_fullEnv_success d (W : WF d) owner ws :
  forall e1 e2 pe1,
    EnvFits d owner (partialData e1) ->
    EnvFits d owner (partialData e2) ->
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
  induction ws as [|w rest IH]; intros e1 e2 pe1 Env1 Env2 Decl2 LocEq Hsl D1;
    cbn [deposit] in D1.
  - injection D1 as <-. exists e2. auto.
  - apply next_done in D1 as [mid1 [Dw1 Drest1]].
    destruct (Hsl w (or_introl eq_refl)) as [l_w SLw].
    destruct (depositOne_to_fullEnv_success d W owner e1 e2 w mid1 l_w
      Env1 Env2 Decl2 LocEq SLw Dw1) as [mid2 [Dw2 LocMid]].
    assert (Emid1 : EnvFits d owner (partialData mid1))
      by exact (depositOne_preserves_envFits d owner e1 w mid1 Env1 (ex_intro _ l_w SLw) Dw1).
    assert (Emid2 : EnvFits d owner (partialData mid2))
      by exact (depositOne_preserves_envFits d owner e2 w mid2 Env2 (ex_intro _ l_w SLw) Dw2).
    assert (Dmid2 : AllDeclaredAt d owner (partialData mid2))
      by exact (depositOne_preserves_allDeclaredAt d owner e2 w mid2 Decl2 Dw2).
    destruct (IH mid1 mid2 pe1 Emid1 Emid2 Dmid2 LocMid
      (fun u Hu => Hsl u (or_intror Hu)) Drest1) as [pe2 [Drest2 LocPe]].
    exists pe2. split; [cbn [deposit]; rewrite Dw2; exact Drest2 | exact LocPe].
Qed.

Lemma store_to_fullEnv_success d (W : WF d) owner e1 e2 a v pe1 :
  EnvFits d owner (partialData e1) ->
  EnvFits d owner (partialData e2) ->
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
  intros Env1 Env2 Decl2 LocEq Wtf St1.
  destruct a as [l k|l b u|l bs]; cbn [store] in St1 |- *.
  - apply next_done in St1 as [x [Hchk [= <-]]].
    rewrite Hchk. cbn [next]. exists (bindFull e2 k x). split; [reflexivity|].
    intro i. unfold bindFull. rewrite !bindPartial_data.
    destruct (lane_slot_dec k (LocalSlot i)) as [<-|Ne].
    + rewrite !lookup_bind, !maskAt_bind_same. auto.
    + rewrite !lookup_other, !maskAt_bind_other by exact Ne. exact (LocEq i).
  - apply next_done in St1 as [ws [Hprep Hdep1]].
    rewrite Hprep. cbn [next].
    exact (deposit_to_fullEnv_success d W owner ws e1 e2 pe1 Env1 Env2 Decl2 LocEq (Wtf ws Hprep) Hdep1).
  - apply next_done in St1 as [ws [Hprep Hdep1]].
    rewrite Hprep. cbn [next].
    exact (deposit_to_fullEnv_success d W owner ws e1 e2 pe1 Env1 Env2 Decl2 LocEq (Wtf ws Hprep) Hdep1).
Qed.

Lemma commitWrites_to_fullEnv_success d (W : WF d) owner ws :
  forall e1 e2 pe1,
    EnvFits d owner (partialData e1) ->
    EnvFits d owner (partialData e2) ->
    AllDeclaredAt d owner (partialData e2) ->
    (forall i,
      lookup (partialData e1) (LocalSlot i) = lookup (partialData e2) (LocalSlot i) /\
      maskAt e1 (LocalSlot i) = maskAt e2 (LocalSlot i)) ->
    (forall a v, In (a, v) ws -> WriteTargetsFit d owner a v) ->
    commitWrites d e1 ws = Done pe1 ->
    exists pe2,
      commitWrites d e2 ws = Done pe2 /\
      (forall i,
        lookup (partialData pe1) (LocalSlot i) = lookup (partialData pe2) (LocalSlot i) /\
        maskAt pe1 (LocalSlot i) = maskAt pe2 (LocalSlot i)).
Proof.
  induction ws as [|[a v] rest IH]; intros e1 e2 pe1 Env1 Env2 Decl2 LocEq Wtf C1;
    cbn [commitWrites] in C1.
  - injection C1 as <-. exists e2. auto.
  - apply next_done in C1 as [mid1 [St1 Crest1]].
    destruct (store_to_fullEnv_success d W owner e1 e2 a v mid1 Env1 Env2 Decl2 LocEq
      (Wtf a v (or_introl eq_refl)) St1) as [mid2 [St2 LocMid]].
    assert (Emid1 : EnvFits d owner (partialData mid1))
      by exact (store_preserves_envFits d owner e1 a v mid1 Env1 (Wtf a v (or_introl eq_refl)) St1).
    assert (Emid2 : EnvFits d owner (partialData mid2))
      by exact (store_preserves_envFits d owner e2 a v mid2 Env2 (Wtf a v (or_introl eq_refl)) St2).
    assert (Dmid2 : AllDeclaredAt d owner (partialData mid2)).
    { intros sym decl l Hds Sh. destruct (Decl2 sym decl l Hds Sh) as [x Fx].
      exact (store_preserves_present d e2 a v mid2 (InstanceSlot sym) x St2 Fx). }
    destruct (IH mid1 mid2 pe1 Emid1 Emid2 Dmid2 LocMid
      (fun b x Hbx => Wtf b x (or_intror Hbx)) Crest1) as [pe2 [Crest2 LocPe]].
    exists pe2. split; [cbn [commitWrites]; rewrite St2; exact Crest2 | exact LocPe].
Qed.

Lemma applyWrite_to_applyWriteEvent d (W : WF d) p s w p' :
  SnapEnvFits d p ->
  sameSkeleton (treeData p) s ->
  EventStateFit d s ->
  AllDeclaredPresent d s ->
  (forall owner, PathOwner d (write_path w) owner ->
    WriteTargetsFit d owner (write_address w) (write_value w)) ->
  Publication.applyWrite d p w = Done p' ->
  exists s', applyWriteEvent d s w = Done s'.
Proof.
  intros Sfit Sk Fit Decl Wtf Hw.
  unfold Publication.applyWrite in Hw.
  apply next_done in Hw as [ep [Hpn Hw]].
  apply next_done in Hw as [aft1 [Hst _]].
  assert (Hdp : exists np, descend (write_path w) (treeData p) = Some np).
  { unfold partialNode in Hpn. destruct (descend (write_path w) (treeData p)) as [np|];
      [eauto | cbn [require next] in Hpn; discriminate]. }
  destruct (proj1 (Sk (write_path w)) Hdp) as [ns Ds].
  destruct (eventStateFit_descend_owner d s (write_path w) ns Fit Ds) as [owner [Po Env2]].
  pose proof (Sfit (write_path w) owner ep Po Hpn) as Env1.
  assert (LocEq : forall i,
    lookup (partialData ep) (LocalSlot i) = lookup (partialData (fullEnv (enter ns))) (LocalSlot i) /\
    maskAt ep (LocalSlot i) = maskAt (fullEnv (enter ns)) (LocalSlot i)).
  { intro i.
    assert (L1 : lookup (partialData ep) (LocalSlot i) = None).
    { unfold partialNode in Hpn. destruct (descend (write_path w) (treeData p));
        cbn [require next] in Hpn; [|discriminate].
      injection Hpn as <-. cbn [lookup partialData enter locals]. apply PositiveMap.gempty. }
    assert (L2 : lookup (partialData (fullEnv (enter ns))) (LocalSlot i) = None)
      by (cbn; apply PositiveMap.gempty).
    rewrite L1, L2, (absent_data_unknown _ _ L1), (absent_data_unknown _ _ L2). auto. }
  destruct (store_to_fullEnv_success d W owner ep (fullEnv (enter ns))
    (write_address w) (write_value w) aft1 Env1 Env2
    (allDeclaredAt_enter d s (write_path w) owner ns Decl Po Ds) LocEq
    (Wtf owner Po) Hst) as [aft2 [Hst2 _]].
  destruct (updateAt_save_exists (write_path w) (partialData aft2) s ns Ds) as [s' Hu].
  exists s'. unfold applyWriteEvent. rewrite Ds. cbn [require next].
  rewrite Hst2. cbn [next]. exact Hu.
Qed.

Lemma applyEffect_to_applyEffectEvent d (W : WF d) eff :
  forall p s p',
    SnapEnvFits d p ->
    sameSkeleton (treeData p) s ->
    EventStateFit d s ->
    AllDeclaredPresent d s ->
    (forall w owner, In w eff -> PathOwner d (write_path w) owner ->
      WriteTargetsFit d owner (write_address w) (write_value w)) ->
    Publication.applyEffect d p eff = Done p' ->
    exists s', applyEffectEvent d s eff = Done s'.
Proof.
  induction eff as [|w rest IH]; intros p s p' Sfit Sk Fit Decl Wtf He;
    cbn [Publication.applyEffect] in He.
  - exists s. reflexivity.
  - apply next_done in He as [mid [Hw Hr]].
    destruct (applyWrite_to_applyWriteEvent d W p s w mid Sfit Sk Fit Decl
      (fun o Ho => Wtf w o (or_introl eq_refl) Ho) Hw) as [ms Hms].
    pose proof (applyWrite_preserves_snapEnvFits d p w mid Sfit
      (fun o Ho => Wtf w o (or_introl eq_refl) Ho) Hw) as SfitM.
    pose proof (applyWrite_skeleton d p w mid Hw) as SkP.
    pose proof (applyWriteEvent_skeleton d s w ms Hms) as SkS.
    assert (SkM : sameSkeleton (treeData mid) ms).
    { eapply sameSkeleton_trans; [intro q; symmetry; apply SkP |].
      eapply sameSkeleton_trans; [exact Sk | exact SkS]. }
    pose proof (applyWriteEvent_preserves_fit d s w ms Fit
      (fun o Ho => Wtf w o (or_introl eq_refl) Ho) Hms) as FitM.
    pose proof (applyWriteEvent_preserves_allDeclared d s w ms Decl Hms) as DeclM.
    destruct (IH mid ms p' SfitM SkM FitM DeclM
      (fun u o Hu Ho => Wtf u o (or_intror Hu) Ho) Hr) as [s' Hs'].
    exists s'. cbn [applyEffectEvent]. rewrite Hms. exact Hs'.
Qed.

(* Bit-level characterization of applyWrite / applyEffect vs applyEffectEvent *)

Definition EffectCoversBit (d : TypedDesign) (eff : CombEffect)
    (path : list InstanceId) (sym : SymbolId) (bit : N) : Prop :=
  exists w pos bi,
    In w eff /\
    write_path w = path /\
    WriteTarget (write_address w, write_value w) (Build_LeafAddr (InstanceSlot sym) pos) bi /\
    laneCoordinate d (Build_LeafAddr (InstanceSlot sym) pos) bi = Some (Z.of_N bit).

Lemma applyWrite_self_cases d (W : WF d) p s w p' q sym bit :
  SnapEnvFits d p ->
  sameSkeleton (treeData p) s ->
  EventStateFit d s ->
  (forall owner, PathOwner d (write_path w) owner ->
    WriteTargetsFit d owner (write_address w) (write_value w)) ->
  Publication.applyWrite d p w = Done p' ->
  ((exists b, laneObservation p' q (symbolKey sym) bit = Some b) /\
   q = write_path w /\
   exists pos bi,
     WriteTarget (write_address w, write_value w) (Build_LeafAddr (InstanceSlot sym) pos) bi /\
     laneCoordinate d (Build_LeafAddr (InstanceSlot sym) pos) bi = Some (Z.of_N bit)) \/
  (laneObservation p' q (symbolKey sym) bit = laneObservation p q (symbolKey sym) bit /\
   ~ (q = write_path w /\
      exists pos bi,
        WriteTarget (write_address w, write_value w) (Build_LeafAddr (InstanceSlot sym) pos) bi /\
        laneCoordinate d (Build_LeafAddr (InstanceSlot sym) pos) bi = Some (Z.of_N bit))).
Proof.
  intros Sfit Sk Fit Wtf Hw.
  unfold Publication.applyWrite in Hw.
  apply next_done in Hw as [ep [Hpn Hw]].
  apply next_done in Hw as [aft [Hst Hsave]].
  destruct (list_eq_dec instance_id_eq_dec q (write_path w)) as [->|Hne].
  - assert (Hdp : exists np, descend (write_path w) (treeData p) = Some np).
    { unfold partialNode in Hpn. destruct (descend (write_path w) (treeData p)) as [np|];
        [eauto | cbn [require next] in Hpn; discriminate]. }
    destruct (proj1 (Sk (write_path w)) Hdp) as [ns Ds].
    destruct (eventStateFit_descend_owner d s (write_path w) ns Fit Ds) as [owner [Po _]].
    pose proof (Sfit (write_path w) owner ep Po Hpn) as EnvEp.
    rewrite (savePartialNode_laneObservation_same (write_path w) p aft p' sym bit Hsave).
    rewrite <- (partialBitObs_partialNode p (write_path w) ep sym bit Hpn).
    destruct (store_self_cases d W owner ep (write_address w) (write_value w) aft sym bit
      EnvEp (Wtf owner Po) Hst) as [[Hob Hwt] | [Heq Hnwt]].
    + left. exact (conj Hob (conj eq_refl Hwt)).
    + right. split; [exact Heq | intros [_ Hwt]; exact (Hnwt Hwt)].
  - right. split.
    + exact (savePartialNode_laneObservation_other (write_path w) p aft p' q sym bit Hne Hsave).
    + intros [Eq _]. exact (Hne Eq).
Qed.

Lemma applyEffect_self_cases d (W : WF d) eff :
  forall p s p' q sym bit,
    SnapEnvFits d p ->
    sameSkeleton (treeData p) s ->
    EventStateFit d s ->
    (forall w owner, In w eff -> PathOwner d (write_path w) owner ->
      WriteTargetsFit d owner (write_address w) (write_value w)) ->
    Publication.applyEffect d p eff = Done p' ->
    ((exists b, laneObservation p' q (symbolKey sym) bit = Some b) /\
     EffectCoversBit d eff q sym bit) \/
    (laneObservation p' q (symbolKey sym) bit = laneObservation p q (symbolKey sym) bit /\
     ~ EffectCoversBit d eff q sym bit).
Proof.
  induction eff as [|w rest IH]; intros p s p' q sym bit Sfit Sk Fit Wtf He;
    cbn [Publication.applyEffect] in He.
  - injection He as <-. right. split; [reflexivity | intros [? [? [? [[] _]]]]].
  - apply next_done in He as [mid [Hw Hr]].
    pose proof (applyWrite_preserves_snapEnvFits d p w mid Sfit
      (fun o Ho => Wtf w o (or_introl eq_refl) Ho) Hw) as SfitM.
    pose proof (applyWrite_skeleton d p w mid Hw) as SkP.
    assert (SkM : sameSkeleton (treeData mid) s)
      by (eapply sameSkeleton_trans; [intro p0; symmetry; apply SkP | exact Sk]).
    destruct (IH mid s p' q sym bit SfitM SkM Fit
      (fun u o Hu Ho => Wtf u o (or_intror Hu) Ho) Hr)
      as [[Hob [u [pos [bi [InU [Hp [Hwt Hc]]]]]]] | [EqR HnoR]].
    + left. split; [exact Hob | exists u, pos, bi; exact (conj (or_intror InU) (conj Hp (conj Hwt Hc)))].
    + destruct (applyWrite_self_cases d W p s w mid q sym bit Sfit Sk Fit
        (fun o Ho => Wtf w o (or_introl eq_refl) Ho) Hw)
        as [[Hob [Hq [pos [bi [Hwt Hc]]]]] | [EqW HnoW]].
      * left. rewrite EqR. split; [exact Hob | exists w, pos, bi; exact (conj (or_introl eq_refl) (conj (eq_sym Hq) (conj Hwt Hc)))].
      * right. split; [congruence|].
        intros [u [pos [bi [[<-|InR] [Hq [Hwt Hc]]]]]].
        -- exact (HnoW (conj (eq_sym Hq) (ex_intro _ pos (ex_intro _ bi (conj Hwt Hc))))).
        -- exact (HnoR (ex_intro _ u (ex_intro _ pos (ex_intro _ bi (conj InR (conj Hq (conj Hwt Hc))))))).
Qed.

Lemma applyWrite_vs_applyWriteEvent d (W : WF d) p s w p' s' q sym bit :
  SnapEnvFits d p ->
  sameSkeleton (treeData p) s ->
  EventStateFit d s ->
  AllDeclaredPresent d s ->
  (forall owner, PathOwner d (write_path w) owner ->
    WriteTargetsFit d owner (write_address w) (write_value w)) ->
  Publication.applyWrite d p w = Done p' ->
  applyWriteEvent d s w = Done s' ->
  ((exists b,
      laneObservation p' q (symbolKey sym) bit = Some b /\
      laneObservation (fullOf s') q (symbolKey sym) bit = Some b) /\
   q = write_path w /\
   exists pos bi,
     WriteTarget (write_address w, write_value w) (Build_LeafAddr (InstanceSlot sym) pos) bi /\
     laneCoordinate d (Build_LeafAddr (InstanceSlot sym) pos) bi = Some (Z.of_N bit)) \/
  (laneObservation p' q (symbolKey sym) bit = laneObservation p q (symbolKey sym) bit /\
   laneObservation (fullOf s') q (symbolKey sym) bit = laneObservation (fullOf s) q (symbolKey sym) bit /\
   ~ (q = write_path w /\
      exists pos bi,
        WriteTarget (write_address w, write_value w) (Build_LeafAddr (InstanceSlot sym) pos) bi /\
        laneCoordinate d (Build_LeafAddr (InstanceSlot sym) pos) bi = Some (Z.of_N bit))).
Proof.
  intros Sfit Sk Fit Decl Wtf Hwp Hws.
  unfold Publication.applyWrite in Hwp.
  apply next_done in Hwp as [ep [Hpn Hwp]].
  apply next_done in Hwp as [aftP [HstP HsaveP]].
  unfold applyWriteEvent in Hws.
  destruct (descend (write_path w) s) as [ns|] eqn:Ds; cbn [require next] in Hws; [|discriminate].
  destruct (store d (fullEnv (enter ns)) (write_address w) (write_value w))
    as [aftS| | | |] eqn:HstS; cbn [next] in Hws; try discriminate.
  destruct (list_eq_dec instance_id_eq_dec q (write_path w)) as [->|Hne].
  - destruct (eventStateFit_descend_owner d s (write_path w) ns Fit Ds) as [owner [Po EnvS]].
    pose proof (Sfit (write_path w) owner ep Po Hpn) as EnvP.
    destruct (updateAt_descend_same (write_path w) (fun n => save n (partialData aftS))
      s ns s' Hws Ds) as [ns' [<- Ds']].
    rewrite (savePartialNode_laneObservation_same (write_path w) p aftP p' sym bit HsaveP).
    rewrite <- (partialBitObs_partialNode p (write_path w) ep sym bit Hpn).
    rewrite (slotBitObs_enter s (write_path w) ns sym bit Ds),
            (slotBitObs_enter s' (write_path w) _ sym bit Ds'),
            slotBitObs_enter_save,
            <- (partialBitObs_fullEnv (enter ns)).
    pose proof (store_preserves_fullInstanceMasks d W owner (fullEnv (enter ns))
      (write_address w) (write_value w) aftS EnvS (fullInstanceMasks_fullEnv _)
      (allDeclaredAt_enter d s (write_path w) owner ns Decl Po Ds) (Wtf owner Po) HstS) as FmS.
    rewrite <- (partialBitObs_of_fullInstanceMasks aftS sym bit FmS).
    destruct (store_self_cases d W owner ep (write_address w) (write_value w) aftP sym bit
      EnvP (Wtf owner Po) HstP) as [[_ Hwt] | [EqP Hnwt]].
    + destruct (store_writeTarget_eq d W owner ep (fullEnv (enter ns))
        (write_address w) (write_value w) aftP aftS sym bit EnvP EnvS (Wtf owner Po) HstP HstS Hwt)
        as [b [ObP ObS]].
      left. split; [exists b; auto | exact (conj eq_refl Hwt)].
    + destruct (store_self_cases d W owner (fullEnv (enter ns)) (write_address w) (write_value w)
        aftS sym bit EnvS (Wtf owner Po) HstS) as [[_ Hwt] | [EqS _]]; [contradiction|].
      right. split; [exact EqP | split; [exact EqS | intros [_ Hwt]; exact (Hnwt Hwt)]].
  - right. split.
    + exact (savePartialNode_laneObservation_other (write_path w) p aftP p' q sym bit Hne HsaveP).
    + split; [|intros [Eq _]; exact (Hne Eq)].
      assert (Hws0 : applyWriteEvent d s w = Done s').
      { unfold applyWriteEvent. rewrite Ds. cbn [require next]. rewrite HstS. cbn [next]. exact Hws. }
      pose proof (applyWriteEvent_skeleton d s w s' Hws0) as SkS.
      rewrite !laneObservation_fullOf_lookup. unfold lookupEventValue.
      destruct (descend q s) as [m1|] eqn:Dm1; destruct (descend q s') as [m2|] eqn:Dm2;
        try reflexivity;
        try (exfalso; destruct (proj1 (SkS q) (ex_intro _ m1 Dm1)); congruence);
        try (exfalso; destruct (proj2 (SkS q) (ex_intro _ m2 Dm2)); congruence).
      rewrite (applyWriteEvent_other_vars d s w s' q m1 m2 Hws0 Hne Dm1 Dm2). reflexivity.
Qed.

Lemma applyEffect_vs_applyEffectEvent d (W : WF d) eff :
  forall p s p' s' q sym bit,
    SnapEnvFits d p ->
    sameSkeleton (treeData p) s ->
    EventStateFit d s ->
    AllDeclaredPresent d s ->
    (forall w owner, In w eff -> PathOwner d (write_path w) owner ->
      WriteTargetsFit d owner (write_address w) (write_value w)) ->
    Publication.applyEffect d p eff = Done p' ->
    applyEffectEvent d s eff = Done s' ->
    ((exists b,
        laneObservation p' q (symbolKey sym) bit = Some b /\
        laneObservation (fullOf s') q (symbolKey sym) bit = Some b) /\
     EffectCoversBit d eff q sym bit) \/
    (laneObservation p' q (symbolKey sym) bit = laneObservation p q (symbolKey sym) bit /\
     laneObservation (fullOf s') q (symbolKey sym) bit = laneObservation (fullOf s) q (symbolKey sym) bit /\
     ~ EffectCoversBit d eff q sym bit).
Proof.
  induction eff as [|w rest IH]; intros p s p' s' q sym bit Sfit Sk Fit Decl Wtf Hp Hs;
    cbn [Publication.applyEffect applyEffectEvent] in Hp, Hs.
  - injection Hp as <-. injection Hs as <-.
    right. split; [reflexivity | split; [reflexivity | intros [? [? [? [[] _]]]]]].
  - apply next_done in Hp as [mp [Hwp Hrp]].
    apply next_done in Hs as [ms [Hws Hrs]].
    pose proof (applyWrite_preserves_snapEnvFits d p w mp Sfit
      (fun o Ho => Wtf w o (or_introl eq_refl) Ho) Hwp) as SfitM.
    pose proof (applyWrite_skeleton d p w mp Hwp) as SkP.
    pose proof (applyWriteEvent_skeleton d s w ms Hws) as SkS.
    assert (SkM : sameSkeleton (treeData mp) ms).
    { eapply sameSkeleton_trans; [intro p0; symmetry; apply SkP |].
      eapply sameSkeleton_trans; [exact Sk | exact SkS]. }
    pose proof (applyWriteEvent_preserves_fit d s w ms Fit
      (fun o Ho => Wtf w o (or_introl eq_refl) Ho) Hws) as FitM.
    pose proof (applyWriteEvent_preserves_allDeclared d s w ms Decl Hws) as DeclM.
    destruct (IH mp ms p' s' q sym bit SfitM SkM FitM DeclM
      (fun u o Hu Ho => Wtf u o (or_intror Hu) Ho) Hrp Hrs)
      as [[Hob [u [pos [bi [InU [Hq [Hwt Hc]]]]]]] | [EqP [EqS HnoR]]].
    + left. split; [exact Hob | exists u, pos, bi; exact (conj (or_intror InU) (conj Hq (conj Hwt Hc)))].
    + destruct (applyWrite_vs_applyWriteEvent d W p s w mp ms q sym bit Sfit Sk Fit Decl
        (fun o Ho => Wtf w o (or_introl eq_refl) Ho) Hwp Hws)
        as [[Hob [Hq [pos [bi [Hwt Hc]]]]] | [Kp [Ks HnoW]]].
      * left. rewrite EqP, EqS. split; [exact Hob | exists w, pos, bi; exact (conj (or_introl eq_refl) (conj (eq_sym Hq) (conj Hwt Hc)))].
      * right. split; [congruence | split; [congruence|]].
        intros [u [pos [bi [[<-|InR] [Hq [Hwt Hc]]]]]].
        -- exact (HnoW (conj (eq_sym Hq) (ex_intro _ pos (ex_intro _ bi (conj Hwt Hc))))).
        -- exact (HnoR (ex_intro _ u (ex_intro _ pos (ex_intro _ bi (conj InR (conj Hq (conj Hwt Hc))))))).
Qed.

(* ========================================================================= *)
(* 3. Single-Round Lifting & Combinational Drain from Complete               *)
(* ========================================================================= *)

Lemma in_effects_iff {A : Type} (rs : list (Result A)) (x : A) :
  In x (effects rs) <-> In (Done x) rs.
Proof.
  induction rs as [|r rest IH]; cbn [effects In]; [tauto|].
  destruct r as [a| | | |]; cbn [In]; rewrite IH; split;
    try (intros [Heq|H]; [left; congruence | right; exact H]);
    try (intros [Heq|H]; [discriminate | exact H]);
    try (intro H; right; exact H).
Qed.

Lemma in_effects_map_runDriver d clocks h p drvs eff :
  In eff (effects (map (fun drv => runDriver d clocks emptyComb h drv p) drvs)) <->
  exists drv, In drv drvs /\ runDriver d clocks emptyComb h drv p = Done eff.
Proof.
  rewrite in_effects_iff, in_map_iff. split;
    intros [drv [Heq Hin]]; exists drv; auto.
Qed.

Lemma mergeEffects_obs_eq_mid d p es p_next :
  Publication.mergeEffects d p es = Done p_next ->
  exists mid,
    Publication.applyEffect d p (concat (canonicalEffects es)) = Done mid /\
    SnapshotRefines p p_next /\
    (forall q key bit, laneObservation p_next q key bit = laneObservation mid q key bit) /\
    sameSkeleton (treeData p) (treeData p_next) /\
    (p_next = mid \/ p_next = p).
Proof.
  unfold Publication.mergeEffects.
  destruct (Publication.mergeEffectsUnchecked d p es) as [mid| | | |] eqn:Hm;
    cbn [next]; try discriminate.
  assert (Happ : Publication.applyEffect d p (concat (canonicalEffects es)) = Done mid).
  { unfold Publication.mergeEffectsUnchecked in Hm.
    destruct (disjointEffects (canonicalEffects es)); [|discriminate].
    destruct (CombSettling.hardErrors (map (Publication.applyWrite d p) (concat (canonicalEffects es))))
      as [|[|[|k]]]; cbn [CombSettling.raiseHard] in Hm; try discriminate.
    exact Hm. }
  destruct (informationCheckAt (treeDepth (treeData p)) [] p mid) eqn:Hchk1; [|discriminate].
  pose proof (informationCheck_sound p mid Hchk1) as Href1.
  destruct (Nat.ltb (knownCount p) (knownCount mid)).
  - intros [= <-]. exists mid.
    split; [exact Happ|].
    split; [exact Href1|].
    split; [intros; reflexivity|].
    split; [exact (applyEffect_skeleton d p (concat (canonicalEffects es)) mid Happ) | left; reflexivity].
  - destruct (informationCheckAt (treeDepth (treeData mid)) [] mid p) eqn:Hchk2; [|discriminate].
    pose proof (informationCheck_sound mid p Hchk2) as Href2.
    intros [= <-]. exists mid.
    split; [exact Happ|].
    split; [apply snapshotRefines_refl|].
    split.
    + intros q key bit.
      destruct (laneObservation p q key bit) as [b1|] eqn:O1;
      destruct (laneObservation mid q key bit) as [b2|] eqn:O2; try reflexivity.
      * pose proof (Href1 q key bit b1 O1). congruence.
      * pose proof (Href1 q key bit b1 O1). congruence.
      * pose proof (Href2 q key bit b2 O2). congruence.
    + split; [apply sameSkeleton_refl | right; reflexivity].
Qed.

Lemma in_split_list {A : Type} (x : A) (xs : list A) :
  In x xs -> exists l1 l2, xs = l1 ++ x :: l2.
Proof.
  induction xs as [|a rest IH]; intro Hin; [contradiction|].
  destruct Hin as [<-|Hin].
  - exists [], rest. reflexivity.
  - destruct (IH Hin) as [l1 [l2 ->]]. exists (a :: l1), l2. reflexivity.
Qed.

Lemma round_effects_writeTargetsFit d clocks h p s p_next pending :
  StaticValid d ->
  StateMatches d p s ->
  round d clocks emptyComb h p = Done (p_next, pending) ->
  forall eff w owner,
    In eff (canonicalEffects (effects (map (fun drv => runDriver d clocks emptyComb h drv p)
                                          (enumerateDrivers d clocks (fun _ => false))))) ->
    In w eff ->
    PathOwner d (write_path w) owner ->
    WriteTargetsFit d owner (write_address w) (write_value w).
Proof.
  intros Valid Hm Hround eff w owner HinC InW Po.
  apply (Permutation_in eff (Permutation_sym (canonicalEffects_permutation _))) in HinC.
  apply in_effects_map_runDriver in HinC as [drv [InDrv HrunP]].
  pose proof (inline_driver_growth_stateMatches d clocks h drv p s eff Valid Hm InDrv HrunP) as HrunS.
  exact (runDriver_writeTargetsFit d clocks h drv s eff Valid InDrv HrunS w owner InW Po).
Qed.

Lemma effect_in_round_agrees_with_next d clocks h p s p_next pending drv eff :
  StaticValid d ->
  uniqueInputTargets d = true ->
  EventStateFit d s ->
  AllDeclaredPresent d s ->
  StateMatches d p s ->
  round d clocks emptyComb h p = Done (p_next, pending) ->
  In drv (enumerateDrivers d clocks (fun _ => false)) ->
  runDriver d clocks emptyComb h drv p = Done eff ->
  exists s',
    applyEffectEvent d s eff = Done s' /\
    (forall q sym bit,
       (EffectCoversBit d eff q sym bit ->
        exists b,
          laneObservation p_next q (symbolKey sym) bit = Some b /\
          laneObservation (fullOf s') q (symbolKey sym) bit = Some b) /\
       (~ EffectCoversBit d eff q sym bit ->
        laneObservation (fullOf s') q (symbolKey sym) bit =
        laneObservation (fullOf s) q (symbolKey sym) bit)) /\
    StateMatches d p s'.
Proof.
  intros Valid Huniq Fit Decl Hm Hround InDrv HrunP.
  pose proof (proj1 Valid) as W.
  pose proof (snapEnvFits_of_stateMatches d p s Hm) as SfitP.
  pose proof (proj1 (proj2 Hm)) as SkPS.
  pose proof (inline_driver_growth_stateMatches d clocks h drv p s eff Valid Hm InDrv HrunP) as HrunS.
  pose proof (runDriver_writeTargetsFit d clocks h drv s eff Valid InDrv HrunS) as WtfDrv.
  pose proof (finishRound_successful_merge _ _ _ _ _ Hround) as Hmerge.
  set (rs := map (fun d0 => runDriver d clocks emptyComb h d0 p)
                 (enumerateDrivers d clocks (fun _ => false))) in Hmerge |- *.
  set (es_canon := canonicalEffects (effects rs)) in *.
  destruct (mergeEffects_obs_eq_mid d p (effects rs) p_next Hmerge)
    as [mid [HappMid [HrefP [HobsEq [SkPP' _]]]]].
  fold es_canon in HappMid.
  assert (HinEff : In eff es_canon).
  { apply (Permutation_in eff (canonicalEffects_permutation (effects rs))).
    apply in_effects_map_runDriver. exists drv. auto. }
  destruct (in_split_list eff es_canon HinEff) as [es1 [es2 HeqEs]].
  rewrite HeqEs, concat_app in HappMid. cbn [concat] in HappMid.
  apply applyEffect_app in HappMid as [m1 [Hm1 Hm1']].
  apply applyEffect_app in Hm1' as [m2 [Hm2 Hm2']].
  assert (WtfAll : forall ws,
    (forall e0, In e0 ws -> In e0 es_canon) ->
    forall w owner, In w (concat ws) -> PathOwner d (write_path w) owner ->
      WriteTargetsFit d owner (write_address w) (write_value w)).
  { intros ws Hsub w owner InW Po.
    apply in_concat in InW as [e0 [InE0 InW]].
    exact (round_effects_writeTargetsFit d clocks h p s p_next pending Valid Hm Hround
      e0 w owner (Hsub e0 InE0) InW Po). }
  assert (SfitM1 : SnapEnvFits d m1).
  { apply (applyEffect_preserves_snapEnvFits d (concat es1) p m1 SfitP); [|exact Hm1].
    apply WtfAll. intros e0 He0. rewrite HeqEs. apply in_or_app; now left. }
  assert (SkM1S : sameSkeleton (treeData m1) s).
  { eapply sameSkeleton_trans; [intro q; symmetry; exact (applyEffect_skeleton d p _ m1 Hm1 q) | exact SkPS]. }
  assert (SfitM2 : SnapEnvFits d m2)
    by exact (applyEffect_preserves_snapEnvFits d eff m1 m2 SfitM1 WtfDrv Hm2).
  assert (SkM2S : sameSkeleton (treeData m2) s).
  { eapply sameSkeleton_trans; [intro q; symmetry; exact (applyEffect_skeleton d m1 _ m2 Hm2 q) | exact SkM1S]. }
  destruct (applyEffect_to_applyEffectEvent d W eff m1 s m2 SfitM1 SkM1S Fit Decl WtfDrv Hm2)
    as [s' Hs'].
  assert (Fit' : EventStateFit d s') by exact (applyEffectEvent_preserves_fit d s eff s' Fit WtfDrv Hs').
  assert (Decl' : AllDeclaredPresent d s') by exact (applyEffectEvent_preserves_allDeclared d s eff s' Decl Hs').
  assert (Hbits : forall q sym bit,
    (EffectCoversBit d eff q sym bit ->
     exists b,
       laneObservation p_next q (symbolKey sym) bit = Some b /\
       laneObservation (fullOf s') q (symbolKey sym) bit = Some b) /\
    (~ EffectCoversBit d eff q sym bit ->
     laneObservation (fullOf s') q (symbolKey sym) bit =
     laneObservation (fullOf s) q (symbolKey sym) bit)).
  { intros q sym bit.
    destruct (applyEffect_vs_applyEffectEvent d W eff m1 s m2 s' q sym bit
      SfitM1 SkM1S Fit Decl WtfDrv Hm2 Hs') as [[[b [ObM2 ObS']] Hcov] | [_ [EqS Hncov]]].
    - split; [intros _|intro Hn; contradiction].
      exists b. split; [|exact ObS'].
      rewrite (HobsEq q (symbolKey sym) bit).
      (* Show laneObservation mid = laneObservation m2 = Some b by induction on es2! *)
      assert (Hpreserve : forall tail cur,
        (forall e0, In e0 tail -> In e0 es_canon) ->
        SnapEnvFits d cur ->
        sameSkeleton (treeData cur) s ->
        laneObservation cur q (symbolKey sym) bit = Some b ->
        Publication.applyEffect d cur (concat tail) = Done mid ->
        laneObservation mid q (symbolKey sym) bit = Some b).
      { induction tail as [|e0 rest IHr]; intros cur Hsub SfC SkC ObC HappC;
          cbn [concat Publication.applyEffect] in HappC.
        - injection HappC as <-. exact ObC.
        - apply applyEffect_app in HappC as [nxt [He0 Hrest]].
          assert (InE0 : In e0 es_canon) by (apply Hsub; now left).
          assert (WtfE0 : forall w owner, In w e0 -> PathOwner d (write_path w) owner ->
            WriteTargetsFit d owner (write_address w) (write_value w)).
          { intros w owner InW Po.
            exact (round_effects_writeTargetsFit d clocks h p s p_next pending Valid Hm Hround
              e0 w owner InE0 InW Po). }
          assert (SfN : SnapEnvFits d nxt)
            by exact (applyEffect_preserves_snapEnvFits d e0 cur nxt SfC WtfE0 He0).
          assert (SkN : sameSkeleton (treeData nxt) s)
            by (eapply sameSkeleton_trans; [intro p0; symmetry; exact (applyEffect_skeleton d cur e0 nxt He0 p0) | exact SkC]).
          apply (IHr nxt (fun x Hx => Hsub x (or_intror Hx)) SfN SkN); [|exact Hrest].
          destruct (applyEffect_self_cases d W e0 cur s nxt q sym bit SfC SkC Fit WtfE0 He0)
            as [[_ HcovE0] | [EqN _]]; [|congruence].
          (* e0 also covers (q, sym, bit) -> must come from the SAME driver drv! *)
          apply (Permutation_in e0 (Permutation_sym (canonicalEffects_permutation _))) in InE0.
          apply in_effects_map_runDriver in InE0 as [drv0 [InDrv0 HrunP0]].
          pose proof (inline_driver_growth_stateMatches d clocks h drv0 p s e0 Valid Hm InDrv0 HrunP0) as HrunS0.
          destruct Hcov as [w1 [pos1 [bi1 [InW1 [Hp1 [Hwt1 Hc1]]]]]].
          destruct HcovE0 as [w0 [pos0 [bi0 [InW0 [Hp0 [Hwt0 Hc0]]]]]].
          pose proof (runDriver_writeTarget_in_writeLane d clocks h drv s eff Valid InDrv HrunS
            w1 sym pos1 bi1 bit InW1 Hwt1 Hc1) as Hwl1.
          pose proof (runDriver_writeTarget_in_writeLane d clocks h drv0 s e0 Valid InDrv0 HrunS0
            w0 sym pos0 bi0 bit InW0 Hwt0 Hc0) as Hwl0.
          rewrite Hp1 in Hwl1. rewrite Hp0 in Hwl0.
          assert (HeqDrv : drv0 = drv).
          { destruct (LocatedDriver_eq_dec drv0 drv) as [Heq|Hne]; [exact Heq|].
            exfalso. exact (comb_drivers_write_disjoint d clocks drv0 drv Valid Huniq InDrv0 InDrv Hne q sym bit Hwl0 Hwl1). }
          subst drv0.
          assert (HeqE0 : e0 = eff) by congruence. subst e0.
          destruct (applyEffect_vs_applyEffectEvent d W eff cur s nxt s' q sym bit
            SfC SkC Fit Decl WtfDrv He0 Hs') as [[[b' [ObN ObS'']] _] | [_ [_ Hnc]]].
          + congruence.
          + exfalso. apply Hnc. exists w1, pos1, bi1. auto. }
      apply (Hpreserve es2 m2 (fun x Hx => ltac:(rewrite HeqEs; apply in_or_app; right; now right))
        SfitM2 SkM2S ObM2 Hm2').
    - split; [intro Hc; contradiction | intros _; exact EqS]. }
  exists s'. split; [exact Hs' | split; [exact Hbits|]].
  (* StateMatches d p s' *)
  apply (stateMatches_of_snapEnvFits_refines d p s' W Fit' Decl'
    (sameSkeleton_trans _ _ _ SkPS (applyEffectEvent_skeleton d s eff s' Hs')) SfitP).
  intros q key bit b ObsP.
  pose proof (Hbits q (symbolOfKey key) bit) as [HcovCase HncovCase].
  rewrite symbolOfKey_inverse in HcovCase, HncovCase.
  destruct (applyEffect_self_cases d W eff m1 s m2 q (symbolOfKey key) bit SfitM1 SkM1S Fit WtfDrv Hm2)
    as [[_ Hcov] | [_ Hncov]].
  - destruct (HcovCase Hcov) as [b' [ObNext ObS']].
    pose proof (HrefP q key bit b ObsP) as ObNext2.
    congruence.
  - rewrite (HncovCase Hncov).
    exact (stateMatches_refines d p s Hm q key bit b ObsP).
Qed.

Lemma comb_round_step d clocks h c p p_next pending :
  StaticValid d ->
  uniqueInputTargets d = true ->
  SchedulerInv d clocks h c ->
  (forall ev, In ev (cfg_active c) -> exists drv, ev = EvComb drv) ->
  cfg_nba c = [] ->
  StateMatches d p (cfg_store c) ->
  round d clocks emptyComb h p = Done (p_next, pending) ->
  exists c',
    ExecSteps d clocks h c c' /\
    SchedulerInv d clocks h c' /\
    (forall ev, In ev (cfg_active c') -> exists drv, ev = EvComb drv) /\
    cfg_nba c' = [] /\
    StateMatches d p_next (cfg_store c').
Proof.
  intros Valid Huniq Inv Hcomb Hnba Hm Hround.
  pose proof (proj1 Valid) as W.
  pose proof (finishRound_successful_merge _ _ _ _ _ Hround) as Hmerge.
  set (all_drvs := enumerateDrivers d clocks (fun _ => false)) in *.
  set (rs := map (fun d0 => runDriver d clocks emptyComb h d0 p) all_drvs) in Hmerge |- *.
  set (es_canon := canonicalEffects (effects rs)) in *.
  destruct (mergeEffects_obs_eq_mid d p (effects rs) p_next Hmerge)
    as [mid [HappMid [HrefP [HobsEq [SkPP' _]]]]].
  fold es_canon in HappMid.
  (* Iterate over drvs (a sublist of all_drvs), executing StepCombDone when ready & active *)
  assert (Hloop : forall drvs c_in,
    (forall drv, In drv drvs -> In drv all_drvs) ->
    SchedulerInv d clocks h c_in ->
    (forall ev, In ev (cfg_active c_in) -> exists drv, ev = EvComb drv) ->
    cfg_nba c_in = [] ->
    StateMatches d p (cfg_store c_in) ->
    exists c_out,
      ExecSteps d clocks h c_in c_out /\
      SchedulerInv d clocks h c_out /\
      (forall ev, In ev (cfg_active c_out) -> exists drv, ev = EvComb drv) /\
      cfg_nba c_out = [] /\
      StateMatches d p (cfg_store c_out) /\
      (forall q sym bit b,
        laneObservation p_next q (symbolKey sym) bit = Some b ->
        laneObservation (fullOf (cfg_store c_in)) q (symbolKey sym) bit = Some b ->
        laneObservation (fullOf (cfg_store c_out)) q (symbolKey sym) bit = Some b) /\
      (forall drv eff q sym bit,
        In drv drvs ->
        runDriver d clocks emptyComb h drv p = Done eff ->
        EffectCoversBit d eff q sym bit ->
        exists b,
          laneObservation p_next q (symbolKey sym) bit = Some b /\
          laneObservation (fullOf (cfg_store c_out)) q (symbolKey sym) bit = Some b)).
  { induction drvs as [|drv rest IH]; intros c_in Hsub InvIn HcIn HnIn HmIn.
    - exists c_in.
      split; [apply execSteps_refl|].
      split; [exact InvIn|].
      split; [exact HcIn|].
      split; [exact HnIn|].
      split; [exact HmIn|].
      split; [intros ? ? ? ? ? H; exact H | intros ? ? ? ? ? []].
    - assert (InDrv : In drv all_drvs) by (apply Hsub; now left).
      destruct (runDriver d clocks emptyComb h drv p) as [eff| | | |] eqn:HrunP.
      + (* drv is ready on p with Done eff *)
        destruct (effect_in_round_agrees_with_next d clocks h p (cfg_store c_in) p_next pending drv eff
          Valid Huniq (proj1 InvIn) (proj1 (proj2 InvIn)) HmIn Hround InDrv HrunP)
          as [s' [Hs' [Hbits Hm']]].
        pose proof (inline_driver_growth_stateMatches d clocks h drv p (cfg_store c_in) eff
          Valid HmIn InDrv HrunP) as HrunS.
        (* Case split on whether EvComb drv is in cfg_active c_in *)
        assert (HdecAct : In (EvComb drv) (cfg_active c_in) \/ ~ In (EvComb drv) (cfg_active c_in)).
        { clear -HcIn.
          induction (cfg_active c_in) as [|ev tl IHq]; [right; intros []|].
          destruct (HcIn ev (or_introl eq_refl)) as [d0 ->].
          destruct (LocatedDriver_eq_dec d0 drv) as [->|Hne]; [left; now left|].
          destruct (IHq (fun x Hx => HcIn x (or_intror Hx))) as [Hin|Hni];
            [left; now right | right; intros [E|Hin]; [injection E; congruence | exact (Hni Hin)]]. }
        assert (Hstep1 : exists c_mid,
          ExecSteps d clocks h c_in c_mid /\
          SchedulerInv d clocks h c_mid /\
          (forall ev, In ev (cfg_active c_mid) -> exists d0, ev = EvComb d0) /\
          cfg_nba c_mid = [] /\
          StateMatches d p (cfg_store c_mid) /\
          (forall q sym bit b,
            laneObservation p_next q (symbolKey sym) bit = Some b ->
            laneObservation (fullOf (cfg_store c_in)) q (symbolKey sym) bit = Some b ->
            laneObservation (fullOf (cfg_store c_mid)) q (symbolKey sym) bit = Some b) /\
          (forall q sym bit,
            EffectCoversBit d eff q sym bit ->
            exists b,
              laneObservation p_next q (symbolKey sym) bit = Some b /\
              laneObservation (fullOf (cfg_store c_mid)) q (symbolKey sym) bit = Some b)).
        { destruct HdecAct as [HinAct | HniAct].
          - destruct (in_split_list (EvComb drv) (cfg_active c_in) HinAct) as [l1 [l2 HeqAct]].
            set (c_mid := mkEventConfig s' ((l1 ++ l2) ++ map EvComb (triggeredComb d clocks (cfg_store c_in) s'))
                                        [] (removeDriver drv (cfg_faults c_in))).
            assert (Hst : ExecStep d clocks h c_in c_mid).
            { destruct c_in as [s_in act_in nba_in flt_in]. cbn [cfg_store cfg_active cfg_nba cfg_faults] in *.
              subst act_in nba_in.
              exact (StepCombDone d clocks h s_in l1 l2 drv [] flt_in eff s' HrunS Hs'). }
            destruct (execStep_comb_only_step d clocks h c_in c_mid HcIn HnIn Hst) as [HcMid [HnMid _]].
            exists c_mid.
            split; [exact (execSteps_step d clocks h c_in c_mid Hst)|].
            split; [exact (schedulerInv_step d clocks h c_in c_mid Valid Huniq InvIn Hst)|].
            split; [exact HcMid|].
            split; [exact HnMid|].
            split; [exact Hm'|].
            split.
            + intros q sym bit b ObNext ObIn. unfold c_mid. cbn [cfg_store].
              destruct (Hbits q sym bit) as [HcovCase HncovCase].
              (* Either eff covers (q, sym, bit) or not *)
              assert (HdecCov : EffectCoversBit d eff q sym bit \/ ~ EffectCoversBit d eff q sym bit).
              { (* Decide via applyEffect_self_cases using the run in round *)
                destruct (in_split_list eff es_canon
                  (Permutation_in eff (canonicalEffects_permutation (effects rs))
                    (proj2 (in_effects_map_runDriver d clocks h p all_drvs eff)
                      (ex_intro _ drv (conj InDrv HrunP))))) as [es1 [es2 HeqEs]].
                pose proof HappMid as Hm0. rewrite HeqEs, concat_app in Hm0. cbn [concat] in Hm0.
                apply applyEffect_app in Hm0 as [m1 [Hm1 Hm1']].
                apply applyEffect_app in Hm1' as [m2 [Hm2 _]].
                assert (SfitM1 : SnapEnvFits d m1).
                { apply (applyEffect_preserves_snapEnvFits d (concat es1) p m1 (snapEnvFits_of_stateMatches d p _ HmIn)); [|exact Hm1].
                  intros w o InW Po. apply in_concat in InW as [e0 [InE0 InW]].
                  exact (round_effects_writeTargetsFit d clocks h p _ p_next pending Valid HmIn Hround e0 w o
                    ltac:(change (In e0 es_canon); rewrite HeqEs; apply in_or_app; now left) InW Po). }
                assert (SkM1 : sameSkeleton (treeData m1) (cfg_store c_in))
                  by (eapply sameSkeleton_trans; [intro p0; symmetry; exact (applyEffect_skeleton d p _ m1 Hm1 p0) | exact (proj1 (proj2 HmIn))]).
                destruct (applyEffect_self_cases d W eff m1 (cfg_store c_in) m2 q sym bit SfitM1 SkM1 (proj1 InvIn)
                  (runDriver_writeTargetsFit d clocks h drv (cfg_store c_in) eff Valid InDrv HrunS) Hm2)
                  as [[_ Hc] | [_ Hnc]]; [left; exact Hc | right; exact Hnc]. }
              destruct HdecCov as [Hcov | Hncov].
              * destruct (HcovCase Hcov) as [b' [ObN' ObS']]. congruence.
              * rewrite (HncovCase Hncov). exact ObIn.
            + intros q sym bit Hcov. unfold c_mid. cbn [cfg_store]. exact (proj1 (Hbits q sym bit) Hcov).
          - (* drv is NOT in cfg_active c_in -> cannot be in cfg_faults -> DriverConsistent! *)
            assert (HniFlt : ~ In drv (cfg_faults c_in)).
            { intro HinF.
              destruct InvIn as (_ & _ & _ & _ & _ & _ & _ & _ & Hflt).
              pose proof (Hflt drv HinF HniAct) as Huns.
              rewrite HrunS in Huns. exact Huns. }
            assert (HconsDrv : DriverConsistent d clocks h (cfg_store c_in) drv).
            { destruct InvIn as (_ & _ & _ & _ & _ & _ & _ & Hcons & _).
              exact (Hcons drv InDrv HniAct HniFlt). }
            destruct HconsDrv as [eff0 [s0' [Hrun0 [Happ0 Heq0]]]].
            assert (eff0 = eff) by congruence. subst eff0.
            assert (s0' = s') by congruence. subst s0'.
            exists c_in.
            split; [apply execSteps_refl|].
            split; [exact InvIn|].
            split; [exact HcIn|].
            split; [exact HnIn|].
            split; [exact HmIn|].
            split; [intros ? ? ? ? ? H; exact H|].
            intros q sym bit Hcov.
            destruct (proj1 (Hbits q sym bit) Hcov) as [b [ObN ObS']].
            exists b. split; [exact ObN|].
            rewrite (eventStateEq_same_obs (cfg_store c_in) s' q sym bit Heq0). exact ObS'. }
        destruct Hstep1 as [c_mid [Hst1 [InvMid [HcMid [HnMid [HmMid [Hkeep1 Hcov1]]]]]]].
        destruct (IH c_mid (fun x Hx => Hsub x (or_intror Hx)) InvMid HcMid HnMid HmMid)
          as [c_out [Hst2 [InvOut [HcOut [HnOut [HmOut [Hkeep2 Hcov2]]]]]]].
        exists c_out.
        split; [exact (execSteps_trans d clocks h c_in c_mid c_out Hst1 Hst2)|].
        split; [exact InvOut|].
        split; [exact HcOut|].
        split; [exact HnOut|].
        split; [exact HmOut|].
        split.
        -- intros q sym bit b ObN ObIn.
           exact (Hkeep2 q sym bit b ObN (Hkeep1 q sym bit b ObN ObIn)).
        -- intros d0 e0 q sym bit [<-|InR] Hrun0 Hcov0.
           ++ assert (e0 = eff) by congruence. subst e0.
              destruct (Hcov1 q sym bit Hcov0) as [b [ObN ObM]].
              exists b. split; [exact ObN | exact (Hkeep2 q sym bit b ObN ObM)].
           ++ exact (Hcov2 d0 e0 q sym bit InR Hrun0 Hcov0).
      + (* Not Done on p: skip drv *)
        destruct (IH c_in (fun x Hx => Hsub x (or_intror Hx)) InvIn HcIn HnIn HmIn)
          as [c_out [Hst2 [InvOut [HcOut [HnOut [HmOut [Hkeep2 Hcov2]]]]]]].
        exists c_out.
        split; [exact Hst2 | split; [exact InvOut | split; [exact HcOut | split; [exact HnOut | split; [exact HmOut | split; [exact Hkeep2|]]]]]].
        intros d0 e0 q sym bit [<-|InR] Hrun0 Hcov0; [congruence | exact (Hcov2 d0 e0 q sym bit InR Hrun0 Hcov0)].
      + destruct (IH c_in (fun x Hx => Hsub x (or_intror Hx)) InvIn HcIn HnIn HmIn)
          as [c_out [Hst2 [InvOut [HcOut [HnOut [HmOut [Hkeep2 Hcov2]]]]]]].
        exists c_out.
        split; [exact Hst2 | split; [exact InvOut | split; [exact HcOut | split; [exact HnOut | split; [exact HmOut | split; [exact Hkeep2|]]]]]].
        intros d0 e0 q sym bit [<-|InR] Hrun0 Hcov0; [congruence | exact (Hcov2 d0 e0 q sym bit InR Hrun0 Hcov0)].
      + destruct (IH c_in (fun x Hx => Hsub x (or_intror Hx)) InvIn HcIn HnIn HmIn)
          as [c_out [Hst2 [InvOut [HcOut [HnOut [HmOut [Hkeep2 Hcov2]]]]]]].
        exists c_out.
        split; [exact Hst2 | split; [exact InvOut | split; [exact HcOut | split; [exact HnOut | split; [exact HmOut | split; [exact Hkeep2|]]]]]].
        intros d0 e0 q sym bit [<-|InR] Hrun0 Hcov0; [congruence | exact (Hcov2 d0 e0 q sym bit InR Hrun0 Hcov0)].
      + destruct (IH c_in (fun x Hx => Hsub x (or_intror Hx)) InvIn HcIn HnIn HmIn)
          as [c_out [Hst2 [InvOut [HcOut [HnOut [HmOut [Hkeep2 Hcov2]]]]]]].
        exists c_out.
        split; [exact Hst2 | split; [exact InvOut | split; [exact HcOut | split; [exact HnOut | split; [exact HmOut | split; [exact Hkeep2|]]]]]].
        intros d0 e0 q sym bit [<-|InR] Hrun0 Hcov0; [congruence | exact (Hcov2 d0 e0 q sym bit InR Hrun0 Hcov0)]. }
  destruct (Hloop all_drvs c (fun _ H => H) Inv Hcomb Hnba Hm)
    as [c_out [Hsteps [InvOut [HcOut [HnOut [HmOut [_ HcovAll]]]]]]].
  exists c_out.
  split; [exact Hsteps | split; [exact InvOut | split; [exact HcOut | split; [exact HnOut|]]]].
  (* Prove StateMatches d p_next (cfg_store c_out) *)
  assert (SfitP : SnapEnvFits d p) by exact (snapEnvFits_of_stateMatches d p _ Hm).
  assert (SfitNext : SnapEnvFits d p_next).
  { destruct (mergeEffects_obs_eq_mid d p (effects rs) p_next Hmerge)
      as [mid0 [HappMid0 [_ [_ [_ [-> | ->]]]]]]; [|exact SfitP].
    apply (applyEffect_preserves_snapEnvFits d (concat es_canon) p mid0 SfitP); [|exact HappMid0].
    intros w owner InW Po. apply in_concat in InW as [eff [InE InW]].
    exact (round_effects_writeTargetsFit d clocks h p (cfg_store c) mid0 pending Valid Hm Hround
      eff w owner InE InW Po). }
  assert (SkNext : sameSkeleton (treeData p_next) (cfg_store c_out)).
  { eapply sameSkeleton_trans; [intro q; symmetry; exact (SkPP' q) | exact (proj1 (proj2 HmOut))]. }
  apply (stateMatches_of_snapEnvFits_refines d p_next (cfg_store c_out) W
    (proj1 InvOut) (proj1 (proj2 InvOut)) SkNext SfitNext).
  intros q key bit b ObNext.
  pose proof ObNext as ObMid. rewrite (HobsEq q key bit) in ObMid.
  assert (WtfConcat : forall w owner, In w (concat es_canon) -> PathOwner d (write_path w) owner ->
    WriteTargetsFit d owner (write_address w) (write_value w)).
  { intros w owner InW Po. apply in_concat in InW as [eff [InE InW]].
    exact (round_effects_writeTargetsFit d clocks h p (cfg_store c) p_next pending Valid Hm Hround
      eff w owner InE InW Po). }
  destruct (applyEffect_self_cases d W (concat es_canon) p (cfg_store c) mid q (symbolOfKey key) bit
    SfitP (proj1 (proj2 Hm)) (proj1 Inv) WtfConcat HappMid)
    as [[_ [w [pos [bi [InW [Hp [Hwt Hc]]]]]]] | [EqP _]].
  - apply in_concat in InW as [eff [InE InW]].
    apply (Permutation_in eff (Permutation_sym (canonicalEffects_permutation _))) in InE.
    apply in_effects_map_runDriver in InE as [drv [InDrv HrunP]].
    destruct (HcovAll drv eff q (symbolOfKey key) bit InDrv HrunP
      (ex_intro _ w (ex_intro _ pos (ex_intro _ bi (conj InW (conj Hp (conj Hwt Hc)))))))
      as [b' [ObN' ObOut]].
    rewrite symbolOfKey_inverse in ObN', ObOut. congruence.
  - rewrite symbolOfKey_inverse in EqP.
    assert (ObP : laneObservation p q key bit = Some b) by congruence.
    exact (stateMatches_refines d p (cfg_store c_out) HmOut q key bit b ObP).
Qed.

Theorem comb_drain_from_reachable d clocks h start p c :
  StaticValid d ->
  uniqueInputTargets d = true ->
  SchedulerInv d clocks h c ->
  (forall ev, In ev (cfg_active c) -> exists drv, ev = EvComb drv) ->
  cfg_nba c = [] ->
  StateMatches d start (cfg_store c) ->
  Reachable (round d clocks emptyComb h) start p ->
  exists c',
    ExecSteps d clocks h c c' /\
    SchedulerInv d clocks h c' /\
    (forall ev, In ev (cfg_active c') -> exists drv, ev = EvComb drv) /\
    cfg_nba c' = [] /\
    StateMatches d p (cfg_store c').
Proof.
  intros Valid Huniq Inv Hcomb Hnba Hm Hreach.
  induction Hreach as [ | before after pending Hreach IH Hround].
  - exists c.
    split; [apply execSteps_refl | split; [exact Inv | split; [exact Hcomb | split; [exact Hnba | exact Hm]]]].
  - destruct IH as [c1 [Hst1 [Inv1 [Hc1 [Hn1 Hm1]]]]].
    destruct (comb_round_step d clocks h c1 before after pending Valid Huniq Inv1 Hc1 Hn1 Hm1 Hround)
      as [c2 [Hst2 [Inv2 [Hc2 [Hn2 Hm2]]]]].
    exists c2.
    split; [exact (execSteps_trans d clocks h c c1 c2 Hst1 Hst2) | split; [exact Inv2 | split; [exact Hc2 | split; [exact Hn2 | exact Hm2]]]].
Qed.

Lemma comb_drain_at_fixed_point d clocks h start settled c :
  StaticValid d ->
  uniqueInputTargets d = true ->
  SchedulerInv d clocks h c ->
  (forall ev, In ev (cfg_active c) -> exists drv, ev = EvComb drv) ->
  cfg_nba c = [] ->
  StateMatches d settled (cfg_store c) ->
  Complete d clocks emptyComb h start settled ->
  exists s_final,
    ExecTimeSlot d clocks h c (mkEventConfig s_final [] [] []) /\
    StateMatches d settled s_final /\
    AllCombConsistent d clocks h s_final.
Proof.
  intros Valid Huniq Inv Hcomb Hnba Hm Hcomp.
  pose proof Hcomp as Hcomp'.
  destruct Hcomp as [_ [Hfixed _]].
  (* Drain cfg_active by induction on its list structure *)
  remember (cfg_active c) as q eqn:Hq.
  revert c Hq Inv Hcomb Hnba Hm.
  induction q as [|ev rest IH]; intros c Hq Inv Hcomb Hnba Hm.
  - (* cfg_active c = [] -> cfg_faults c must be []! *)
    assert (Hflts : cfg_faults c = []).
    { destruct (cfg_faults c) as [|drv flts] eqn:Hf; [reflexivity|].
      exfalso.
      destruct Inv as (_ & _ & _ & _ & _ & _ & Hfm & _ & Hfl).
      assert (InF : In drv (cfg_faults c)) by (rewrite Hf; now left).
      pose proof (Hfm drv InF) as InDrv.
      pose proof (Hfl drv InF ltac:(rewrite <- Hq; intros [])) as Huns.
      destruct (complete_all_drivers d clocks emptyComb h start settled Hcomp' drv InDrv)
        as [eff HrunP].
      pose proof (inline_driver_growth_stateMatches d clocks h drv settled (cfg_store c) eff
        Valid Hm InDrv HrunP) as HrunS.
      rewrite HrunS in Huns. exact Huns. }
    destruct c as [s_final act_c nba_c flt_c]. cbn [cfg_store cfg_active cfg_nba cfg_faults] in *.
    subst act_c nba_c flt_c.
    exists s_final.
    split; [split; [apply execSteps_refl | exact (conj eq_refl (conj eq_refl eq_refl))]|].
    split; [exact Hm|].
    exact (schedulerInv_quiescent_consistent d clocks h (mkEventConfig s_final [] [] []) Inv
        (conj eq_refl (conj eq_refl eq_refl))).
  - (* ev :: rest *)
    destruct (Hcomb ev (or_introl eq_refl)) as [drv ->].
    assert (InDrv : In drv (enumerateDrivers d clocks (fun _ => false))).
    { destruct Inv as (_ & _ & HcAct & _). apply HcAct. rewrite <- Hq; now left. }
    destruct (complete_all_drivers d clocks emptyComb h start settled Hcomp' drv InDrv)
      as [eff HrunP].
    pose proof (inline_driver_growth_stateMatches d clocks h drv settled (cfg_store c) eff
      Valid Hm InDrv HrunP) as HrunS.
    destruct (effect_in_round_agrees_with_next d clocks h settled (cfg_store c) settled false drv eff
      Valid Huniq (proj1 Inv) (proj1 (proj2 Inv)) Hm Hfixed InDrv HrunP)
      as [s' [Hs' [Hbits Hm']]].
    (* Show no lane changed between cfg_store c and s', so triggeredComb = []! *)
    assert (HnoCh : forall path sym bit, ~ ChangedLane (cfg_store c) s' path sym bit).
    { intros path sym bit Hch. apply Hch.
      destruct (Hbits path sym bit) as [HcovCase HncovCase].
      (* Decide EffectCoversBit *)
      pose proof (finishRound_successful_merge _ _ _ _ _ Hfixed) as Hmerge.
      set (rs := map (fun d0 => runDriver d clocks emptyComb h d0 settled)
                     (enumerateDrivers d clocks (fun _ => false))) in Hmerge |- *.
      destruct (mergeEffects_obs_eq_mid d settled (effects rs) settled Hmerge) as [mid [HappMid _]].
      destruct (in_split_list eff (canonicalEffects (effects rs))
        (Permutation_in eff (canonicalEffects_permutation (effects rs))
          (proj2 (in_effects_map_runDriver d clocks h settled _ eff)
            (ex_intro _ drv (conj InDrv HrunP))))) as [es1 [es2 HeqEs]].
      rewrite HeqEs, concat_app in HappMid. cbn [concat] in HappMid.
      apply applyEffect_app in HappMid as [m1 [Hm1 Hm1']].
      apply applyEffect_app in Hm1' as [m2 [Hm2 _]].
      assert (SfitM1 : SnapEnvFits d m1).
      { apply (applyEffect_preserves_snapEnvFits d (concat es1) settled m1
          (snapEnvFits_of_stateMatches d settled _ Hm)); [|exact Hm1].
        intros w o InW Po. apply in_concat in InW as [e0 [InE0 InW]].
        exact (round_effects_writeTargetsFit d clocks h settled _ settled false Valid Hm Hfixed e0 w o
          ltac:(change (In e0 (canonicalEffects (effects rs))); rewrite HeqEs; apply in_or_app; now left) InW Po). }
      assert (SkM1 : sameSkeleton (treeData m1) (cfg_store c))
        by (eapply sameSkeleton_trans; [intro p0; symmetry; exact (applyEffect_skeleton d settled _ m1 Hm1 p0) | exact (proj1 (proj2 Hm))]).
      destruct (applyEffect_self_cases d (proj1 Valid) eff m1 (cfg_store c) m2 path sym bit SfitM1 SkM1 (proj1 Inv)
        (runDriver_writeTargetsFit d clocks h drv (cfg_store c) eff Valid InDrv HrunS) Hm2)
        as [[_ Hcov] | [_ Hncov]].
      - destruct (HcovCase Hcov) as [b [ObSet ObS']].
        pose proof (stateMatches_refines d settled (cfg_store c) Hm path (symbolKey sym) bit b ObSet) as ObS.
        congruence.
      - symmetry. exact (HncovCase Hncov). }
    pose proof (triggeredComb_nil_of_no_change d clocks (cfg_store c) s' HnoCh) as HtrigNil.
    set (c_nxt := mkEventConfig s' rest [] (removeDriver drv (cfg_faults c))).
    assert (Hst : ExecStep d clocks h c c_nxt).
    { destruct c as [s_c act_c nba_c flt_c]. unfold c_nxt. cbn [cfg_store cfg_active cfg_nba cfg_faults] in *.
      subst act_c nba_c.
      change (EvComb drv :: rest) with ([] ++ EvComb drv :: rest).
      replace rest with (([] ++ rest) ++ map EvComb (triggeredComb d clocks s_c s')) at 2
        by (rewrite HtrigNil, app_nil_r; reflexivity).
      exact (StepCombDone d clocks h s_c [] rest drv [] flt_c eff s' HrunS Hs'). }
    pose proof (schedulerInv_step d clocks h c c_nxt Valid Huniq Inv Hst) as InvNxt.
    assert (HcNxt : forall ev0, In ev0 (cfg_active c_nxt) -> exists d0, ev0 = EvComb d0).
    { intros ev0 Hin. apply Hcomb. now right. }
    destruct (IH c_nxt eq_refl InvNxt HcNxt eq_refl Hm') as [s_final [[HstRest HqFin] [HmFin HconsFin]]].
    exists s_final.
    split; [split; [exact (execSteps_trans d clocks h c c_nxt (mkEventConfig s_final [] [] [])
      (execSteps_step d clocks h c c_nxt Hst) HstRest) | exact HqFin]|].
    exact (conj HmFin HconsFin).
Qed.

Theorem comb_drain_from_complete d clocks h start settled c :
  StaticValid d ->
  uniqueInputTargets d = true ->
  SchedulerInv d clocks h c ->
  (forall ev, In ev (cfg_active c) -> exists drv, ev = EvComb drv) ->
  cfg_nba c = [] ->
  StateMatches d start (cfg_store c) ->
  Complete d clocks emptyComb h start settled ->
  exists s_final,
    ExecTimeSlot d clocks h c (mkEventConfig s_final [] [] []) /\
    StateMatches d settled s_final /\
    AllCombConsistent d clocks h s_final.
Proof.
  intros Valid Huniq Inv Hcomb Hnba Hm Hcomp.
  destruct (comb_drain_from_reachable d clocks h start settled c Valid Huniq Inv Hcomb Hnba Hm (proj1 Hcomp))
    as [c1 [Hst1 [Inv1 [Hc1 [Hn1 Hm1]]]]].
  destruct (comb_drain_at_fixed_point d clocks h start settled c1 Valid Huniq Inv1 Hc1 Hn1 Hm1 Hcomp)
    as [s_final [[Hst2 Hq2] [Hm2 Hcons2]]].
  exists s_final.
  split; [split; [exact (execSteps_trans d clocks h c c1 (mkEventConfig s_final [] [] []) Hst1 Hst2) | exact Hq2]|].
  exact (conj Hm2 Hcons2).
Qed.

(* ========================================================================= *)
(* 4. Constructive Existence of TrsInit and TrsI                             *)
(* ========================================================================= *)

Lemma zeroInputs_find_spec d clocks k v :
  PositiveMap.find k (variables (zeroInputs d clocks)) = Some v ->
  exists s decl l,
    k = symbolKey s /\
    inputKeyb d clocks (rootInstance d) s = true /\
    table_lookup symbol_id_eq_dec s (symbol_table d) = Some decl /\
    shapeOf d (symbol_type decl) = Some l /\
    v = zeroValue l.
Proof.
  unfold zeroInputs. cbn [variables].
  induction (port_table d) as [|[pid p] rows IH]; cbn [fold_right snd]; intro H.
  - rewrite PositiveMap.gempty in H. discriminate.
  - destruct (inputKeyb d clocks (rootInstance d) (port_internal p)) eqn:Hik; [|exact (IH H)].
    destruct (table_lookup symbol_id_eq_dec (port_internal p) (symbol_table d)) as [decl|] eqn:Td; [|exact (IH H)].
    destruct (shapeOf d (symbol_type decl)) as [l|] eqn:Sh; [|exact (IH H)].
    destruct (Pos.eq_dec k (symbolKey (port_internal p))) as [->|Hne].
    + rewrite PositiveMap.gss in H. injection H as <-.
      exists (port_internal p), decl, l. auto.
    + rewrite PositiveMap.gso in H by exact Hne. exact (IH H).
Qed.

Lemma initEventState_inputsMatch_zeroInputs d clocks r0 s0 :
  StaticValid d ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  initEventState d r0 = Done s0 ->
  InputsMatch d clocks s0 (zeroInputs d clocks).
Proof.
  intros Valid [_ Hfk] Hinit k v Fk.
  destruct (zeroInputs_find_spec d clocks k v Fk) as [s [decl [l [-> [Hik [Td [Sh ->]]]]]]].
  destruct (initEventTree_spec d (rootInstance d) r0 s0 Hinit) as [_ [_ [Hvars _]]].
  rewrite Hvars, overlayValues_find.
  (* Show k is absent from r0 *)
  assert (HnoneR0 : PositiveMap.find (symbolKey s) (variables r0) = None).
  { destruct (PositiveMap.find (symbolKey s) (variables r0)) as [vr|] eqn:Fr0; [|reflexivity].
    exfalso.
    inversion Hfk as [? B | _ Hloc _]; subst; [discriminate|].
    destruct (Hloc (symbolKey s) vr Fr0) as [Hmk _].
    rewrite symbolOfKey_symbolKey in Hmk.
    unfold maskedFlopsKeyb, flopsKeybIndexed in Hmk. rewrite symbolMap_lookup, Td in Hmk.
    unfold inputKeyb in Hik. rewrite Td in Hik.
    repeat (apply andb_true_iff in Hik as [Hik ?]).
    destruct (symbol_owner decl), (value_role decl); try discriminate.
    destruct (symbol_lifetime decl); cbn in Hmk; rewrite ?Bool.andb_false_r in Hmk; discriminate. }
  rewrite HnoneR0.
  (* Show DeclaredStaticSymbol d (rootInstance d) s decl from WF d + inputKeyb *)
  assert (Hds : DeclaredStaticSymbol d (rootInstance d) s decl).
  { pose proof (proj1 Valid) as W.
    unfold inputKeyb in Hik. rewrite Td in Hik.
    apply andb_true_iff in Hik as [_ Hrole].
    destruct (symbol_owner decl) as [j| | |] eqn:Hown; [|discriminate..].
    destruct (value_role decl) eqn:Hvr; try discriminate.
    apply sameInstance_exact in Hrole. subst j.
    assert (Hdecl : Declared d s decl).
    { destruct W as (_ & _ & _ & _ & _ & _ & Hdecls & _).
      rewrite Forall_forall in Hdecls.
      exact (Hdecls (s, decl) (table_lookup_in symbol_id_eq_dec s (symbol_table d) decl Td)). }
    destruct Hdecl as [_ [Hst _]]. unfold Storage in Hst. rewrite Hvr in Hst.
    destruct Hst as [Hsv Hlt].
    repeat split; try assumption.
    unfold slotOf. rewrite Hvr, Hown.
    destruct (instance_id_eq_dec (rootInstance d) (rootInstance d)); [reflexivity | contradiction]. }
  exact (declaredZeroMap_complete d (rootInstance d) s decl l Hds Sh).
Qed.

Theorem trsInit_exists d clocks h n r0 settled :
  StaticValid d ->
  uniqueInputTargets d = true ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  maskedSettle d clocks emptyImports n h (zeroInputs d clocks) r0 = Done settled ->
  exists s0,
    TrsInit d clocks h r0 s0 /\
    EventStateFit d s0 /\
    AllDeclaredPresent d s0 /\
    StateMatches d settled s0 /\
    AllCombConsistent d clocks h s0 /\
    FlopsMatch d s0 r0 /\
    InputsMatch d clocks s0 (zeroInputs d clocks).
Proof.
  intros Valid Huniq FlopsFit0 Hsettle.
  destruct (maskedSettle_unpack d clocks n h (zeroInputs d clocks) r0 settled Hsettle)
    as [start [HinitM [_ [Hcomp [_ [_ Ifit]]]]]].
  destruct (initEventState_exists d r0 FlopsFit0) as [s_init Hinit].
  destruct (initEventState_sound d r0 s_init FlopsFit0 Hinit) as [Fit0 [Decl0 Fm0]].
  pose proof (initEventState_inputsMatch_zeroInputs d clocks r0 s_init Valid FlopsFit0 Hinit) as Im0.
  pose proof (stateMatches_initial d clocks (zeroInputs d clocks) r0 start s_init
    (proj1 Valid) HinitM Fit0 Fm0 Im0) as Hm0.
  set (c0 := mkEventConfig s_init (map EvComb (enumerateDrivers d clocks (fun _ => false))) [] []).
  pose proof (schedulerInv_init d clocks h s_init Fit0 Decl0) as Inv0.
  assert (Hc0 : forall ev, In ev (cfg_active c0) -> exists drv, ev = EvComb drv).
  { intros ev Hin. apply in_map_iff in Hin as [drv [<- _]]. eauto. }
  destruct (comb_drain_from_complete d clocks h start settled c0 Valid Huniq Inv0 Hc0 eq_refl Hm0 Hcomp)
    as [s_final [[Hsteps Hq] [HmFin HconsFin]]].
  pose proof (schedulerInv_steps d clocks h c0 (mkEventConfig s_final [] [] []) Valid Huniq Inv0 Hsteps) as InvFin.
  pose proof (execSteps_comb_only_preserves_flopsMatch d clocks h r0 c0 (mkEventConfig s_final [] [] [])
    Valid Huniq Inv0 Hc0 eq_refl Fm0 Hsteps) as FmFin.
  pose proof (execSteps_preserves_inputsMatch d clocks h (zeroInputs d clocks) c0 (mkEventConfig s_final [] [] [])
    Valid Huniq Ifit Inv0 Im0 Hsteps) as ImFin.
  exists s_final.
  split; [exists s_init, (mkEventConfig s_final [] [] []); exact (conj Hinit (conj (conj Hsteps Hq) eq_refl))|].
  split; [exact (proj1 InvFin)|].
  split; [exact (proj1 (proj2 InvFin))|].
  split; [exact HmFin|].
  split; [exact HconsFin|].
  exact (conj FmFin ImFin).
Qed.

Theorem trsInitAt_exists d clocks h n i0 r0 settled :
  StaticValid d ->
  uniqueInputTargets d = true ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  maskedSettle d clocks emptyImports n h i0 r0 = Done settled ->
  exists s_init,
    TrsInitAt d clocks h i0 r0 s_init /\
    EventStateFit d s_init /\
    AllDeclaredPresent d s_init /\
    StateMatches d settled s_init /\
    AllCombConsistent d clocks h s_init /\
    FlopsMatch d s_init r0 /\
    InputsMatch d clocks s_init i0.
Proof.
  intros Valid Huniq FlopsFit0 Hsettle.
  destruct (maskedSettle_unpack d clocks n h i0 r0 settled Hsettle)
    as [start [HinitM [_ [Hcomp [Iok [Noc Ifit]]]]]].
  destruct (initEventStateAt_exists d clocks i0 r0 FlopsFit0 Iok Noc) as [s0 Hinit].
  destruct (initEventStateAt_sound d clocks i0 r0 s0 FlopsFit0 Hinit)
    as [Fit0 [Decl0 [Fm0 [Im0 _]]]].
  pose proof (stateMatches_initial d clocks i0 r0 start s0
    (proj1 Valid) HinitM Fit0 Fm0 Im0) as Hm0.
  set (c0 := mkEventConfig s0 (map EvComb (enumerateDrivers d clocks (fun _ => false))) [] []).
  pose proof (schedulerInv_init d clocks h s0 Fit0 Decl0) as Inv0.
  assert (Hc0 : forall ev, In ev (cfg_active c0) -> exists drv, ev = EvComb drv).
  { intros ev Hin. apply in_map_iff in Hin as [drv [<- _]]. eauto. }
  destruct (comb_drain_from_complete d clocks h start settled c0 Valid Huniq Inv0 Hc0 eq_refl Hm0 Hcomp)
    as [s_final [[Hsteps Hq] [HmFin HconsFin]]].
  pose proof (schedulerInv_steps d clocks h c0 (mkEventConfig s_final [] [] []) Valid Huniq Inv0 Hsteps) as InvFin.
  pose proof (execSteps_comb_only_preserves_flopsMatch d clocks h r0 c0 (mkEventConfig s_final [] [] [])
    Valid Huniq Inv0 Hc0 eq_refl Fm0 Hsteps) as FmFin.
  pose proof (execSteps_preserves_inputsMatch d clocks h i0 c0 (mkEventConfig s_final [] [] [])
    Valid Huniq Ifit Inv0 Im0 Hsteps) as ImFin.
  exists s_final.
  split; [exists s0, (mkEventConfig s_final [] [] []); exact (conj Hinit (conj (conj Hsteps Hq) eq_refl))|].
  split; [exact (proj1 InvFin)|].
  split; [exact (proj1 (proj2 InvFin))|].
  split; [exact HmFin|].
  split; [exact HconsFin|].
  exact (conj FmFin ImFin).
Qed.

Theorem trsI_exists d clocks h n ports s_prev i r0 settled o :
  StaticValid d ->
  uniqueInputTargets d = true ->
  EventStateFit d s_prev ->
  AllDeclaredPresent d s_prev ->
  FlopsMatch d s_prev r0 ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  AllCombConsistent d clocks h s_prev ->
  maskedSettle d clocks emptyImports n h i r0 = Done settled ->
  extractPartialOutputs ports settled = Done o ->
  exists s_mid,
    TrsI d clocks h i s_prev s_mid /\
    EventStateFit d s_mid /\
    AllDeclaredPresent d s_mid /\
    StateMatches d settled s_mid /\
    extractOutputs ports s_mid = Done o /\
    AllCombConsistent d clocks h s_mid /\
    FlopsMatch d s_mid r0 /\
    InputsMatch d clocks s_mid i.
Proof.
  intros Valid Huniq FitPrev DeclPrev FmPrev FlopsFit0 ConsPrev Hsettle Hout.
  destruct (maskedSettle_unpack d clocks n h i r0 settled Hsettle)
    as [start [HinitM [_ [Hcomp [Iok [Noc Ifit]]]]]].
  set (s0 := save s_prev (Build_Env (overlayValues (variables s_prev) (variables i))
                                    (PositiveMap.empty Value))).
  assert (Hwrite : writeRootInputs d clocks s_prev i = Done s0).
  { unfold writeRootInputs. rewrite Iok, Noc. reflexivity. }
  destruct (writeRootInputs_sound d clocks s_prev i s0 FitPrev Hwrite) as [Fit0 [Im0 _]].
  pose proof (writeRootInputs_preserves_allDeclared d clocks s_prev i s0 DeclPrev Hwrite) as Decl0.
  pose proof (writeRootInputs_preserves_flopsMatch d clocks s_prev i r0 s0 FlopsFit0 FmPrev Hwrite) as Fm0.
  pose proof (stateMatches_initial d clocks i r0 start s0 (proj1 Valid) HinitM Fit0 Fm0 Im0) as Hm0.
  set (c0 := mkEventConfig s0 (map EvComb (triggeredComb d clocks s_prev s0)) [] []).
  pose proof (schedulerInv_trsI_start d clocks h s_prev i s0 Valid FitPrev DeclPrev ConsPrev Hwrite) as Inv0.
  assert (Hc0 : forall ev, In ev (cfg_active c0) -> exists drv, ev = EvComb drv).
  { intros ev Hin. apply in_map_iff in Hin as [drv [<- _]]. eauto. }
  destruct (comb_drain_from_complete d clocks h start settled c0 Valid Huniq Inv0 Hc0 eq_refl Hm0 Hcomp)
    as [s_mid [[Hsteps Hq] [HmMid HconsMid]]].
  pose proof (schedulerInv_steps d clocks h c0 (mkEventConfig s_mid [] [] []) Valid Huniq Inv0 Hsteps) as InvMid.
  pose proof (execSteps_comb_only_preserves_flopsMatch d clocks h r0 c0 (mkEventConfig s_mid [] [] [])
    Valid Huniq Inv0 Hc0 eq_refl Fm0 Hsteps) as FmMid.
  pose proof (execSteps_preserves_inputsMatch d clocks h i c0 (mkEventConfig s_mid [] [] [])
    Valid Huniq Ifit Inv0 Im0 Hsteps) as ImMid.
  pose proof (extractOutputs_of_stateMatches d ports settled s_mid o HmMid Hout) as HoutMid.
  exists s_mid.
  split; [exists s0, (mkEventConfig s_mid [] [] []); exact (conj Hwrite (conj (conj Hsteps Hq) eq_refl))|].
  split; [exact (proj1 InvMid)|].
  split; [exact (proj1 (proj2 InvMid))|].
  split; [exact HmMid|].
  split; [exact HoutMid|].
  split; [exact HconsMid|].
  exact (conj FmMid ImMid).
Qed.

(* ========================================================================= *)
(* 5. Constructive Existence of TrsC                                         *)
(* ========================================================================= *)

Definition edgeEffectOf (d : TypedDesign) (h : nat) (settled : PartialHMap)
    (e : LocatedEdge) : Writes * Writes :=
  match partialNode (edge_path e) settled with
  | Done ep =>
      match isolatedEdge d h ep (edge_proc e) with
      | Done eff => eff
      | _ => ([], [])
      end
  | _ => ([], [])
  end.

Lemma edgeEffectOf_spec d h settled u e ep :
  edgeTree d emptyExternalUpdate (List.length (instance_table d)) h (rootInstance d) settled = Done u ->
  In e (enumerateEdges d) ->
  partialNode (edge_path e) settled = Done ep ->
  isolatedEdge d h ep (edge_proc e) = Done (edgeEffectOf d h settled e).
Proof.
  intros Htree HinE Hpn.
  destruct (edgeTree_isolatedEdge_done d h settled u Htree e HinE) as [ep0 [bs [ns [Hpn0 Hie]]]].
  assert (ep0 = ep) by congruence. subst ep0.
  unfold edgeEffectOf. rewrite Hpn, Hie. reflexivity.
Qed.

Lemma commitWrites_app d ws1 ws2 :
  forall e pe,
    commitWrites d e (ws1 ++ ws2) = Done pe <->
    exists mid, commitWrites d e ws1 = Done mid /\ commitWrites d mid ws2 = Done pe.
Proof.
  induction ws1 as [|[a v] rest IH]; intros e pe; cbn [app commitWrites].
  - split; [intro H; exists e; auto | intros [mid [[= <-] H]]; exact H].
  - split.
    + intro H. apply next_done in H as [m [St Hr]].
      apply IH in Hr as [mid [H1 H2]].
      exists mid. split; [rewrite St; exact H1 | exact H2].
    + intros [mid [H1 H2]]. apply next_done in H1 as [m [St Hr]].
      rewrite St. cbn [next]. apply IH. eauto.
Qed.

Lemma effectsDisjoint_in_footprint d effects eff :
  effectsDisjoint d effects = Done tt ->
  In eff effects ->
  exists fp, effectFootprint d eff = Done fp.
Proof.
  unfold effectsDisjoint. intros Hdisj Hin.
  assert (Hfail : failure (aggregate (map (effectFootprint d) effects)) = None).
  { destruct (failure (aggregate (map (effectFootprint d) effects))) as [e|]; [|reflexivity].
    destruct (failure (if allPairsApart (doneFootprints (map (effectFootprint d) effects))
                       then Done tt else Invalid)) as [e2|];
      cbn [joinFailure] in Hdisj;
      [destruct (joinError e e2) | destruct e]; discriminate. }
  assert (Hagg_in : forall (rs : list (Result PartialEnv)) r,
    failure (aggregate rs) = None -> In r rs ->
    exists fp, r = Done fp).
  { clear. induction rs as [|x rest IH]; intros r Hf Inr; [contradiction|].
    cbn [aggregate] in Hf.
    destruct x as [fp| | | |];
      destruct (aggregate rest) as [fps| | | |];
      cbn [failure joinFailure raiseError] in Hf; try discriminate.
    destruct Inr as [<-|Inr]; [eauto | exact (IH r eq_refl Inr)]. }
  exact (Hagg_in _ _ Hfail (in_map (effectFootprint d) _ _ Hin)).
Qed.

Lemma store_no_local_of_logCovered d spans a v e pe :
  LogCovered d spans [(a, v)] ->
  store d e a v = Done pe ->
  forall i,
    lookup (partialData pe) (LocalSlot i) = lookup (partialData e) (LocalSlot i) /\
    maskAt pe (LocalSlot i) = maskAt e (LocalSlot i).
Proof.
  intros Hcov Hst i.
  assert (HdepOne : forall e0 w e1,
    (forall bi, (startBit (region w) <= bi < bitLimit (region w))%Z ->
      ~ exists j, slot (leaf (region w)) = LocalSlot j) ->
    depositOne d e0 w = Done e1 ->
    lookup (partialData e1) (LocalSlot i) = lookup (partialData e0) (LocalSlot i) /\
    maskAt e1 (LocalSlot i) = maskAt e0 (LocalSlot i)).
  { intros e0 w e1 Hnl D.
    assert (Hne : slot (leaf (region w)) <> LocalSlot i).
    { intro Heq. apply (Hnl (startBit (region w)) ltac:(unfold bitLimit; lia)). eauto. }
    exact (depositOne_other d e0 w e1 (LocalSlot i) D Hne). }
  assert (Hdep : forall ws e0 e1,
    (forall w, In w ws ->
      forall bi, (startBit (region w) <= bi < bitLimit (region w))%Z ->
        ~ exists j, slot (leaf (region w)) = LocalSlot j) ->
    deposit d e0 ws = Done e1 ->
    lookup (partialData e1) (LocalSlot i) = lookup (partialData e0) (LocalSlot i) /\
    maskAt e1 (LocalSlot i) = maskAt e0 (LocalSlot i)).
  { induction ws as [|w rest IH]; intros e0 e1 Hnl D; cbn [deposit] in D; [injection D as <-; auto|].
    apply next_done in D as [mid [Dw Dr]].
    destruct (HdepOne e0 w mid (Hnl w (or_introl eq_refl)) Dw) as [L1 M1].
    destruct (IH mid e1 (fun u Hu => Hnl u (or_intror Hu)) Dr) as [L2 M2].
    split; congruence. }
  destruct a as [l k|l b u|l bs]; cbn [store] in Hst.
  - apply next_done in Hst as [x [_ [= <-]]].
    assert (Hne : k <> LocalSlot i).
    { intros ->.
      assert (Hpos : (0 < sizeOf l)%N).
      { clear. induction l as [p|r el IH]; cbn [sizeOf]; [unfold width; lia | unfold extent; nia]. }
      destruct (laneOffset_exists_for_bit l 0%N Hpos) as [pos [bi Hlo]].
      apply (logCovered_excludes_local d spans [(RootAt l (LocalSlot i), v)] Hcov
        (Build_LeafAddr (LocalSlot i) pos) bi i eq_refl).
      exists (RootAt l (LocalSlot i), v). split; [now left|].
      cbn [WriteTarget fst snd slot positions]. split; [reflexivity | exists (Z.of_N 0%N); exact Hlo]. }
    unfold bindFull. rewrite bindPartial_data, lookup_other, maskAt_bind_other by exact Hne. auto.
  - apply next_done in Hst as [ws [Hprep Hdep']].
    apply (Hdep ws e pe); [|exact Hdep'].
    intros w InW bi Hbi [j Hsl].
    apply (logCovered_excludes_local d spans [(Within l b u, v)] Hcov (leaf (region w)) bi j Hsl).
    exists (Within l b u, v). split; [now left|].
    cbn [WriteTarget fst snd]. exists ws, w. split; [exact Hprep | split; [exact InW | exact (conj eq_refl Hbi)]].
  - apply next_done in Hst as [ws [Hprep Hdep']].
    apply (Hdep ws e pe); [|exact Hdep'].
    intros w InW bi Hbi [j Hsl].
    apply (logCovered_excludes_local d spans [(Joined l bs, v)] Hcov (leaf (region w)) bi j Hsl).
    exists (Joined l bs, v). split; [now left|].
    cbn [WriteTarget fst snd]. exists ws, w. split; [exact Hprep | split; [exact InW | exact (conj eq_refl Hbi)]].
Qed.

Lemma commitWrites_no_local_of_logCovered d spans ws :
  forall e pe,
    LogCovered d spans ws ->
    commitWrites d e ws = Done pe ->
    forall i,
      lookup (partialData pe) (LocalSlot i) = lookup (partialData e) (LocalSlot i) /\
      maskAt pe (LocalSlot i) = maskAt e (LocalSlot i).
Proof.
  induction ws as [|[a v] rest IH]; intros e pe Hcov C i; cbn [commitWrites] in C.
  - injection C as <-. auto.
  - apply next_done in C as [mid [St Cr]].
    assert (Hcov1 : LogCovered d spans [(a, v)]).
    { intros la bi [w [[<-|[]] Hwt]]. exact (Hcov la bi (ex_intro _ (a, v) (conj (or_introl eq_refl) Hwt))). }
    assert (HcovR : LogCovered d spans rest).
    { intros la bi [w [Hin Hwt]]. exact (Hcov la bi (ex_intro _ w (conj (or_intror Hin) Hwt))). }
    destruct (store_no_local_of_logCovered d spans a v e mid Hcov1 St i) as [L1 M1].
    destruct (IH mid pe HcovR Cr i) as [L2 M2].
    split; congruence.
Qed.

Lemma edgeTree_edge_commits_exist d h settled u e s :
  StaticValid d ->
  edgeTree d emptyExternalUpdate (List.length (instance_table d)) h (rootInstance d) settled = Done u ->
  EventStateFit d s ->
  AllDeclaredPresent d s ->
  In e (enumerateEdges d) ->
  (exists s', applyWritesAtPath d (edge_path e) s (fst (edgeEffectOf d h settled e)) = Done s') /\
  (exists s', applyWritesAtPath d (edge_path e) s (snd (edgeEffectOf d h settled e)) = Done s').
Proof.
  intros Valid Htree Fit Decl HinE.
  pose proof (proj1 Valid) as W.
  destruct (enumerateEdges_props d e HinE) as [Po [_ [InProc _]]].
  destruct (edgeTree_descend_local d W (List.length (instance_table d)) h
    [] (rootInstance d) (edge_path e) (process_owner (edge_proc e)) settled settled u eq_refl Htree Po)
    as [sub [u_local [u_node [Hpn [Hloc _]]]]].
  cbn [app] in Hpn.
  pose proof (edgeEffectOf_spec d h settled u e (partialEnter sub) Htree HinE Hpn) as Hie.
  destruct (edgeEffectOf d h settled e) as [bs ns] eqn:Eeff. cbn [fst snd].
  destruct (isolatedEdge_writeTargetsFit d W (edge_proc_id e) h (edge_proc e) (edge_path e)
    (partialEnter sub) bs ns InProc Po Hie) as [WtfB WtfN].
  assert (HcovBoth : LogCovered d (bodyWrites d false (edge_proc e)) bs /\
                     LogCovered d (bodyWrites d false (edge_proc e)) ns).
  { unfold isolatedEdge in Hie. apply next_done in Hie as [[[aft bs0] ns0] [Hact [= -> ->]]].
    destruct (activation_checked_log_footprints d h (edge_proc e) (partialEnter sub) aft bs ns Hact)
      as [_ [CB CN]].
    split; [|exact CN].
    intros la bi Hwt. destruct (CB la bi Hwt) as [sp [InSp Sl]].
    exists sp. exact (conj (bodyWrites_blocking_incl_all d (edge_proc e) sp InSp) Sl). }
  destruct HcovBoth as [HcovB HcovN].
  (* Extract effectFootprint d (bs, ns) = Done fp from edgeLocal *)
  unfold edgeLocal, edgeLocalWith in Hloc.
  apply next_done in Hloc as [effects [Hagg Hloc]].
  apply next_done in Hloc as [after [Hrepl _]].
  unfold replayEffects in Hrepl.
  apply next_done in Hrepl as [[] [Hdisj _]].
  assert (HinEff : In (bs, ns) (canonicalEdgeEffects effects)).
  { apply (Permutation_in (bs, ns) (canonicalEdgeEffects_permutation effects)).
    apply aggregate_inv in Hagg.
    assert (InP : In (edge_proc e) (localEdges d (process_owner (edge_proc e)))).
    { unfold localEdges. apply in_map_iff.
      exists (edge_proc_id e, edge_proc e). split; [reflexivity|].
      apply filter_In.
      destruct (enumerateEdges_props d e HinE) as [_ [InRow _]].
      split; [exact InRow|]. cbn [snd]. unfold sameInstance.
      destruct (instance_id_eq_dec (process_owner (edge_proc e)) (process_owner (edge_proc e)));
        [reflexivity | contradiction]. }
    assert (InD : In (Done (bs, ns)) (map Done effects)).
    { rewrite <- Hagg, <- Hie. apply in_map. exact InP. }
    apply in_map_iff in InD as [x [Heq InX]]. injection Heq as ->. exact InX. }
  destruct (effectsDisjoint_in_footprint d (canonicalEdgeEffects effects) (bs, ns) Hdisj HinEff)
    as [fp Hfp].
  unfold effectFootprint in Hfp. cbn [fst snd] in Hfp.
  apply commitWrites_app in Hfp as [fp_b [Hcb Hcn]].
  set (e0 := mkPartialEnv emptyEnv (PositiveMap.empty N) (PositiveMap.empty N)) in Hcb.
  assert (Env0 : EnvFits d (process_owner (edge_proc e)) (partialData e0)).
  { intros [sym|sym] v Lk; cbn [lookup partialData e0 emptyEnv own locals] in Lk;
      rewrite PositiveMap.gempty in Lk; discriminate. }
  assert (EnvFb : EnvFits d (process_owner (edge_proc e)) (partialData fp_b))
    by exact (commitWrites_preserves_envFits d (process_owner (edge_proc e)) e0 bs fp_b
                Env0 (fun a v H => WtfB (process_owner (edge_proc e)) a v Po H) Hcb).
  (* Descend edge_path e in s *)
  assert (Hds : exists ns_s, descend (edge_path e) s = Some ns_s).
  { (* PathOwner implies descend exists in any EventStateFit *)
    clear -Po Fit. unfold PathOwner in Po. unfold EventStateFit in Fit.
    revert s Fit. induction Po as [i | i e0 j rest k Ei Hj Po' IH]; intros s Fit.
    - cbn [descend]. eauto.
    - inversion Fit as [e1 Ei1 _ Ch Sub]; subst.
      assert (e1 = e0) by congruence. subst e1.
      destruct (proj1 (Ch j) Hj) as [t Ct].
      cbn [descend]. rewrite Ct. exact (IH t (Sub j t Ct)). }
  destruct Hds as [ns_s Ds].
  destruct (eventStateFit_descend_owner d s (edge_path e) ns_s Fit Ds) as [o' [Po' EnvS]].
  assert (o' = process_owner (edge_proc e)) by exact (pathOwner_det d (edge_path e) o' _ Po' Po).
  subst o'.
  assert (Loc0 : forall i,
    lookup (partialData e0) (LocalSlot i) = lookup (partialData (fullEnv (enter ns_s))) (LocalSlot i) /\
    maskAt e0 (LocalSlot i) = maskAt (fullEnv (enter ns_s)) (LocalSlot i)).
  { intro i.
    assert (L1 : lookup (partialData e0) (LocalSlot i) = None) by (cbn; apply PositiveMap.gempty).
    assert (L2 : lookup (partialData (fullEnv (enter ns_s))) (LocalSlot i) = None) by (cbn; apply PositiveMap.gempty).
    rewrite L1, L2, (absent_data_unknown _ _ L1), (absent_data_unknown _ _ L2). auto. }
  assert (LocFb : forall i,
    lookup (partialData fp_b) (LocalSlot i) = lookup (partialData (fullEnv (enter ns_s))) (LocalSlot i) /\
    maskAt fp_b (LocalSlot i) = maskAt (fullEnv (enter ns_s)) (LocalSlot i)).
  { intro i.
    destruct (commitWrites_no_local_of_logCovered d _ bs e0 fp_b HcovB Hcb i)
      as [L1 M1].
    rewrite L1, M1. exact (Loc0 i). }
  split.
  - destruct (commitWrites_to_fullEnv_success d W (process_owner (edge_proc e)) bs
      e0 (fullEnv (enter ns_s)) fp_b Env0 EnvS
      (allDeclaredAt_enter d s (edge_path e) (process_owner (edge_proc e)) ns_s Decl Po Ds)
      Loc0 (fun a v H => WtfB (process_owner (edge_proc e)) a v Po H) Hcb) as [aftB [HcbS _]].
    destruct (updateAt_save_exists (edge_path e) (partialData aftB) s ns_s Ds) as [s' Hu].
    exists s'. unfold applyWritesAtPath. rewrite Ds. cbn [require next]. rewrite HcbS. cbn [next]. exact Hu.
  - destruct (commitWrites_to_fullEnv_success d W (process_owner (edge_proc e)) ns
      fp_b (fullEnv (enter ns_s)) fp EnvFb EnvS
      (allDeclaredAt_enter d s (edge_path e) (process_owner (edge_proc e)) ns_s Decl Po Ds)
      LocFb (fun a v H => WtfN (process_owner (edge_proc e)) a v Po H) Hcn) as [aftN [HcnS _]].
    destruct (updateAt_save_exists (edge_path e) (partialData aftN) s ns_s Ds) as [s' Hu].
    exists s'. unfold applyWritesAtPath. rewrite Ds. cbn [require next]. rewrite HcnS. cbn [next]. exact Hu.
Qed.

Definition nbaEventsOfEdges (d : TypedDesign) (h : nat) (settled : PartialHMap)
    (es : list LocatedEdge) : list NbaEvent :=
  flat_map (fun e =>
    match snd (edgeEffectOf d h settled e) with
    | [] => []
    | ns => [mkNbaEvent (edge_path e) ns]
    end) es.

Definition activeNbaEdges (d : TypedDesign) (h : nat) (settled : PartialHMap)
    (es : list LocatedEdge) : list LocatedEdge :=
  filter (fun e =>
    match snd (edgeEffectOf d h settled e) with
    | [] => false
    | _ => true
    end) es.

Lemma nbaEventsOfEdges_eq_map d h settled es :
  nbaEventsOfEdges d h settled es =
  map (fun e => mkNbaEvent (edge_path e) (snd (edgeEffectOf d h settled e)))
      (activeNbaEdges d h settled es).
Proof.
  induction es as [|e rest IH]; cbn [nbaEventsOfEdges activeNbaEdges flat_map filter]; [reflexivity|].
  destruct (snd (edgeEffectOf d h settled e)) as [|w ws] eqn:E; cbn [map app];
    [exact IH | f_equal; [rewrite E; reflexivity | exact IH]].
Qed.

Lemma trsC_exec_edges d clocks h settled u s_mid :
  StaticValid d ->
  uniqueInputTargets d = true ->
  EventStateFit d s_mid ->
  AllDeclaredPresent d s_mid ->
  AllCombConsistent d clocks h s_mid ->
  StateMatches d settled s_mid ->
  edgeTree d emptyExternalUpdate (List.length (instance_table d)) h (rootInstance d) settled = Done u ->
  exists s1 comb_q1,
    ExecSteps d clocks h
      (mkEventConfig s_mid (map EvEdge (enumerateEdges d)) [] [])
      (mkEventConfig s1 comb_q1 (nbaEventsOfEdges d h settled (enumerateEdges d)) []) /\
    SchedulerInv d clocks h
      (mkEventConfig s1 comb_q1 (nbaEventsOfEdges d h settled (enumerateEdges d)) []) /\
    (forall ev, In ev comb_q1 -> exists drv, ev = EvComb drv /\ InBlockerCone d clocks drv) /\
    EdgeReplay d (edgeEffectOf d h settled) (enumerateEdges d) [] s_mid s1.
Proof.
  intros Valid Huniq FitMid DeclMid ConsMid Hm Htree.
  pose proof (proj1 Valid) as W.
  pose proof (schedulerInv_trsC_start d clocks h s_mid FitMid DeclMid ConsMid) as Inv0.
  assert (Hloop : forall done_es pend_es s_cur comb_cur,
    enumerateEdges d = done_es ++ pend_es ->
    ExecSteps d clocks h
      (mkEventConfig s_mid (map EvEdge (enumerateEdges d)) [] [])
      (mkEventConfig s_cur (map EvEdge pend_es ++ comb_cur) (nbaEventsOfEdges d h settled done_es) []) ->
    SchedulerInv d clocks h
      (mkEventConfig s_cur (map EvEdge pend_es ++ comb_cur) (nbaEventsOfEdges d h settled done_es) []) ->
    (forall ev, In ev comb_cur -> exists drv, ev = EvComb drv /\ InBlockerCone d clocks drv) ->
    (forall q sym bit, ChangedLane s_mid s_cur q sym bit ->
      exists e0, In e0 done_es /\ EdgeBlockLane d (edge_path e0) (edge_proc e0) q sym bit) ->
    EdgeReplay d (edgeEffectOf d h settled) done_es [] s_mid s_cur ->
    exists s1 comb_q1,
      ExecSteps d clocks h
        (mkEventConfig s_mid (map EvEdge (enumerateEdges d)) [] [])
        (mkEventConfig s1 comb_q1 (nbaEventsOfEdges d h settled (enumerateEdges d)) []) /\
      SchedulerInv d clocks h
        (mkEventConfig s1 comb_q1 (nbaEventsOfEdges d h settled (enumerateEdges d)) []) /\
      (forall ev, In ev comb_q1 -> exists drv, ev = EvComb drv /\ InBlockerCone d clocks drv) /\
      EdgeReplay d (edgeEffectOf d h settled) (enumerateEdges d) [] s_mid s1).
  { intros done_es pend_es. revert done_es.
    induction pend_es as [|e rest IH]; intros done_es s_cur comb_cur HeqE Hsteps InvCur HcCur HchCur HrepCur.
    - rewrite app_nil_r in HeqE. subst done_es. cbn [map app] in Hsteps, InvCur.
      exists s_cur, comb_cur. auto.
    - assert (InE : In e (enumerateEdges d)) by (rewrite HeqE; apply in_or_app; right; now left).
      destruct (enumerateEdges_props d e InE) as [PoE [InRowE [InProcE _]]].
      destruct (edgeTree_isolatedEdge_done d h settled u Htree e InE) as [ep [bs [ns [Hpn Hie0]]]].
      pose proof (edgeEffectOf_spec d h settled u e ep Htree InE Hpn) as HieEff.
      assert (HeffEq : edgeEffectOf d h settled e = (bs, ns)) by congruence.
      (* Find descend (edge_path e) s_cur *)
      assert (Hds : exists n_cur, descend (edge_path e) s_cur = Some n_cur).
      { assert (Hdp : pathExists (edge_path e) (treeData settled)).
        { unfold partialNode in Hpn. destruct (descend (edge_path e) (treeData settled)) as [np|] eqn:Dnp;
            [exists np; exact Dnp | cbn [require next] in Hpn; discriminate]. }
        destruct (proj1 (proj1 (proj2 Hm) (edge_path e)) Hdp) as [n_mid Dmid].
        exact (proj1 (eventStateFit_sameSkeleton d s_mid s_cur FitMid (proj1 InvCur) (edge_path e))
                (ex_intro _ n_mid Dmid)). }
      destruct Hds as [n_cur Dcur].
      (* Show EdgeReadLane of e has no ChangedLane from s_mid to s_cur! *)
      assert (HnoChE : forall q sym bit,
        EdgeReadLane d (edge_path e) (edge_proc e) q sym bit ->
        ~ ChangedLane s_mid s_cur q sym bit).
      { intros q sym bit Hrl Hch.
        destruct (HchCur q sym bit Hch) as [e0 [InDone Hbl0]].
        assert (InE0 : In e0 (enumerateEdges d)) by (rewrite HeqE; apply in_or_app; now left).
        assert (HneE : e0 <> e).
        { pose proof (enumerateEdges_NoDup d W) as Hnd. rewrite HeqE in Hnd.
          intro Heq. subst e0.
          clear -Hnd InDone. induction done_es as [|x xs IHx]; [contradiction|].
          cbn [app] in Hnd. inversion Hnd as [|? ? Hni Hnd']; subst.
          destruct InDone as [<-|InR]; [apply Hni; apply in_or_app; right; now left | exact (IHx InR Hnd')]. }
        assert (HneId : edge_proc_id e0 <> edge_proc_id e)
          by (intro E; apply HneE; exact (enumerateEdges_id_inj d W e0 e InE0 InE E)).
        destruct (enumerateEdges_props d e0 InE0) as [_ [InRow0 _]].
        destruct (no_cross_edge_race_lifts d (edge_proc_id e0) (edge_proc e0)
          (edge_proc_id e) (edge_proc e) Valid InRow0 InRowE HneId) as [Hlift Hdisj].
        destruct (Hlift (edge_path e0) q sym bit Hbl0) as [sp [Hinf Hcov]].
        exact (Hdisj sp (edge_path e) q sym bit Hinf Hcov Hrl). }
      pose proof (isolatedEdge_of_stateMatches_and_unchanged d h (edge_proc_id e) (edge_proc e)
        (edge_path e) settled ep s_mid s_cur n_cur bs ns W InProcE Hm (proj1 InvCur) Hpn Dcur Hie0 HnoChE)
        as HieCur.
      destruct (proj1 (edgeTree_edge_commits_exist d h settled u e s_cur Valid Htree
        (proj1 InvCur) (proj1 (proj2 InvCur)) InE)) as [s_nxt Hbs].
      rewrite HeffEq in Hbs. cbn [fst] in Hbs.
      set (trig := triggeredComb d clocks s_cur s_nxt).
      set (c_cur := mkEventConfig s_cur (map EvEdge (e :: rest) ++ comb_cur)
                                  (nbaEventsOfEdges d h settled done_es) []).
      set (c_nxt := mkEventConfig s_nxt (map EvEdge rest ++ (comb_cur ++ map EvComb trig))
                                  (nbaEventsOfEdges d h settled (done_es ++ [e])) []).
      assert (Hstep : ExecStep d clocks h c_cur c_nxt).
      { unfold c_cur, c_nxt.
        change (map EvEdge (e :: rest) ++ comb_cur)
          with ([] ++ EvEdge e :: (map EvEdge rest ++ comb_cur)).
        replace (map EvEdge rest ++ comb_cur ++ map EvComb trig)
          with (([] ++ (map EvEdge rest ++ comb_cur)) ++ map EvComb trig)
          by (cbn [app]; rewrite app_assoc; reflexivity).
        replace (nbaEventsOfEdges d h settled (done_es ++ [e]))
          with (nbaEventsOfEdges d h settled done_es ++
                match ns with [] => [] | _ => [mkNbaEvent (edge_path e) ns] end).
        - exact (StepEdge d clocks h s_cur [] (map EvEdge rest ++ comb_cur) e
            (nbaEventsOfEdges d h settled done_es) [] n_cur bs ns s_nxt Dcur HieCur Hbs).
        - unfold nbaEventsOfEdges. rewrite flat_map_app. cbn [flat_map].
          rewrite HeffEq. cbn [snd]. rewrite app_nil_r. destruct ns; reflexivity. }
      pose proof (schedulerInv_step d clocks h c_cur c_nxt Valid Huniq InvCur Hstep) as InvNxt.
      assert (HblStep : forall q sym bit,
        ChangedLane s_cur s_nxt q sym bit ->
        EdgeBlockLane d (edge_path e) (edge_proc e) q sym bit).
      { intros q sym bit Hch.
        exact (isolatedEdge_block_footprint d W (edge_proc_id e) h (edge_proc e) (edge_path e)
          (fullEnv (enter n_cur)) s_cur s_nxt bs ns InProcE PoE (proj1 InvCur) (proj1 (proj2 InvCur))
          HieCur Hbs q sym bit Hch). }
      assert (HcNxt : forall ev, In ev (comb_cur ++ map EvComb trig) ->
        exists drv, ev = EvComb drv /\ InBlockerCone d clocks drv).
      { intros ev Hin. apply in_app_or in Hin as [Hin|Hin]; [exact (HcCur ev Hin)|].
        apply in_map_iff in Hin as [drv [<- Htr]].
        apply in_triggeredComb in Htr as [InDrv [q [sym [bit [Hch Hrl]]]]].
        exists drv. split; [reflexivity | split; [exact InDrv|]].
        exists q, sym, bit. split; [|exact Hrl].
        destruct (HblStep q sym bit Hch) as [_ [sp [InSp Hcov]]].
        exists sp. split; [|exact Hcov].
        apply Direct. unfold all_blockers, blockers.
        apply in_flat_map. exists (edge_proc_id e, bodyWrites d true (edge_proc e)).
        split; [apply in_map_iff; exists (edge_proc_id e, edge_proc e); auto | exact InSp]. }
      assert (HchNxt : forall q sym bit, ChangedLane s_mid s_nxt q sym bit ->
        exists e0, In e0 (done_es ++ [e]) /\ EdgeBlockLane d (edge_path e0) (edge_proc e0) q sym bit).
      { intros q sym bit Hch.
        destruct (ChangedLane_dec s_cur s_nxt q sym bit) as [Hcs|Hncs].
        - exists e. split; [apply in_or_app; right; now left | exact (HblStep q sym bit Hcs)].
        - assert (Hmc : ChangedLane s_mid s_cur q sym bit).
          { unfold ChangedLane in Hch, Hncs |- *.
            destruct (option_eq_dec_local Bool.bool_dec
              (laneObservation (fullOf s_cur) q (symbolKey sym) bit)
              (laneObservation (fullOf s_nxt) q (symbolKey sym) bit)); [congruence | contradiction]. }
          destruct (HchCur q sym bit Hmc) as [e0 [In0 Hbl0]].
          exists e0. split; [apply in_or_app; left; exact In0 | exact Hbl0]. }
      assert (HrepNxt : EdgeReplay d (edgeEffectOf d h settled) (done_es ++ [e]) [] s_mid s_nxt).
      { apply (edgeReplay_trans_blocks d (edgeEffectOf d h settled) done_es s_mid s_cur HrepCur [e] [] s_nxt).
        eapply ER_block; [rewrite HeffEq; exact Hbs | apply ER_refl]. }
      apply (IH (done_es ++ [e]) s_nxt (comb_cur ++ map EvComb trig)
        ltac:(rewrite <- app_assoc; exact HeqE)
        (execSteps_trans d clocks h _ c_cur c_nxt Hsteps (execSteps_step d clocks h c_cur c_nxt Hstep))
        InvNxt HcNxt HchNxt HrepNxt). }
  exact (Hloop [] (enumerateEdges d) s_mid [] eq_refl
    ltac:(cbn [app nbaEventsOfEdges]; rewrite app_nil_r; apply execSteps_refl)
    ltac:(cbn [app nbaEventsOfEdges]; rewrite app_nil_r; exact Inv0)
    (fun _ H => False_rect _ H)
    (fun _ _ _ H => False_rect _ (H eq_refl))
    (ER_refl d (edgeEffectOf d h settled) s_mid)).
Qed.

Lemma trsC_exec_nbas d clocks h settled u s2 flts2 es :
  StaticValid d ->
  uniqueInputTargets d = true ->
  edgeTree d emptyExternalUpdate (List.length (instance_table d)) h (rootInstance d) settled = Done u ->
  (forall e, In e es -> In e (enumerateEdges d)) ->
  SchedulerInv d clocks h
    (mkEventConfig s2
      (map EvNBA (map (fun e => mkNbaEvent (edge_path e) (snd (edgeEffectOf d h settled e))) es))
      [] flts2) ->
  exists s_post comb_post,
    ExecSteps d clocks h
      (mkEventConfig s2
        (map EvNBA (map (fun e => mkNbaEvent (edge_path e) (snd (edgeEffectOf d h settled e))) es))
        [] flts2)
      (mkEventConfig s_post comb_post [] flts2) /\
    SchedulerInv d clocks h (mkEventConfig s_post comb_post [] flts2) /\
    (forall ev, In ev comb_post -> exists drv, ev = EvComb drv) /\
    EdgeReplay d (edgeEffectOf d h settled) [] es s2 s_post.
Proof.
  intros Valid Huniq Htree.
  assert (Hloop : forall pend_es s_cur comb_cur,
    (forall e, In e pend_es -> In e (enumerateEdges d)) ->
    SchedulerInv d clocks h
      (mkEventConfig s_cur
        (map EvNBA (map (fun e => mkNbaEvent (edge_path e) (snd (edgeEffectOf d h settled e))) pend_es) ++ comb_cur)
        [] flts2) ->
    (forall ev, In ev comb_cur -> exists drv, ev = EvComb drv) ->
    exists s_post comb_post,
      ExecSteps d clocks h
        (mkEventConfig s_cur
          (map EvNBA (map (fun e => mkNbaEvent (edge_path e) (snd (edgeEffectOf d h settled e))) pend_es) ++ comb_cur)
          [] flts2)
        (mkEventConfig s_post comb_post [] flts2) /\
      SchedulerInv d clocks h (mkEventConfig s_post comb_post [] flts2) /\
      (forall ev, In ev comb_post -> exists drv, ev = EvComb drv) /\
      EdgeReplay d (edgeEffectOf d h settled) [] pend_es s_cur s_post).
  { induction pend_es as [|e rest IH]; intros s_cur comb_cur Hsub InvCur HcCur.
    - cbn [map app] in InvCur |- *.
      exists s_cur, comb_cur.
      split; [apply execSteps_refl | split; [exact InvCur | split; [exact HcCur | apply ER_refl]]].
    - assert (InE : In e (enumerateEdges d)) by (apply Hsub; now left).
      destruct (proj2 (edgeTree_edge_commits_exist d h settled u e s_cur Valid Htree
        (proj1 InvCur) (proj1 (proj2 InvCur)) InE)) as [s_nxt Hns].
      set (ev := mkNbaEvent (edge_path e) (snd (edgeEffectOf d h settled e))).
      set (trig := triggeredComb d clocks s_cur s_nxt).
      set (c_cur := mkEventConfig s_cur
        (map EvNBA (map (fun e0 => mkNbaEvent (edge_path e0) (snd (edgeEffectOf d h settled e0))) (e :: rest)) ++ comb_cur)
        [] flts2).
      set (c_nxt := mkEventConfig s_nxt
        (map EvNBA (map (fun e0 => mkNbaEvent (edge_path e0) (snd (edgeEffectOf d h settled e0))) rest) ++
          (comb_cur ++ map EvComb trig))
        [] flts2).
      assert (Hstep : ExecStep d clocks h c_cur c_nxt).
      { unfold c_cur, c_nxt.
        change (map EvNBA (map (fun e0 => mkNbaEvent (edge_path e0) (snd (edgeEffectOf d h settled e0))) (e :: rest)) ++ comb_cur)
          with ([] ++ EvNBA ev :: (map EvNBA (map (fun e0 => mkNbaEvent (edge_path e0) (snd (edgeEffectOf d h settled e0))) rest) ++ comb_cur)).
        replace (map EvNBA (map (fun e0 => mkNbaEvent (edge_path e0) (snd (edgeEffectOf d h settled e0))) rest) ++
                 comb_cur ++ map EvComb trig)
          with (([] ++ (map EvNBA (map (fun e0 => mkNbaEvent (edge_path e0) (snd (edgeEffectOf d h settled e0))) rest) ++ comb_cur)) ++
                map EvComb trig)
          by (cbn [app]; rewrite app_assoc; reflexivity).
        exact (StepNBA d clocks h s_cur [] _ ev [] flts2 s_nxt Hns). }
      pose proof (schedulerInv_step d clocks h c_cur c_nxt Valid Huniq InvCur Hstep) as InvNxt.
      assert (HcNxt : forall ev0, In ev0 (comb_cur ++ map EvComb trig) -> exists drv, ev0 = EvComb drv).
      { intros ev0 Hin. apply in_app_or in Hin as [Hin|Hin]; [exact (HcCur ev0 Hin)|].
        apply in_map_iff in Hin as [drv [<- _]]. eauto. }
      destruct (IH s_nxt (comb_cur ++ map EvComb trig) (fun x Hx => Hsub x (or_intror Hx)) InvNxt HcNxt)
        as [s_post [comb_post [HstR [InvPost [HcPost HrepR]]]]].
      exists s_post, comb_post.
      split; [exact (execSteps_trans d clocks h c_cur c_nxt _ (execSteps_step d clocks h c_cur c_nxt Hstep) HstR)|].
      split; [exact InvPost|].
      split; [exact HcPost|].
      exact (ER_nba d (edgeEffectOf d h settled) e rest s_cur s_nxt s_post Hns HrepR). }
  intros Hsub Inv2.
  destruct (Hloop es s2 [] Hsub ltac:(rewrite app_nil_r; exact Inv2) (fun _ H => False_rect _ H))
    as [s_post [comb_post [Hst [InvP [HcP Hrep]]]]].
  rewrite app_nil_r in Hst. exists s_post, comb_post. auto.
Qed.

Theorem trsC_exists d clocks h s_mid i r0 settled u :
  StaticValid d ->
  uniqueInputTargets d = true ->
  ActiveDrainsAfterBlockers d clocks h ->
  EventStateFit d s_mid ->
  AllDeclaredPresent d s_mid ->
  FlopsMatch d s_mid r0 ->
  InputsMatch d clocks s_mid i ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  AllCombConsistent d clocks h s_mid ->
  StateMatches d settled s_mid ->
  edgeTree d emptyExternalUpdate (List.length (instance_table d)) h (rootInstance d) settled = Done u ->
  PostNbaSettled d clocks h i (trsT r0 u) ->
  exists s_next,
    TrsC d clocks h s_mid s_next /\
    EventStateFit d s_next /\
    AllDeclaredPresent d s_next /\
    FlopsMatch d s_next (trsT r0 u) /\
    InputsMatch d clocks s_next i /\
    AllCombConsistent d clocks h s_next /\
    (forall n1 settled1,
       maskedSettle d clocks emptyImports n1 h i (trsT r0 u) = Done settled1 ->
       StateMatches d settled1 s_next).
Proof.
  intros Valid Huniq Hdrain FitMid DeclMid FmMid ImMid FlopsFit0 ConsMid Hm Htree Hpost.
  pose proof (proj1 Valid) as W.
  destruct Hpost as [n1 [settled1 Hsettle1]].
  destruct (maskedSettle_unpack d clocks n1 h i (trsT r0 u) settled1 Hsettle1)
    as [start1 [Hinit1 [Hcap1 [Hcomp1 [_ [_ Ifit]]]]]].
  set (c0 := mkEventConfig s_mid (map EvEdge (enumerateEdges d)) [] []).
  pose proof (schedulerInv_trsC_start d clocks h s_mid FitMid DeclMid ConsMid) as Inv0.
  (* Step 1: execute all EvEdge events *)
  destruct (trsC_exec_edges d clocks h settled u s_mid Valid Huniq FitMid DeclMid ConsMid Hm Htree)
    as [s1 [comb_q1 [Hst01 [Inv1 [Hc1 Hrep01]]]]].
  set (nba_q := nbaEventsOfEdges d h settled (enumerateEdges d)) in *.
  set (nba_es := activeNbaEdges d h settled (enumerateEdges d)).
  assert (HnbaEq : nba_q = map (fun e => mkNbaEvent (edge_path e) (snd (edgeEffectOf d h settled e))) nba_es)
    by exact (nbaEventsOfEdges_eq_map d h settled (enumerateEdges d)).
  (* Step 2: drain blocker-cone comb drivers via ActiveDrainsAfterBlockers *)
  destruct (Hdrain (mkEventConfig s1 comb_q1 nba_q []) Inv1 Hc1)
    as [c2 [Hst12 [Hact2 [Hnba2 _]]]].
  pose proof (schedulerInv_steps d clocks h _ c2 Valid Huniq Inv1 Hst12) as Inv2.
  (* Build EdgeReplay through Step 2 using ER_nonpersist *)
  assert (Hc1Only : forall ev, In ev (cfg_active (mkEventConfig s1 comb_q1 nba_q [])) ->
    exists drv, ev = EvComb drv).
  { intros ev Hin. destruct (Hc1 ev Hin) as [drv [Heq _]]. eauto. }
  destruct (execSteps_comb_only_preserves_nba_eq d clocks h
    (mkEventConfig s1 comb_q1 nba_q []) c2 Hc1Only Hnba2 Hst12) as [_ Hst12_nil].
  assert (Inv1_nil : SchedulerInv d clocks h (mkEventConfig s1 comb_q1 [] [])).
  { destruct Inv1 as (F & D & CA & EA & NA & _ & FL & CS & FLT).
    repeat split; try assumption; intros ? []. }
  pose proof (execSteps_comb_only_nonpersist d clocks h
    (mkEventConfig s1 comb_q1 [] []) (mkEventConfig (cfg_store c2) (cfg_active c2) [] (cfg_faults c2))
    Valid Huniq Inv1_nil Hc1Only eq_refl Hst12_nil) as Hnp12.
  assert (Hrep02 : EdgeReplay d (edgeEffectOf d h settled) (enumerateEdges d) [] s_mid (cfg_store c2)).
  { rewrite <- (app_nil_r (enumerateEdges d)).
    apply (edgeReplay_trans_blocks d (edgeEffectOf d h settled) (enumerateEdges d) s_mid s1 Hrep01 [] [] (cfg_store c2)).
    exact (ER_nonpersist d (edgeEffectOf d h settled) [] [] s1 (cfg_store c2) (cfg_store c2)
      (proj1 Inv2) (proj1 (proj2 Inv2)) Hnp12 (ER_refl d _ _)). }
  (* Steps 3 & 4: move NBA events (if nonempty) and execute them *)
  destruct c2 as [s2 act2 nba2 flts2]. cbn [cfg_store cfg_active cfg_nba cfg_faults] in *.
  subst act2 nba2.
  assert (Hstep34 : exists s_post comb_post,
    ExecSteps d clocks h (mkEventConfig s2 [] nba_q flts2) (mkEventConfig s_post comb_post [] flts2) /\
    SchedulerInv d clocks h (mkEventConfig s_post comb_post [] flts2) /\
    (forall ev, In ev comb_post -> exists drv, ev = EvComb drv) /\
    EdgeReplay d (edgeEffectOf d h settled) (enumerateEdges d) nba_es s_mid s_post).
  { destruct nba_es as [|e0 rest_es] eqn:Enba.
    - cbn [map] in HnbaEq. rewrite HnbaEq in Inv2 |- *.
      exists s2, [].
      split; [apply execSteps_refl | split; [exact Inv2 | split; [intros ? [] | exact Hrep02]]].
    - assert (Hne : nba_q <> []).
      { rewrite HnbaEq. cbn [map]. discriminate. }
      set (c3 := mkEventConfig s2 (map EvNBA nba_q) [] flts2).
      assert (Hmv : ExecStep d clocks h (mkEventConfig s2 [] nba_q flts2) c3)
        by exact (ExecMoveNBA d clocks h s2 nba_q flts2 Hne).
      pose proof (schedulerInv_step d clocks h _ c3 Valid Huniq Inv2 Hmv) as Inv3.
      assert (HsubNba : forall e, In e (e0 :: rest_es) -> In e (enumerateEdges d)).
      { intros e Hin. rewrite <- Enba in Hin. unfold activeNbaEdges in Hin.
        apply filter_In in Hin as [Hin _]. exact Hin. }
      unfold c3 in Hmv, Inv3. rewrite HnbaEq in Hmv, Inv3.
      destruct (trsC_exec_nbas d clocks h settled u s2 flts2 (e0 :: rest_es)
        Valid Huniq Htree HsubNba Inv3) as [s_post [comb_post [Hst34 [InvPost [HcPost Hrep34]]]]].
      exists s_post, comb_post.
      split; [rewrite HnbaEq; exact (execSteps_trans d clocks h _ _ _ (execSteps_step d clocks h _ _ Hmv) Hst34)|].
      split; [exact InvPost|].
      split; [exact HcPost|].
      rewrite <- (app_nil_r (enumerateEdges d)).
      exact (edgeReplay_trans_blocks d (edgeEffectOf d h settled) (enumerateEdges d)
          s_mid s2 Hrep02 [] (e0 :: rest_es) s_post Hrep34). }
  destruct Hstep34 as [s_post [comb_post [Hst24 [Inv4 [Hc4 Hrep04]]]]].
  set (c4 := mkEventConfig s_post comb_post [] flts2) in *.
  assert (Hst04 : ExecSteps d clocks h c0 c4).
  { eapply execSteps_trans; [exact Hst01|].
    eapply execSteps_trans; [exact Hst12 | exact Hst24]. }
  (* Step 5: FlopsMatch and InputsMatch at s_post *)
  assert (HndNba : NoDup nba_es)
    by exact (Scheduler.NoDup_filter _ _ (enumerateEdges_NoDup d W)).
  assert (HsubNba : forall e, In e nba_es -> In e (enumerateEdges d)).
  { intros e Hin. unfold nba_es, activeNbaEdges in Hin.
    apply filter_In in Hin as [Hin _]. exact Hin. }
  assert (HcovNba : forall e, In e (enumerateEdges d) -> snd (edgeEffectOf d h settled e) <> [] -> In e nba_es).
  { intros e Hin Hne. unfold nba_es, activeNbaEdges. apply filter_In. split; [exact Hin|].
    destruct (snd (edgeEffectOf d h settled e)); [contradiction | reflexivity]. }
  destruct (replay_edge_effects_flops_match d h settled r0 u s_mid s_post
    (edgeEffectOf d h settled) (enumerateEdges d) nba_es Valid FlopsFit0 Hm DeclMid FmMid Htree
    (fun e ep Hin Hpn => edgeEffectOf_spec d h settled u e ep Htree Hin Hpn)
    (Permutation_refl _) HndNba HsubNba HcovNba Hrep04) as [FitPost [DeclPost FmPost]].
  pose proof (execSteps_preserves_inputsMatch d clocks h i c0 c4 Valid Huniq Ifit Inv0 ImMid Hst04) as ImPost.
  (* Step 6: drain remaining comb events via comb_drain_from_complete *)
  pose proof (stateMatches_initial d clocks i (trsT r0 u) start1 s_post W Hinit1 FitPost FmPost ImPost) as HmPost.
  destruct (comb_drain_from_complete d clocks h start1 settled1 c4 Valid Huniq Inv4 Hc4 eq_refl HmPost Hcomp1)
    as [s_next [[Hst45 Hq5] [HmNext HconsNext]]].
  pose proof (schedulerInv_steps d clocks h c4 (mkEventConfig s_next [] [] []) Valid Huniq Inv4 Hst45) as InvNext.
  pose proof (execSteps_comb_only_preserves_flopsMatch d clocks h (trsT r0 u) c4 (mkEventConfig s_next [] [] [])
    Valid Huniq Inv4 Hc4 eq_refl FmPost Hst45) as FmNext.
  pose proof (execSteps_preserves_inputsMatch d clocks h i c4 (mkEventConfig s_next [] [] [])
    Valid Huniq Ifit Inv4 ImPost Hst45) as ImNext.
  exists s_next.
  split; [exists (mkEventConfig s_next [] [] []);
          split; [split; [exact (execSteps_trans d clocks h c0 c4 _ Hst04 Hst45) | exact Hq5] | reflexivity]|].
  split; [exact (proj1 InvNext)|].
  split; [exact (proj1 (proj2 InvNext))|].
  split; [exact FmNext|].
  split; [exact ImNext|].
  split; [exact HconsNext|].
  intros n1' settled1' Hsettle1'.
    destruct (maskedSettle_unpack d clocks n1' h i (trsT r0 u) settled1' Hsettle1')
      as [start1' [Hinit1' [Hcap1' _]]].
    assert (start1' = start1) by congruence. subst start1'.
    pose proof (capacity_design_unique d clocks emptyComb h n1' n1 start1 settled1' settled1 Hcap1' Hcap1) as ->.
    exact HmNext.
Qed.
