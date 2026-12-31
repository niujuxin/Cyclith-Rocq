From Stdlib Require Import List Bool NArith ZArith FMapPositive Lia
  Sorting.Permutation.
Require Export Cyclith.Runtime.Event.EventState.
Require Export Cyclith.Runtime.Event.DriverFootprints.
Require Export Cyclith.Runtime.Event.Scheduler.
Require Import Cyclith.Check.Core.Layout.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Check.Access.
Require Import Cyclith.Check.Drivers.
Require Import Cyclith.Check.Check.
Require Import Cyclith.Activation.Masked.Storage.
Require Import Cyclith.Activation.Masked.StorageLaws.
Require Import Cyclith.Activation.Masked.LaneLaws.
Require Import Cyclith.Activation.Proofs.Operands.
Require Import Cyclith.Activation.Proofs.StorageLaws.
Require Import Cyclith.Runtime.Core.Initial.
Require Import Cyclith.Runtime.Core.Persistence.
Require Import Cyclith.Runtime.Core.PatchFits.
Require Import Cyclith.Runtime.Trace.LayoutBounds.
Require Import Cyclith.Runtime.Composition.FlatObsEquiv.
Require Import Cyclith.Runtime.Comb.ConcreteCombBase.
Require Import Cyclith.Runtime.Comb.CombCanonical.
Require Import Cyclith.Runtime.Comb.CombOrigin.
Require Import Cyclith.Runtime.Comb.CombSettling.
Require Import Cyclith.Runtime.Comb.Publication.
Require Import Cyclith.Runtime.Comb.ConcreteComb.
Require Import Cyclith.Runtime.Comb.DriverGrowth.
Require Import Cyclith.Runtime.Comb.DriverResult.
Require Import Cyclith.Runtime.Comb.FixedPoint.
Require Import Cyclith.Runtime.Comb.Frame.
Require Import Cyclith.Runtime.Comb.SettlingBridge.
Require Import Cyclith.Runtime.Edge.EdgePhaseBase.
Require Import Cyclith.Runtime.Edge.EdgePhase.
Require Import Cyclith.Runtime.Cycle.MTrsBase.
Require Import Cyclith.Runtime.Cycle.MTrs.
Import ListNotations.

(* ========================================================================= *)
(* 1. Partial-Snapshot Preservation and Reachability Consistency             *)
(* ========================================================================= *)

Lemma valueLaneLe_sameShape v1 m1 v2 m2 :
  ValueLaneLe v1 m1 v2 m2 -> SameShape v1 v2.
Proof.
  revert v1 m1 v2 m2. fix IH 1.
  intros [x|xs] m1 [y|ys] m2 H; cbn [ValueLaneLe SameShape] in H |- *; try contradiction.
  - exact (proj1 H).
  - revert ys H. generalize 0%N.
    induction xs as [|a t1 IHt]; intros off [|b t2] H; try contradiction; [exact I|].
    destruct H as [Hab Hrest]. exact (conj (IH a _ b _ Hab) (IHt _ t2 Hrest)).
Qed.

Lemma stateMatches_partialNode_envFits d p s path owner ep :
  StateMatches d p s ->
  PathOwner d path owner ->
  partialNode path p = Done ep ->
  EnvFits d owner (partialData ep).
Proof.
  intros [Fit [Sk Ext]] Po Pnp.
  pose proof (Ext path) as Ep.
  rewrite Pnp, partialNode_fullOf in Ep.
  destruct (descend path s) as [ns|] eqn:Ds; [|discriminate].
  destruct Ep as [_ Lext].
  destruct (eventStateFit_descend_owner d s path ns Fit Ds) as [o0 [Po0 Env0]].
  assert (o0 = owner) by exact (pathOwner_det d path o0 owner Po0 Po). subst o0.
  intros [sym|sym] v Lk.
  - pose proof (Lext (InstanceSlot sym)) as Hs.
    unfold SlotExtension in Hs. rewrite Lk in Hs.
    destruct (lookup (partialData (fullEnv (enter ns))) (InstanceSlot sym)) as [vs|] eqn:Lks;
      [|contradiction].
    destruct (Env0 (InstanceSlot sym) vs Lks) as [l [SL Vf]].
    exists l. split; [exact SL|].
    apply conforms_exact.
    rewrite (sameShape_conforms_eq l v vs (valueLaneLe_sameShape _ _ _ _ Hs)).
    apply conforms_exact. exact Vf.
  - unfold partialNode in Pnp.
    destruct (descend path (treeData p)) as [np|]; cbn [require next] in Pnp; [|discriminate].
    injection Pnp as <-. cbn [lookup partialData enter locals] in Lk.
    rewrite PositiveMap.gempty in Lk. discriminate.
Qed.

Lemma stateMatches_eventStateEq d p s1 s2 :
  EventStateFit d s1 ->
  EventStateEq s1 s2 ->
  StateMatches d p s2 ->
  StateMatches d p s1.
Proof.
  intros Fit1 [Sk12 Eq12] [Fit2 [SkP2 Ext2]].
  split; [exact Fit1|].
  split; [eapply sameSkeleton_trans; [exact SkP2 | intro q; symmetry; exact (Sk12 q)]|].
  intro path.
  pose proof (Ext2 path) as E2.
  rewrite partialNode_fullOf in E2 |- *.
  destruct (partialNode path p) as [ep| | | |] eqn:Pnp;
    destruct (descend path s2) as [n2|] eqn:D2;
    destruct (descend path s1) as [n1|] eqn:D1;
    try exact E2;
    try (exfalso; destruct (proj1 (Sk12 path) (ex_intro _ n1 D1)); congruence);
    try (exfalso; destruct (proj2 (Sk12 path) (ex_intro _ n2 D2)); congruence).
  destruct E2 as [Kd2 Lext2].
  assert (Hlk : forall k, lookup (partialData (fullEnv (enter n1))) k =
                          lookup (partialData (fullEnv (enter n2))) k).
  { intros [sym|sym]; [exact (Eq12 path n1 n2 (symbolKey sym) D1 D2) | reflexivity]. }
  assert (Hmk : forall k, maskAt (fullEnv (enter n1)) k = maskAt (fullEnv (enter n2)) k).
  { intro k. destruct (lookup (partialData (fullEnv (enter n1))) k) as [v|] eqn:L1.
    - pose proof L1 as L2. rewrite Hlk in L2.
      rewrite (fullEnv_mask (enter n1) k v L1), (fullEnv_mask (enter n2) k v L2). reflexivity.
    - pose proof L1 as L2. rewrite Hlk in L2.
      rewrite (absent_data_unknown _ k L1), (absent_data_unknown _ k L2). reflexivity. }
  split.
  - intros k v Lk. apply (Kd2 k v). rewrite <- Hlk. exact Lk.
  - intro k. pose proof (Lext2 k) as Hk. unfold SlotExtension in Hk |- *.
    rewrite Hlk, Hmk. exact Hk.
Qed.

Lemma positiveMap_fold_add_find {A B : Type} (f : positive -> A -> B) (m : PositiveMap.t A) :
  forall k,
    PositiveMap.find k (PositiveMap.fold (fun j v acc => PositiveMap.add j (f j v) acc)
      m (PositiveMap.empty B)) =
    option_map (f k) (PositiveMap.find k m).
Proof.
  intro k. rewrite PositiveMap.fold_1.
  pose proof (NoDup_map_fst_elements m) as Hnd.
  assert (Hgo : forall (xs : list (positive * A)) (acc : PositiveMap.t B),
    NoDup (map fst xs) ->
    PositiveMap.find k (fold_left (fun a p => PositiveMap.add (fst p) (f (fst p) (snd p)) a) xs acc) =
    match find (fun p => Pos.eqb (fst p) k) xs with
    | Some (_, v) => Some (f k v)
    | None => PositiveMap.find k acc
    end).
  { induction xs as [|[j v] rest IH]; intros acc Nd; cbn [fold_left find fst snd]; [reflexivity|].
    cbn [map fst] in Nd. inversion Nd as [|? ? Hni Nd']; subst.
    rewrite (IH (PositiveMap.add j (f j v) acc) Nd').
    destruct (Pos.eqb j k) eqn:Ejk.
    - apply Pos.eqb_eq in Ejk. subst j.
      destruct (find (fun p => Pos.eqb (fst p) k) rest) as [[j0 v0]|] eqn:Frest.
      + exfalso. apply find_some in Frest as [InR Hj0].
        cbn [fst] in Hj0. apply Pos.eqb_eq in Hj0. subst j0.
        apply Hni. apply in_map_iff. exists (k, v0). auto.
      + apply PositiveMap.gss.
    - apply Pos.eqb_neq in Ejk.
      destruct (find (fun p => Pos.eqb (fst p) k) rest) as [[j0 v0]|]; [reflexivity|].
      apply PositiveMap.gso. congruence. }
  rewrite (Hgo (PositiveMap.elements m) (PositiveMap.empty B) Hnd).
  rewrite PositiveMap.gempty.
  destruct (PositiveMap.find k m) as [v|] eqn:Fk.
  - assert (Hin : In (k, v) (PositiveMap.elements m))
      by exact (PositiveMap.elements_correct m k Fk).
    destruct (find (fun p => Pos.eqb (fst p) k) (PositiveMap.elements m)) as [[j0 v0]|] eqn:Fnd.
    + apply find_some in Fnd as [In0 Hj0]. cbn [fst] in Hj0. apply Pos.eqb_eq in Hj0. subst j0.
      apply PositiveMap.elements_complete in In0.
      assert (v0 = v) by congruence. subst v0. reflexivity.
    + exfalso. pose proof (find_none _ _ Fnd (k, v) Hin) as Hc. cbn [fst] in Hc.
      rewrite Pos.eqb_refl in Hc. discriminate.
  - destruct (find (fun p => Pos.eqb (fst p) k) (PositiveMap.elements m)) as [[j0 v0]|] eqn:Fnd;
      [|reflexivity].
    exfalso. apply find_some in Fnd as [In0 Hj0]. cbn [fst] in Hj0. apply Pos.eqb_eq in Hj0. subst j0.
    apply PositiveMap.elements_complete in In0. congruence.
Qed.

Lemma savePartialNode_obs path p ep1 p1 :
  savePartialNode path p ep1 = Done p1 ->
  forall q sym bit,
    (q = path ->
     laneObservation p1 path (symbolKey sym) bit = partialBitObs ep1 sym bit) /\
    (q <> path ->
     laneObservation p1 q (symbolKey sym) bit = laneObservation p q (symbolKey sym) bit).
Proof.
  intro Hsave. unfold savePartialNode in Hsave.
  destruct (updateAt path (fun n => Done (save n (partialData ep1))) (treeData p))
    as [data| | | |] eqn:Hu; cbn [next] in Hsave; [|discriminate..].
  injection Hsave as <-.
  set (saveMasks := fix saveMasks (path0 : list InstanceId) (data0 masks0 : HMap) {struct path0} : HMap :=
    match path0 with
    | [] => Node (PositiveMap.fold (fun k v acc =>
          let m := match PositiveMap.find k (partialMasks ep1) with
            | Some m => m | None => N.ones (linearWidth v) end in
          PositiveMap.add k (buildMaskValue v m) acc)
        (own (partialData ep1)) (PositiveMap.empty Value))
        (let 'Node _ cs := masks0 in cs)
    | i :: rest => match child data0 i with
      | None => masks0
      | Some sub => let old := match child masks0 i with
          | Some t => t | None => emptyTree end in
        install masks0 i (saveMasks rest sub old) end
    end).
  assert (Hdata_same : exists np1, descend path data = Some np1 /\
    variables np1 = own (partialData ep1)).
  { clear -Hu. revert p data Hu.
    assert (Hgen : forall path0 t d0,
      updateAt path0 (fun n => Done (save n (partialData ep1))) t = Done d0 ->
      exists np1, descend path0 d0 = Some np1 /\ variables np1 = own (partialData ep1)).
    { induction path0 as [|j rest IH]; intros t d0 H; cbn [updateAt] in H.
      - injection H as <-. cbn [descend]. destruct t; cbn [save variables]. eauto.
      - destruct (child t j) as [sub|] eqn:Cj; cbn [require next] in H; [|discriminate].
        destruct (updateAt rest (fun n => Done (save n (partialData ep1))) sub)
          as [sub'| | | |] eqn:Ur; cbn [next] in H; try discriminate.
        injection H as <-. cbn [descend]. rewrite child_install_same.
        exact (IH sub sub' Ur). }
    intros p data Hu. exact (Hgen path (treeData p) data Hu). }
  assert (Hmasks_same : forall path0 d0 m0 np1,
    descend path0 d0 = Some np1 ->
    exists nm1, descend path0 (saveMasks path0 d0 m0) = Some nm1 /\
      variables nm1 = PositiveMap.fold (fun k v acc =>
        let m := match PositiveMap.find k (partialMasks ep1) with
          | Some m => m | None => N.ones (linearWidth v) end in
        PositiveMap.add k (buildMaskValue v m) acc)
        (own (partialData ep1)) (PositiveMap.empty Value)).
  { induction path0 as [|j rest IH]; intros d0 m0 np1 Hd; cbn [descend saveMasks] in Hd |- *.
    - destruct m0; cbn [variables]. eauto.
    - destruct (child d0 j) as [sub|] eqn:Cj; [|discriminate].
      rewrite child_install_same. exact (IH sub _ np1 Hd). }
  assert (Hmasks_other : forall path0 d0 m0 q key,
    q <> path0 ->
    (match descend q (saveMasks path0 d0 m0) with
     | Some n => PositiveMap.find key (variables n) | None => None end) =
    (match descend q m0 with
     | Some n => PositiveMap.find key (variables n) | None => None end)).
  { induction path0 as [|j rest IH]; intros d0 m0 q key Hne; cbn [saveMasks].
    - destruct q as [|j0 qrest]; [contradiction|].
      destruct m0 as [mv mc]. cbn [descend]. reflexivity.
    - destruct (child d0 j) as [sub|] eqn:Cj; [|reflexivity].
      destruct q as [|j0 qrest].
      + cbn [descend]. destruct m0; reflexivity.
      + cbn [descend]. destruct (instance_id_eq_dec j j0) as [->|Hnej].
        * rewrite child_install_same.
          rewrite (IH sub _ qrest key ltac:(intro E; apply Hne; now subst qrest)).
          destruct (child m0 j0) as [t|]; [reflexivity|].
          destruct qrest as [|k0 qr]; cbn [descend]; [apply PositiveMap.gempty | rewrite child_empty; reflexivity].
        * rewrite child_install_other by exact Hnej. reflexivity. }
  intros q sym bit. split.
  - intros ->.
    destruct Hdata_same as [np1 [Hd1 Hv1]].
    destruct (Hmasks_same path data (treeMasks p) np1 Hd1) as [nm1 [Hm1 Hvm1]].
    unfold laneObservation, partialBitObs. cbn [treeData treeMasks].
    rewrite Hd1, Hv1, Hm1, Hvm1.
    cbn [lookup].
    destruct (PositiveMap.find (symbolKey sym) (own (partialData ep1))) as [v|] eqn:Fv;
      [|reflexivity].
    rewrite (positiveMap_fold_add_find
      (fun k v0 => buildMaskValue v0
        (match PositiveMap.find k (partialMasks ep1) with
         | Some m => m | None => N.ones (linearWidth v0) end))
      (own (partialData ep1)) (symbolKey sym)).
    rewrite Fv. cbn [option_map].
    destruct (N.ltb bit (linearWidth v)) eqn:Hlt; [|reflexivity].
    apply N.ltb_lt in Hlt.
    rewrite buildMaskValue_linearValue_bit by exact Hlt.
    unfold maskAt, maskEntry. cbn [lookup]. rewrite Fv.
    destruct (PositiveMap.find (symbolKey sym) (partialMasks ep1)) as [m|]; [reflexivity|].
    unfold fullMask. rewrite <- valueWidth_eq_linearWidth. reflexivity.
  - intro Hne.
    pose proof (updateAt_save_skeleton path (treeData p) (partialData ep1) data Hu) as Sk.
    unfold laneObservation. cbn [treeData treeMasks].
    destruct (descend q data) as [nd|] eqn:Dd;
    destruct (descend q (treeData p)) as [np|] eqn:Dp;
      try reflexivity;
      try (exfalso; destruct (proj1 (Sk q) (ex_intro _ np Dp)); congruence);
      try (exfalso; destruct (proj2 (Sk q) (ex_intro _ nd Dd)); congruence).
    rewrite (updateAt_descend_other_vars path (fun _ => partialData ep1) (treeData p) data q np nd Hu Hne Dp Dd).
    destruct (PositiveMap.find (symbolKey sym) (variables np)) as [v|]; [|reflexivity].
    pose proof (Hmasks_other path data (treeMasks p) q (symbolKey sym) Hne) as Hm.
    destruct (descend q (saveMasks path data (treeMasks p))) as [m1|];
    destruct (descend q (treeMasks p)) as [m0|];
      try rewrite Hm; try rewrite <- Hm; reflexivity.
Qed.

Lemma stateMatches_applyWrite d (W : WF d) p s w p1 s1 :
  StateMatches d p s ->
  AllDeclaredPresent d s ->
  (forall owner, PathOwner d (write_path w) owner ->
    WriteTargetsFit d owner (write_address w) (write_value w)) ->
  Publication.applyWrite d p w = Done p1 ->
  applyWriteEvent d s w = Done s1 ->
  StateMatches d p1 s1.
Proof.
  intros Matches Decl Wtf Haw Hawe.
  pose proof (proj1 Matches) as Fit.
  pose proof (stateMatches_refines d p s Matches) as Href.
  pose proof (applyWriteEvent_preserves_fit d s w s1 Fit Wtf Hawe) as Fit1.
  pose proof (applyWriteEvent_preserves_allDeclared d s w s1 Decl Hawe) as Decl1.
  pose proof (applyWrite_skeleton d p w p1 Haw) as SkP.
  pose proof (applyWriteEvent_skeleton d s w s1 Hawe) as SkS.
  assert (Sk1 : sameSkeleton (treeData p1) s1).
  { eapply sameSkeleton_trans; [intro q; symmetry; exact (SkP q)|].
    eapply sameSkeleton_trans; [exact (proj1 (proj2 Matches)) | exact SkS]. }
  unfold Publication.applyWrite in Haw.
  destruct (partialNode (write_path w) p) as [ep| | | |] eqn:Pnp; cbn [next] in Haw; try discriminate.
  destruct (store d ep (write_address w) (write_value w)) as [ep1| | | |] eqn:StP;
    cbn [next] in Haw; try discriminate.
  unfold applyWriteEvent in Hawe.
  destruct (descend (write_path w) s) as [ns|] eqn:Ds; cbn [require next] in Hawe; [|discriminate].
  destruct (store d (fullEnv (enter ns)) (write_address w) (write_value w)) as [es1| | | |] eqn:StS;
    cbn [next] in Hawe; try discriminate.
  destruct (eventStateFit_descend_owner d s (write_path w) ns Fit Ds) as [owner [Po EnvS]].
  pose proof (stateMatches_partialNode_envFits d p s (write_path w) owner ep Matches Po Pnp) as EnvP.
  pose proof (store_preserves_envFits d owner ep (write_address w) (write_value w) ep1 EnvP (Wtf owner Po) StP)
    as EnvP1.
  pose proof (store_preserves_fullInstanceMasks d W owner (fullEnv (enter ns))
    (write_address w) (write_value w) es1 EnvS (fullInstanceMasks_fullEnv _)
    (allDeclaredAt_enter d s (write_path w) owner ns Decl Po Ds) (Wtf owner Po) StS) as FmS1.
  (* EnvFits at every path of p1 *)
  assert (HenvP1_all : forall q qown np1,
    PathOwner d q qown ->
    descend q (treeData p1) = Some np1 ->
    EnvFits d qown (enter np1)).
  { intros q qown np1 Hpo Dq1.
    pose proof (savePartialNode_data (write_path w) p ep1 p1 Haw) as HuP.
    destruct (list_eq_dec instance_id_eq_dec q (write_path w)) as [->|Hne].
    - assert (qown = owner) by exact (pathOwner_det d (write_path w) qown owner Hpo Po). subst qown.
      unfold partialNode in Pnp.
      destruct (descend (write_path w) (treeData p)) as [np0|] eqn:Dp0; cbn [require next] in Pnp; [|discriminate].
      destruct (updateAt_descend_same (write_path w) (fun n => save n (partialData ep1))
        (treeData p) np0 (treeData p1) HuP Dp0) as [out [<- Dout]].
      rewrite Dq1 in Dout. injection Dout as ->.
      intros [sym|sym] v Lk; [destruct np0; exact (EnvP1 (InstanceSlot sym) v Lk)|].
      destruct np0; cbn [lookup enter save locals] in Lk; rewrite PositiveMap.gempty in Lk; discriminate.
    - destruct (proj2 (SkP q) (ex_intro _ np1 Dq1)) as [np0 Dp0].
      pose proof (updateAt_descend_other_vars (write_path w) (fun _ => partialData ep1)
        (treeData p) (treeData p1) q np0 np1 HuP Hne Dp0 Dq1) as Hvars.
      assert (Pnq : exists eq0, partialNode q p = Done eq0 /\
        own (partialData eq0) = variables np0).
      { unfold partialNode. rewrite Dp0. cbn [require next]. eexists; split; reflexivity. }
      destruct Pnq as [eq0 [Pnq Hown]].
      pose proof (stateMatches_partialNode_envFits d p s q qown eq0 Matches Hpo Pnq) as EnvQ.
      intros [sym|sym] v Lk.
      + apply (EnvQ (InstanceSlot sym) v). cbn [lookup]. rewrite Hown, <- Hvars. exact Lk.
      + cbn [lookup enter locals] in Lk. rewrite PositiveMap.gempty in Lk. discriminate. }
  apply (stateMatches_of_refines_all_declared d p1 s1 W Fit1 Decl1 Sk1).
  - intros q eq1 Pnq1.
    unfold partialNode in Pnq1.
    destruct (descend q (treeData p1)) as [np1|] eqn:Dq1; cbn [require next] in Pnq1; [|discriminate].
    injection Pnq1 as <-.
    destruct (proj1 (Sk1 q) (ex_intro _ np1 Dq1)) as [ns1 Ds1].
    destruct (eventStateFit_descend_owner d s1 q ns1 Fit1 Ds1) as [qown [PoQ _]].
    destruct (envFits_keysDeclared_fullEnv d qown (enter np1) W (HenvP1_all q qown np1 PoQ Dq1)) as [Kd Wt].
    split; [exact Kd | exact Wt].
  - intros q qown np1 k v PoQ Dq1 Fv.
    pose proof (HenvP1_all q qown np1 PoQ Dq1 (InstanceSlot (symbolOfKey k)) v
      ltac:(cbn [lookup enter own]; now rewrite symbolOfKey_inverse, Fv)) as [l [SL _]].
    destruct (slotLayout_declared_static d W qown (symbolOfKey k) l SL) as [decl [Hds _]].
    eauto.
  - (* SnapshotRefines p1 (fullOf s1) *)
    intros q k bit b Obs1.
    rewrite <- (symbolOfKey_inverse k) in Obs1 |- *.
    set (sym := symbolOfKey k) in *.
    pose proof (savePartialNode_obs (write_path w) p ep1 p1 Haw q sym bit) as [Hsame Hother].
    destruct (list_eq_dec instance_id_eq_dec q (write_path w)) as [->|Hne].
    + rewrite (Hsame eq_refl) in Obs1.
      destruct (updateAt_descend_same (write_path w) (fun n => save n (partialData es1))
        s ns s1 Hawe Ds) as [ns1 [<- Ds1]].
      rewrite (slotBitObs_enter s1 (write_path w) _ sym bit Ds1), slotBitObs_enter_save,
              <- (partialBitObs_of_fullInstanceMasks es1 sym bit FmS1).
      destruct (store_partialBitObs d W owner ep (fullEnv (enter ns)) (write_address w) (write_value w)
        ep1 es1 EnvP EnvS (Wtf owner Po) StP StS sym bit) as [[[b0 [ObP ObS]] _] | [EqP EqS]].
      * congruence.
      * rewrite EqP in Obs1. rewrite EqS.
        rewrite (partialBitObs_fullEnv (enter ns)), <- (slotBitObs_enter s (write_path w) ns sym bit Ds).
        apply Href.
        rewrite <- (partialBitObs_partialNode p (write_path w) ep sym bit Pnp). exact Obs1.
    + rewrite (Hother Hne) in Obs1.
      pose proof (Href q (symbolKey sym) bit b Obs1) as ObsS.
      rewrite <- ObsS.
      rewrite !laneObservation_fullOf_lookup. unfold lookupEventValue.
      destruct (descend q s) as [ms|] eqn:Dms; destruct (descend q s1) as [ms1|] eqn:Dms1;
        try reflexivity;
        try (exfalso; destruct (proj1 (SkS q) (ex_intro _ ms Dms)); congruence);
        try (exfalso; destruct (proj2 (SkS q) (ex_intro _ ms1 Dms1)); congruence).
      assert (HaweFull : applyWriteEvent d s w = Done s1).
      { unfold applyWriteEvent. rewrite Ds. cbn [require next]. rewrite StS. cbn [next]. exact Hawe. }
      rewrite (applyWriteEvent_other_vars d s w s1 q ms ms1 HaweFull Hne Dms Dms1). reflexivity.
Qed.

Lemma stateMatches_applyEffect d (W : WF d) eff :
  forall p s p' s',
    StateMatches d p s ->
    AllDeclaredPresent d s ->
    (forall w owner, In w eff -> PathOwner d (write_path w) owner ->
      WriteTargetsFit d owner (write_address w) (write_value w)) ->
    Publication.applyEffect d p eff = Done p' ->
    applyEffectEvent d s eff = Done s' ->
    StateMatches d p' s'.
Proof.
  induction eff as [|w rest IH]; intros p s p' s' Matches Decl Wtf Hap Hae;
    cbn [Publication.applyEffect applyEffectEvent] in Hap, Hae.
  - injection Hap as <-. injection Hae as <-. exact Matches.
  - apply next_done in Hap as [pm [Hwp Hrp]].
    apply next_done in Hae as [sm [Hws Hrs]].
    pose proof (stateMatches_applyWrite d W p s w pm sm Matches Decl
      (fun o Ho => Wtf w o (or_introl eq_refl) Ho) Hwp Hws) as Mmid.
    pose proof (applyWriteEvent_preserves_allDeclared d s w sm Decl Hws) as Dmid.
    exact (IH pm sm p' s' Mmid Dmid (fun u o Hu Ho => Wtf u o (or_intror Hu) Ho) Hrp Hrs).
Qed.

Lemma applyEffect_app d ws1 ws2 :
  forall p,
    Publication.applyEffect d p (ws1 ++ ws2) =
    (take mid <- Publication.applyEffect d p ws1; Publication.applyEffect d mid ws2).
Proof.
  induction ws1 as [|w rest IH]; intro p; cbn [app Publication.applyEffect]; [reflexivity|].
  destruct (Publication.applyWrite d p w); cbn [next]; try reflexivity.
  apply IH.
Qed.

Lemma mergeEffects_canonical_cases d snap es after :
  Publication.mergeEffects d snap es = Done after ->
  after = snap \/
  exists es', Permutation es es' /\ Publication.applyEffect d snap (concat es') = Done after.
Proof.
  unfold Publication.mergeEffects.
  destruct (Publication.mergeEffectsUnchecked d snap es) as [mid| | | |] eqn:M;
    cbn [next]; try discriminate.
  destruct (informationCheckAt (treeDepth (treeData snap)) [] snap mid); [|discriminate].
  destruct (Nat.ltb (knownCount snap) (knownCount mid)).
  - intros [= <-]. right.
    unfold Publication.mergeEffectsUnchecked in M.
    destruct (disjointEffects (canonicalEffects es)); [|discriminate].
    destruct (CombSettling.hardErrors (map (Publication.applyWrite d snap) (concat (canonicalEffects es))))
      as [|[|[|n]]]; cbn [raiseHard] in M; try discriminate.
    exists (canonicalEffects es).
    exact (conj (canonicalEffects_permutation es) M).
  - destruct (informationCheckAt (treeDepth (treeData mid)) [] mid snap); [|discriminate].
    intros [= <-]. now left.
Qed.

Lemma effects_in_done {A : Type} (rs : list (Result A)) eff :
  In eff (effects rs) -> In (Done eff) rs.
Proof.
  induction rs as [|r rest IH]; cbn [effects]; intro H; [contradiction|].
  destruct r as [a| | | |]; try (right; exact (IH H)).
  destruct H as [<-|H]; [now left | right; exact (IH H)].
Qed.

Theorem stateMatches_round_of_consistent d clocks h before after pending s :
  StaticValid d ->
  StateMatches d before s ->
  AllDeclaredPresent d s ->
  AllCombConsistent d clocks h s ->
  round d clocks emptyComb h before = Done (after, pending) ->
  StateMatches d after s.
Proof.
  intros Valid Matches Decl Cons Hround.
  pose proof (proj1 Valid) as W.
  pose proof (proj1 Matches) as Fit.
  apply finishRound_successful_merge in Hround.
  apply mergeEffects_canonical_cases in Hround as [-> | [es' [Hperm Happ]]]; [exact Matches|].
  assert (Hsub : forall eff, In eff es' ->
    exists drv,
      In drv (enumerateDrivers d clocks (fun _ => false)) /\
      runDriver d clocks emptyComb h drv before = Done eff).
  { intros eff Hin.
    apply (Permutation_in eff (Permutation_sym Hperm)) in Hin.
    apply effects_in_done in Hin.
    apply in_map_iff in Hin as [drv [Hrun InDrv]].
    exists drv. exact (conj InDrv Hrun). }
  assert (Hfold : forall es0 p0 p1,
    StateMatches d p0 s ->
    (forall eff, In eff es0 ->
      exists drv,
        In drv (enumerateDrivers d clocks (fun _ => false)) /\
        runDriver d clocks emptyComb h drv before = Done eff) ->
    Publication.applyEffect d p0 (concat es0) = Done p1 ->
    StateMatches d p1 s).
  { clear -Valid W Fit Matches Decl Cons.
    induction es0 as [|eff rest IH]; intros p0 p1 M0 Hsrc Hap; cbn [concat] in Hap.
    - cbn [Publication.applyEffect] in Hap. injection Hap as <-. exact M0.
    - rewrite applyEffect_app in Hap. apply next_done in Hap as [pm [Heff Hrest]].
      destruct (Hsrc eff (or_introl eq_refl)) as [drv [InDrv HrunBefore]].
      assert (Hinline : forall parent child, driver_body drv <> ExternalDriver parent child).
      { intros parent child Hext.
        pose proof (enumerateDrivers_static_origin d Valid clocks (fun _ => false) drv InDrv) as Orig.
        rewrite Hext in Orig. cbn [StaticDriverOrigin] in Orig.
        destruct Orig as [_ [Hc _]]. discriminate. }
      destruct (DriverGrowth.inline_driver_growth d clocks emptyComb h drv before (fullOf s)
        (stateMatches_node_growth d before s Matches) Hinline eff HrunBefore)
        as [eff2 [HrunS <-]].
      destruct (Cons drv InDrv) as [eff0 [s' [HrunS0 [Hae Heq]]]].
      rewrite HrunS in HrunS0. injection HrunS0 as <-.
      pose proof (runDriver_writeTargetsFit d clocks h drv s eff Valid InDrv HrunS) as Wtf.
      pose proof (stateMatches_applyEffect d W eff p0 s pm s' M0 Decl Wtf Heff Hae) as Mpm'.
      pose proof (stateMatches_eventStateEq d pm s s' Fit Heq Mpm') as Mpm.
      exact (IH pm p1 Mpm (fun x Hx => Hsrc x (or_intror Hx)) Hrest). }
  exact (Hfold es' before after Matches Hsub Happ).
Qed.

Theorem reachable_stateMatches_of_consistent d clocks h start p s :
  StaticValid d ->
  StateMatches d start s ->
  AllDeclaredPresent d s ->
  AllCombConsistent d clocks h s ->
  Reachable (round d clocks emptyComb h) start p ->
  StateMatches d p s.
Proof.
  intros Valid Mstart Decl Cons Hreach.
  induction Hreach as [ | before after pending _ IH Hround]; [exact Mstart|].
  exact (stateMatches_round_of_consistent d clocks h before after pending s Valid IH Decl Cons Hround).
Qed.

Lemma maskedSettle_unpack d clocks n h i r0 settled :
  maskedSettle d clocks emptyImports n h i r0 = Done settled ->
  exists start,
    initialMaskedCycle d clocks (fun _ => None) i r0 = Done start /\
    Reachable (round d clocks emptyComb h) start settled.
Proof.
  intro Hms.
  unfold maskedSettle in Hms.
  change (importedComb emptyImports) with emptyComb in Hms.
  change (cycleChecks emptyImports) with (fun _ : InstanceId => @None (HMap -> bool)) in Hms.
  assert (Hinit : exists start, initialMaskedCycle d clocks (fun _ => None) i r0 = Done start /\
    runCapacityDesign d clocks emptyComb n h (Done start) = Done settled).
  { unfold runCapacityDesign in Hms |- *.
    destruct (uniqueInputTargets d && uniqueActivePortInternals d); [|discriminate].
    apply next_done in Hms as [start [Hi Hr]].
    exists start. split; [exact Hi|]. exact Hr. }
  destruct Hinit as [start [Hi Hr]].
  exists start. split; [exact Hi|].
  exact (proj1 (FixedPoint.capacity_design_complete d clocks emptyComb h n start settled Hr)).
Qed.

Lemma settled_stateMatches_of_consistent d clocks n h i r0 settled s :
  StaticValid d ->
  EventStateFit d s ->
  AllDeclaredPresent d s ->
  FlopsMatch d s r0 ->
  InputsMatch d clocks s i ->
  AllCombConsistent d clocks h s ->
  maskedSettle d clocks emptyImports n h i r0 = Done settled ->
  StateMatches d settled s.
Proof.
  intros Valid Fit Decl Fm Im Cons Hms.
  destruct (maskedSettle_unpack d clocks n h i r0 settled Hms) as [start [Hinit Hreach]].
  pose proof (stateMatches_initial d clocks i r0 start s (proj1 Valid) Hinit Fit Fm Im) as Mstart.
  exact (reachable_stateMatches_of_consistent d clocks h start settled s Valid Mstart Decl Cons Hreach).
Qed.

(* ========================================================================= *)
(* 2. TrsInit and TrsI Soundness and Observational Confluence                *)
(* ========================================================================= *)

Lemma initEventState_inputsMatch_zeroInputs d (W : WF d) clocks r0 s0 :
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  initEventState d r0 = Done s0 ->
  InputsMatch d clocks s0 (zeroInputs d clocks).
Proof.
  intros [_ Keys] Hinit k v Fv.
  destruct (initEventTree_spec d (rootInstance d) r0 s0 Hinit) as [_ [_ [Hvars _]]].
  pose proof (zeroInputs_fit d clocks) as [EnvZ [Hkw _]].
  destruct (Hkw k v Fv) as [sym [Hk Hik]]. subst k.
  (* Find the port/decl/layout that produced (symbolKey sym, v) in zeroInputs *)
  assert (Hzero : exists decl l,
    table_lookup symbol_id_eq_dec sym (symbol_table d) = Some decl /\
    shapeOf d (symbol_type decl) = Some l /\
    v = zeroValue l).
  { clear -Fv. cbn [variables zeroInputs] in Fv.
    induction (port_table d) as [|[pid p] rows IH]; cbn [fold_right snd] in Fv.
    - rewrite PositiveMap.gempty in Fv. discriminate.
    - destruct (inputKeyb d clocks (rootInstance d) (port_internal p)); [|exact (IH Fv)].
      destruct (table_lookup symbol_id_eq_dec (port_internal p) (symbol_table d)) as [decl|] eqn:Td;
        [|exact (IH Fv)].
      destruct (shapeOf d (symbol_type decl)) as [l|] eqn:Sh; [|exact (IH Fv)].
      destruct (symbol_id_eq_dec sym (port_internal p)) as [->|Hne].
      + rewrite PositiveMap.gss in Fv. injection Fv as <-. exists decl, l. auto.
      + rewrite PositiveMap.gso in Fv by (intro E; apply Hne; now apply symbolKey_inj).
        exact (IH Fv). }
  destruct Hzero as [decl [l [Td [Sh ->]]]].
  rewrite Hvars, overlayValues_find.
  (* sym is InputStorage, so it cannot be in r0 *)
  destruct (PositiveMap.find (symbolKey sym) (variables r0)) as [vr|] eqn:Fr0.
  - exfalso.
    inversion Keys as [? B | _ Loc _]; subst; [discriminate|].
    destruct (Loc (symbolKey sym) vr Fr0) as [Hmk _].
    rewrite symbolOfKey_symbolKey in Hmk.
    unfold maskedFlopsKeyb, flopsKeybIndexed in Hmk. rewrite symbolMap_lookup in Hmk.
    destruct Hik as [_ [_ [p [_ [_ [_ [_ [inDecl [Lin [_ Rin]]]]]]]]]].
    rewrite Lin in Hmk.
    destruct (symbol_owner inDecl), (symbol_lifetime inDecl);
      try rewrite Rin in Hmk; cbn in Hmk; rewrite ?Bool.andb_false_r in Hmk; discriminate.
  - (* sym is DeclaredStaticSymbol at rootInstance d via EnvFits + slotLayout_declared_static *)
    destruct (EnvZ (InstanceSlot sym) (zeroValue l) Fv) as [l0 [SL0 _]].
    destruct (slotLayout_declared_static d W (rootInstance d) sym l0 SL0) as [decl0 [Hds0 _]].
    assert (decl0 = decl) by (destruct Hds0 as [Td0 _]; congruence). subst decl0.
    exact (declaredZeroMap_complete d (rootInstance d) sym decl l Hds0 Sh).
Qed.

Theorem trsInit_matches_settled d clocks n h r0 settled s_init :
  StaticValid d ->
  uniqueInputTargets d = true ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  maskedSettle d clocks emptyImports n h (zeroInputs d clocks) r0 = Done settled ->
  TrsInit d clocks h r0 s_init ->
  EventStateFit d s_init /\
  AllDeclaredPresent d s_init /\
  AllCombConsistent d clocks h s_init /\
  FlopsMatch d s_init r0 /\
  InputsMatch d clocks s_init (zeroInputs d clocks) /\
  StateMatches d settled s_init.
Proof.
  intros Valid Huniq FlopsFit0 Hms [s0 [c1 [Hinit [[Hsteps Hq] <-]]]].
  destruct (initEventState_sound d r0 s0 FlopsFit0 Hinit) as [Fit0 [Decl0 Fm0]].
  pose proof (initEventState_inputsMatch_zeroInputs d (proj1 Valid) clocks r0 s0 FlopsFit0 Hinit) as Im0.
  pose proof (schedulerInv_init d clocks h s0 Fit0 Decl0) as Inv0.
  pose proof (schedulerInv_steps d clocks h _ c1 Valid Huniq Inv0 Hsteps) as Inv1.
  pose proof (proj1 Inv1) as Fit1.
  pose proof (proj1 (proj2 Inv1)) as Decl1.
  pose proof (schedulerInv_quiescent_consistent d clocks h c1 Inv1 Hq) as Cons1.
  assert (Hcomb0 : forall ev, In ev (cfg_active (mkEventConfig s0 (map EvComb (enumerateDrivers d clocks (fun _ => false))) [] [])) ->
    exists drv, ev = EvComb drv).
  { cbn [cfg_active]. intros ev Hin. apply in_map_iff in Hin as [drv [<- _]]. eauto. }
  pose proof (execSteps_comb_only_preserves_flopsMatch d clocks h r0 _ c1 Valid Huniq Inv0 Hcomb0 eq_refl Fm0 Hsteps) as Fm1.
  pose proof (execSteps_preserves_inputsMatch d clocks h (zeroInputs d clocks) _ c1 Valid Huniq
    (zeroInputs_fit d clocks) Inv0 Im0 Hsteps) as Im1.
  pose proof (settled_stateMatches_of_consistent d clocks n h (zeroInputs d clocks) r0 settled (cfg_store c1)
    Valid Fit1 Decl1 Fm1 Im1 Cons1 Hms) as Match1.
  exact (conj Fit1 (conj Decl1 (conj Cons1 (conj Fm1 (conj Im1 Match1))))).
Qed.

Theorem trsInitAt_preserves_invariants d clocks h i0 r0 s_init :
  StaticValid d ->
  uniqueInputTargets d = true ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  TrsInitAt d clocks h i0 r0 s_init ->
  EventStateFit d s_init /\
  AllDeclaredPresent d s_init /\
  AllCombConsistent d clocks h s_init /\
  FlopsMatch d s_init r0 /\
  InputsMatch d clocks s_init i0.
Proof.
  intros Valid Huniq FlopsFit0 [s0 [c1 [Hinit [[Hsteps Hq] <-]]]].
  destruct (initEventStateAt_sound d clocks i0 r0 s0 FlopsFit0 Hinit)
    as [Fit0 [Decl0 [Fm0 [Im0 Ifit0]]]].
  pose proof (schedulerInv_init d clocks h s0 Fit0 Decl0) as Inv0.
  pose proof (schedulerInv_steps d clocks h _ c1 Valid Huniq Inv0 Hsteps) as Inv1.
  pose proof (proj1 Inv1) as Fit1.
  pose proof (proj1 (proj2 Inv1)) as Decl1.
  pose proof (schedulerInv_quiescent_consistent d clocks h c1 Inv1 Hq) as Cons1.
  assert (Hcomb0 : forall ev,
    In ev (cfg_active (mkEventConfig s0 (map EvComb (enumerateDrivers d clocks (fun _ => false))) [] [])) ->
    exists drv, ev = EvComb drv).
  { cbn [cfg_active]. intros ev Hin. apply in_map_iff in Hin as [drv [<- _]]. eauto. }
  pose proof (execSteps_comb_only_preserves_flopsMatch d clocks h r0 _ c1 Valid Huniq Inv0 Hcomb0 eq_refl Fm0 Hsteps) as Fm1.
  pose proof (execSteps_preserves_inputsMatch d clocks h i0 _ c1 Valid Huniq Ifit0 Inv0 Im0 Hsteps) as Im1.
  exact (conj Fit1 (conj Decl1 (conj Cons1 (conj Fm1 Im1)))).
Qed.

Theorem trsInitAt_matches_settled d clocks n h i0 r0 settled s_init :
  StaticValid d ->
  uniqueInputTargets d = true ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  maskedSettle d clocks emptyImports n h i0 r0 = Done settled ->
  TrsInitAt d clocks h i0 r0 s_init ->
  EventStateFit d s_init /\
  AllDeclaredPresent d s_init /\
  AllCombConsistent d clocks h s_init /\
  FlopsMatch d s_init r0 /\
  InputsMatch d clocks s_init i0 /\
  StateMatches d settled s_init.
Proof.
  intros Valid Huniq FlopsFit0 Hms Hinit.
  destruct (trsInitAt_preserves_invariants d clocks h i0 r0 s_init Valid Huniq FlopsFit0 Hinit)
    as (Fit1 & Decl1 & Cons1 & Fm1 & Im1).
  pose proof (settled_stateMatches_of_consistent d clocks n h i0 r0 settled s_init
    Valid Fit1 Decl1 Fm1 Im1 Cons1 Hms) as Match1.
  exact (conj Fit1 (conj Decl1 (conj Cons1 (conj Fm1 (conj Im1 Match1))))).
Qed.

Theorem trsI_matches_settled d clocks n h ports i r0 settled o s_prev s_mid :
  StaticValid d ->
  uniqueInputTargets d = true ->
  EventStateFit d s_prev ->
  AllDeclaredPresent d s_prev ->
  FlopsMatch d s_prev r0 ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  AllCombConsistent d clocks h s_prev ->
  maskedSettle d clocks emptyImports n h i r0 = Done settled ->
  extractPartialOutputs ports settled = Done o ->
  TrsI d clocks h i s_prev s_mid ->
  EventStateFit d s_mid /\
  AllDeclaredPresent d s_mid /\
  AllCombConsistent d clocks h s_mid /\
  FlopsMatch d s_mid r0 /\
  InputsMatch d clocks s_mid i /\
  StateMatches d settled s_mid /\
  extractOutputs ports s_mid = Done o.
Proof.
  intros Valid Huniq FitP DeclP FmP FlopsFit0 ConsP Hms Hout [s0 [c1 [Hw [[Hsteps Hq] <-]]]].
  destruct (writeRootInputs_sound d clocks s_prev i s0 FitP Hw) as [Fit0 [Im0 [Ifit _]]].
  pose proof (writeRootInputs_preserves_allDeclared d clocks s_prev i s0 DeclP Hw) as Decl0.
  pose proof (writeRootInputs_preserves_flopsMatch d clocks s_prev i r0 s0 FlopsFit0 FmP Hw) as Fm0.
  pose proof (schedulerInv_trsI_start d clocks h s_prev i s0 Valid FitP DeclP ConsP Hw) as Inv0.
  pose proof (schedulerInv_steps d clocks h _ c1 Valid Huniq Inv0 Hsteps) as Inv1.
  pose proof (proj1 Inv1) as Fit1.
  pose proof (proj1 (proj2 Inv1)) as Decl1.
  pose proof (schedulerInv_quiescent_consistent d clocks h c1 Inv1 Hq) as Cons1.
  assert (Hcomb0 : forall ev, In ev (cfg_active (mkEventConfig s0 (map EvComb (triggeredComb d clocks s_prev s0)) [] [])) ->
    exists drv, ev = EvComb drv).
  { cbn [cfg_active]. intros ev Hin. apply in_map_iff in Hin as [drv [<- _]]. eauto. }
  pose proof (execSteps_comb_only_preserves_flopsMatch d clocks h r0 _ c1 Valid Huniq Inv0 Hcomb0 eq_refl Fm0 Hsteps) as Fm1.
  pose proof (execSteps_preserves_inputsMatch d clocks h i _ c1 Valid Huniq Ifit Inv0 Im0 Hsteps) as Im1.
  pose proof (settled_stateMatches_of_consistent d clocks n h i r0 settled (cfg_store c1)
    Valid Fit1 Decl1 Fm1 Im1 Cons1 Hms) as Match1.
  pose proof (extractOutputs_of_stateMatches d ports settled (cfg_store c1) o Match1 Hout) as Hout1.
  exact (conj Fit1 (conj Decl1 (conj Cons1 (conj Fm1 (conj Im1 (conj Match1 Hout1)))))).
Qed.

Theorem trsI_observational_confluence d clocks n h ports i r0 settled o s_prev s_mid1 s_mid2 :
  StaticValid d ->
  uniqueInputTargets d = true ->
  EventStateFit d s_prev ->
  AllDeclaredPresent d s_prev ->
  FlopsMatch d s_prev r0 ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  AllCombConsistent d clocks h s_prev ->
  maskedSettle d clocks emptyImports n h i r0 = Done settled ->
  extractPartialOutputs ports settled = Done o ->
  TrsI d clocks h i s_prev s_mid1 ->
  TrsI d clocks h i s_prev s_mid2 ->
  StateMatches d settled s_mid1 /\
  StateMatches d settled s_mid2 /\
  extractOutputs ports s_mid1 = Done o /\
  extractOutputs ports s_mid2 = Done o /\
  FlopsMatch d s_mid1 r0 /\
  FlopsMatch d s_mid2 r0 /\
  InputsMatch d clocks s_mid1 i /\
  InputsMatch d clocks s_mid2 i.
Proof.
  intros Valid Huniq FitP DeclP FmP FlopsFit0 ConsP Hms Hout H1 H2.
  destruct (trsI_matches_settled d clocks n h ports i r0 settled o s_prev s_mid1
    Valid Huniq FitP DeclP FmP FlopsFit0 ConsP Hms Hout H1)
    as (_ & _ & _ & Fm1 & Im1 & M1 & O1).
  destruct (trsI_matches_settled d clocks n h ports i r0 settled o s_prev s_mid2
    Valid Huniq FitP DeclP FmP FlopsFit0 ConsP Hms Hout H2)
    as (_ & _ & _ & Fm2 & Im2 & M2 & O2).
  exact (conj M1 (conj M2 (conj O1 (conj O2 (conj Fm1 (conj Fm2 (conj Im1 Im2))))))).
Qed.

(* ========================================================================= *)
(* 3. AllPresentKnown and Latch-Free Strict Confluence                       *)
(* ========================================================================= *)

Definition AllPresentKnown (settled : PartialHMap) (s : EventState) : Prop :=
  forall path ns k v,
    descend path s = Some ns ->
    PositiveMap.find k (variables ns) = Some v ->
    forall bit, (bit < valueWidth v)%N ->
      exists b, laneObservation settled path k bit = Some b.

Lemma sizeOf_pos l : (0 < sizeOf l)%N.
Proof.
  induction l as [p|r el IH]; cbn [sizeOf]; [unfold width; lia | unfold extent; nia].
Qed.

Lemma eventStateFit_valueWidth_pos d s path n k v :
  EventStateFit d s ->
  descend path s = Some n ->
  PositiveMap.find k (variables n) = Some v ->
  (0 < valueWidth v)%N.
Proof.
  intros Fit D Fv.
  destruct (eventStateFit_descend_owner d s path n Fit D) as [owner [_ Env]].
  destruct (Env (InstanceSlot (symbolOfKey k)) v
    ltac:(cbn [lookup enter own]; now rewrite symbolOfKey_inverse, Fv)) as [l [_ Vf]].
  rewrite (valueWidth_conforms l v (proj2 (conforms_exact l v) Vf)).
  exact (sizeOf_pos l).
Qed.

Theorem latch_free_strict_confluence d settled s1 s2 :
  WF d ->
  StateMatches d settled s1 ->
  StateMatches d settled s2 ->
  AllPresentKnown settled s1 ->
  AllPresentKnown settled s2 ->
  EventStateEq s1 s2.
Proof.
  intros W M1 M2 K1 K2.
  pose proof (stateMatches_refines d settled s1 M1) as R1.
  pose proof (stateMatches_refines d settled s2 M2) as R2.
  apply (eventStateEq_of_all_known d settled s1 s2 W M1 M2); [|exact K1].
  intros path n1 n2 k D1 D2. split; intro Hnone.
  - destruct (PositiveMap.find k (variables n2)) as [v2|] eqn:F2; [|reflexivity].
    exfalso.
    pose proof (eventStateFit_valueWidth_pos d s2 path n2 k v2 (proj1 M2) D2 F2) as W2.
    destruct (K2 path n2 k v2 D2 F2 0%N W2) as [b ObsP].
    pose proof (R1 path k 0%N b ObsP) as Obs1.
    apply laneObservation_present in Obs1 as [n1' [v1 [D1' [F1' _]]]].
    cbn [treeData fullOf] in D1'. congruence.
  - destruct (PositiveMap.find k (variables n1)) as [v1|] eqn:F1; [|reflexivity].
    exfalso.
    pose proof (eventStateFit_valueWidth_pos d s1 path n1 k v1 (proj1 M1) D1 F1) as W1.
    destruct (K1 path n1 k v1 D1 F1 0%N W1) as [b ObsP].
    pose proof (R2 path k 0%N b ObsP) as Obs2.
    apply laneObservation_present in Obs2 as [n2' [v2 [D2' [F2' _]]]].
    cbn [treeData fullOf] in D2'. congruence.
Qed.

Definition AllDrivenKnown (d : TypedDesign) (clocks : list SymbolId)
    (settled : PartialHMap) (s : EventState) : Prop :=
  forall path ns k v,
    descend path s = Some ns ->
    PositiveMap.find k (variables ns) = Some v ->
    forall bit, (bit < valueWidth v)%N ->
      DrivenLane d clocks path (symbolOfKey k) bit ->
      exists b, laneObservation settled path k bit = Some b.

Theorem latch_free_strict_confluence_driven d clocks settled s1 s2 :
  WF d ->
  StateMatches d settled s1 ->
  StateMatches d settled s2 ->
  (forall path n1 n2 k,
    descend path s1 = Some n1 ->
    descend path s2 = Some n2 ->
    (PositiveMap.find k (variables n1) = None <->
     PositiveMap.find k (variables n2) = None)) ->
  (forall path sym bit,
    ~ DrivenLane d clocks path sym bit ->
    laneObservation (fullOf s1) path (symbolKey sym) bit =
    laneObservation (fullOf s2) path (symbolKey sym) bit) ->
  AllDrivenKnown d clocks settled s1 ->
  EventStateEq s1 s2.
Proof.
  intros W M1 M2 SameDom NonDrv Known.
  pose proof (stateMatches_refines d settled s1 M1) as R1.
  pose proof (stateMatches_refines d settled s2 M2) as R2.
  destruct M1 as [Fit1 [Sk1 _]]. destruct M2 as [Fit2 [Sk2 _]].
  split; [exact (eventStateFit_sameSkeleton d s1 s2 Fit1 Fit2)|].
  intros path n1 n2 k D1 D2.
  destruct (PositiveMap.find k (variables n1)) as [v1|] eqn:F1;
  destruct (PositiveMap.find k (variables n2)) as [v2|] eqn:F2;
    try reflexivity.
  - f_equal.
    destruct (eventStateFit_descend_owner d s1 path n1 Fit1 D1) as [o1 [Own1 Env1]].
    destruct (eventStateFit_descend_owner d s2 path n2 Fit2 D2) as [o2 [Own2 Env2]].
    assert (o1 = o2) by exact (pathOwner_det d path o1 o2 Own1 Own2). subst o2.
    destruct (Env1 (InstanceSlot (symbolOfKey k)) v1
      ltac:(cbn [lookup enter own]; now rewrite symbolOfKey_inverse, F1))
      as [l1 [SL1 Vf1]].
    destruct (Env2 (InstanceSlot (symbolOfKey k)) v2
      ltac:(cbn [lookup enter own]; now rewrite symbolOfKey_inverse, F2))
      as [l2 [SL2 Vf2]].
    destruct SL1 as [sym1 [decl1 [Td1 [So1 At1]]]].
    destruct SL2 as [sym2 [decl2 [Td2 [So2 At2]]]].
    pose proof (slotOf_instance_slot o1 sym1 decl1 (symbolOfKey k) So1) as <-.
    pose proof (slotOf_instance_slot o1 sym2 decl2 (symbolOfKey k) So2) as <-.
    assert (decl1 = decl2) by congruence. subst decl2.
    destruct W as [[TU [FU _]] _].
    destruct At1 as [h1 H1]. destruct At2 as [h2 H2].
    assert (l1 = l2) by exact (layout_unique d TU FU _ _ _ _ _ H1 H2). subst l2.
    pose proof (proj2 (conforms_exact l1 v1) Vf1) as Cf1.
    pose proof (proj2 (conforms_exact l1 v2) Vf2) as Cf2.
    assert (W12 : linearWidth v1 = linearWidth v2)
      by (rewrite (linearWidth_conforms l1 v1 Cf1), (linearWidth_conforms l1 v2 Cf2); reflexivity).
    assert (Hobs : forall bit, (bit < valueWidth v1)%N ->
      N.testbit (linearValue v1) bit = N.testbit (linearValue v2) bit).
    { intros bit Bit.
      destruct (laneObservation settled path k bit) as [b|] eqn:ObsP.
      - pose proof (R1 path k bit b ObsP) as O1.
        pose proof (R2 path k bit b ObsP) as O2.
        rewrite (laneObservation_fullOf_present s1 path k bit n1 v1 D1 F1
          ltac:(rewrite linearWidth_eq_valueWidth; exact Bit)) in O1.
        rewrite (laneObservation_fullOf_present s2 path k bit n2 v2 D2 F2
          ltac:(rewrite <- W12, linearWidth_eq_valueWidth; exact Bit)) in O2.
        congruence.
      - assert (Hnd : ~ DrivenLane d clocks path (symbolOfKey k) bit).
        { intro Hdr.
          destruct (Known path n1 k v1 D1 F1 bit Bit Hdr) as [b Hb].
          congruence. }
        pose proof (NonDrv path (symbolOfKey k) bit Hnd) as Hobs12.
        rewrite symbolOfKey_inverse in Hobs12.
        rewrite (laneObservation_fullOf_present s1 path k bit n1 v1 D1 F1
          ltac:(rewrite linearWidth_eq_valueWidth; exact Bit)) in Hobs12.
        rewrite (laneObservation_fullOf_present s2 path k bit n2 v2 D2 F2
          ltac:(rewrite <- W12, linearWidth_eq_valueWidth; exact Bit)) in Hobs12.
        congruence. }
    assert (H12 : ValueLaneLe v1 (fullMask v1) v2 (fullMask v2)).
    { apply (valueLaneLe_of_conforms_observations l1 v1 v2 _ _ Cf1 Cf2).
      intros bit Bit _. split.
      - unfold fullMask. apply N.ones_spec_low.
        rewrite (valueWidth_eq_linearWidth v2), <- W12, <- (valueWidth_eq_linearWidth v1).
        exact Bit.
      - exact (Hobs bit Bit). }
    assert (H21 : ValueLaneLe v2 (fullMask v2) v1 (fullMask v1)).
    { apply (valueLaneLe_of_conforms_observations l1 v2 v1 _ _ Cf2 Cf1).
      intros bit Bit _.
      assert (Bit1 : (bit < valueWidth v1)%N)
        by (rewrite valueWidth_eq_linearWidth, W12, <- valueWidth_eq_linearWidth; exact Bit).
      split.
      - unfold fullMask. apply N.ones_spec_low. exact Bit1.
      - symmetry. exact (Hobs bit Bit1). }
    pose proof (valueLaneLe_canonical_eq v1 (fullMask v1) v2 (fullMask v2) H12 H21) as Hceq.
    rewrite (canonicalValue_known v1 (fullMask v1) (proj2 (coversWidth_iff _ _) (N.land_diag _))) in Hceq.
    rewrite (canonicalValue_known v2 (fullMask v2) (proj2 (coversWidth_iff _ _) (N.land_diag _))) in Hceq.
    exact Hceq.
  - exfalso. pose proof (proj2 (SameDom path n1 n2 k D1 D2) F2). congruence.
  - exfalso. pose proof (proj1 (SameDom path n1 n2 k D1 D2) F1). congruence.
Qed.

Corollary trsI_latch_free_strict_confluence d clocks n h ports i r0 settled o s_prev s_mid1 s_mid2 :
  StaticValid d ->
  uniqueInputTargets d = true ->
  EventStateFit d s_prev ->
  AllDeclaredPresent d s_prev ->
  FlopsMatch d s_prev r0 ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  AllCombConsistent d clocks h s_prev ->
  maskedSettle d clocks emptyImports n h i r0 = Done settled ->
  extractPartialOutputs ports settled = Done o ->
  TrsI d clocks h i s_prev s_mid1 ->
  TrsI d clocks h i s_prev s_mid2 ->
  AllDrivenKnown d clocks settled s_mid1 ->
  EventStateEq s_mid1 s_mid2.
Proof.
  intros Valid Huniq FitP DeclP FmP FlopsFit0 ConsP Hms Hout H1 H2 K1.
  destruct (trsI_observational_confluence d clocks n h ports i r0 settled o s_prev s_mid1 s_mid2
    Valid Huniq FitP DeclP FmP FlopsFit0 ConsP Hms Hout H1 H2) as (M1 & M2 & _).
  destruct (trsI_preserves_keys_and_nondriven d clocks h i s_prev s_mid1
    Valid Huniq FitP DeclP ConsP H1) as [Hkey1 Hnd1].
  destruct (trsI_preserves_keys_and_nondriven d clocks h i s_prev s_mid2
    Valid Huniq FitP DeclP ConsP H2) as [Hkey2 Hnd2].
  apply (latch_free_strict_confluence_driven d clocks settled s_mid1 s_mid2
    (proj1 Valid) M1 M2); [| |exact K1].
  - intros path n1 n2 k D1 D2.
    pose proof (eventStateFit_sameSkeleton d s_prev s_mid1 FitP (proj1 M1)) as Sk01.
    destruct (proj2 (Sk01 path) (ex_intro _ n1 D1)) as [n0 D0].
    pose proof (Hkey1 path n0 n1 k D0 D1) as E1.
    pose proof (Hkey2 path n0 n2 k D0 D2) as E2.
    tauto.
  - intros path sym bit Hnd.
    rewrite (Hnd1 path sym bit Hnd), (Hnd2 path sym bit Hnd). reflexivity.
Qed.

(* ========================================================================= *)
(* 4. TrsC Soundness, Observational Confluence, and Strict Confluence        *)
(* ========================================================================= *)

Definition edgeEffectOn (d : TypedDesign) (h : nat) (settled : PartialHMap)
    (e : LocatedEdge) : Writes * Writes :=
  match partialNode (edge_path e) settled with
  | Done ep =>
      match isolatedEdge d h ep (edge_proc e) with
      | Done eff => eff
      | _ => ([], [])
      end
  | _ => ([], [])
  end.

Lemma edgeEffectOn_spec d h settled u e ep :
  edgeTree d emptyExternalUpdate (List.length (instance_table d)) h (rootInstance d) settled = Done u ->
  In e (enumerateEdges d) ->
  partialNode (edge_path e) settled = Done ep ->
  isolatedEdge d h ep (edge_proc e) = Done (edgeEffectOn d h settled e).
Proof.
  intros Htree Hin Hpn.
  destruct (edgeTree_isolatedEdge_done d h settled u Htree e Hin) as [ep0 [bs [ns [Hpn0 Hie]]]].
  assert (ep0 = ep) by congruence. subst ep0.
  unfold edgeEffectOn. rewrite Hpn, Hie. reflexivity.
Qed.

Fixpoint activeEdges (q : list ActiveEvent) : list LocatedEdge :=
  match q with
  | [] => []
  | EvEdge e :: rest => e :: activeEdges rest
  | _ :: rest => activeEdges rest
  end.

Fixpoint activeNbas (q : list ActiveEvent) : list NbaEvent :=
  match q with
  | [] => []
  | EvNBA ev :: rest => ev :: activeNbas rest
  | _ :: rest => activeNbas rest
  end.

Definition edgeNbaEvents (eff_of : LocatedEdge -> Writes * Writes)
    (es : list LocatedEdge) : list NbaEvent :=
  flat_map (fun e => match snd (eff_of e) with
    | [] => []
    | ns => [mkNbaEvent (edge_path e) ns]
    end) es.

Lemma activeEdges_app l1 l2 :
  activeEdges (l1 ++ l2) = activeEdges l1 ++ activeEdges l2.
Proof.
  induction l1 as [|[| | ] rest IH]; cbn [app activeEdges]; try exact IH; [reflexivity | now f_equal].
Qed.

Lemma activeEdges_map_EvComb ds :
  activeEdges (map EvComb ds) = [].
Proof. induction ds; cbn; auto. Qed.

Lemma activeEdges_map_EvEdge es :
  activeEdges (map EvEdge es) = es.
Proof. induction es; cbn; congruence. Qed.

Lemma activeEdges_map_EvNBA ns :
  activeEdges (map EvNBA ns) = [].
Proof. induction ns; cbn; auto. Qed.

Lemma activeNbas_app l1 l2 :
  activeNbas (l1 ++ l2) = activeNbas l1 ++ activeNbas l2.
Proof.
  induction l1 as [|[| | ] rest IH]; cbn [app activeNbas]; try exact IH; [reflexivity | now f_equal].
Qed.

Lemma activeNbas_map_EvComb ds :
  activeNbas (map EvComb ds) = [].
Proof. induction ds; cbn; auto. Qed.

Lemma activeNbas_map_EvEdge es :
  activeNbas (map EvEdge es) = [].
Proof. induction es; cbn; auto. Qed.

Lemma activeNbas_map_EvNBA ns :
  activeNbas (map EvNBA ns) = ns.
Proof. induction ns; cbn; congruence. Qed.

Lemma edgeNbaEvents_app eff_of es1 es2 :
  edgeNbaEvents eff_of (es1 ++ es2) = edgeNbaEvents eff_of es1 ++ edgeNbaEvents eff_of es2.
Proof. unfold edgeNbaEvents. apply flat_map_app. Qed.

Lemma edgeNbaEvents_filter eff_of es :
  edgeNbaEvents eff_of es =
  map (fun e => mkNbaEvent (edge_path e) (snd (eff_of e)))
      (filter (fun e => match snd (eff_of e) with [] => false | _ => true end) es).
Proof.
  induction es as [|e rest IH]; cbn [edgeNbaEvents flat_map filter map]; [reflexivity|].
  destruct (snd (eff_of e)) as [|w ws] eqn:E; cbn [app map].
  - exact IH.
  - f_equal; [f_equal; symmetry; exact E | exact IH].
Qed.

Lemma map_split_cons {A B : Type} (f : A -> B) (xs : list A) (a : list B) (y : B) (b : list B) :
  map f xs = a ++ y :: b ->
  exists p1 x p2, xs = p1 ++ x :: p2 /\ map f p1 = a /\ f x = y /\ map f p2 = b.
Proof.
  revert a. induction xs as [|x xs IH]; intros a H.
  - destruct a; discriminate.
  - destruct a as [|h t]; cbn [map app] in H.
    + injection H as Hy Hrest. exists [], x, xs. repeat split; assumption.
    + injection H as Hh Hrest.
      destruct (IH t Hrest) as [p1 [x0 [p2 [-> [Hp1 [Hx0 Hp2]]]]]].
      exists (x :: p1), x0, p2.
      split; [reflexivity | split; [cbn [map]; congruence | exact (conj Hx0 Hp2)]].
Qed.

Lemma NoDup_app_disjoint {A : Type} (l1 l2 : list A) :
  NoDup (l1 ++ l2) ->
  forall x, In x l1 -> In x l2 -> False.
Proof.
  induction l1 as [|a rest IH]; intros Hnd x H1 H2; [contradiction|].
  cbn [app] in Hnd. inversion Hnd as [|? ? Hni Hnd']; subst.
  destruct H1 as [<-|H1]; [apply Hni, in_or_app; now right | exact (IH Hnd' x H1 H2)].
Qed.

(* Two-phase TrsC inductive invariant *)
Definition TrsCInv (d : TypedDesign) (clocks : list SymbolId) (h : nat)
    (settled : PartialHMap) (s_mid : EventState) (c : EventConfig) : Prop :=
  let eff_of := edgeEffectOn d h settled in
  SchedulerInv d clocks h c /\
  ((exists done_edges,
      activeNbas (cfg_active c) = [] /\
      Permutation (done_edges ++ activeEdges (cfg_active c)) (enumerateEdges d) /\
      cfg_nba c = edgeNbaEvents eff_of done_edges /\
      EdgeReplay d eff_of done_edges [] s_mid (cfg_store c) /\
      (forall q sym bit,
        ChangedLane s_mid (cfg_store c) q sym bit ->
        exists e_done sp,
          In e_done done_edges /\
          Influences (combFlows d) (bodyWrites d true (edge_proc e_done)) sp /\
          SpanCoversLane sp sym bit)) \/
   (exists all_blks done_nbas pending_nbas s_barrier,
      activeEdges (cfg_active c) = [] /\
      cfg_nba c = [] /\
      Permutation all_blks (enumerateEdges d) /\
      NoDup (done_nbas ++ pending_nbas) /\
      (forall e, In e (done_nbas ++ pending_nbas) -> In e (enumerateEdges d)) /\
      (forall e, In e (enumerateEdges d) -> snd (eff_of e) <> [] -> In e (done_nbas ++ pending_nbas)) /\
      activeNbas (cfg_active c) =
        map (fun e => mkNbaEvent (edge_path e) (snd (eff_of e))) pending_nbas /\
      EdgeReplay d eff_of all_blks [] s_mid s_barrier /\
      EdgeReplay d eff_of [] done_nbas s_barrier (cfg_store c))).

Lemma trsCInv_init d clocks h settled s_mid :
  EventStateFit d s_mid ->
  AllDeclaredPresent d s_mid ->
  AllCombConsistent d clocks h s_mid ->
  TrsCInv d clocks h settled s_mid
    (mkEventConfig s_mid (map EvEdge (enumerateEdges d)) [] []).
Proof.
  intros Fit Decl Cons.
  split; [exact (schedulerInv_trsC_start d clocks h s_mid Fit Decl Cons)|].
  left. exists []. cbn [cfg_store cfg_active cfg_nba].
  rewrite activeNbas_map_EvEdge, activeEdges_map_EvEdge.
  repeat split.
  - apply Permutation_refl.
  - apply ER_refl.
  - intros q sym bit Hch. exfalso. exact (Hch eq_refl).
Qed.

Lemma trsCInv_step d clocks h settled u s_mid c c' :
  StaticValid d ->
  uniqueInputTargets d = true ->
  StateMatches d settled s_mid ->
  AllDeclaredPresent d s_mid ->
  AllCombConsistent d clocks h s_mid ->
  edgeTree d emptyExternalUpdate (List.length (instance_table d)) h (rootInstance d) settled = Done u ->
  TrsCInv d clocks h settled s_mid c ->
  ExecStep d clocks h c c' ->
  TrsCInv d clocks h settled s_mid c'.
Proof.
  intros Valid Huniq Matches DeclMid ConsMid Htree [Inv Hphase] Hstep.
  pose proof (proj1 Valid) as W.
  pose proof (proj1 Matches) as FitMid.
  pose proof (schedulerInv_step d clocks h c c' Valid Huniq Inv Hstep) as Inv'.
  pose proof (proj1 Inv) as FitC.
  pose proof (proj1 (proj2 Inv)) as DeclC.
  pose proof (proj1 Inv') as FitC'.
  pose proof (proj1 (proj2 Inv')) as DeclC'.
  split; [exact Inv'|].
  set (eff_of := edgeEffectOn d h settled) in *.
  destruct Hphase as
    [(done_edges & HnoNba & Hperm & HnbaEq & Hrep & Hprov) |
     (all_blks & done_nbas & pending_nbas & s_barrier &
      HnoEdge & HnbaNil & HpermB & HndN & HsubN & HcovN & HactN & HrepB & HrepN)].
  - (* Phase 1 *)
    inversion Hstep; subst; cbn [cfg_store cfg_active cfg_nba cfg_faults] in *.
    + (* StepCombDone *)
      left. exists done_edges.
      rewrite !activeNbas_app, activeNbas_map_EvComb, app_nil_r.
      rewrite !activeEdges_app, activeEdges_map_EvComb, app_nil_r.
      rewrite activeNbas_app in HnoNba. cbn [activeNbas] in HnoNba.
      rewrite activeEdges_app in Hperm. cbn [activeEdges] in Hperm.
      assert (InDrv : In drv (enumerateDrivers d clocks (fun _ => false))).
      { destruct Inv as (_ & _ & HcAct & _).
        apply HcAct. apply in_or_app; right; now left. }
      repeat split; try assumption.
      * (* EdgeReplay via ER_nonpersist *)
        replace done_edges with (done_edges ++ []) by apply app_nil_r.
        apply (edgeReplay_trans_blocks d eff_of done_edges s_mid s Hrep [] [] s').
        apply (ER_nonpersist d eff_of [] [] s s' s' FitC' DeclC'); [|apply ER_refl].
        intros q owner sym bit Po Hch.
        exact (comb_write_disjoint_persistent d clocks drv q owner sym bit Valid InDrv
          (runDriver_write_footprint d clocks h drv s eff s' Valid InDrv FitC DeclC H H0 q sym bit Hch)).
      * (* ChangedLane provenance *)
        intros q' sym' bit' Hch'.
        destruct (ChangedLane_dec s_mid s q' sym' bit') as [HchMid | HnchMid];
          [exact (Hprov q' sym' bit' HchMid)|].
        assert (HchSS' : ChangedLane s s' q' sym' bit').
        { intro EqSS'. apply Hch'.
          unfold ChangedLane in HnchMid.
          destruct (option_eq_dec_local Bool.bool_dec
            (laneObservation (fullOf s_mid) q' (symbolKey sym') bit')
            (laneObservation (fullOf s) q' (symbolKey sym') bit')); [congruence | contradiction]. }
        pose proof (runDriver_write_footprint d clocks h drv s eff s' Valid InDrv FitC DeclC H H0
          q' sym' bit' HchSS') as Hwl.
        destruct (driverTriggeredBy d s_mid s drv) eqn:Htrig.
        -- apply driverTriggeredBy_spec in Htrig as [q [sym [bit [HchIn Hrl]]]].
           destruct (Hprov q sym bit HchIn) as [e_done [sp_in [InDone [HinfIn HcovIn]]]].
           destruct (comb_driver_influences_step d clocks drv (bodyWrites d true (edge_proc e_done))
             sp_in q sym bit q' sym' bit' Valid InDrv HinfIn Hrl HcovIn Hwl) as [sp_out [HinfOut HcovOut]].
           exists e_done, sp_out. exact (conj InDone (conj HinfOut HcovOut)).
        -- exfalso.
           assert (HnoR : forall q sym bit, DriverReadLane d drv q sym bit -> ~ ChangedLane s_mid s q sym bit).
           { intros q sym bit Hrl HchIn.
             assert (Ht : driverTriggeredBy d s_mid s drv = true)
               by (apply driverTriggeredBy_spec; exists q, sym, bit; exact (conj HchIn Hrl)).
             congruence. }
           pose proof (runDriver_read_locality d clocks h drv s_mid s Valid InDrv FitMid FitC HnoR) as Hloc.
           destruct (ConsMid drv InDrv) as [eff0 [s0' [HrunMid [HaeMid HeqMid]]]].
           rewrite HrunMid, H in Hloc. injection Hloc as <-.
           pose proof (runDriver_writeTargetsFit d clocks h drv s_mid eff0 Valid InDrv HrunMid) as Wtf0.
           destruct (applyEffectEvent_transfer d W eff0 s_mid s s0' FitMid FitC DeclMid DeclC Wtf0 HaeMid)
             as [s'' [Hae'' Htr]].
           rewrite H0 in Hae''. injection Hae'' as <-.
           destruct (Htr q' sym' bit') as [[[b [Ob0 Ob']] _] | [_ EqSS']].
           ++ pose proof (eventStateEq_same_obs s_mid s0' q' sym' bit' HeqMid) as EqMid.
              unfold ChangedLane in HnchMid, HchSS'.
              destruct (option_eq_dec_local Bool.bool_dec
                (laneObservation (fullOf s_mid) q' (symbolKey sym') bit')
                (laneObservation (fullOf s) q' (symbolKey sym') bit')) as [EqMS|];
                [|contradiction].
              apply HchSS'. congruence.
           ++ apply HchSS'. symmetry. exact EqSS'.
    + (* StepCombUnsafe *)
      left. exists done_edges.
      rewrite activeNbas_app in HnoNba |- *. cbn [activeNbas] in HnoNba.
      rewrite activeEdges_app in Hperm |- *. cbn [activeEdges] in Hperm.
      repeat split; assumption.
    + (* StepCombMissing *)
      left. exists done_edges.
      rewrite activeNbas_app in HnoNba |- *. cbn [activeNbas] in HnoNba.
      rewrite activeEdges_app in Hperm |- *. cbn [activeEdges] in Hperm.
      repeat split; assumption.
    + (* StepCombExhausted *)
      left. exists done_edges.
      rewrite activeNbas_app in HnoNba |- *. cbn [activeNbas] in HnoNba.
      rewrite activeEdges_app in Hperm |- *. cbn [activeEdges] in Hperm.
      repeat split; assumption.
    + (* StepEdge *)
      left. exists (done_edges ++ [e]).
      rewrite !activeNbas_app, activeNbas_map_EvComb, app_nil_r.
      rewrite !activeEdges_app, activeEdges_map_EvComb, app_nil_r.
      rewrite activeNbas_app in HnoNba. cbn [activeNbas] in HnoNba.
      rewrite activeEdges_app in Hperm. cbn [activeEdges] in Hperm.
      assert (InE : In e (enumerateEdges d)).
      { apply (Permutation_in e Hperm). apply in_or_app; right; apply in_or_app; right; now left. }
      assert (HndAll : NoDup (done_edges ++ activeEdges l1 ++ e :: activeEdges l2))
        by exact (Permutation_NoDup (Permutation_sym Hperm) (enumerateEdges_NoDup d W)).
      assert (HnotDone : ~ In e done_edges).
      { intro Hin.
        eapply (NoDup_app_disjoint done_edges (activeEdges l1 ++ e :: activeEdges l2) HndAll e Hin).
        apply in_or_app; right; now left. }
      destruct (enumerateEdges_props d e InE) as [HpoE [InRowE [InProcE _]]].
      (* Prove no read lane of e changed since s_mid *)
      assert (Hunch : forall q sym bit,
        EdgeReadLane d (edge_path e) (edge_proc e) q sym bit ->
        ~ ChangedLane s_mid s q sym bit).
      { intros q sym bit Hrl Hch.
        destruct (Hprov q sym bit Hch) as [e_done [sp [InDone [Hinf Hcov]]]].
        assert (InDoneE : In e_done (enumerateEdges d))
          by (apply (Permutation_in e_done Hperm); apply in_or_app; now left).
        assert (HneE : e_done <> e) by (intro Eq; subst e_done; exact (HnotDone InDone)).
        assert (HneId : edge_proc_id e_done <> edge_proc_id e)
          by (intro Eq; apply HneE; exact (enumerateEdges_id_inj d W e_done e InDoneE InE Eq)).
        destruct (enumerateEdges_props d e_done InDoneE) as [_ [InRowDone _]].
        exact (proj2 (no_cross_edge_race_lifts d (edge_proc_id e_done) (edge_proc e_done)
          (edge_proc_id e) (edge_proc e) Valid InRowDone InRowE HneId)
          sp (edge_path e) q sym bit Hinf Hcov Hrl). }
      (* Therefore isolatedEdge on s yields the exact same (bs, ns) = eff_of e! *)
      destruct (edgeTree_isolatedEdge_done d h settled u Htree e InE) as [ep [bs0 [ns0 [Hpn Hie0]]]].
      pose proof (edgeEffectOn_spec d h settled u e ep Htree InE Hpn) as HieEff.
      rewrite Hie0 in HieEff. injection HieEff as HeffEq.
      pose proof (isolatedEdge_of_stateMatches_and_unchanged d h (edge_proc_id e) (edge_proc e)
        (edge_path e) settled ep s_mid s n bs0 ns0 W InProcE Matches FitC Hpn H Hie0 Hunch) as HieS.
      rewrite H0 in HieS. injection HieS as <- <-.
      assert (Hbs : bs = fst (eff_of e)) by (unfold eff_of; rewrite <- HeffEq; reflexivity).
      assert (Hns : ns = snd (eff_of e)) by (unfold eff_of; rewrite <- HeffEq; reflexivity).
      repeat split; [exact HnoNba | | | |].
      * (* Permutation *)
        eapply perm_trans; [|exact Hperm].
        rewrite <- app_assoc. apply Permutation_app_head.
        cbn [app]. apply Permutation_middle.
      * (* cfg_nba = edgeNbaEvents eff_of (done_edges ++ [e]) *)
        rewrite HnbaEq, edgeNbaEvents_app. f_equal.
        unfold edgeNbaEvents. cbn [flat_map]. rewrite app_nil_r, <- Hns. destruct ns; reflexivity.
      * (* EdgeReplay *)
        apply (edgeReplay_trans_blocks d eff_of done_edges s_mid s Hrep [e] [] s').
        apply (ER_block d eff_of e [] [] s s' s'); [rewrite <- Hbs; exact H1 | apply ER_refl].
      * (* ChangedLane provenance *)
        intros q' sym' bit' Hch'.
        destruct (ChangedLane_dec s_mid s q' sym' bit') as [HchMid | HnchMid].
        -- destruct (Hprov q' sym' bit' HchMid) as [e_done [sp [InDone Hrest]]].
           exists e_done, sp. split; [apply in_or_app; now left | exact Hrest].
        -- assert (HchSS' : ChangedLane s s' q' sym' bit').
           { intro EqSS'. apply Hch'.
             unfold ChangedLane in HnchMid.
             destruct (option_eq_dec_local Bool.bool_dec
               (laneObservation (fullOf s_mid) q' (symbolKey sym') bit')
               (laneObservation (fullOf s) q' (symbolKey sym') bit')); [congruence | contradiction]. }
           pose proof (isolatedEdge_block_footprint d W (edge_proc_id e) h (edge_proc e)
             (edge_path e) (fullEnv (enter n)) s s' bs ns InProcE HpoE FitC DeclC H0 H1
             q' sym' bit' HchSS') as [_ [sp [InSp Hcov]]].
           exists e, sp. split; [apply in_or_app; right; now left|].
           split; [exact (Direct (combFlows d) (bodyWrites d true (edge_proc e)) sp InSp) | exact Hcov].
    + (* ExecMoveNBA: transition to Phase 2! *)
      right.
      cbn [activeEdges] in Hperm. rewrite app_nil_r in Hperm.
      set (pend := filter (fun e => match snd (eff_of e) with [] => false | _ => true end) done_edges).
      exists done_edges, [], pend, s.
      rewrite activeEdges_map_EvNBA, activeNbas_map_EvNBA.
      cbn [app].
      assert (HndDone : NoDup done_edges)
        by exact (Permutation_NoDup (Permutation_sym Hperm) (enumerateEdges_NoDup d W)).
      repeat split; try assumption.
      * exact (Scheduler.NoDup_filter _ _ HndDone).
      * intros e Hin. apply filter_In in Hin as [Hin _].
        exact (Permutation_in e Hperm Hin).
      * intros e Hin Hne. apply filter_In. split.
        -- exact (Permutation_in e (Permutation_sym Hperm) Hin).
        -- destruct (snd (eff_of e)); [contradiction | reflexivity].
      * rewrite HnbaEq. apply edgeNbaEvents_filter.
      * apply ER_refl.
    + (* StepNBA: impossible in Phase 1 *)
      exfalso. rewrite activeNbas_app in HnoNba. cbn [activeNbas] in HnoNba.
      destruct (activeNbas l1); discriminate.
  - (* Phase 2 *)
    inversion Hstep; subst; cbn [cfg_store cfg_active cfg_nba cfg_faults] in *.
    + (* StepCombDone *)
      right. exists all_blks, done_nbas, pending_nbas, s_barrier.
      rewrite !activeEdges_app, activeEdges_map_EvComb, app_nil_r.
      rewrite !activeNbas_app, activeNbas_map_EvComb, app_nil_r.
      rewrite activeEdges_app in HnoEdge. cbn [activeEdges] in HnoEdge.
      rewrite activeNbas_app in HactN. cbn [activeNbas] in HactN.
      assert (InDrv : In drv (enumerateDrivers d clocks (fun _ => false))).
      { destruct Inv as (_ & _ & HcAct & _).
        apply HcAct. apply in_or_app; right; now left. }
      repeat split; try assumption.
      replace done_nbas with (done_nbas ++ []) by apply app_nil_r.
      apply (edgeReplay_trans_nbas d eff_of done_nbas s_barrier s HrepN [] s').
      apply (ER_nonpersist d eff_of [] [] s s' s' FitC' DeclC'); [|apply ER_refl].
      intros q owner sym bit Po Hch.
      exact (comb_write_disjoint_persistent d clocks drv q owner sym bit Valid InDrv
        (runDriver_write_footprint d clocks h drv s eff s' Valid InDrv FitC DeclC H H0 q sym bit Hch)).
    + (* StepCombUnsafe *)
      right. exists all_blks, done_nbas, pending_nbas, s_barrier.
      rewrite activeEdges_app in HnoEdge |- *. cbn [activeEdges] in HnoEdge.
      rewrite activeNbas_app in HactN |- *. cbn [activeNbas] in HactN.
      repeat split; assumption.
    + (* StepCombMissing *)
      right. exists all_blks, done_nbas, pending_nbas, s_barrier.
      rewrite activeEdges_app in HnoEdge |- *. cbn [activeEdges] in HnoEdge.
      rewrite activeNbas_app in HactN |- *. cbn [activeNbas] in HactN.
      repeat split; assumption.
    + (* StepCombExhausted *)
      right. exists all_blks, done_nbas, pending_nbas, s_barrier.
      rewrite activeEdges_app in HnoEdge |- *. cbn [activeEdges] in HnoEdge.
      rewrite activeNbas_app in HactN |- *. cbn [activeNbas] in HactN.
      repeat split; assumption.
    + (* StepEdge: impossible in Phase 2 *)
      exfalso. rewrite activeEdges_app in HnoEdge. cbn [activeEdges] in HnoEdge.
      destruct (activeEdges l1); discriminate.
    + (* ExecMoveNBA: impossible in Phase 2 *)
      exfalso. exact (H HnbaNil).
    + (* StepNBA *)
      right.
      rewrite !activeEdges_app, activeEdges_map_EvComb, app_nil_r.
      rewrite !activeNbas_app, activeNbas_map_EvComb, app_nil_r.
      rewrite activeEdges_app in HnoEdge. cbn [activeEdges] in HnoEdge.
      rewrite activeNbas_app in HactN. cbn [activeNbas] in HactN.
      destruct (map_split_cons (fun e => mkNbaEvent (edge_path e) (snd (eff_of e)))
        pending_nbas (activeNbas l1) ev (activeNbas l2) (eq_sym HactN))
        as [p1 [e [p2 [Hpend [Hp1 [Hev Hp2]]]]]].
      subst pending_nbas.
      assert (HpermStep : Permutation ((done_nbas ++ [e]) ++ (p1 ++ p2)) (done_nbas ++ p1 ++ e :: p2)).
      { rewrite <- app_assoc. apply Permutation_app_head.
        cbn [app]. apply Permutation_middle. }
      exists all_blks, (done_nbas ++ [e]), (p1 ++ p2), s_barrier.
      repeat split; try assumption.
      * exact (Permutation_NoDup (Permutation_sym HpermStep) HndN).
      * intros e0 Hin. exact (HsubN e0 (Permutation_in e0 HpermStep Hin)).
      * intros e0 Hin Hne. exact (Permutation_in e0 (Permutation_sym HpermStep) (HcovN e0 Hin Hne)).
      * rewrite map_app, Hp1, Hp2. reflexivity.
      * apply (edgeReplay_trans_nbas d eff_of done_nbas s_barrier s HrepN [e] s').
        apply (ER_nba d eff_of e [] s s' s'); [|apply ER_refl].
        rewrite <- Hev in H. cbn [nba_path nba_writes] in H. exact H.
Qed.

Lemma trsCInv_steps d clocks h settled u s_mid c c' :
  StaticValid d ->
  uniqueInputTargets d = true ->
  StateMatches d settled s_mid ->
  AllDeclaredPresent d s_mid ->
  AllCombConsistent d clocks h s_mid ->
  edgeTree d emptyExternalUpdate (List.length (instance_table d)) h (rootInstance d) settled = Done u ->
  TrsCInv d clocks h settled s_mid c ->
  ExecSteps d clocks h c c' ->
  TrsCInv d clocks h settled s_mid c'.
Proof.
  intros Valid Huniq Matches DeclMid ConsMid Htree Hinv Hsteps.
  induction Hsteps as [c0 | c1 c2 c3 H12 H23 IH] using execSteps_ind_left; [exact Hinv|].
  exact (IH (trsCInv_step d clocks h settled u s_mid c1 c2 Valid Huniq Matches DeclMid ConsMid Htree Hinv H12)).
Qed.

Theorem trsC_matches_edgePhase d clocks h settled i r0 u s_mid s_next :
  StaticValid d ->
  uniqueInputTargets d = true ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  InputsFit d clocks i ->
  StateMatches d settled s_mid ->
  AllDeclaredPresent d s_mid ->
  FlopsMatch d s_mid r0 ->
  InputsMatch d clocks s_mid i ->
  AllCombConsistent d clocks h s_mid ->
  edgeTree d emptyExternalUpdate (List.length (instance_table d)) h (rootInstance d) settled = Done u ->
  TrsC d clocks h s_mid s_next ->
  EventStateFit d s_next /\
  AllDeclaredPresent d s_next /\
  AllCombConsistent d clocks h s_next /\
  FlopsMatch d s_next (trsT r0 u) /\
  InputsMatch d clocks s_next i.
Proof.
  intros Valid Huniq FlopsFit0 Ifit Matches DeclMid FmMid ImMid ConsMid Htree [c1 [[Hsteps Hq] <-]].
  pose proof (proj1 Matches) as FitMid.
  pose proof (trsCInv_init d clocks h settled s_mid FitMid DeclMid ConsMid) as Inv0.
  pose proof (trsCInv_steps d clocks h settled u s_mid _ c1 Valid Huniq Matches DeclMid ConsMid Htree Inv0 Hsteps)
    as [Sinv1 Hphase1].
  pose proof (schedulerInv_quiescent_consistent d clocks h c1 Sinv1 Hq) as Cons1.
  pose proof (execSteps_preserves_inputsMatch d clocks h i _ c1 Valid Huniq Ifit
    (proj1 Inv0) ImMid Hsteps) as Im1.
  destruct Hq as [Ha [Hn _]].
  set (eff_of := edgeEffectOn d h settled) in *.
  assert (Hfm : EventStateFit d (cfg_store c1) /\
                AllDeclaredPresent d (cfg_store c1) /\
                FlopsMatch d (cfg_store c1) (trsT r0 u)).
  { destruct Hphase1 as
      [(done_edges & _ & Hperm & HnbaEq & Hrep & _) |
       (all_blks & done_nbas & pending_nbas & s_barrier &
        _ & _ & HpermB & HndN & HsubN & HcovN & HactN & HrepB & HrepN)].
    - (* Phase 1 quiescent: all NBAs were empty *)
      rewrite Ha in Hperm. cbn [activeEdges] in Hperm. rewrite app_nil_r in Hperm.
      rewrite Hn in HnbaEq.
      apply (replay_edge_effects_flops_match d h settled r0 u s_mid (cfg_store c1)
        eff_of done_edges [] Valid FlopsFit0 Matches DeclMid FmMid Htree
        (fun e ep Hin Hpn => edgeEffectOn_spec d h settled u e ep Htree Hin Hpn)
        Hperm (NoDup_nil _) (fun _ H => False_rect _ H)); [|exact Hrep].
      intros e Hin Hne. exfalso.
      assert (HinD : In e done_edges) by exact (Permutation_in e (Permutation_sym Hperm) Hin).
      assert (Hnil : edgeNbaEvents eff_of done_edges = []) by (symmetry; exact HnbaEq).
      unfold edgeNbaEvents in Hnil.
      assert (HinF : In (mkNbaEvent (edge_path e) (snd (eff_of e)))
        (flat_map (fun e0 => match snd (eff_of e0) with [] => [] | ns => [mkNbaEvent (edge_path e0) ns] end)
          done_edges)).
      { apply in_flat_map. exists e. split; [exact HinD|].
        destruct (snd (eff_of e)) as [|w ws]; [contradiction | now left]. }
      rewrite Hnil in HinF. exact HinF.
    - (* Phase 2 quiescent: pending_nbas = [] *)
      rewrite Ha in HactN. cbn [activeNbas] in HactN.
      assert (HpendNil : pending_nbas = []).
      { destruct pending_nbas; [reflexivity | discriminate]. }
      subst pending_nbas. rewrite app_nil_r in HndN, HsubN, HcovN.
      pose proof (edgeReplay_trans_blocks d eff_of all_blks s_mid s_barrier HrepB
        [] done_nbas (cfg_store c1) HrepN) as HrepAll.
      rewrite app_nil_r in HrepAll.
      exact (replay_edge_effects_flops_match d h settled r0 u s_mid (cfg_store c1)
        eff_of all_blks done_nbas Valid FlopsFit0 Matches DeclMid FmMid Htree
        (fun e ep Hin Hpn => edgeEffectOn_spec d h settled u e ep Htree Hin Hpn)
        HpermB HndN HsubN HcovN HrepAll). }
  destruct Hfm as [Fit1 [Decl1 Fm1]].
  exact (conj Fit1 (conj Decl1 (conj Cons1 (conj Fm1 Im1)))).
Qed.

Theorem trsC_matches_settled d clocks n1 h settled i r0 u settled1 s_mid s_next :
  StaticValid d ->
  uniqueInputTargets d = true ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  InputsFit d clocks i ->
  StateMatches d settled s_mid ->
  AllDeclaredPresent d s_mid ->
  FlopsMatch d s_mid r0 ->
  InputsMatch d clocks s_mid i ->
  AllCombConsistent d clocks h s_mid ->
  edgeTree d emptyExternalUpdate (List.length (instance_table d)) h (rootInstance d) settled = Done u ->
  maskedSettle d clocks emptyImports n1 h i (trsT r0 u) = Done settled1 ->
  TrsC d clocks h s_mid s_next ->
  EventStateFit d s_next /\
  AllDeclaredPresent d s_next /\
  AllCombConsistent d clocks h s_next /\
  FlopsMatch d s_next (trsT r0 u) /\
  InputsMatch d clocks s_next i /\
  StateMatches d settled1 s_next.
Proof.
  intros Valid Huniq FlopsFit0 Ifit Matches DeclMid FmMid ImMid ConsMid Htree Hms1 Hc.
  destruct (trsC_matches_edgePhase d clocks h settled i r0 u s_mid s_next
    Valid Huniq FlopsFit0 Ifit Matches DeclMid FmMid ImMid ConsMid Htree Hc)
    as (Fit1 & Decl1 & Cons1 & Fm1 & Im1).
  pose proof (settled_stateMatches_of_consistent d clocks n1 h i (trsT r0 u) settled1 s_next
    Valid Fit1 Decl1 Fm1 Im1 Cons1 Hms1) as M1.
  exact (conj Fit1 (conj Decl1 (conj Cons1 (conj Fm1 (conj Im1 M1))))).
Qed.

Theorem trsC_observational_confluence d clocks h settled i r0 u s_mid s_next1 s_next2 :
  StaticValid d ->
  uniqueInputTargets d = true ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  InputsFit d clocks i ->
  StateMatches d settled s_mid ->
  AllDeclaredPresent d s_mid ->
  FlopsMatch d s_mid r0 ->
  InputsMatch d clocks s_mid i ->
  AllCombConsistent d clocks h s_mid ->
  edgeTree d emptyExternalUpdate (List.length (instance_table d)) h (rootInstance d) settled = Done u ->
  TrsC d clocks h s_mid s_next1 ->
  TrsC d clocks h s_mid s_next2 ->
  EventStateFit d s_next1 /\
  EventStateFit d s_next2 /\
  AllDeclaredPresent d s_next1 /\
  AllDeclaredPresent d s_next2 /\
  AllCombConsistent d clocks h s_next1 /\
  AllCombConsistent d clocks h s_next2 /\
  FlopsMatch d s_next1 (trsT r0 u) /\
  FlopsMatch d s_next2 (trsT r0 u) /\
  InputsMatch d clocks s_next1 i /\
  InputsMatch d clocks s_next2 i /\
  (forall n1 settled1,
    maskedSettle d clocks emptyImports n1 h i (trsT r0 u) = Done settled1 ->
    StateMatches d settled1 s_next1 /\ StateMatches d settled1 s_next2).
Proof.
  intros Valid Huniq FlopsFit0 Ifit Matches DeclMid FmMid ImMid ConsMid Htree H1 H2.
  destruct (trsC_matches_edgePhase d clocks h settled i r0 u s_mid s_next1
    Valid Huniq FlopsFit0 Ifit Matches DeclMid FmMid ImMid ConsMid Htree H1)
    as (Fit1 & Decl1 & Cons1 & Fm1 & Im1).
  destruct (trsC_matches_edgePhase d clocks h settled i r0 u s_mid s_next2
    Valid Huniq FlopsFit0 Ifit Matches DeclMid FmMid ImMid ConsMid Htree H2)
    as (Fit2 & Decl2 & Cons2 & Fm2 & Im2).
  refine (conj Fit1 (conj Fit2 (conj Decl1 (conj Decl2 (conj Cons1 (conj Cons2
    (conj Fm1 (conj Fm2 (conj Im1 (conj Im2 _)))))))))).
  intros n1 settled1 Hms1. split.
  - exact (settled_stateMatches_of_consistent d clocks n1 h i (trsT r0 u) settled1 s_next1
      Valid Fit1 Decl1 Fm1 Im1 Cons1 Hms1).
  - exact (settled_stateMatches_of_consistent d clocks n1 h i (trsT r0 u) settled1 s_next2
      Valid Fit2 Decl2 Fm2 Im2 Cons2 Hms1).
Qed.

Corollary trsC_latch_free_strict_confluence d clocks n1 h settled i r0 u settled1 s_mid s_next1 s_next2 :
  StaticValid d ->
  uniqueInputTargets d = true ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  InputsFit d clocks i ->
  StateMatches d settled s_mid ->
  AllDeclaredPresent d s_mid ->
  FlopsMatch d s_mid r0 ->
  InputsMatch d clocks s_mid i ->
  AllCombConsistent d clocks h s_mid ->
  edgeTree d emptyExternalUpdate (List.length (instance_table d)) h (rootInstance d) settled = Done u ->
  maskedSettle d clocks emptyImports n1 h i (trsT r0 u) = Done settled1 ->
  TrsC d clocks h s_mid s_next1 ->
  TrsC d clocks h s_mid s_next2 ->
  AllDrivenKnown d clocks settled1 s_next1 ->
  EventStateEq s_next1 s_next2.
Proof.
  intros Valid Huniq FlopsFit0 Ifit Matches DeclMid FmMid ImMid ConsMid Htree Hms1 H1 H2 K1.
  destruct (trsC_observational_confluence d clocks h settled i r0 u s_mid s_next1 s_next2
    Valid Huniq FlopsFit0 Ifit Matches DeclMid FmMid ImMid ConsMid Htree H1 H2)
    as (_ & _ & _ & _ & _ & _ & _ & _ & _ & _ & Hset).
  destruct (Hset n1 settled1 Hms1) as [M1 M2].
  pose proof (proj1 Matches) as FitMid.
  destruct (trsC_preserves_keys_and_nondriven d clocks h s_mid s_next1
    Valid Huniq FitMid DeclMid ConsMid H1) as [Hkey1 Hnd1].
  destruct (trsC_preserves_keys_and_nondriven d clocks h s_mid s_next2
    Valid Huniq FitMid DeclMid ConsMid H2) as [Hkey2 Hnd2].
  apply (latch_free_strict_confluence_driven d clocks settled1 s_next1 s_next2
    (proj1 Valid) M1 M2); [| |exact K1].
  - intros path m1 m2 k D1 D2.
    pose proof (eventStateFit_sameSkeleton d s_mid s_next1 FitMid (proj1 M1)) as Sk01.
    destruct (proj2 (Sk01 path) (ex_intro _ m1 D1)) as [m0 D0].
    pose proof (Hkey1 path m0 m1 k D0 D1) as E1.
    pose proof (Hkey2 path m0 m2 k D0 D2) as E2.
    tauto.
  - intros path sym bit Hnd.
    rewrite (Hnd1 path sym bit Hnd), (Hnd2 path sym bit Hnd). reflexivity.
Qed.
