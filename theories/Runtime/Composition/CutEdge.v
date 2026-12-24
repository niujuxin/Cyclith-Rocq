From Stdlib Require Import List.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Runtime.Composition.EdgeAssembly.
Require Import Cyclith.Runtime.Core.Patch.
Import ListNotations.

Inductive CutRel (d : TypedDesign) (cut : InstanceId -> bool)
    (R : InstanceId -> HMap -> HMap -> Prop) :
    InstanceId -> HMap -> HMap -> Prop :=
| CutOpaque : forall j boxed flat,
    cut j = true -> R j boxed flat -> CutRel d cut R j boxed flat
| CutInline : forall j boxed flat occurrence,
    cut j = false -> variables boxed = variables flat ->
    entry d j = Some occurrence ->
    (forall k, In k (selected_children occurrence) ->
      exists b f, child boxed k = Some b /\ child flat k = Some f /\
        CutRel d cut R k b f) ->
    CutRel d cut R j boxed flat.

Inductive CutFrame (d : TypedDesign) (cut : InstanceId -> bool)
    (P : InstanceId -> HMap -> HMap -> HMap -> HMap -> Prop) :
    InstanceId -> HMap -> HMap -> HMap -> HMap -> Prop :=
| FrameOpaque : forall j bo fo bs fs,
    cut j = true -> P j bo fo bs fs -> CutFrame d cut P j bo fo bs fs
| FrameInline : forall j bo fo bs fs occurrence,
    cut j = false -> variables bo = variables fo -> variables bs = variables fs ->
    entry d j = Some occurrence ->
    (forall k, In k (selected_children occurrence) ->
      exists bo' fo' bs' fs', child bo k = Some bo' /\ child fo k = Some fo' /\
        child bs k = Some bs' /\ child fs k = Some fs' /\
        CutFrame d cut P k bo' fo' bs' fs') ->
    CutFrame d cut P j bo fo bs fs.

Lemma edgeLocal_variables_eq d owner height a b :
  variables a = variables b -> edgeLocal d owner height a = edgeLocal d owner height b.
Proof.
  destruct a as [av ac], b as [bv bc]. cbn. intro E. cbn in E. subst bv.
  reflexivity.
Qed.

Theorem edgeTree_cut_replace d cut P R boxedExternal height fuel j
    boxedOld flatOld boxedSettled flatSettled flatUpdate :
  (forall k, cut k = false -> boxedExternal k = None) ->
  (forall k bo fo bs fs fu n,
    cut k = true -> P k bo fo bs fs ->
    edgeTree d (fun _ => None) n height k fs = Done fu ->
    exists bu, boxedExternal k = Some (Done bu) /\
      R k (trsT bo bu) (trsT fo fu)) ->
  CutFrame d cut P j boxedOld flatOld boxedSettled flatSettled ->
  edgeTree d (fun _ => None) fuel height j flatSettled = Done flatUpdate ->
  exists boxedUpdate,
    edgeTree d boxedExternal fuel height j boxedSettled = Done boxedUpdate /\
    CutRel d cut R j (trsT boxedOld boxedUpdate) (trsT flatOld flatUpdate).
Proof.
  intros External Local. revert j boxedOld flatOld boxedSettled flatSettled flatUpdate.
  induction fuel as [|fuel IH]; intros j bo fo bs fs fu Frame Flat.
  - cbn [edgeTree] in Flat. discriminate.
  - inversion Frame as [j0 bo0 fo0 bs0 fs0 Cut Pcut
      |j0 bo0 fo0 bs0 fs0 occurrence Cut OldVars SettledVars Entry Kids]; subst.
    + destruct (Local j bo fo bs fs fu (S fuel) Cut Pcut Flat) as [bu [Box Rel]].
      cbn [edgeTree]. rewrite Box. exists bu. split; [reflexivity|].
      apply CutOpaque; assumption.
    + assert (LocalEq : edgeLocal d j height bs = edgeLocal d j height fs)
        by (apply edgeLocal_variables_eq; exact SettledVars).
      pose proof (proj1 (edge_assembly d (fun _ => None) fuel height j fs occurrence fu
        eq_refl Entry) Flat) as [here [flatPairs [LocalFlat [FlatChildren UpdateEq]]]].
      (* The flat decomposition gives each child update. The induction
         hypothesis supplies the corresponding boxed update independently. *)
      assert (Each : forall k, In k (selected_children occurrence) ->
        exists v u b f,
          edgeChild d boxedExternal fuel height bs k = Done v /\
          edgeChild d (fun _ => None) fuel height fs k = Done u /\
          child bo k = Some b /\ child fo k = Some f /\
          CutRel d cut R k (trsT b v) (trsT f u)).
      { intros k Kin.
        destruct (Kids k Kin) as [b [f [bs' [fs' [B0 [F0 [B1 [F1 Sub]]]]]]]].
        destruct (mounted_success _ _ _ FlatChildren here) as [_ FlatPresent].
        destruct (FlatPresent k Kin) as [u [U _]].
        assert (Utree : edgeTree d (fun _ => None) fuel height k fs' = Done u).
        { unfold edgeChild in U. rewrite F1 in U. exact U. }
        destruct (IH k b f bs' fs' u Sub Utree) as [v [V Post]].
        exists v,u,b,f. split.
        - unfold edgeChild. rewrite B1. exact V.
        - repeat split; assumption. }
      assert (BoxComplete : forall k, In k (selected_children occurrence) ->
          exists v, edgeChild d boxedExternal fuel height bs k = Done v).
      { intros k K. destruct (Each k K) as [v [u [b [f [V Rest]]]]]. eauto. }
      destruct (gather_complete (edgeChild d boxedExternal fuel height bs)
        (selected_children occurrence) BoxComplete) as [boxPairs BoxGather].
      assert (BoxLocal : edgeLocal d j height bs = Done here) by (rewrite LocalEq; exact LocalFlat).
      assert (BoxRun : edgeTree d boxedExternal (S fuel) height j bs =
        Done (mounted here boxPairs)).
      { apply (proj2 (edge_assembly d boxedExternal fuel height j bs occurrence
          (mounted here boxPairs) (External j Cut) Entry)).
        exists here,boxPairs. repeat split; try assumption. }
      exists (mounted here boxPairs). split; [exact BoxRun|].
      rewrite UpdateEq.
      destruct (mounted_success _ _ _ BoxGather here) as [BoxVars BoxPresent].
      destruct (mounted_success _ _ _ FlatChildren here) as [FlatVars FlatPresent].
      eapply CutInline; [exact Cut| |exact Entry|].
      * assert (PatchVars : variables (mounted here boxPairs) =
            variables (mounted here flatPairs)) by congruence.
        destruct bo as [bov boc], fo as [fov foc].
        destruct (mounted here boxPairs) as [buv buc].
        destruct (mounted here flatPairs) as [fuv fuc].
        cbn [variables] in OldVars, PatchVars.
        subst fov fuv. reflexivity.
      * intros k Kin. destruct (Each k Kin) as [v [u [b [f [V [U [B [F Rel]]]]]]]].
        destruct (BoxPresent k Kin) as [v' [V' ChildB]].
        destruct (FlatPresent k Kin) as [u' [U' ChildF]].
        assert (v = v') by congruence. assert (u = u') by congruence. subst v' u'.
        exists (trsT b v), (trsT f u). split.
        -- rewrite trsT_child, ChildB, B. reflexivity.
        -- split; [rewrite trsT_child, ChildF, F; reflexivity|exact Rel].
Qed.
