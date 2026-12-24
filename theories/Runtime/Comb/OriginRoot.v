From Stdlib Require Import List Bool.
From Cyclith.Activation.Exec Require Import HMap Operands Address Deposit Statement.
From Cyclith.Activation.Spec Require Import Storage Address Statement.
From Cyclith.Activation.Proofs Require Import Operands.
Require Import Cyclith.Check.Check.
From Cyclith.Runtime Require Import Comb.ConcreteComb Core.State Comb.CombTargets
  Comb.CombBase Comb.EffectOrigin Edge.NativeDelta Edge.EdgePhase Edge.ActivationOrder
  Comb.CombOriginComplete.
Import ListNotations.

(* Partial extraction always wraps its address in Within, so a root in a
   successful batch necessarily came from the whole-span branch. *)
Lemma extract_origin_root d path env span batch w l s :
  extractSpan d path env span = Done batch -> In w batch ->
  write_address w = RootAt l (InstanceSlot s) ->
  storage span = s /\ exists decl v,
    table_lookup symbol_id_eq_dec (storage span) (symbol_table d) = Some decl /\
    shapeOf d (symbol_type decl) = Some l /\
    lookup env (InstanceSlot (storage span)) = Some v.
Proof.
  unfold extractSpan. intros E M A.
  apply next_done in E as [decl [D E]]. apply require_done in D.
  apply next_done in E as [q [Q E]]. apply require_done in Q.
  destruct (lookup env (InstanceSlot (storage span))) as [v|] eqn:V.
  2: { injection E as <-. contradiction. }
  destruct (_ && _)%bool.
  - injection E as <-. destruct M as [<-|[]]. cbn [scoped write_address] in A.
    injection A as <- S. split; [exact S|].
    exists decl,v. auto.
  - destruct (collected_member _ _ _ _ E M) as [piece [_ P]].
    unfold pieceWrite in P. apply next_done in P as [a [_ P]].
    apply next_done in P as [sub [_ P]]. destruct sub; try discriminate.
    injection P as <-. discriminate A.
Qed.

Theorem origin_root_safe d clocks etrs h snapshot w l s :
  StaticValid d -> TreeFitsEtrs d etrs (rootInstance d) snapshot ->
  Forall (fun j => etrs j=None) (rootInstance d::write_path w) ->
  WriteOrigin d h snapshot w -> write_address w=RootAt l (InstanceSlot s) ->
  SlotLayout d (last (write_path w) (rootInstance d)) (InstanceSlot s) l /\
  ~FlopsKey d (last (write_path w) (rootInstance d)) s /\
  ~InputKey d clocks (last (write_path w) (rootInstance d)) s.
Proof.
  intros Valid Tree Open Origin Address.
  destruct Origin as [path row c shape e a v M T R|
    path id p target ctx shape e a v M T R|
    path j sub id p q v Entry Parent Port Owner Dir Shape|
    path id p node env span batch w M Owner Comb Reach Activate Span Extract Member Path].
  - cbn [scoped write_address write_path] in *. subst a.
    eapply comb_continuous_root_target; eassumption.
  - cbn [scoped write_address write_path] in *. subst a.
    eapply comb_output_root_target; eassumption.
  - cbn [scoped write_address write_path] in *.
    injection Address as L S. subst l s.
    rewrite last_last. rewrite <- Owner.
    eapply comb_child_input_root_target; eauto.
    rewrite Owner. eapply static_child_not_root; eassumption.
  - rewrite Path in Open |- *.
    pose proof (tree_open_env _ _ _ _ _ _ Tree Open Reach) as Before.
    rewrite <- Owner in Before.
    assert (Run : runEdgeProcess d h (enter node) p = Done (env,[])).
    { unfold runEdgeProcess. rewrite Activate. reflexivity. }
    pose proof (runEdgeProcess_delta d h (enter node) p env [] (process_owner p)
      (proj1 Valid) (ex_intro _ id M) eq_refl Before Run) as Delta.
    pose proof (proj1 (proj2 Delta)) as After.
    destruct (extract_origin_root _ _ _ _ _ _ _ _ Extract Member Address)
      as [Storage [decl [v [D [L V]]]]].
    assert (V' : lookup (freshFrame env) (InstanceSlot (storage span)) = Some v)
      by exact V.
    destruct (comb_process_whole_target d clocks id p span (freshFrame env) decl l v
      Valid M Comb Span After D L V') as [Layout [Flops [Inputs Fit]]].
    rewrite <- Owner, <- Storage. auto.
Qed.
