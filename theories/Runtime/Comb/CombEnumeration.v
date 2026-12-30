From Stdlib Require Import List Bool.
Require Export Cyclith.Runtime.Comb.ConcreteCombBase.
Require Export Cyclith.Runtime.Comb.CombSettling.
Require Export Cyclith.Activation.Exec.HMap.
Require Export Cyclith.Runtime.Core.State.
Require Import Cyclith.Check.Check.
Import ListNotations.

Inductive EnumerationPath d (external : InstanceId -> bool) :
    list InstanceId -> InstanceId -> Prop :=
| EnumerationRoot : EnumerationPath d external [] (rootInstance d)
| EnumerationChild path owner e child :
    EnumerationPath d external path owner -> entry d owner = Some e ->
    In child (selected_children e) -> external child = false ->
    EnumerationPath d external (path ++ [child]) child.

Lemma enumerationPath_last d external path owner :
  EnumerationPath d external path owner ->
  last path (rootInstance d) = owner.
Proof.
  intro H; induction H; [reflexivity|].
  rewrite last_last. reflexivity.
Qed.

Lemma enumerationPath_nonexternal d external path owner :
  EnumerationPath d external path owner ->
  Forall (fun child => external child = false) path.
Proof.
  intro H; induction H; [constructor|].
  apply Forall_app; split; [assumption|now constructor].
Qed.

Inductive EnumeratedBody d clocks (external : InstanceId -> bool) owner e :
    CombDriver -> Prop :=
| EnumeratedContinuous c : In (ContinuousItem c) (instance_items e) ->
    EnumeratedBody d clocks external owner e (ContinuousDriver owner c)
| EnumeratedProcess id p : In (ProcessItem id) (instance_items e) ->
    table_lookup process_id_eq_dec id (process_table d) = Some p ->
    combProcess p = true ->
    EnumeratedBody d clocks external owner e (ProcessDriver id)
| EnumeratedAssociation child sub a b :
    In child (selected_children e) -> external child = false ->
    entry d child = Some sub -> In a (associations sub) ->
    In b (associationDriver d clocks owner a) ->
    EnumeratedBody d clocks external owner e b
| EnumeratedExternal child : In child (selected_children e) ->
    external child = true ->
    EnumeratedBody d clocks external owner e (ExternalDriver owner child).

Lemma enumerateAt_origin d clocks external fuel path owner driver :
  EnumerationPath d external path owner ->
  In driver (enumerateAt d clocks external fuel path owner) ->
  exists node e, EnumerationPath d external (driver_path driver) node /\
    entry d node = Some e /\
    EnumeratedBody d clocks external node e (driver_body driver).
Proof.
  revert path owner driver. induction fuel as [|fuel IH]; intros path owner driver P M;
    cbn [enumerateAt] in M; [contradiction|].
  destruct (entry d owner) as [e|] eqn:E; [|contradiction].
  apply in_app_iff in M. destruct M as [M|M].
  - apply in_map_iff in M. destruct M as [b [<- M]].
    exists owner,e. split; [exact P|]. split; [exact E|]. cbn.
    apply in_flat_map in M. destruct M as [item [MI M]].
    destruct item as [c|id|a]; cbn in M; try contradiction.
    + destruct M as [<-|[]]. now apply EnumeratedContinuous.
    + destruct (table_lookup process_id_eq_dec id (process_table d)) as [p|] eqn:L;
        [|contradiction]. destruct (combProcess p) eqn:C; [|contradiction].
      destruct M as [<-|[]]. eapply EnumeratedProcess; eauto.
  - apply in_flat_map in M. destruct M as [child [MC M]].
    destruct (external child) eqn:X.
    + destruct M as [<-|[]]. exists owner,e. repeat split; auto.
      now apply EnumeratedExternal.
    + apply in_app_iff in M. destruct M as [M|M].
      * apply in_map_iff in M. destruct M as [b [<- M]].
        destruct (entry d child) as [sub|] eqn:S; [|contradiction].
        apply in_flat_map in M. destruct M as [a [MA M]].
        exists owner,e. split; [exact P|]. split; [exact E|]. cbn.
        eapply EnumeratedAssociation; eauto.
      * eapply IH; [eapply EnumerationChild; eauto|exact M].
Qed.

Theorem enumerateDrivers_origin d clocks external driver :
  In driver (enumerateDrivers d clocks external) ->
  exists e, EnumerationPath d external (driver_path driver)
      (last (driver_path driver) (rootInstance d)) /\
    entry d (last (driver_path driver) (rootInstance d)) = Some e /\
    EnumeratedBody d clocks external
      (last (driver_path driver) (rootInstance d)) e (driver_body driver).
Proof.
  intro M. destruct (enumerateAt_origin d clocks external _ [] (rootInstance d)
    driver (EnumerationRoot d external) M) as [node [e [P [E B]]]].
  rewrite (enumerationPath_last _ _ _ _ P). eauto.
Qed.

Theorem enumerateDrivers_no_opaque_path d clocks external driver :
  In driver (enumerateDrivers d clocks external) ->
  Forall (fun child => external child = false) (driver_path driver).
Proof.
  intro M. destruct (enumerateDrivers_origin _ _ _ _ M) as [e [P _]].
  eapply enumerationPath_nonexternal; eauto.
Qed.
