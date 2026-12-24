From Stdlib Require Import List Lia Sorting.Permutation.
From Cyclith.Activation.Spec Require Import Address.
From Cyclith.Activation.Proofs Require Import Operands.
From Cyclith.Runtime Require Import Comb.EffectOrigin Comb.FlatOrder Core.Initial
  Comb.DriverSemantics Comb.CombOriginExternal Comb.CombCanonical.
Import ListNotations.

Lemma merge_publications s es t : mergeEffects s es = Done t ->
  exists ws, Permutation (concat es) ws /\ applyEffect s ws = Done t /\
    forall p l k v, In (scoped p (RootAt l (InstanceSlot k)) v) ws ->
      bindingAt t p k = Some v.
Proof.
  intro M. destruct (mergeEffects_publications _ _ _ M) as [ws [Perm [A P]]].
  exists ws. split; [exact Perm|]. split; [exact A|].
    intros p l k v I. apply forallb_forall with (x:=scoped p (RootAt l (InstanceSlot k)) v) in P;
      [|exact I]. cbn [published scoped write_address write_path write_value] in P.
    unfold bindingAt. destruct (descend p t); [|discriminate].
    destruct (lookup _ _) as [u|]; [|discriminate]. destruct (valueDecision u v); congruence.
Qed.

Lemma barrier_done snapshot rs r : finishConcreteRound snapshot rs = Done r ->
  Forall Completed rs /\ mergeEffects snapshot (effects rs) = Done (round_state r) /\
  round_pending r = pending rs.
Proof.
  unfold finishConcreteRound, finishEffects.
  destruct (Nat.max _ _) as [|[|[|n]]] eqn:E; try discriminate.
  intro R. apply next_done in R as [t [T R]]. injection R as <-.
  split; [|auto]. assert (Z : CombSettling.hardErrors rs = 0).
  { pose proof (Nat.le_max_l (CombSettling.hardErrors rs)
        (hardRank (mergeEffects snapshot (effects rs)))). lia. }
  clear E T. induction rs as [|x xs IH]; constructor.
  - cbn [CombSettling.hardErrors] in Z.
    assert (H : hardRank x = 0) by lia. destruct x; cbn in H; try discriminate;
      unfold Completed; eauto.
  - apply IH. cbn [CombSettling.hardErrors] in Z. lia.
Qed.

Lemma effect_in {A} rs (ws : A) : In ws (effects rs) <-> In (Done ws) rs.
Proof.
  induction rs as [|r rs IH]; [reflexivity|]. destruct r; cbn [effects In];
    rewrite IH; intuition congruence.
Qed.

Definition Emits d clocks boxes a p k v := exists dr h ws l,
  In dr (enumerateDrivers d clocks (selectedExternal boxes)) /\
  runDriver d h (externalDriver d clocks boxes) dr a = Done ws /\
  In (scoped p (RootAt l (InstanceSlot k)) v) ws.

Section Barrier.
Context (d : TypedDesign) (clocks : list SymbolId) (boxes : CombExternals) (init : Result HMap).
Let rt := typedDesignRuntime d clocks boxes init.
Let drivers := enumerateDrivers d clocks (selectedExternal boxes).
Let run dr h a := runDriver d h (externalDriver d clocks boxes) dr a.

(* All rows of a successful barrier are either genuine completions or
   atomic deferrals. In particular, no exhausted observation can be chosen. *)
Theorem native_barrier a r : RoundStep rt a r <->
  exists rs, Forall2 (fun dr result => Completed result /\ NativeDriver d clocks boxes dr a result)
    drivers rs /\ finishConcreteRound a rs = Done r.
Proof.
  split.
  - intros [rs [Obs B]]. exists rs. split; [|exact B].
    pose proof (proj1 (barrier_done _ _ _ B)) as F.
    change (Forall2 (fun dr result => exists h, run dr h a = result) drivers rs) in Obs.
    clear B. induction Obs; constructor. all: inversion F; subst; auto.
    split; [assumption|]. split; [|assumption].
    match goal with H : Completed _ |- _ => destruct H as [->|[v ->]]; discriminate end.
  - intros [rs [Obs B]]. exists rs. split; [|exact B].
    change (Forall2 (fun dr result => exists h, run dr h a = result) drivers rs).
    clear B. induction Obs as [|dr y ds rs [_ [_ Run]] Obs IH]; constructor; assumption.
Qed.

Theorem barrier_writes a r : RoundStep rt a r -> exists ws,
  applyEffect a ws = Done (round_state r) /\
  (forall w, In w ws -> exists dr h xs, In dr drivers /\ run dr h a = Done xs /\ In w xs) /\
  (forall p l k v, In (scoped p (RootAt l (InstanceSlot k)) v) ws ->
    bindingAt (round_state r) p k = Some v).
Proof.
  intros [rs [Obs B]]. destruct (barrier_done _ _ _ B) as [_ [M _]].
  destruct (merge_publications _ _ _ M) as [ws [P [A Pub]]]. exists ws.
  split; [exact A|]. split; [|exact Pub]. intros w I.
  apply (Permutation_in _ (Permutation_sym P)) in I.
  apply in_concat in I as [xs [X W]]. apply effect_in in X.
  change (Forall2 (fun dr result => exists h, run dr h a = result) drivers rs) in Obs.
  clear B M P A Pub. induction Obs as [|dr result ds rs [h H] Obs IH]; [contradiction|].
  destruct X as [->|X].
  - exists dr,h,xs. split; [now left|auto].
  - destruct (IH X) as [j [k [ys [J Rest]]]]. exists j,k,ys. split; [now right|exact Rest].
Qed.

Lemma observed_row a rs dr :
  Forall2 (fun dr result => Completed result /\ NativeDriver d clocks boxes dr a result)
    drivers rs -> In dr drivers ->
  exists k result, In result rs /\ Completed result /\ run dr k a = result.
Proof.
  induction 1 as [|j y ds rs [C [_ [k K]]] Obs IH]; [contradiction|].
  intros [<-|I].
  - exists k,y. split; [now left|auto].
  - destruct (IH I) as [h [r [M E]]]. exists h,r. split; [now right|exact E].
Qed.

Theorem barrier_publishes
  (transport : forall dr h a b xs result p l k v,
    In dr drivers -> Extends boxes a b -> run dr h a = Done xs ->
    Completed result -> run dr h b = result ->
    In (scoped p (RootAt l (InstanceSlot k)) v) xs ->
    exists ys, result = Done ys /\ In (scoped p (RootAt l (InstanceSlot k)) v) ys)
  a b c p k v : Extends boxes a b -> Emits d clocks boxes a p k v ->
  (exists r, RoundStep rt b r /\ round_state r = c) -> bindingAt c p k = Some v.
Proof.
  intros L [dr [n [xs [l [D [X I]]]]]] [r [Step <-]].
  apply native_barrier in Step as [rs [Obs B]].
  destruct (observed_row b rs dr Obs D) as [m [result [M [C R]]]].
  pose proof (driver_stable d clocks boxes dr a n (n+m) _ ltac:(lia)
    (or_intror (ex_intro _ xs eq_refl)) X) as X'.
  pose proof (driver_stable d clocks boxes dr b m (n+m) _ ltac:(lia) C R) as R'.
  destruct (transport dr (n+m) a b xs result p l k v D L X' C R' I) as [ys [-> J]].
  destruct (barrier_done _ _ _ B) as [_ [Merge _]].
  destruct (merge_publications _ _ _ Merge) as [ws [P [_ Pub]]].
  apply (Pub p l k v). eapply Permutation_in; [exact P|].
  apply in_concat. exists ys. split; [now apply effect_in|exact J].
Qed.
End Barrier.
