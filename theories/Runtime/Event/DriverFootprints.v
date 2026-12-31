From Stdlib Require Import List Bool NArith ZArith FMapPositive Lia.
Require Export Cyclith.Runtime.Event.EventState.
Require Import Cyclith.Check.Core.Layout.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Check.Access.
Require Import Cyclith.Check.Drivers.
Require Import Cyclith.Check.Check.
Require Import Cyclith.Activation.Exec.Prepare.
Require Import Cyclith.Activation.Proofs.Operands.
Require Import Cyclith.Activation.Proofs.StorageLaws.
Require Import Cyclith.Activation.Proofs.RegionLaws.
Require Import Cyclith.Activation.Masked.Storage.
Require Import Cyclith.Activation.Masked.StorageLaws.
Require Import Cyclith.Activation.Masked.Eval.
Require Import Cyclith.Activation.Masked.Address.
Require Import Cyclith.Activation.Masked.Assignment.
Require Import Cyclith.Activation.Masked.Control.
Require Import Cyclith.Activation.Masked.Statement.
Require Import Cyclith.Activation.Masked.Activation.
Require Import Cyclith.Activation.Masked.LaneLaws.
Require Import Cyclith.Runtime.Core.Persistence.
Require Import Cyclith.Runtime.Trace.DriverRegions.
Require Import Cyclith.Runtime.Trace.LayoutBounds.
Require Import Cyclith.Runtime.Trace.SelectBounds.
Require Import Cyclith.Runtime.Trace.TargetSpan.
Require Import Cyclith.Runtime.Trace.ReadPresence.
Require Import Cyclith.Runtime.Trace.TraceSites.
Require Import Cyclith.Runtime.Trace.FootprintRoot.
Require Import Cyclith.Runtime.Trace.StatementView.
Require Import Cyclith.Runtime.Trace.SelectorConstancy.
Require Import Cyclith.Runtime.Trace.PlannerAttempt.
Require Import Cyclith.Runtime.Trace.ContextPlannerSoundness.
Require Import Cyclith.Runtime.Trace.WriteCoverage.
Require Import Cyclith.Runtime.Trace.Footprints.
Require Import Cyclith.Runtime.Comb.ConcreteComb.
Require Import Cyclith.Runtime.Comb.CombOrigin.
Require Import Cyclith.Runtime.Comb.CombTargets.
Require Import Cyclith.Runtime.Comb.DriverGrowth.
Require Import Cyclith.Runtime.Edge.EdgePhase.
Require Import Cyclith.Runtime.Composition.FlatObsEquiv.
Import ListNotations.

(* ========================================================================= *)
(* 1. Core Driver & Edge Footprint Definitions and Trigger Decision          *)
(* ========================================================================= *)

Definition SpanCoversLane (sp : Span) (sym : SymbolId) (bit : N) : Prop :=
  storage sp = sym /\ (low sp <= bit < high sp)%N.

Definition LaneInSpans (spans : list Span) (sym : SymbolId) (bit : N) : Prop :=
  exists sp, In sp spans /\ SpanCoversLane sp sym bit.

Definition SpanCoveredBy (spans : list Span) (sp : Span) : Prop :=
  forall bit, (low sp <= bit < high sp)%N -> LaneInSpans spans (storage sp) bit.

Definition DriverReadSpans (d : TypedDesign) (drv : LocatedDriver)
    : list (list InstanceId * Span) :=
  let path := driver_path drv in
  match driver_body drv with
  | ContinuousDriver _ c =>
      map (fun sp => (path, sp))
        (reads d (continuous_value c) ++ indices d (continuous_target c))
  | ProcessDriver id =>
      match table_lookup process_id_eq_dec id (process_table d) with
      | Some p => map (fun sp => (path, sp)) (bodyReads d p)
      | None => []
      end
  | InputDriver _ child _ binding =>
      match binding with
      | InputValue x => map (fun sp => (path, sp)) (reads d x)
      | InputDefault x => map (fun sp => (path ++ [child], sp)) (reads d x)
      | _ => []
      end
  | OutputDriver _ child id binding =>
      match table_lookup port_id_eq_dec id (port_table d) with
      | Some p =>
          (path ++ [child], portSpan d p) ::
          match binding with
          | OutputValue l _ => map (fun sp => (path, sp)) (indices d l)
          | _ => []
          end
      | None => []
      end
  | ExternalDriver _ _ => []
  end.

Definition DriverWriteSpans (d : TypedDesign) (drv : LocatedDriver)
    : list (list InstanceId * Span) :=
  let path := driver_path drv in
  match driver_body drv with
  | ContinuousDriver _ c =>
      map (fun sp => (path, sp)) (writes d (continuous_target c))
  | ProcessDriver id =>
      match table_lookup process_id_eq_dec id (process_table d) with
      | Some p => map (fun sp => (path, sp)) (bodyWrites d false p)
      | None => []
      end
  | InputDriver _ child id binding =>
      match table_lookup port_id_eq_dec id (port_table d), binding with
      | Some p, (InputValue _ | InputDefault _) =>
          [(path ++ [child], portSpan d p)]
      | _, _ => []
      end
  | OutputDriver _ _ _ binding =>
      match binding with
      | OutputValue l _ => map (fun sp => (path, sp)) (writes d l)
      | _ => []
      end
  | ExternalDriver _ _ => []
  end.

Definition DriverReadLane (d : TypedDesign) (drv : LocatedDriver)
    (path : list InstanceId) (sym : SymbolId) (bit : N) : Prop :=
  exists sp, In (path, sp) (DriverReadSpans d drv) /\ SpanCoversLane sp sym bit.

Definition DriverWriteLane (d : TypedDesign) (drv : LocatedDriver)
    (path : list InstanceId) (sym : SymbolId) (bit : N) : Prop :=
  exists sp, In (path, sp) (DriverWriteSpans d drv) /\ SpanCoversLane sp sym bit.

Definition EdgeReadLane (d : TypedDesign) (epath : list InstanceId) (p : Process)
    (path : list InstanceId) (sym : SymbolId) (bit : N) : Prop :=
  path = epath /\ exists sp, In sp (bodyReads d p) /\ SpanCoversLane sp sym bit.

Definition EdgeBlockLane (d : TypedDesign) (epath : list InstanceId) (p : Process)
    (path : list InstanceId) (sym : SymbolId) (bit : N) : Prop :=
  path = epath /\ exists sp, In sp (bodyWrites d true p) /\ SpanCoversLane sp sym bit.

Definition EdgeWriteLane (d : TypedDesign) (epath : list InstanceId) (p : Process)
    (path : list InstanceId) (sym : SymbolId) (bit : N) : Prop :=
  path = epath /\ exists sp, In sp (bodyWrites d false p) /\ SpanCoversLane sp sym bit.

(* Computable bitwise trigger check over EventState *)

Definition lookupEventValue (s : EventState) (path : list InstanceId)
    (sym : SymbolId) : option Value :=
  match descend path s with
  | None => None
  | Some n => PositiveMap.find (symbolKey sym) (variables n)
  end.

Definition spanTriggeredBy (s1 s2 : EventState) (path : list InstanceId)
    (sp : Span) : bool :=
  let lo := low sp in
  let hi := high sp in
  if N.ltb lo hi then
    match lookupEventValue s1 path (storage sp), lookupEventValue s2 path (storage sp) with
    | None, None => false
    | Some v1, None => N.ltb lo (linearWidth v1)
    | None, Some v2 => N.ltb lo (linearWidth v2)
    | Some v1, Some v2 =>
        let w1 := linearWidth v1 in
        let w2 := linearWidth v2 in
        let wmin := N.min w1 w2 in
        let wmax := N.max w1 w2 in
        let widthDiff := N.ltb (N.max lo wmin) (N.min hi wmax) in
        let commonHi := N.min hi wmin in
        let valDiff :=
          if N.ltb lo commonHi then
            negb (N.eqb (N.land (N.shiftr (N.lxor (linearValue v1) (linearValue v2)) lo)
                                (N.ones (commonHi - lo))) 0%N)
          else false in
        widthDiff || valDiff
    end
  else false.

Definition driverTriggeredBy (d : TypedDesign) (s1 s2 : EventState)
    (drv : LocatedDriver) : bool :=
  existsb (fun ps => spanTriggeredBy s1 s2 (fst ps) (snd ps)) (DriverReadSpans d drv).

Fixpoint pos_first_bit (p : positive) : N :=
  match p with
  | xH => 0%N
  | xI _ => 0%N
  | xO q => N.succ (pos_first_bit q)
  end.

Lemma pos_first_bit_spec p : N.testbit (Npos p) (pos_first_bit p) = true.
Proof.
  induction p as [q IH|q IH|]; cbn [pos_first_bit]; [reflexivity| |reflexivity].
  change (N.testbit (N.double (Npos q)) (N.succ (pos_first_bit q)) = true).
  rewrite N.double_spec, N.testbit_even_succ by lia. exact IH.
Qed.

Lemma N_neq_0_exists_bit n :
  n <> 0%N <-> exists k, N.testbit n k = true.
Proof.
  split.
  - destruct n as [|p]; [contradiction|]. intros _.
    exists (pos_first_bit p). exact (pos_first_bit_spec p).
  - intros [k Hk] E. subst n. rewrite N.bits_0 in Hk. discriminate.
Qed.

Lemma laneObservation_fullOf_lookup s path sym bit :
  laneObservation (fullOf s) path (symbolKey sym) bit =
  match lookupEventValue s path sym with
  | None => None
  | Some v => if N.ltb bit (linearWidth v) then Some (N.testbit (linearValue v) bit) else None
  end.
Proof.
  unfold lookupEventValue.
  destruct (descend path s) as [n|] eqn:Dn.
  - destruct (PositiveMap.find (symbolKey sym) (variables n)) as [v|] eqn:Fv.
    + destruct (N.ltb bit (linearWidth v)) eqn:Lt.
      * apply N.ltb_lt in Lt.
        exact (laneObservation_fullOf_present s path (symbolKey sym) bit n v Dn Fv Lt).
      * unfold laneObservation, fullOf. cbn [treeData treeMasks].
        rewrite Dn, Fv, Lt. reflexivity.
    + apply laneObservation_fullOf_absent. right. eauto.
  - apply laneObservation_fullOf_absent. left. exact Dn.
Qed.

Lemma spanTriggeredBy_spec s1 s2 path sp :
  spanTriggeredBy s1 s2 path sp = true <->
  exists bit, ChangedLane s1 s2 path (storage sp) bit /\
    (low sp <= bit < high sp)%N.
Proof.
  unfold spanTriggeredBy, ChangedLane.
  destruct (N.ltb (low sp) (high sp)) eqn:Hlh.
  - apply N.ltb_lt in Hlh.
    destruct (lookupEventValue s1 path (storage sp)) as [v1|] eqn:L1;
    destruct (lookupEventValue s2 path (storage sp)) as [v2|] eqn:L2.
    + split.
      * intro H. apply orb_true_iff in H as [Hwd | Hvd].
        -- apply N.ltb_lt in Hwd.
           exists (N.max (low sp) (N.min (linearWidth v1) (linearWidth v2))).
           rewrite !laneObservation_fullOf_lookup, L1, L2.
           split; [|lia].
           destruct (N.lt_ge_cases (linearWidth v1) (linearWidth v2)) as [W|W].
           ++ assert (H1 : N.ltb (N.max (low sp) (N.min (linearWidth v1) (linearWidth v2))) (linearWidth v1) = false)
                by (apply N.ltb_ge; lia).
              assert (H2 : N.ltb (N.max (low sp) (N.min (linearWidth v1) (linearWidth v2))) (linearWidth v2) = true)
                by (apply N.ltb_lt; lia).
              rewrite H1, H2. discriminate.
           ++ assert (H1 : N.ltb (N.max (low sp) (N.min (linearWidth v1) (linearWidth v2))) (linearWidth v1) = true)
                by (apply N.ltb_lt; lia).
              assert (H2 : N.ltb (N.max (low sp) (N.min (linearWidth v1) (linearWidth v2))) (linearWidth v2) = false)
                by (apply N.ltb_ge; lia).
              rewrite H1, H2. discriminate.
        -- destruct (N.ltb (low sp) (N.min (high sp) (N.min (linearWidth v1) (linearWidth v2)))) eqn:Hc;
             [|discriminate].
           apply N.ltb_lt in Hc. apply negb_true_iff in Hvd. apply N.eqb_neq in Hvd.
           apply N_neq_0_exists_bit in Hvd as [k Hk].
           rewrite N.land_spec, N.shiftr_spec', N.lxor_spec in Hk.
           apply andb_true_iff in Hk as [Hx Ho].
           assert (Hklt : (k < N.min (high sp) (N.min (linearWidth v1) (linearWidth v2)) - low sp)%N).
           { destruct (N.lt_ge_cases k (N.min (high sp) (N.min (linearWidth v1) (linearWidth v2)) - low sp)) as [Lt|Ge];
               [exact Lt | rewrite N.ones_spec_high in Ho by exact Ge; discriminate]. }
           exists (k + low sp)%N.
           rewrite !laneObservation_fullOf_lookup, L1, L2.
           assert (Lt1 : N.ltb (k + low sp) (linearWidth v1) = true) by (apply N.ltb_lt; lia).
           assert (Lt2 : N.ltb (k + low sp) (linearWidth v2) = true) by (apply N.ltb_lt; lia).
           rewrite Lt1, Lt2. split; [|lia].
           intro Eq. injection Eq as Eq. rewrite Eq, xorb_nilpotent in Hx. discriminate.
      * intros [bit [Ch B]].
        rewrite !laneObservation_fullOf_lookup, L1, L2 in Ch.
        apply orb_true_iff.
        destruct (N.lt_ge_cases bit (N.min (linearWidth v1) (linearWidth v2))) as [Lmin | Gmin].
        -- right.
           assert (Hc : N.ltb (low sp) (N.min (high sp) (N.min (linearWidth v1) (linearWidth v2))) = true)
             by (apply N.ltb_lt; lia).
           rewrite Hc. apply negb_true_iff, N.eqb_neq, N_neq_0_exists_bit.
           exists (bit - low sp)%N.
           rewrite N.land_spec, N.shiftr_spec', N.lxor_spec.
           replace (bit - low sp + low sp)%N with bit by lia.
           apply andb_true_iff. split.
           ++ assert (Lt1 : N.ltb bit (linearWidth v1) = true) by (apply N.ltb_lt; lia).
              assert (Lt2 : N.ltb bit (linearWidth v2) = true) by (apply N.ltb_lt; lia).
              rewrite Lt1, Lt2 in Ch.
              destruct (N.testbit (linearValue v1) bit), (N.testbit (linearValue v2) bit);
                try reflexivity; exfalso; apply Ch; reflexivity.
           ++ apply N.ones_spec_low. lia.
        -- left. apply N.ltb_lt.
           destruct (N.lt_ge_cases bit (N.max (linearWidth v1) (linearWidth v2))) as [Lmax | Gmax]; [lia|].
           exfalso.
           assert (Ge1 : N.ltb bit (linearWidth v1) = false) by (apply N.ltb_ge; lia).
           assert (Ge2 : N.ltb bit (linearWidth v2) = false) by (apply N.ltb_ge; lia).
           rewrite Ge1, Ge2 in Ch. apply Ch. reflexivity.
    + split.
      * intro H. apply N.ltb_lt in H.
        exists (low sp). rewrite !laneObservation_fullOf_lookup, L1, L2.
        assert (Lt : N.ltb (low sp) (linearWidth v1) = true) by (apply N.ltb_lt; exact H).
        rewrite Lt. split; [discriminate | lia].
      * intros [bit [Ch B]]. rewrite !laneObservation_fullOf_lookup, L1, L2 in Ch.
        destruct (N.ltb bit (linearWidth v1)) eqn:Lt; [|contradiction].
        apply N.ltb_lt in Lt. apply N.ltb_lt. lia.
    + split.
      * intro H. apply N.ltb_lt in H.
        exists (low sp). rewrite !laneObservation_fullOf_lookup, L1, L2.
        assert (Lt : N.ltb (low sp) (linearWidth v2) = true) by (apply N.ltb_lt; exact H).
        rewrite Lt. split; [discriminate | lia].
      * intros [bit [Ch B]]. rewrite !laneObservation_fullOf_lookup, L1, L2 in Ch.
        destruct (N.ltb bit (linearWidth v2)) eqn:Lt; [|contradiction].
        apply N.ltb_lt in Lt. apply N.ltb_lt. lia.
    + split; [discriminate|].
      intros [bit [Ch _]]. rewrite !laneObservation_fullOf_lookup, L1, L2 in Ch.
      contradiction.
  - apply N.ltb_ge in Hlh. split; [discriminate|].
    intros [bit [_ B]]. lia.
Qed.

Theorem driverTriggeredBy_spec d s1 s2 drv :
  driverTriggeredBy d s1 s2 drv = true <->
  exists path sym bit,
    ChangedLane s1 s2 path sym bit /\ DriverReadLane d drv path sym bit.
Proof.
  unfold driverTriggeredBy, DriverReadLane, SpanCoversLane.
  rewrite existsb_exists. split.
  - intros [[path sp] [Hin Htrig]]. cbn [fst snd] in Htrig.
    apply spanTriggeredBy_spec in Htrig as [bit [Ch B]].
    exists path, (storage sp), bit. split; [exact Ch|].
    exists sp. exact (conj Hin (conj eq_refl B)).
  - intros [path [sym [bit [Ch [sp [Hin [<- B]]]]]]].
    exists (path, sp). split; [exact Hin|]. cbn [fst snd].
    apply spanTriggeredBy_spec. exists bit. exact (conj Ch B).
Qed.

(* ========================================================================= *)
(* 2. EnvValid, EnvAgreesOn, ReadRestrictedExt & SameShape / Project Laws    *)
(* ========================================================================= *)

Definition EnvValid (d : TypedDesign) (e : PartialEnv) : Prop :=
  KeysDeclared d e /\ LayoutWellTypedEnv d e /\ CanonicalEnv e.

Definition EnvAgreesOn (d : TypedDesign) (spans : list Span)
    (e1 e2 : PartialEnv) : Prop :=
  (forall i,
    lookup (partialData e1) (LocalSlot i) = lookup (partialData e2) (LocalSlot i) /\
    maskAt e1 (LocalSlot i) = maskAt e2 (LocalSlot i)) /\
  (forall sym bit,
    LaneInSpans spans sym bit ->
    (lookup (partialData e1) (InstanceSlot sym) = None <->
     lookup (partialData e2) (InstanceSlot sym) = None) /\
    (forall v1 v2,
      lookup (partialData e1) (InstanceSlot sym) = Some v1 ->
      lookup (partialData e2) (InstanceSlot sym) = Some v2 ->
      N.testbit (maskAt e1 (InstanceSlot sym)) bit =
      N.testbit (maskAt e2 (InstanceSlot sym)) bit /\
      (N.testbit (maskAt e1 (InstanceSlot sym)) bit = true ->
       N.testbit (linearValue v1) bit = N.testbit (linearValue v2) bit))).

Definition ReadRestrictedExt (d : TypedDesign) (spans : list Span)
    (e1 e2 : PartialEnv) : Prop :=
  (forall i,
    lookup (partialData e1) (LocalSlot i) = lookup (partialData e2) (LocalSlot i) /\
    maskAt e1 (LocalSlot i) = maskAt e2 (LocalSlot i)) /\
  (forall sym bit,
    LaneInSpans spans sym bit ->
    forall v1,
      lookup (partialData e1) (InstanceSlot sym) = Some v1 ->
      exists v2,
        lookup (partialData e2) (InstanceSlot sym) = Some v2 /\
        (N.testbit (maskAt e1 (InstanceSlot sym)) bit = true ->
         N.testbit (maskAt e2 (InstanceSlot sym)) bit = true /\
         N.testbit (linearValue v1) bit = N.testbit (linearValue v2) bit)).

Lemma envAgreesOn_sym d spans e1 e2 :
  EnvAgreesOn d spans e1 e2 -> EnvAgreesOn d spans e2 e1.
Proof.
  intros [Loc Inst]. split.
  - intro i. destruct (Loc i) as [L M]. split; congruence.
  - intros sym bit Hin. destruct (Inst sym bit Hin) as [Dom Bits].
    split; [tauto|].
    intros v2 v1 F2 F1. destruct (Bits v1 v2 F1 F2) as [Hm Hv].
    split; [symmetry; exact Hm | intro T; rewrite <- Hm in T; symmetry; exact (Hv T)].
Qed.

Lemma envAgreesOn_incl d spans1 spans2 e1 e2 :
  (forall sym bit, LaneInSpans spans1 sym bit -> LaneInSpans spans2 sym bit) ->
  EnvAgreesOn d spans2 e1 e2 -> EnvAgreesOn d spans1 e1 e2.
Proof.
  intros Sub [Loc Inst]. split; [exact Loc | intros sym bit Hin; exact (Inst sym bit (Sub sym bit Hin))].
Qed.

Lemma envAgreesOn_freshPartial d spans e1 e2 :
  EnvAgreesOn d spans e1 e2 ->
  EnvAgreesOn d spans (freshPartial e1) (freshPartial e2).
Proof.
  intros [_ Inst]. split.
  - intro i.
    assert (L1 : lookup (partialData (freshPartial e1)) (LocalSlot i) = None)
      by (cbn [lookup partialData freshPartial freshFrame locals]; apply PositiveMap.gempty).
    assert (L2 : lookup (partialData (freshPartial e2)) (LocalSlot i) = None)
      by (cbn [lookup partialData freshPartial freshFrame locals]; apply PositiveMap.gempty).
    rewrite L1, L2. split; [reflexivity|].
    rewrite (absent_data_unknown _ _ L1), (absent_data_unknown _ _ L2). reflexivity.
  - intros sym bit Hin. exact (Inst sym bit Hin).
Qed.

Lemma envValid_freshPartial d e :
  EnvValid d e -> EnvValid d (freshPartial e).
Proof.
  intros [Kd [Wt Can]]. split; [|split].
  - intros [s|s] v Lk.
    + exact (Kd (InstanceSlot s) v Lk).
    + cbn [lookup partialData freshPartial freshFrame locals] in Lk.
      rewrite PositiveMap.gempty in Lk. discriminate.
  - intros [s|s] v decl l Lk Td Sh.
    + exact (Wt (InstanceSlot s) v decl l Lk Td Sh).
    + cbn [lookup partialData freshPartial freshFrame locals] in Lk.
      rewrite PositiveMap.gempty in Lk. discriminate.
  - intros [s|s].
    + exact (Can (InstanceSlot s)).
    + unfold CanonicalSlot. cbn [lookup partialData freshPartial freshFrame locals].
      rewrite PositiveMap.gempty. exact I.
Qed.

Lemma envAgreesOn_forgetPartial d spans e1 e2 i :
  EnvAgreesOn d spans e1 e2 ->
  EnvAgreesOn d spans (forgetPartial e1 i) (forgetPartial e2 i).
Proof.
  intros [Loc Inst]. split.
  - intro j. destruct (symbol_id_eq_dec j i) as [->|Ne].
    + assert (L1 : lookup (partialData (forgetPartial e1 i)) (LocalSlot i) = None)
        by (cbn [lookup partialData forgetPartial forgetLocal locals]; apply PositiveMap.grs).
      assert (L2 : lookup (partialData (forgetPartial e2 i)) (LocalSlot i) = None)
        by (cbn [lookup partialData forgetPartial forgetLocal locals]; apply PositiveMap.grs).
      rewrite L1, L2, (absent_data_unknown _ _ L1), (absent_data_unknown _ _ L2). auto.
    + assert (Lne : LocalSlot j <> LocalSlot i) by congruence.
      rewrite !maskAt_forget_other by exact Lne.
      cbn [lookup partialData forgetPartial forgetLocal locals].
      rewrite !PositiveMap.gro by (intro E; apply Ne; symmetry; now apply symbolKey_inj).
      exact (Loc j).
  - intros sym bit Hin.
    assert (Lne : InstanceSlot sym <> LocalSlot i) by discriminate.
    rewrite !maskAt_forget_other by exact Lne.
    exact (Inst sym bit Hin).
Qed.

Lemma envValid_forgetPartial d e i :
  EnvValid d e -> EnvValid d (forgetPartial e i).
Proof.
  intros [Kd [Wt Can]]. split; [|split].
  - intros [s|s] v Lk; [exact (Kd (InstanceSlot s) v Lk)|].
    cbn [lookup partialData forgetPartial forgetLocal locals] in Lk.
    destruct (symbol_id_eq_dec i s) as [->|Ne]; [rewrite PositiveMap.grs in Lk; discriminate|].
    rewrite PositiveMap.gro in Lk by (intro E; apply Ne; now apply symbolKey_inj).
    exact (Kd (LocalSlot s) v Lk).
  - intros [s|s] v decl l Lk Td Sh; [exact (Wt (InstanceSlot s) v decl l Lk Td Sh)|].
    cbn [lookup partialData forgetPartial forgetLocal locals] in Lk.
    destruct (symbol_id_eq_dec i s) as [->|Ne]; [rewrite PositiveMap.grs in Lk; discriminate|].
    rewrite PositiveMap.gro in Lk by (intro E; apply Ne; now apply symbolKey_inj).
    exact (Wt (LocalSlot s) v decl l Lk Td Sh).
  - intros [s|s].
    + unfold CanonicalSlot. rewrite maskAt_forget_other by discriminate. exact (Can (InstanceSlot s)).
    + unfold CanonicalSlot. cbn [lookup partialData forgetPartial forgetLocal locals].
      destruct (symbol_id_eq_dec i s) as [->|Ne]; [rewrite PositiveMap.grs; exact I|].
      rewrite PositiveMap.gro by (intro E; apply Ne; now apply symbolKey_inj).
      rewrite maskAt_forget_other by congruence. exact (Can (LocalSlot s)).
Qed.

Lemma envAgreesOn_bindFull_local d spans e1 e2 i v :
  EnvAgreesOn d spans e1 e2 ->
  EnvAgreesOn d spans (bindFull e1 (LocalSlot i) v) (bindFull e2 (LocalSlot i) v).
Proof.
  intros [Loc Inst]. split.
  - intro j. destruct (symbol_id_eq_dec i j) as [->|Ne].
    + unfold bindFull. rewrite !bindPartial_data, !lookup_bind, !maskAt_bind_same. auto.
    + unfold bindFull.
      rewrite !bindPartial_data, !lookup_other, !maskAt_bind_other by congruence.
      exact (Loc j).
  - intros sym bit Hin. unfold bindFull.
    rewrite !bindPartial_data, !lookup_other, !maskAt_bind_other by discriminate.
    exact (Inst sym bit Hin).
Qed.

Lemma envValid_bindFull d e k v decl l :
  EnvValid d e ->
  table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d) = Some decl ->
  shapeOf d (symbol_type decl) = Some l ->
  conforms l v = true ->
  EnvValid d (bindFull e k v).
Proof.
  intros [Kd [Wt Can]] Td Sh Cf. split; [|split].
  - intros a w Lk. unfold bindFull in Lk. rewrite bindPartial_data in Lk.
    destruct (lane_slot_dec k a) as [<-|Ne].
    + exists decl, l. exact (conj Td Sh).
    + rewrite lookup_other in Lk by exact Ne. exact (Kd a w Lk).
  - intros a w d0 l0 Lk Td0 Sh0. unfold bindFull in Lk. rewrite bindPartial_data in Lk.
    destruct (lane_slot_dec k a) as [<-|Ne].
    + rewrite lookup_bind in Lk. injection Lk as <-.
      assert (d0 = decl) by congruence. subst d0.
      assert (l0 = l) by congruence. subst l0. exact Cf.
    + rewrite lookup_other in Lk by exact Ne. exact (Wt a w d0 l0 Lk Td0 Sh0).
  - unfold bindFull. apply canonical_bind; [exact Can|].
    apply canonicalValue_known, coversWidth_iff, N.land_diag.
Qed.

(* Structural SameShape on Values *)

Fixpoint SameShape (v1 v2 : Value) {struct v1} : Prop :=
  match v1, v2 with
  | VBits x, VBits y => szWidth x = szWidth y
  | VArray xs, VArray ys =>
      (fix go xs ys :=
        match xs, ys with
        | [], [] => True
        | a :: t1, b :: t2 => SameShape a b /\ go t1 t2
        | _, _ => False
        end) xs ys
  | _, _ => False
  end.

Lemma sameShape_array_iff xs ys :
  SameShape (VArray xs) (VArray ys) <-> Forall2 SameShape xs ys.
Proof.
  revert ys. induction xs as [|a t1 IH]; intros [|b t2]; cbn [SameShape]; split; intro H.
  - constructor.
  - exact I.
  - contradiction.
  - inversion H.
  - contradiction.
  - inversion H.
  - destruct H as [Hab Ht]. constructor; [exact Hab | apply IH; exact Ht].
  - inversion H; subst. split; [assumption | apply IH; assumption].
Qed.

Lemma sameShape_refl v : SameShape v v.
Proof.
  revert v. fix IH 1. intros [x|xs]; [reflexivity|].
  apply sameShape_array_iff.
  induction xs as [|x xs IHx]; constructor; [apply IH | exact IHx].
Qed.

Lemma sameShape_sym v1 v2 : SameShape v1 v2 -> SameShape v2 v1.
Proof.
  revert v1 v2. fix IH 1. intros [x|xs] [y|ys] H; try (cbn in H; contradiction).
  - cbn in H |- *. symmetry; exact H.
  - cbn [SameShape] in H |- *.
    revert ys H. induction xs as [|a t1 IHt]; intros [|b t2] H; try contradiction; [exact I|].
    destruct H as [Hab Ht]. exact (conj (IH a b Hab) (IHt t2 Ht)).
Qed.

Lemma sameShape_of_conforms l v1 v2 :
  conforms l v1 = true -> conforms l v2 = true -> SameShape v1 v2.
Proof.
  revert v1 v2. induction l as [p|r el IH]; intros [x1|xs1] [x2|xs2] C1 C2;
    cbn [conforms] in C1, C2; try discriminate.
  - cbn [SameShape]. apply Pos.eqb_eq in C1, C2. congruence.
  - apply sameShape_array_iff.
    apply andb_true_iff in C1 as [L1 A1]. apply andb_true_iff in C2 as [L2 A2].
    apply N.eqb_eq in L1, L2.
    assert (Hlen : List.length xs1 = List.length xs2) by lia. clear L1 L2.
    revert xs2 Hlen A1 A2.
    induction xs1 as [|a1 t1 IHx]; intros [|a2 t2] Hlen A1 A2;
      cbn [List.length forallb] in *; try lia; [constructor|].
    apply andb_true_iff in A1 as [Ha1 Ht1].
    apply andb_true_iff in A2 as [Ha2 Ht2].
    constructor; [exact (IH a1 a2 Ha1 Ha2) | exact (IHx t2 ltac:(lia) Ht1 Ht2)].
Qed.

Lemma sameShape_conforms_eq l v1 v2 :
  SameShape v1 v2 -> conforms l v1 = conforms l v2.
Proof.
  revert v1 v2. induction l as [p|r el IH]; intros [x1|xs1] [x2|xs2] H;
    cbn [conforms].
  - cbn [SameShape] in H. now rewrite H.
  - cbn [SameShape] in H. contradiction.
  - cbn [SameShape] in H. contradiction.
  - reflexivity.
  - reflexivity.
  - cbn [SameShape] in H. contradiction.
  - cbn [SameShape] in H. contradiction.
  - apply sameShape_array_iff in H.
    assert (Hlen : List.length xs1 = List.length xs2) by (now apply Forall2_length in H).
    rewrite Hlen. f_equal. clear Hlen.
    induction H as [|a1 a2 t1 t2 Ha Ht IHt]; cbn [forallb]; [reflexivity|].
    rewrite (IH a1 a2 Ha), IHt. reflexivity.
Qed.

Lemma valueWidth_conforms l v :
  conforms l v = true -> valueWidth v = sizeOf l.
Proof.
  revert v. induction l as [p|r el IH]; intros [x|xs] C; cbn [conforms valueWidth sizeOf] in *;
    try discriminate.
  - apply Pos.eqb_eq in C. unfold width. now rewrite C.
  - apply andb_true_iff in C as [Hlen Hall]. apply N.eqb_eq in Hlen.
    rewrite <- Hlen. clear Hlen.
    induction xs as [|a t IHt]; cbn [List.length forallb fold_right]; [lia|].
    apply andb_true_iff in Hall as [Ha Ht].
    rewrite (IH a Ha), (IHt Ht). lia.
Qed.

Lemma linearWidth_conforms_eq l v :
  conforms l v = true -> linearWidth v = sizeOf l.
Proof.
  intro C. rewrite linearWidth_eq_valueWidth. exact (valueWidth_conforms l v C).
Qed.

Lemma sameShape_valueWidth v1 v2 :
  SameShape v1 v2 -> valueWidth v1 = valueWidth v2.
Proof.
  revert v1 v2. fix IH 1. intros [x1|xs1] [x2|xs2] H; try (cbn [SameShape] in H; contradiction).
  - cbn [SameShape valueWidth] in H |- *. now rewrite H.
  - cbn [SameShape valueWidth] in H |- *.
    revert xs2 H. induction xs1 as [|a1 t1 IHt]; intros [|a2 t2] H; try contradiction; [reflexivity|].
    destruct H as [Ha Ht]. cbn [fold_right].
    rewrite (IH a1 a2 Ha), (IHt t2 Ht). reflexivity.
Qed.

Lemma Z_testbit_bounded_high z w i :
  (0 <= z < 2 ^ w)%Z -> (0 <= w)%Z -> (w <= i)%Z ->
  Z.testbit z i = false.
Proof.
  intros [Hz0 Hzw] Hw Hi.
  destruct (Z.eq_dec z 0) as [->|Hnz]; [apply Z.testbit_0_l|].
  apply Z.bits_above_log2; [lia|].
  pose proof (proj1 (Z.log2_lt_pow2 z w ltac:(lia)) Hzw). lia.
Qed.

Lemma sameShape_eq_of_linear_bits v1 v2 :
  SameShape v1 v2 ->
  (forall bit, (bit < valueWidth v1)%N ->
    N.testbit (linearValue v1) bit = N.testbit (linearValue v2) bit) ->
  v1 = v2.
Proof.
  revert v1 v2. fix IH 1. intros [x1|xs1] [x2|xs2] H Hbits; try (cbn [SameShape] in H; contradiction).
  - destruct x1 as [w1 z1], x2 as [w2 z2]. cbn [SameShape szWidth] in H. subst w2.
    f_equal. f_equal. apply Zmod.unsigned_inj.
    pose proof (bits.unsigned_range z1 ltac:(lia)) as R1.
    pose proof (bits.unsigned_range z2 ltac:(lia)) as R2.
    apply Z.bits_inj. intro i.
    destruct (Z_lt_ge_dec i 0) as [Neg|Nonneg];
      [rewrite !Z.testbit_neg_r by lia; reflexivity|].
    destruct (Z_lt_ge_dec i (Z.pos w1)) as [Lt|Ge].
    + specialize (Hbits (Z.to_N i) ltac:(cbn [valueWidth szWidth]; lia)).
      cbn [linearValue szValue] in Hbits.
      rewrite <- (Z2N.id (Zmod.unsigned z1) (proj1 R1)).
      rewrite <- (Z2N.id (Zmod.unsigned z2) (proj1 R2)).
      rewrite !Z.testbit_of_N' by lia. exact Hbits.
    + rewrite (Z_testbit_bounded_high (Zmod.unsigned z1) (Z.pos w1) i R1 ltac:(lia) ltac:(lia)).
      rewrite (Z_testbit_bounded_high (Zmod.unsigned z2) (Z.pos w1) i R2 ltac:(lia) ltac:(lia)).
      reflexivity.
  - f_equal. cbn [SameShape] in H.
    revert xs2 H Hbits.
    induction xs1 as [|a1 t1 IHt]; intros [|a2 t2] H Hbits; try contradiction; [reflexivity|].
    destruct H as [Ha Ht].
    assert (Wa : valueWidth a1 = valueWidth a2) by exact (sameShape_valueWidth a1 a2 Ha).
    f_equal.
    + apply (IH a1 a2 Ha). intros bit Bit.
      specialize (Hbits bit ltac:(cbn [valueWidth fold_right]; lia)).
      cbn [linearValue fold_right] in Hbits.
      rewrite !N.lor_spec in Hbits.
      rewrite (linearWidth_eq_valueWidth a1), (linearWidth_eq_valueWidth a2), <- Wa in Hbits.
      rewrite !N.shiftl_spec_low in Hbits by exact Bit.
      rewrite !Bool.orb_false_r in Hbits. exact Hbits.
    + apply (IHt t2 Ht). intros bit Bit.
      specialize (Hbits (valueWidth a1 + bit)%N ltac:(cbn [valueWidth fold_right] in Bit |- *; lia)).
      cbn [linearValue fold_right] in Hbits.
      rewrite !N.lor_spec in Hbits.
      rewrite (linearWidth_eq_valueWidth a1), (linearWidth_eq_valueWidth a2), <- Wa in Hbits.
      rewrite (linearValue_high a1 (valueWidth a1 + bit)%N) in Hbits by (rewrite linearWidth_eq_valueWidth; lia).
      rewrite (linearValue_high a2 (valueWidth a1 + bit)%N) in Hbits by (rewrite linearWidth_eq_valueWidth; lia).
      rewrite !Bool.orb_false_l, !N.shiftl_spec_high' in Hbits by lia.
      replace (valueWidth a1 + bit - valueWidth a1)%N with bit in Hbits by lia.
      exact Hbits.
Qed.

Lemma envAgreesOn_of_fullOf d s1 s2 path n1 n2 spans :
  WF d ->
  EventStateFit d s1 ->
  EventStateFit d s2 ->
  descend path s1 = Some n1 ->
  descend path s2 = Some n2 ->
  Forall (ReadSpan d) spans ->
  (forall sym bit, LaneInSpans spans sym bit -> ~ ChangedLane s1 s2 path sym bit) ->
  EnvAgreesOn d spans (fullEnv (enter n1)) (fullEnv (enter n2)).
Proof.
  intros W Fit1 Fit2 D1 D2 Hspan NoCh.
  destruct (eventStateFit_node_props d s1 path (fullEnv (enter n1)) W Fit1
    ltac:(rewrite partialNode_fullOf, D1; reflexivity)) as [Kd1 [Wt1 _]].
  destruct (eventStateFit_node_props d s2 path (fullEnv (enter n2)) W Fit2
    ltac:(rewrite partialNode_fullOf, D2; reflexivity)) as [Kd2 [Wt2 _]].
  split.
  - intro i.
    assert (L1 : lookup (partialData (fullEnv (enter n1))) (LocalSlot i) = None)
      by (cbn; apply PositiveMap.gempty).
    assert (L2 : lookup (partialData (fullEnv (enter n2))) (LocalSlot i) = None)
      by (cbn; apply PositiveMap.gempty).
    rewrite L1, L2, (absent_data_unknown _ _ L1), (absent_data_unknown _ _ L2). auto.
  - intros sym bit Hin.
    pose proof (NoCh sym bit Hin) as EqObs.
    unfold ChangedLane in EqObs.
    assert (EqObs' : laneObservation (fullOf s1) path (symbolKey sym) bit =
                     laneObservation (fullOf s2) path (symbolKey sym) bit).
    { destruct (option_eq_dec_local Bool.bool_dec
        (laneObservation (fullOf s1) path (symbolKey sym) bit)
        (laneObservation (fullOf s2) path (symbolKey sym) bit)); [assumption | contradiction]. }
    destruct Hin as [sp [InSp [Hsym Hbit]]].
    rewrite Forall_forall in Hspan.
    destruct (Hspan sp InSp) as [decl [l [Td [Sh Hbound]]]].
    rewrite Hsym in Td.
    assert (BitLt : (bit < sizeOf l)%N) by lia.
    split.
    + split; intro Hnone.
      * destruct (PositiveMap.find (symbolKey sym) (variables n2)) as [v2|] eqn:F2; [|exact F2].
        exfalso.
        pose proof (Wt2 (InstanceSlot sym) v2 decl l F2 Td Sh) as Cf2.
        assert (W2 : (bit < linearWidth v2)%N) by (rewrite (linearWidth_conforms_eq l v2 Cf2); exact BitLt).
        rewrite (laneObservation_fullOf_absent s1 path (symbolKey sym) bit (or_intror (ex_intro _ n1 (conj D1 Hnone)))) in EqObs'.
        rewrite (laneObservation_fullOf_present s2 path (symbolKey sym) bit n2 v2 D2 F2 W2) in EqObs'.
        discriminate.
      * destruct (PositiveMap.find (symbolKey sym) (variables n1)) as [v1|] eqn:F1; [|exact F1].
        exfalso.
        pose proof (Wt1 (InstanceSlot sym) v1 decl l F1 Td Sh) as Cf1.
        assert (W1 : (bit < linearWidth v1)%N) by (rewrite (linearWidth_conforms_eq l v1 Cf1); exact BitLt).
        rewrite (laneObservation_fullOf_present s1 path (symbolKey sym) bit n1 v1 D1 F1 W1) in EqObs'.
        rewrite (laneObservation_fullOf_absent s2 path (symbolKey sym) bit (or_intror (ex_intro _ n2 (conj D2 Hnone)))) in EqObs'.
        discriminate.
    + intros v1 v2 F1 F2.
      pose proof (Wt1 (InstanceSlot sym) v1 decl l F1 Td Sh) as Cf1.
      pose proof (Wt2 (InstanceSlot sym) v2 decl l F2 Td Sh) as Cf2.
      assert (W1 : (bit < linearWidth v1)%N) by (rewrite (linearWidth_conforms_eq l v1 Cf1); exact BitLt).
      assert (W2 : (bit < linearWidth v2)%N) by (rewrite (linearWidth_conforms_eq l v2 Cf2); exact BitLt).
      rewrite (fullEnv_mask (enter n1) (InstanceSlot sym) v1 F1).
      rewrite (fullEnv_mask (enter n2) (InstanceSlot sym) v2 F2).
      unfold fullMask.
      rewrite (valueWidth_conforms l v1 Cf1), (valueWidth_conforms l v2 Cf2).
      split; [reflexivity|].
      intros _.
      rewrite (laneObservation_fullOf_present s1 path (symbolKey sym) bit n1 v1 D1 F1 W1) in EqObs'.
      rewrite (laneObservation_fullOf_present s2 path (symbolKey sym) bit n2 v2 D2 F2 W2) in EqObs'.
      congruence.
Qed.

(* Focus-relative PartialValue agreement *)

Definition PartialValueAgreesOn (Q : N -> Prop) (p1 p2 : PartialValue) : Prop :=
  SameShape (partialPayload p1) (partialPayload p2) /\
  forall bit, (bit < valueWidth (partialPayload p1))%N -> Q bit ->
    N.testbit (knownMask p1) bit = N.testbit (knownMask p2) bit /\
    (N.testbit (knownMask p1) bit = true ->
     N.testbit (linearValue (partialPayload p1)) bit =
     N.testbit (linearValue (partialPayload p2)) bit).

Definition PartialResultAgrees (Q : N -> Prop) (r1 r2 : Result PartialValue) : Prop :=
  match r1, r2 with
  | Done p1, Done p2 => PartialValueAgreesOn Q p1 p2
  | _, _ => r1 = r2
  end.

Lemma partialValueAgreesOn_refl pv Q :
  PartialValueAgreesOn Q pv pv.
Proof.
  split; [apply sameShape_refl | intros; auto].
Qed.

Lemma partialValueAgreesOn_weaken Q1 Q2 p1 p2 :
  (forall b, Q1 b -> Q2 b) ->
  PartialValueAgreesOn Q2 p1 p2 ->
  PartialValueAgreesOn Q1 p1 p2.
Proof.
  intros Sub [Sh H]. split; [exact Sh | intros bit B Hb; exact (H bit B (Sub bit Hb))].
Qed.

Lemma partialValueAgreesOn_demand p1 p2 :
  PartialValueAgreesOn (fun _ => True) p1 p2 ->
  demand p1 = demand p2.
Proof.
  intros [Sh H].
  pose proof (sameShape_valueWidth _ _ Sh) as W12.
  assert (Hfk : fullyKnown p1 = fullyKnown p2).
  { unfold fullyKnown, fullMask. rewrite <- W12.
    set (w := valueWidth (partialPayload p1)).
    destruct (N.eqb (N.land (knownMask p1) (N.ones w)) (N.ones w)) eqn:E1;
    destruct (N.eqb (N.land (knownMask p2) (N.ones w)) (N.ones w)) eqn:E2;
      try reflexivity.
    - apply N.eqb_eq in E1. apply N.eqb_neq in E2. exfalso. apply E2.
      apply N.bits_inj. intro bit. rewrite N.land_spec.
      destruct (N.lt_ge_cases bit w) as [Lt|Ge].
      + rewrite N.ones_spec_low by exact Lt. rewrite Bool.andb_true_r.
        destruct (H bit Lt I) as [Hm _]. rewrite <- Hm.
        pose proof (f_equal (fun z => N.testbit z bit) E1) as Eb. cbn beta in Eb.
        rewrite N.land_spec, N.ones_spec_low, Bool.andb_true_r in Eb by exact Lt. exact Eb.
      + rewrite N.ones_spec_high by exact Ge. apply Bool.andb_false_r.
    - apply N.eqb_eq in E2. apply N.eqb_neq in E1. exfalso. apply E1.
      apply N.bits_inj. intro bit. rewrite N.land_spec.
      destruct (N.lt_ge_cases bit w) as [Lt|Ge].
      + rewrite N.ones_spec_low by exact Lt. rewrite Bool.andb_true_r.
        destruct (H bit Lt I) as [Hm _]. rewrite Hm.
        pose proof (f_equal (fun z => N.testbit z bit) E2) as Eb. cbn beta in Eb.
        rewrite N.land_spec, N.ones_spec_low, Bool.andb_true_r in Eb by exact Lt. exact Eb.
      + rewrite N.ones_spec_high by exact Ge. apply Bool.andb_false_r. }
  unfold demand. rewrite Hfk.
  destruct (fullyKnown p2) eqn:Fk2; [|reflexivity].
  f_equal. apply (sameShape_eq_of_linear_bits _ _ Sh).
  intros bit Bit.
  destruct (H bit Bit I) as [Hm Hv].
  apply Hv. rewrite Hm.
  unfold fullyKnown, fullMask in Fk2. rewrite <- W12 in Fk2. apply N.eqb_eq in Fk2.
  pose proof (f_equal (fun z => N.testbit z bit) Fk2) as Eb. cbn beta in Eb.
  rewrite N.land_spec, N.ones_spec_low, Bool.andb_true_r in Eb by exact Bit. exact Eb.
Qed.

Lemma partialResultAgrees_demand r1 r2 :
  PartialResultAgrees (fun _ => True) r1 r2 ->
  next r1 demand = next r2 demand.
Proof.
  destruct r1 as [p1| | | |], r2 as [p2| | | |]; cbn [PartialResultAgrees next];
    try discriminate; try reflexivity.
  apply partialValueAgreesOn_demand.
Qed.

Lemma partialResultAgrees_refl Q r : PartialResultAgrees Q r r.
Proof.
  destruct r; cbn [PartialResultAgrees]; [apply partialValueAgreesOn_refl | reflexivity..].
Qed.

Lemma partialResultAgrees_checked Q l r1 r2 :
  PartialResultAgrees Q r1 r2 ->
  PartialResultAgrees Q
    (take v <- r1; take x <- checked l (partialPayload v); Done (mkPartialValue x (knownMask v)))
    (take v <- r2; take x <- checked l (partialPayload v); Done (mkPartialValue x (knownMask v))).
Proof.
  destruct r1 as [p1| | | |], r2 as [p2| | | |]; cbn [PartialResultAgrees next];
    try discriminate; try reflexivity.
  intros [Sh H]. unfold checked.
  rewrite (sameShape_conforms_eq l _ _ Sh).
  destruct (conforms l (partialPayload p2)); cbn [next]; [exact (conj Sh H) | reflexivity].
Qed.

(* Projection bit laws *)

Lemma linearValue_array_nth_bit_gen xs j v bit :
  nth_error xs j = Some v ->
  (bit < valueWidth v)%N ->
  N.testbit (linearValue (VArray xs))
    (fold_right (fun x n => (valueWidth x + n)%N) 0%N (firstn j xs) + bit)%N =
  N.testbit (linearValue v) bit.
Proof.
  revert j v bit. induction xs as [|x xs IH]; intros [|j] v bit Nth Bit;
    cbn [nth_error firstn fold_right linearValue] in *; try discriminate.
  - injection Nth as <-. rewrite N.add_0_l, N.lor_spec.
    rewrite N.shiftl_spec_low by (rewrite linearWidth_eq_valueWidth; exact Bit).
    apply Bool.orb_false_r.
  - rewrite N.lor_spec, (linearWidth_eq_valueWidth x).
    rewrite (linearValue_high x _ ) by (rewrite linearWidth_eq_valueWidth; lia).
    rewrite Bool.orb_false_l, N.shiftl_spec_high' by lia.
    replace (valueWidth x + fold_right (fun x0 n => (valueWidth x0 + n)%N) 0%N (firstn j xs) + bit - valueWidth x)%N
      with (fold_right (fun x0 n => (valueWidth x0 + n)%N) 0%N (firstn j xs) + bit)%N by lia.
    exact (IH j v bit Nth Bit).
Qed.

Lemma linearValue_array_slice_bit_gen xs j n bit :
  (bit < valueWidth (VArray (firstn n (skipn j xs))))%N ->
  N.testbit (linearValue (VArray (firstn n (skipn j xs)))) bit =
  N.testbit (linearValue (VArray xs))
    (fold_right (fun x m => (valueWidth x + m)%N) 0%N (firstn j xs) + bit)%N.
Proof.
  revert j n bit. induction xs as [|x xs IH]; intros j n bit Bit.
  - destruct j, n; cbn [skipn firstn valueWidth fold_right] in Bit; lia.
  - destruct j as [|j].
    + destruct n as [|n]; [cbn [skipn firstn valueWidth fold_right] in Bit; lia|].
      cbn [skipn firstn fold_right linearValue valueWidth] in Bit |- *.
      rewrite N.add_0_l, !N.lor_spec, (linearWidth_eq_valueWidth x).
      destruct (N.lt_ge_cases bit (valueWidth x)) as [Lt|Ge].
      * rewrite !N.shiftl_spec_low by exact Lt. rewrite !Bool.orb_false_r. reflexivity.
      * rewrite (linearValue_high x bit) by (rewrite linearWidth_eq_valueWidth; exact Ge).
        rewrite !Bool.orb_false_l, !N.shiftl_spec_high' by exact Ge.
        specialize (IH 0%nat n (bit - valueWidth x)%N ltac:(cbn [skipn valueWidth]; lia)).
        cbn [skipn firstn fold_right] in IH. rewrite N.add_0_l in IH. exact IH.
    + cbn [skipn firstn fold_right] in Bit |- *.
      rewrite (IH j n bit Bit).
      cbn [linearValue fold_right]. rewrite N.lor_spec, (linearWidth_eq_valueWidth x).
      rewrite (linearValue_high x _) by (rewrite linearWidth_eq_valueWidth; lia).
      rewrite Bool.orb_false_l, N.shiftl_spec_high' by lia.
      f_equal. lia.
Qed.

Lemma firstn_valueWidth_sameShape xs1 xs2 j :
  Forall2 SameShape xs1 xs2 ->
  fold_right (fun v n => (valueWidth v + n)%N) 0%N (firstn j xs1) =
  fold_right (fun v n => (valueWidth v + n)%N) 0%N (firstn j xs2).
Proof.
  intro H. revert j. induction H as [|a1 a2 t1 t2 Ha Ht IH]; intros [|j]; cbn; try reflexivity.
  rewrite (sameShape_valueWidth a1 a2 Ha), (IH j). reflexivity.
Qed.

Lemma firstn_valueWidth_conforms xs el j :
  forallb (conforms el) xs = true ->
  (j <= List.length xs)%nat ->
  fold_right (fun v n => (valueWidth v + n)%N) 0%N (firstn j xs) = (N.of_nat j * sizeOf el)%N.
Proof.
  revert j. induction xs as [|x xs IH]; intros [|j] All Len;
    cbn [firstn fold_right forallb List.length] in *; try lia.
  apply andb_true_iff in All as [Cx Ct].
  rewrite (valueWidth_conforms el x Cx), (IH j Ct ltac:(lia)), Nat2N.inj_succ. nia.
Qed.

Lemma valueWidth_firstn_skipn_le xs j n :
  (fold_right (fun v m => (valueWidth v + m)%N) 0%N (firstn j xs) +
   valueWidth (VArray (firstn n (skipn j xs))) <= valueWidth (VArray xs))%N.
Proof.
  revert j n. induction xs as [|x xs IH]; intros j n; [destruct j, n; cbn; lia|].
  destruct j as [|j].
  - destruct n as [|n]; cbn [firstn skipn valueWidth fold_right]; [lia|].
    specialize (IH 0%nat n). cbn [firstn skipn valueWidth] in IH. lia.
  - cbn [firstn skipn valueWidth fold_right]. specialize (IH j n).
    cbn [valueWidth] in IH. lia.
Qed.

Lemma valueWidth_nth_le xs j v :
  nth_error xs j = Some v ->
  (fold_right (fun x m => (valueWidth x + m)%N) 0%N (firstn j xs) +
   valueWidth v <= valueWidth (VArray xs))%N.
Proof.
  revert j v. induction xs as [|x xs IH]; intros [|j] v Nth;
    cbn [nth_error firstn valueWidth fold_right] in *; try discriminate.
  - injection Nth as <-. lia.
  - specialize (IH j v Nth). cbn [valueWidth] in IH. lia.
Qed.

Lemma Forall2_nth_error {A B} (R : A -> B -> Prop) xs ys j :
  Forall2 R xs ys ->
  match nth_error xs j, nth_error ys j with
  | Some x, Some y => R x y
  | None, None => True
  | _, _ => False
  end.
Proof.
  intro H. revert j. induction H as [|x y xs ys Hxy Hrest IH]; intros [|j]; cbn; auto.
  exact (IH j).
Qed.

Lemma Forall2_skipn {A B} (R : A -> B -> Prop) xs ys j :
  Forall2 R xs ys -> Forall2 R (skipn j xs) (skipn j ys).
Proof.
  intro H. revert j. induction H; intros [|j]; cbn; try constructor; auto.
Qed.

Lemma Forall2_firstn {A B} (R : A -> B -> Prop) xs ys n :
  Forall2 R xs ys -> Forall2 R (firstn n xs) (firstn n ys).
Proof.
  intro H. revert n. induction H; intros [|n]; cbn; try constructor; auto.
Qed.

Lemma sliceBits_linear_bit x i n y bit :
  sliceBits i n (szValue x) = Some y ->
  (0 <= i)%Z ->
  (i + Z.pos n <= Z.pos (szWidth x))%Z ->
  (bit < N.pos n)%N ->
  N.testbit (linearValue (VBits (Build_SzBits n y))) bit =
  N.testbit (linearValue (VBits x)) (Z.to_N i + bit)%N.
Proof.
  intros Hs Hi Hbound Hbit.
  unfold sliceBits in Hs.
  assert (Hcond : ((0 <=? i)%Z && (i + Z.pos n <=? Z.pos (szWidth x))%Z) = true).
  { apply andb_true_iff. split; [apply Z.leb_le; exact Hi | apply Z.leb_le; exact Hbound]. }
  rewrite Hcond in Hs. injection Hs as <-.
  change (N.testbit (Z.to_N (Zmod.unsigned (bits.of_Z (Z.pos n) (Z.shiftr (Zmod.unsigned (szValue x)) i)))) bit =
          N.testbit (Z.to_N (Zmod.unsigned (szValue x))) (Z.to_N i + bit)%N).
  pose proof (bits.unsigned_range (bits.of_Z (Z.pos n) (Z.shiftr (Zmod.unsigned (szValue x)) i)) ltac:(lia)) as Hr1.
  pose proof (bits.unsigned_range (szValue x) ltac:(lia)) as Hr2.
  assert (Htb : forall z k, (0 <= z)%Z -> N.testbit (Z.to_N z) k = Z.testbit z (Z.of_N k)).
  { intros z k Hz. rewrite <- (Z2N.id z Hz) at 2. symmetry. apply Z.testbit_of_N. }
  rewrite (Htb _ bit (proj1 Hr1)), (Htb _ (Z.to_N i + bit)%N (proj1 Hr2)).
  rewrite bits.unsigned_of_Z, Z.mod_pow2_bits_low by lia.
  rewrite Z.shiftr_spec by lia.
  f_equal. lia.
Qed.

Definition projOffset (u : Region) (v : Value) : N :=
  match u, v with
  | Lanes i _, _ => Z.to_N i
  | ElementAt i, VArray xs | ArrayPart i _, VArray xs =>
      fold_right (fun x n => (valueWidth x + n)%N) 0%N (firstn i xs)
  | _, _ => 0%N
  end.

Lemma partialProject_agrees_gen p1 p2 u Q :
  SameShape (partialPayload p1) (partialPayload p2) ->
  (forall v1 bit,
    project (partialPayload p1) u = Done v1 ->
    (bit < valueWidth v1)%N ->
    Q bit ->
    let off := projOffset u (partialPayload p1) in
    N.testbit (knownMask p1) (off + bit) = N.testbit (knownMask p2) (off + bit) /\
    (N.testbit (knownMask p1) (off + bit) = true ->
     N.testbit (linearValue (partialPayload p1)) (off + bit) =
     N.testbit (linearValue (partialPayload p2)) (off + bit))) ->
  PartialResultAgrees Q (partialProject p1 u) (partialProject p2 u).
Proof.
  intros Sh Hbits.
  destruct p1 as [v1 m1], p2 as [v2 m2]. cbn [partialPayload knownMask] in *.
  destruct v1 as [x1|xs1], v2 as [x2|xs2]; cbn [SameShape] in Sh; try contradiction.
  - destruct x1 as [w1 z1], x2 as [w2 z2]. cbn in Sh. subst w2.
    destruct u as [i n|j|j n]; unfold partialProject, PartialResultAgrees, project, extract;
      cbn [partialPayload knownMask next]; try reflexivity.
    unfold sliceBits. cbn [szWidth szValue].
    change (szWidth {| szWidth := w1; szValue := z1 |}) with w1.
    change (szWidth {| szWidth := w1; szValue := z2 |}) with w1.
    change (szValue {| szWidth := w1; szValue := z1 |}) with z1.
    change (szValue {| szWidth := w1; szValue := z2 |}) with z2.
    destruct ((0 <=? i)%Z && (i + Z.pos n <=? Z.pos w1)%Z) eqn:Cond;
      cbn [require next]; [|reflexivity].
    apply andb_true_iff in Cond as [Hi Hhi]. apply Z.leb_le in Hi. apply Z.leb_le in Hhi.
    split; [cbn [SameShape partialPayload szWidth]; reflexivity|].
    intros bit Bit Hq. cbn [partialPayload knownMask valueWidth szWidth] in Bit |- *.
    rewrite !N.land_spec, !N.shiftr_spec'.
    unfold fullMask. cbn [valueWidth szWidth].
    rewrite N.ones_spec_low by exact Bit. rewrite !Bool.andb_true_r.
    assert (Hs1 : sliceBits i n z1 = Some (bits.of_Z (Z.pos n) (Z.shiftr (Zmod.unsigned z1) i))).
    { unfold sliceBits.
      replace ((0 <=? i)%Z && (i + Z.pos n <=? Z.pos w1)%Z) with true
        by (symmetry; apply andb_true_iff; split; [apply Z.leb_le; exact Hi | apply Z.leb_le; exact Hhi]).
      reflexivity. }
    assert (Hs2 : sliceBits i n z2 = Some (bits.of_Z (Z.pos n) (Z.shiftr (Zmod.unsigned z2) i))).
    { unfold sliceBits.
      replace ((0 <=? i)%Z && (i + Z.pos n <=? Z.pos w1)%Z) with true
        by (symmetry; apply andb_true_iff; split; [apply Z.leb_le; exact Hi | apply Z.leb_le; exact Hhi]).
      reflexivity. }
    assert (Hp1 : project (VBits (Build_SzBits w1 z1)) (Lanes i n) = Done (VBits (Build_SzBits n (bits.of_Z (Z.pos n) (Z.shiftr (Zmod.unsigned z1) i))))).
    { unfold project, extract.
      change (szWidth {| szWidth := w1; szValue := z1 |}) with w1.
      change (szValue {| szWidth := w1; szValue := z1 |}) with z1.
      now rewrite Hs1. }
    destruct (Hbits _ bit Hp1 Bit Hq) as [Hm Hv]. cbn [projOffset] in Hm, Hv.
    replace (bit + Z.to_N i)%N with (Z.to_N i + bit)%N by lia.
    split; [exact Hm|].
    intro T.
    rewrite (sliceBits_linear_bit (Build_SzBits w1 z1) i n _ bit Hs1 Hi Hhi Bit).
    rewrite (sliceBits_linear_bit (Build_SzBits w1 z2) i n _ bit Hs2 Hi Hhi Bit).
    exact (Hv T).
  - apply sameShape_array_iff in Sh.
    destruct u as [i n|j|j n]; unfold partialProject, PartialResultAgrees, project;
      cbn [partialPayload knownMask next]; try reflexivity.
    + pose proof (Forall2_nth_error SameShape xs1 xs2 j Sh) as Hnth.
      destruct (nth_error xs1 j) as [u1|] eqn:E1;
      destruct (nth_error xs2 j) as [u2|] eqn:E2;
        cbn [require next]; try contradiction; [|reflexivity].
      rewrite (firstn_valueWidth_sameShape xs1 xs2 j Sh).
      split; [exact Hnth|].
      intros bit Bit Hq. cbn [partialPayload knownMask] in Bit |- *.
      rewrite !N.land_spec, !N.shiftr_spec'.
      unfold fullMask. rewrite <- (sameShape_valueWidth u1 u2 Hnth).
      rewrite N.ones_spec_low by exact Bit. rewrite !Bool.andb_true_r.
      set (off := fold_right (fun v n0 => (valueWidth v + n0)%N) 0%N (firstn j xs1)).
      assert (Hoff : fold_right (fun v n0 => (valueWidth v + n0)%N) 0%N (firstn j xs2) = off)
        by (symmetry; apply firstn_valueWidth_sameShape; exact Sh).
      rewrite Hoff.
      assert (Hp1 : project (VArray xs1) (ElementAt j) = Done u1)
        by (unfold project; now rewrite E1).
      destruct (Hbits u1 bit Hp1 Bit Hq) as [Hm Hv].
      cbn [projOffset] in Hm, Hv. fold off in Hm, Hv.
      replace (bit + off)%N with (off + bit)%N by lia.
      split; [exact Hm|].
      intro T.
      rewrite <- (linearValue_array_nth_bit_gen xs1 j u1 bit E1 Bit).
      rewrite <- (linearValue_array_nth_bit_gen xs2 j u2 bit E2 ltac:(rewrite <- (sameShape_valueWidth u1 u2 Hnth); exact Bit)).
      fold off. rewrite Hoff. exact (Hv T).
    + assert (ShS : SameShape (VArray (firstn n (skipn j xs1))) (VArray (firstn n (skipn j xs2)))).
      { apply sameShape_array_iff. apply Forall2_firstn, Forall2_skipn, Sh. }
      rewrite (firstn_valueWidth_sameShape xs1 xs2 j Sh).
      split; [exact ShS|].
      intros bit Bit Hq. cbn [partialPayload knownMask] in Bit |- *.
      rewrite !N.land_spec, !N.shiftr_spec'.
      unfold fullMask. rewrite <- (sameShape_valueWidth _ _ ShS).
      rewrite N.ones_spec_low by exact Bit. rewrite !Bool.andb_true_r.
      set (off := fold_right (fun v m => (valueWidth v + m)%N) 0%N (firstn j xs1)).
      assert (Hoff : fold_right (fun v m => (valueWidth v + m)%N) 0%N (firstn j xs2) = off)
        by (symmetry; apply firstn_valueWidth_sameShape; exact Sh).
      rewrite Hoff.
      assert (Hp1 : project (VArray xs1) (ArrayPart j n) = Done (VArray (firstn n (skipn j xs1))))
        by reflexivity.
      destruct (Hbits _ bit Hp1 Bit Hq) as [Hm Hv].
      cbn [projOffset] in Hm, Hv. fold off in Hm, Hv.
      replace (bit + off)%N with (off + bit)%N by lia.
      split; [exact Hm|].
      intro T.
      rewrite (linearValue_array_slice_bit_gen xs1 j n bit Bit).
      rewrite (linearValue_array_slice_bit_gen xs2 j n bit ltac:(rewrite <- (sameShape_valueWidth _ _ ShS); exact Bit)).
      fold off. rewrite Hoff. exact (Hv T).
Qed.

Lemma project_valueWidth_off_bound v u v' :
  project v u = Done v' ->
  (projOffset u v + valueWidth v' <= valueWidth v)%N.
Proof.
  destruct v as [x|xs], u as [i n|j|j n]; unfold project, extract; try discriminate.
  - unfold sliceBits.
    destruct ((0 <=? i)%Z && (i + Z.pos n <=? Z.pos (szWidth x))%Z) eqn:Cond;
      cbn [require next]; [|discriminate].
    apply andb_true_iff in Cond as [Hi Hhi]. apply Z.leb_le in Hi. apply Z.leb_le in Hhi.
    intros [= <-]. cbn [projOffset valueWidth szWidth]. lia.
  - destruct (nth_error xs j) as [u0|] eqn:E; cbn [require next]; [|discriminate].
    intros [= <-]. cbn [projOffset]. exact (valueWidth_nth_le xs j u0 E).
  - intros [= <-]. cbn [projOffset]. exact (valueWidth_firstn_skipn_le xs j n).
Qed.

Lemma partialProject_agrees_all p1 p2 u :
  PartialValueAgreesOn (fun _ => True) p1 p2 ->
  PartialResultAgrees (fun _ => True) (partialProject p1 u) (partialProject p2 u).
Proof.
  intros [Sh Hbits]. apply partialProject_agrees_gen; [exact Sh|].
  intros v1 bit Hp Bit _.
  pose proof (project_valueWidth_off_bound _ _ _ Hp) as Hle.
  exact (Hbits (projOffset u (partialPayload p1) + bit)%N ltac:(lia) I).
Qed.

Lemma project_conforms_segmentOffset base out v u v' off len :
  conforms base v = true ->
  FitsRegion base out u ->
  SegmentOffset (Some base) u = Some (off, len) ->
  project v u = Done v' ->
  projOffset u v = off /\ valueWidth v' = len.
Proof.
  intros Cv Hfit Hseg Hp.
  destruct base as [q|r el], v as [x|xs]; cbn [conforms] in Cv; try discriminate;
    destruct u as [i n|j|j n]; cbn [SegmentOffset] in Hseg; unfold project, extract in Hp;
    try discriminate; injection Hseg as <- <-.
  - destruct (sliceBits i n (szValue x)) as [y|]; cbn [require next] in Hp; [|discriminate].
    injection Hp as <-. split; reflexivity.
  - apply andb_true_iff in Cv as [Hlen Hall]. apply N.eqb_eq in Hlen.
    destruct (nth_error xs j) as [u0|] eqn:E; cbn [require next] in Hp; [|discriminate].
    injection Hp as <-.
    assert (Hj : (j < List.length xs)%nat).
    { destruct (lt_dec j (List.length xs)); [assumption|].
      pose proof (proj2 (nth_error_None xs j) ltac:(lia)). congruence. }
    split.
    + cbn [projOffset]. exact (firstn_valueWidth_conforms xs el j Hall ltac:(lia)).
    + rewrite forallb_forall in Hall. exact (valueWidth_conforms el u0 (Hall u0 (nth_error_In _ _ E))).
  - destruct out as [|r' el']; cbn [FitsRegion] in Hfit; [contradiction|].
    destruct Hfit as [Hjn _].
    apply andb_true_iff in Cv as [Hlen Hall]. apply N.eqb_eq in Hlen.
    injection Hp as <-.
    assert (Cond : (j + n <= List.length xs)%nat) by lia.
    split.
    + cbn [projOffset]. exact (firstn_valueWidth_conforms xs el j Hall ltac:(lia)).
    + clear Hlen Hjn. revert j n Cond.
      induction xs as [|x xs IH]; intros j n Cond; cbn [List.length forallb] in *.
      * assert (n = 0)%nat by lia. subst n. destruct j; cbn; lia.
      * apply andb_true_iff in Hall as [Cx Ct].
        destruct j as [|j].
        -- destruct n as [|n]; cbn [skipn firstn valueWidth fold_right]; [lia|].
           rewrite (valueWidth_conforms el x Cx).
           specialize (IH Ct 0%nat n ltac:(lia)). cbn [skipn valueWidth] in IH.
           rewrite Nat2N.inj_succ. nia.
        -- exact (IH Ct j n ltac:(lia)).
Qed.

Lemma partialProject_agrees_segment base out p1 p2 u off len Q :
  conforms base (partialPayload p1) = true ->
  FitsRegion base out u ->
  SegmentOffset (Some base) u = Some (off, len) ->
  PartialValueAgreesOn (fun b => (off <= b)%N /\ (b - off < len)%N /\ Q (b - off)%N) p1 p2 ->
  PartialResultAgrees Q (partialProject p1 u) (partialProject p2 u).
Proof.
  intros C1 Hfit Hseg [Sh Hbits]. apply partialProject_agrees_gen; [exact Sh|].
  intros v1 bit Hp Bit Hq.
  destruct (project_conforms_segmentOffset base out (partialPayload p1) u v1 off len C1 Hfit Hseg Hp)
    as [Hoff Hw].
  pose proof (project_valueWidth_off_bound _ _ _ Hp) as Hle.
  rewrite Hoff in Hle |- *.
  apply (Hbits (off + bit)%N ltac:(lia)).
  split; [lia|]. replace (off + bit - off)%N with bit by lia.
  rewrite Hw in Bit. exact (conj Bit Hq).
Qed.

(* SameShape helpers for store / depositOne read-locality *)

Lemma sameShape_pathOffset path v1 v2 :
  SameShape v1 v2 -> pathOffset path v1 = pathOffset path v2.
Proof.
  revert v1 v2. induction path as [|j rest IH]; intros [x1|xs1] [x2|xs2] Sh;
    cbn [pathOffset]; try (cbn [SameShape] in Sh; contradiction); try reflexivity.
  apply sameShape_array_iff in Sh.
  pose proof (Forall2_nth_error SameShape xs1 xs2 j Sh) as Hnth.
  destruct (nth_error xs1 j) as [u1|] eqn:E1;
  destruct (nth_error xs2 j) as [u2|] eqn:E2; try contradiction; [|reflexivity].
  rewrite (IH u1 u2 Hnth), (firstn_valueWidth_sameShape xs1 xs2 j Sh). reflexivity.
Qed.

Lemma sameShape_leafAt path v1 v2 :
  SameShape v1 v2 ->
  match leafAt path v1, leafAt path v2 with
  | Some x1, Some x2 => szWidth x1 = szWidth x2
  | None, None => True
  | _, _ => False
  end.
Proof.
  revert v1 v2. induction path as [|j rest IH]; intros [x1|xs1] [x2|xs2] Sh;
    unfold leafAt in *; cbn [valueAt]; try (cbn [SameShape] in Sh; contradiction); auto.
  apply sameShape_array_iff in Sh.
  pose proof (Forall2_nth_error SameShape xs1 xs2 j Sh) as Hnth.
  destruct (nth_error xs1 j) as [u1|] eqn:E1;
  destruct (nth_error xs2 j) as [u2|] eqn:E2; try contradiction; auto.
  exact (IH u1 u2 Hnth).
Qed.

Lemma sameShape_replaceLeaf path y1 y2 v1 v2 :
  SameShape v1 v2 ->
  szWidth y1 = szWidth y2 ->
  match replaceLeaf path y1 v1, replaceLeaf path y2 v2 with
  | Some w1, Some w2 => SameShape w1 w2
  | None, None => True
  | _, _ => False
  end.
Proof.
  revert v1 v2. induction path as [|j rest IH]; intros [x1|xs1] [x2|xs2] Sh Hy;
    cbn [replaceLeaf]; try (cbn [SameShape] in Sh; contradiction); auto.
  - cbn [SameShape] in Sh.
    destruct (Pos.eq_dec (szWidth x1) (szWidth y1)) as [E1|N1];
    destruct (Pos.eq_dec (szWidth x2) (szWidth y2)) as [E2|N2]; try congruence; auto.
  - apply sameShape_array_iff in Sh.
    pose proof (Forall2_nth_error SameShape xs1 xs2 j Sh) as Hnth.
    destruct (nth_error xs1 j) as [u1|] eqn:E1;
    destruct (nth_error xs2 j) as [u2|] eqn:E2; try contradiction; auto.
    specialize (IH u1 u2 Hnth Hy).
    destruct (replaceLeaf rest y1 u1) as [r1|] eqn:R1;
    destruct (replaceLeaf rest y2 u2) as [r2|] eqn:R2; try contradiction; auto.
    apply sameShape_array_iff. clear E1 E2 R1 R2 Hnth.
    revert j. induction Sh as [|a1 a2 t1 t2 Ha Ht IHt]; intros [|j]; cbn [setNth];
      constructor; auto.
Qed.

(* Bit coordinate <-> leafAt/laneOffset correspondence *)

Lemma laneOffset_exists_for_bit l bit :
  (bit < sizeOf l)%N ->
  exists path bi, laneOffset l path bi = Some (Z.of_N bit).
Proof.
  revert bit. induction l as [p|r el IH]; intros bit Bit.
  - cbn [sizeOf] in Bit. unfold width in Bit.
    exists [], (Z.of_N bit). cbn [laneOffset].
    assert (H1 : (0 <=? Z.of_N bit)%Z = true) by (apply Z.leb_le; lia).
    assert (H2 : (Z.of_N bit <? Z.pos (packed_width p))%Z = true) by (apply Z.ltb_lt; lia).
    rewrite H1, H2. reflexivity.
  - cbn [sizeOf] in Bit.
    pose proof (sizeOf_positive el) as Hpos.
    set (j := N.to_nat (bit / sizeOf el)).
    set (rem := (bit mod sizeOf el)%N).
    assert (Hrem : (rem < sizeOf el)%N) by (apply N.mod_lt; lia).
    assert (Hj : (N.of_nat j < extent r)%N).
    { unfold j. rewrite N2Nat.id. apply N.Div0.div_lt_upper_bound; nia. }
    destruct (IH rem Hrem) as [rest [bi Hlo]].
    exists (j :: rest), bi. cbn [laneOffset].
    apply N.ltb_lt in Hj as Hjb. rewrite Hjb, Hlo. cbn [option_map].
    f_equal.
    pose proof (N.div_mod bit (sizeOf el) ltac:(lia)) as Hdm.
    unfold j, rem in *.
    rewrite <- nat_N_Z, N2Nat.id, <- N2Z.inj_mul, <- N2Z.inj_add.
    f_equal. lia.
Qed.

Lemma laneOffset_eq_pathOffset l v path bi n :
  conforms l v = true ->
  laneOffset l path bi = Some n ->
  exists off x,
    pathOffset path v = Some off /\
    leafAt path v = Some x /\
    (0 <= bi < Z.pos (szWidth x))%Z /\
    n = Z.of_N (off + Z.to_N bi) /\
    N.testbit (linearValue v) (off + Z.to_N bi) = lane (szValue x) bi.
Proof.
  revert l v n. induction path as [|j rest IH]; intros [p|r el] [x|xs] n Cf Hlo;
    cbn [conforms laneOffset] in Cf, Hlo; try discriminate.
  - apply Pos.eqb_eq in Cf.
    destruct ((0 <=? bi)%Z && (bi <? Z.pos (packed_width p))%Z) eqn:Cond; [|discriminate].
    apply andb_true_iff in Cond as [H0 Hhi]. apply Z.leb_le in H0. apply Z.ltb_lt in Hhi.
    injection Hlo as <-.
    exists 0%N, x. repeat split; try reflexivity; try lia.
    cbn [linearValue]. rewrite N.add_0_l. unfold lane.
    pose proof (bits.unsigned_range (szValue x) ltac:(lia)) as Hr.
    rewrite <- (Z2N.id (Zmod.unsigned (szValue x)) (proj1 Hr)) at 2.
    rewrite Z.testbit_of_N' by lia. reflexivity.
  - apply andb_true_iff in Cf as [Hlen Hall]. apply N.eqb_eq in Hlen.
    destruct (N.ltb (N.of_nat j) (extent r)) eqn:Hj; [|discriminate].
    apply N.ltb_lt in Hj.
    destruct (laneOffset el rest bi) as [m|] eqn:Hrest; [|discriminate].
    injection Hlo as <-.
    destruct (nth_error xs j) as [u|] eqn:E; [|apply nth_error_None in E; lia].
    assert (Cu : conforms el u = true)
      by (rewrite forallb_forall in Hall; exact (Hall u (nth_error_In _ _ E))).
    destruct (IH el u m Cu Hrest) as [off0 [x [Hpo [Hla [Hbi [Hm Hbit]]]]]].
    exists (fold_right (fun v0 k => (valueWidth v0 + k)%N) 0%N (firstn j xs) + off0)%N, x.
    assert (Hpre : fold_right (fun v0 k => (valueWidth v0 + k)%N) 0%N (firstn j xs) = (N.of_nat j * sizeOf el)%N)
      by exact (firstn_valueWidth_conforms xs el j Hall ltac:(lia)).
    split; [cbn [pathOffset]; rewrite E, Hpo; reflexivity|].
    split; [unfold leafAt; cbn [valueAt]; rewrite E; exact Hla|].
    split; [exact Hbi|].
    split.
    + rewrite Hpre, Hm, !N2Z.inj_add, N2Z.inj_mul. lia.
    + rewrite <- N.add_assoc.
      assert (Hlt : (off0 + Z.to_N bi < valueWidth u)%N).
      { rewrite (valueWidth_conforms el u Cu).
        pose proof (laneOffset_bounds el rest bi m Hrest). lia. }
      rewrite (linearValue_array_nth_bit_gen xs j u (off0 + Z.to_N bi)%N E Hlt).
      exact Hbit.
Qed.

Lemma leafAt_pathOffset_laneOffset l v path x off bi :
  conforms l v = true ->
  leafAt path v = Some x ->
  pathOffset path v = Some off ->
  (0 <= bi < Z.pos (szWidth x))%Z ->
  laneOffset l path bi = Some (Z.of_N (off + Z.to_N bi)).
Proof.
  revert l v x off. induction path as [|j rest IH]; intros [p|r el] [x0|xs] x off Cf Hla Hpo Hbi;
    unfold leafAt in Hla; cbn [conforms valueAt pathOffset] in Cf, Hla, Hpo; try discriminate.
  - apply Pos.eqb_eq in Cf. injection Hla as <-. injection Hpo as <-.
    cbn [laneOffset]. rewrite <- Cf.
    assert (H1 : (0 <=? bi)%Z = true) by (apply Z.leb_le; lia).
    assert (H2 : (bi <? Z.pos (szWidth x0))%Z = true) by (apply Z.ltb_lt; lia).
    rewrite H1, H2. f_equal. rewrite N.add_0_l, Z2N.id by lia. reflexivity.
  - apply andb_true_iff in Cf as [Hlen Hall]. apply N.eqb_eq in Hlen.
    destruct (nth_error xs j) as [u|] eqn:E; [|discriminate].
    destruct (pathOffset rest u) as [off0|] eqn:Po; [|discriminate].
    injection Hpo as <-.
    assert (Hj : (j < List.length xs)%nat)
      by (destruct (lt_dec j (List.length xs)); [assumption|pose proof (proj2 (nth_error_None xs j) ltac:(lia)); congruence]).
    assert (Cu : conforms el u = true)
      by (rewrite forallb_forall in Hall; exact (Hall u (nth_error_In _ _ E))).
    cbn [laneOffset].
    assert (Hlt : (N.of_nat j <? extent r)%N = true) by (apply N.ltb_lt; lia).
    rewrite Hlt, (IH el u x off0 Cu Hla Po Hbi). cbn [option_map]. f_equal.
    rewrite (firstn_valueWidth_conforms xs el j Hall ltac:(lia)).
    rewrite !N2Z.inj_add, N2Z.inj_mul, nat_N_Z. lia.
Qed.

Lemma laneOffset_inj l p1 p2 b1 b2 n :
  laneOffset l p1 b1 = Some n ->
  laneOffset l p2 b2 = Some n ->
  p1 = p2 /\ b1 = b2.
Proof.
  revert p1 p2 n. induction l as [p|r el IH]; intros [|j1 t1] [|j2 t2] n H1 H2;
    cbn [laneOffset] in H1, H2; try discriminate.
  - destruct (_ && _) in H1; [|discriminate].
    destruct (_ && _) in H2; [|discriminate].
    injection H1 as E1. injection H2 as E2. split; [reflexivity | congruence].
  - destruct (N.ltb (N.of_nat j1) (extent r)) eqn:B1; [|discriminate].
    destruct (N.ltb (N.of_nat j2) (extent r)) eqn:B2; [|discriminate].
    destruct (laneOffset el t1 b1) as [m1|] eqn:M1; [|discriminate].
    destruct (laneOffset el t2 b2) as [m2|] eqn:M2; [|discriminate].
    injection H1 as E1. injection H2 as E2.
    pose proof (laneOffset_bounds el t1 b1 m1 M1) as Bm1.
    pose proof (laneOffset_bounds el t2 b2 m2 M2) as Bm2.
    pose proof (sizeOf_positive el) as Hpos.
    assert (Hj : j1 = j2) by nia. subst j2.
    assert (Hm : m1 = m2) by lia. subst m2.
    destruct (IH t1 t2 m1 M1 M2) as [-> ->]. auto.
Qed.

(* Store & DepositOne read locality *)

Definition EnvPairResultAgrees d spans (r1 r2 : Result PartialEnv) : Prop :=
  match r1, r2 with
  | Done e1, Done e2 => EnvValid d e1 /\ EnvValid d e2 /\ EnvAgreesOn d spans e1 e2
  | _, _ => r1 = r2
  end.

Lemma allocateSlot_valid d e k se :
  EnvValid d e ->
  allocateSlot d e k = Done se ->
  EnvValid d se.
Proof.
  intros [Kd [Wt Can]] Ha. unfold allocateSlot in Ha.
  destruct (lookup (partialData e) k) eqn:Hlk; cbn [next] in Ha; [injection Ha as <-; exact (conj Kd (conj Wt Can))|].
  destruct (table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d)) as [decl|] eqn:Td;
    cbn [require next] in Ha; [|discriminate].
  destruct (shapeOf d (symbol_type decl)) as [l|] eqn:Sh;
    cbn [require next] in Ha; [|discriminate].
  injection Ha as <-.
  assert (Hcan : CanonicalEnv (bindPartial e k (zeroValue l) 0%N)).
  { eapply allocateSlot_canonical; [exact Can|].
    unfold allocateSlot. rewrite Hlk, Td. cbn [require next]. rewrite Sh. reflexivity. }
  split; [|split; [|exact Hcan]].
  - intros a v Lk. rewrite bindPartial_data in Lk.
    destruct (lane_slot_dec k a) as [<-|Ne].
    + exists decl, l. exact (conj Td Sh).
    + rewrite lookup_other in Lk by exact Ne. exact (Kd a v Lk).
  - intros a v d0 l0 Lk Td0 Sh0. rewrite bindPartial_data in Lk.
    destruct (lane_slot_dec k a) as [<-|Ne].
    + rewrite lookup_bind in Lk. injection Lk as <-.
      assert (d0 = decl) by congruence. subst d0.
      assert (l0 = l) by congruence. subst l0. exact (zeroValue_conforms l).
    + rewrite lookup_other in Lk by exact Ne. exact (Wt a v d0 l0 Lk Td0 Sh0).
Qed.

Lemma depositOne_valid d e w pe :
  EnvValid d e ->
  depositOne d e w = Done pe ->
  EnvValid d pe.
Proof.
  intros Ev Hd.
  pose proof (depositOne_canonical d e w pe (proj2 (proj2 Ev)) Hd) as Can'.
  apply depositOne_lane_exact in Hd as (st & old & off & raw & v & A & O & P & Dep & Vr & Eff & E).
  cbn zeta in E. subst pe.
  destruct (allocateSlot_valid d e _ st Ev A) as [Kd [Wt _]].
  destruct (Kd _ old O) as [decl [l [Td Sh]]].
  pose proof (Wt _ old decl l O Td Sh) as Cold.
  pose proof (proj1 (deposited _ _ _) Dep) as [x [X [W [B [U R]]]]].
  unfold writeLeaf in R. rewrite O in R.
  destruct (replaceLeaf (positions (leaf (region w)))
    (insertBits x (startBit (region w)) (payload w)) old) as [nw|] eqn:Rep;
    cbn [option_map] in R; [|discriminate].
  injection R as <-. rewrite lookup_bind in Vr. injection Vr as <-.
  split; [|split; [|exact Can']].
  - intros a val Lk. rewrite bindPartial_data in Lk.
    destruct (lane_slot_dec (slot (leaf (region w))) a) as [<-|Ne].
    + exists decl, l. exact (conj Td Sh).
    + rewrite lookup_other in Lk by exact Ne. exact (Kd a val Lk).
  - intros a val d0 l0 Lk Td0 Sh0. rewrite bindPartial_data in Lk.
    destruct (lane_slot_dec (slot (leaf (region w))) a) as [<-|Ne].
    + rewrite lookup_bind in Lk. injection Lk as <-.
      assert (d0 = decl) by congruence. subst d0.
      assert (l0 = l) by congruence. subst l0.
      apply canonicalValue_conforms. eapply replaceLeaf_conforms; [exact Cold | exact Rep].
    + rewrite lookup_other in Lk by exact Ne. exact (Wt a val d0 l0 Lk Td0 Sh0).
Qed.

Lemma depositOne_read_locality d spans e1 e2 w :
  EnvValid d e1 ->
  EnvValid d e2 ->
  EnvAgreesOn d spans e1 e2 ->
  EnvPairResultAgrees d spans (depositOne d e1 w) (depositOne d e2 w).
Proof.
  intros Ev1 Ev2 Ag.
  set (s := region w). set (k := slot (leaf s)).
  assert (Halloc :
    match allocateSlot d e1 k, allocateSlot d e2 k with
    | Done st1, Done st2 =>
        EnvValid d st1 /\ EnvValid d st2 /\ EnvAgreesOn d spans st1 st2 /\
        exists decl l old1 old2,
          table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d) = Some decl /\
          shapeOf d (symbol_type decl) = Some l /\
          lookup (partialData st1) k = Some old1 /\
          lookup (partialData st2) k = Some old2 /\
          conforms l old1 = true /\ conforms l old2 = true
    | r1, r2 => r1 = r2
    end).
  { destruct Ev1 as [Kd1 [Wt1 Can1]]. destruct Ev2 as [Kd2 [Wt2 Can2]].
    unfold allocateSlot.
    destruct (lookup (partialData e1) k) as [v1|] eqn:L1;
    destruct (lookup (partialData e2) k) as [v2|] eqn:L2; cbn [next].
    - destruct (Kd1 k v1 L1) as [decl [l [Td Sh]]].
      split; [exact (conj Kd1 (conj Wt1 Can1))|].
      split; [exact (conj Kd2 (conj Wt2 Can2))|].
      split; [exact Ag|].
      exists decl, l, v1, v2. repeat split; try assumption.
      + exact (Wt1 k v1 decl l L1 Td Sh).
      + exact (Wt2 k v2 decl l L2 Td Sh).
    - destruct (Kd1 k v1 L1) as [decl [l [Td Sh]]].
      rewrite Td. cbn [require next]. rewrite Sh. cbn [require next].
      assert (Ev2' : EnvValid d (bindPartial e2 k (zeroValue l) 0%N)).
      { eapply allocateSlot_valid; [exact (conj Kd2 (conj Wt2 Can2))|].
        unfold allocateSlot. rewrite L2, Td. cbn [require next]. rewrite Sh. reflexivity. }
      split; [exact (conj Kd1 (conj Wt1 Can1))|]. split; [exact Ev2'|]. split.
      + destruct Ag as [Loc Inst]. destruct k as [sym|sym].
        * split.
          -- intro i. rewrite bindPartial_data, lookup_other, maskAt_bind_other by discriminate.
             exact (Loc i).
          -- intros sym0 bit Hin.
             destruct (symbol_id_eq_dec sym sym0) as [->|Ne].
             ++ exfalso. destruct (Inst sym0 bit Hin) as [Dom _].
                pose proof (proj2 Dom L2) as C. congruence.
             ++ rewrite bindPartial_data, lookup_other, maskAt_bind_other by congruence.
                exact (Inst sym0 bit Hin).
        * exfalso. destruct (Loc sym) as [EqL _]. congruence.
      + exists decl, l, v1, (zeroValue l).
        rewrite bindPartial_data, lookup_bind.
        repeat split; try assumption; [exact (Wt1 k v1 decl l L1 Td Sh) | exact (zeroValue_conforms l)].
    - destruct (Kd2 k v2 L2) as [decl [l [Td Sh]]].
      rewrite Td. cbn [require next]. rewrite Sh. cbn [require next].
      assert (Ev1' : EnvValid d (bindPartial e1 k (zeroValue l) 0%N)).
      { eapply allocateSlot_valid; [exact (conj Kd1 (conj Wt1 Can1))|].
        unfold allocateSlot. rewrite L1, Td. cbn [require next]. rewrite Sh. reflexivity. }
      split; [exact Ev1'|]. split; [exact (conj Kd2 (conj Wt2 Can2))|]. split.
      + destruct Ag as [Loc Inst]. destruct k as [sym|sym].
        * split.
          -- intro i. rewrite bindPartial_data, lookup_other, maskAt_bind_other by discriminate.
             exact (Loc i).
          -- intros sym0 bit Hin.
             destruct (symbol_id_eq_dec sym sym0) as [->|Ne].
             ++ exfalso. destruct (Inst sym0 bit Hin) as [Dom _].
                pose proof (proj1 Dom L1) as C. congruence.
             ++ rewrite bindPartial_data, lookup_other, maskAt_bind_other by congruence.
                exact (Inst sym0 bit Hin).
        * exfalso. destruct (Loc sym) as [EqL _]. congruence.
      + exists decl, l, (zeroValue l), v2.
        rewrite bindPartial_data, lookup_bind.
        repeat split; try assumption; [exact (zeroValue_conforms l) | exact (Wt2 k v2 decl l L2 Td Sh)].
    - destruct (table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d)) as [decl|] eqn:Td;
        cbn [require next]; [|reflexivity].
      destruct (shapeOf d (symbol_type decl)) as [l|] eqn:Sh;
        cbn [require next]; [|reflexivity].
      assert (Ev1' : EnvValid d (bindPartial e1 k (zeroValue l) 0%N))
        by (eapply allocateSlot_valid; [exact (conj Kd1 (conj Wt1 Can1)) | unfold allocateSlot; rewrite L1, Td; cbn [require next]; rewrite Sh; reflexivity]).
      assert (Ev2' : EnvValid d (bindPartial e2 k (zeroValue l) 0%N))
        by (eapply allocateSlot_valid; [exact (conj Kd2 (conj Wt2 Can2)) | unfold allocateSlot; rewrite L2, Td; cbn [require next]; rewrite Sh; reflexivity]).
      split; [exact Ev1'|]. split; [exact Ev2'|]. split.
      + destruct Ag as [Loc Inst]. split.
        * intro i. destruct (lane_slot_dec k (LocalSlot i)) as [<-|Ne].
          -- rewrite !bindPartial_data, !lookup_bind, !maskAt_bind_same. auto.
          -- rewrite !bindPartial_data, !lookup_other, !maskAt_bind_other by exact Ne. exact (Loc i).
        * intros sym bit Hin. destruct (lane_slot_dec k (InstanceSlot sym)) as [<-|Ne].
          -- rewrite !bindPartial_data, !lookup_bind, !maskAt_bind_same.
             split; [split; discriminate|].
             intros v1 v2 [= <-] [= <-]. auto.
          -- rewrite !bindPartial_data, !lookup_other, !maskAt_bind_other by exact Ne.
             exact (Inst sym bit Hin).
      + exists decl, l, (zeroValue l), (zeroValue l).
        rewrite !bindPartial_data, !lookup_bind.
        repeat split; try assumption; exact (zeroValue_conforms l). }
  unfold depositOne, EnvPairResultAgrees. fold s k.
  destruct (allocateSlot d e1 k) as [st1| | | |] eqn:A1;
  destruct (allocateSlot d e2 k) as [st2| | | |] eqn:A2;
    cbn [next] in Halloc |- *; try discriminate; try reflexivity.
  destruct Halloc as [Est1 [Est2 [AgSt [decl [l [old1 [old2 [Td [Sh [O1 [O2 [C1 C2]]]]]]]]]]]].
  rewrite O1, O2. cbn [fetch next].
  pose proof (sameShape_of_conforms l old1 old2 C1 C2) as ShOld.
  rewrite (sameShape_pathOffset (positions (leaf s)) old1 old2 ShOld).
  destruct (pathOffset (positions (leaf s)) old2) as [off|] eqn:Poff; cbn [require next]; [|reflexivity].
  assert (Poff1 : pathOffset (positions (leaf s)) old1 = Some off)
    by (rewrite (sameShape_pathOffset _ _ _ ShOld); exact Poff).
  pose proof (sameShape_leafAt (positions (leaf s)) old1 old2 ShOld) as Hla.
  unfold Prepare.depositOne. fold s.
  unfold readLeaf. fold k. rewrite O1, O2.
  destruct (leafAt (positions (leaf s)) old1) as [x1|] eqn:Lx1;
  destruct (leafAt (positions (leaf s)) old2) as [x2|] eqn:Lx2;
    cbn [fetch next]; try contradiction; [|reflexivity].
  rewrite <- Hla.
  destruct (Pos.eqb (szWidth (payload w)) (spanWidth s) &&
            (0 <=? startBit s)%Z && (bitLimit s <=? Z.pos (szWidth x1))%Z) eqn:Cond;
    [|reflexivity].
  unfold writeLeaf. fold k. rewrite O1, O2.
  assert (HinsW : szWidth (insertBits x1 (startBit s) (payload w)) =
                  szWidth (insertBits x2 (startBit s) (payload w)))
    by (cbn [insertBits szWidth]; exact Hla).
  pose proof (sameShape_replaceLeaf (positions (leaf s)) _ _ old1 old2 ShOld HinsW) as Hrep.
  destruct (replaceLeaf (positions (leaf s)) (insertBits x1 (startBit s) (payload w)) old1) as [nw1|] eqn:R1;
  destruct (replaceLeaf (positions (leaf s)) (insertBits x2 (startBit s) (payload w)) old2) as [nw2|] eqn:R2;
    cbn [option_map require next]; try contradiction; [|reflexivity].
  rewrite !lookup_bind. cbn [fetch next].
  set (written := N.shiftl (N.ones (N.pos (spanWidth s))) (off + Z.to_N (startBit s))%N).
  set (m1 := N.lor (maskAt st1 k) written).
  set (m2 := N.lor (maskAt st2 k) written).
  set (pe1 := bindPartial st1 k (canonicalValue nw1 m1) m1).
  set (pe2 := bindPartial st2 k (canonicalValue nw2 m2) m2).
  assert (Hd1 : depositOne d e1 w = Done pe1).
  { unfold depositOne. fold s k. rewrite A1. cbn [next]. rewrite O1. cbn [fetch next].
    rewrite Poff1. cbn [require next].
    unfold Prepare.depositOne. fold s. unfold readLeaf. fold k. rewrite O1, Lx1.
    cbn [fetch next]. rewrite Cond. unfold writeLeaf. fold k. rewrite O1, R1. cbn [option_map require next].
    rewrite lookup_bind. reflexivity. }
  assert (Hd2 : depositOne d e2 w = Done pe2).
  { unfold depositOne. fold s k. rewrite A2. cbn [next]. rewrite O2. cbn [fetch next].
    rewrite Poff. cbn [require next].
    unfold Prepare.depositOne. fold s. unfold readLeaf. fold k. rewrite O2, Lx2.
    cbn [fetch next]. rewrite <- Hla, Cond. unfold writeLeaf. fold k. rewrite O2, R2. cbn [option_map require next].
    rewrite lookup_bind. reflexivity. }
  split; [exact (depositOne_valid d e1 w pe1 Ev1 Hd1)|].
  split; [exact (depositOne_valid d e2 w pe2 Ev2 Hd2)|].
  (* Now prove EnvAgreesOn d spans pe1 pe2 *)
  unfold k in *; clear k.
  destruct (slot (leaf s)) as [sym|sym] eqn:Hk.
  - split.
    + intro i.
      destruct (depositOne_other d e1 w pe1 (LocalSlot i) Hd1 ltac:(unfold s in Hk; rewrite Hk; discriminate)) as [L1' M1'].
      destruct (depositOne_other d e2 w pe2 (LocalSlot i) Hd2 ltac:(unfold s in Hk; rewrite Hk; discriminate)) as [L2' M2'].
      rewrite L1', L2', M1', M2'. exact (proj1 Ag i).
    + intros sym0 bit Hin.
      destruct (symbol_id_eq_dec sym sym0) as [->|Ne].
      * split.
        -- unfold pe1, pe2. rewrite !bindPartial_data, !lookup_bind. split; discriminate.
        -- intros v1 v2 Lv1 Lv2.
           unfold pe1, pe2 in Lv1, Lv2. rewrite !bindPartial_data, !lookup_bind in Lv1, Lv2.
           injection Lv1 as <-. injection Lv2 as <-.
           assert (Hm1 : maskAt pe1 (InstanceSlot sym0) = m1) by (unfold pe1; apply maskAt_bind_same).
           assert (Hm2 : maskAt pe2 (InstanceSlot sym0) = m2) by (unfold pe2; apply maskAt_bind_same).
           rewrite Hm1, Hm2.
           destruct (proj2 AgSt sym0 bit Hin) as [_ Hbits].
           destruct (Hbits old1 old2 O1 O2) as [Hms Hvs].
           assert (Hmeq : N.testbit m1 bit = N.testbit m2 bit).
           { unfold m1, m2. rewrite !N.lor_spec, Hms. reflexivity. }
           split; [exact Hmeq|].
           intro Hmt.
           destruct (N.lt_ge_cases bit (sizeOf l)) as [BitLt | BitGe].
           ++ destruct (laneOffset_exists_for_bit l bit BitLt) as [pos [bi Hlo]].
              assert (Cnw1 : conforms l (canonicalValue nw1 m1) = true)
                by (apply canonicalValue_conforms; eapply replaceLeaf_conforms; [exact C1 | exact R1]).
              assert (Cnw2 : conforms l (canonicalValue nw2 m2) = true)
                by (apply canonicalValue_conforms; eapply replaceLeaf_conforms; [exact C2 | exact R2]).
              destruct (laneOffset_eq_pathOffset l _ pos bi (Z.of_N bit) Cnw1 Hlo)
                as [off1 [y1 [P1 [Ly1 [Hbi1 [Heq1 Htb1]]]]]].
              destruct (laneOffset_eq_pathOffset l _ pos bi (Z.of_N bit) Cnw2 Hlo)
                as [off2 [y2 [P2 [Ly2 [Hbi2 [Heq2 Htb2]]]]]].
              assert (Hbo1 : (off1 + Z.to_N bi = bit)%N) by lia.
              assert (Hbo2 : (off2 + Z.to_N bi = bit)%N) by lia.
              rewrite <- Hbo1 at 1. rewrite Htb1. rewrite <- Hbo2. rewrite Htb2.
              set (la := Build_LeafAddr (InstanceSlot sym0) pos).
              assert (Hdec : {Covers s la bi} + {~ Covers s la bi}).
              { unfold Covers, bitLimit.
                destruct (list_eq_dec Nat.eq_dec (positions (leaf s)) pos) as [Ep|Np].
                - destruct (Z_le_gt_dec (startBit s) bi) as [Hlo'|];
                  destruct (Z_lt_ge_dec bi (startBit s + Z.pos (spanWidth s))) as [Hhi'|];
                  try (right; intros [_ B]; lia).
                  left. split; [unfold la; destruct (leaf s) as [sl ps]; cbn in *; congruence | lia].
                - right. intros [E _]. apply Np. unfold la in E. rewrite E. reflexivity. }
              destruct Hdec as [Hcov | Hncov].
              ** assert (HlaEq : leaf s = la) by (exact (proj1 Hcov)).
                 pose proof (depositOne_assigned_known d e1 w pe1 Hd1 bi ltac:(fold s; rewrite HlaEq; exact Hcov)) as K1.
                 pose proof (depositOne_assigned_known d e2 w pe2 Hd2 bi ltac:(fold s; rewrite HlaEq; exact Hcov)) as K2.
                 unfold observePartial in K1, K2. fold s in K1, K2.
                 rewrite HlaEq in K1, K2. unfold la in K1, K2. cbn [slot positions] in K1, K2.
                 unfold pe1 in K1; unfold pe2 in K2.
                 rewrite bindPartial_data, lookup_bind, maskAt_bind_same in K1, K2.
                 rewrite P1, Ly1, Hbo1, Hmt in K1.
                 rewrite P2, Ly2, Hbo2, <- Hmeq, Hmt in K2.
                 rewrite (proj2 (Z.leb_le 0 bi) ltac:(lia)), (proj2 (Z.ltb_lt bi (Z.pos (szWidth y1))) ltac:(lia)) in K1.
                 rewrite (proj2 (Z.leb_le 0 bi) ltac:(lia)), (proj2 (Z.ltb_lt bi (Z.pos (szWidth y2))) ltac:(lia)) in K2.
                 cbn in K1, K2. congruence.
              ** assert (Hwf : N.testbit written bit = false).
                 { apply andb_true_iff in Cond as [Cond1 Hbl].
                   apply andb_true_iff in Cond1 as [_ Hsb].
                   apply Z.leb_le in Hsb. apply Z.leb_le in Hbl.
                   unfold written.
                   destruct (N.lt_ge_cases bit (off + Z.to_N (startBit s))) as [Lt|Ge];
                     [apply N.shiftl_spec_low; exact Lt|].
                   rewrite N.shiftl_spec_high' by exact Ge.
                   destruct (N.lt_ge_cases (bit - (off + Z.to_N (startBit s))) (N.pos (spanWidth s))) as [Lt'|Ge'];
                     [|apply N.ones_spec_high; exact Ge'].
                   exfalso. apply Hncov.
                   set (bi' := (startBit s + Z.of_N (bit - (off + Z.to_N (startBit s))))%Z).
                   assert (Hbi'B : (0 <= bi' < Z.pos (szWidth x1))%Z)
                     by (unfold bi', bitLimit in *; lia).
                   pose proof (leafAt_pathOffset_laneOffset l old1 (positions (leaf s)) x1 off bi' C1 Lx1 Poff1 Hbi'B) as Hlo'.
                   assert (Hbit' : Z.of_N (off + Z.to_N bi') = Z.of_N bit) by (unfold bi'; lia).
                   rewrite Hbit' in Hlo'.
                   destruct (laneOffset_inj l (positions (leaf s)) pos bi' bi (Z.of_N bit) Hlo' Hlo) as [Ep Eb].
                   subst bi. split.
                   - unfold la. destruct (leaf s) as [sl ps]; cbn in *; congruence.
                   - unfold bitLimit, bi'. lia. }
                 assert (Hmst1 : N.testbit (maskAt st1 (InstanceSlot sym0)) bit = true).
                 { unfold m1 in Hmt. rewrite N.lor_spec, Hwf, Bool.orb_false_r in Hmt. exact Hmt. }
                 assert (Hmst2 : N.testbit (maskAt st2 (InstanceSlot sym0)) bit = true)
                   by (rewrite <- Hms; exact Hmst1).
                 destruct (laneOffset_eq_pathOffset l old1 pos bi (Z.of_N bit) C1 Hlo)
                   as [offo1 [xo1 [Po1 [Lo1 [Hbio1 [Heqo1 Htbo1]]]]]].
                 destruct (laneOffset_eq_pathOffset l old2 pos bi (Z.of_N bit) C2 Hlo)
                   as [offo2 [xo2 [Po2 [Lo2 [Hbio2 [Heqo2 Htbo2]]]]]].
                 assert (Hboo1 : (offo1 + Z.to_N bi = bit)%N) by lia.
                 assert (Hboo2 : (offo2 + Z.to_N bi = bit)%N) by lia.
                 (* Direct check on pe1/pe2 via Effect of Prepare.depositOne *)
                 assert (Hraw1 : Prepare.depositOne (partialData st1) w = Done (bind (partialData st1) (InstanceSlot sym0) nw1)).
                 { unfold Prepare.depositOne. fold s. unfold readLeaf. rewrite Hk, O1, Lx1.
                   cbn [fetch next]. rewrite Cond. unfold writeLeaf. rewrite Hk, O1, R1. reflexivity. }
                 assert (Hraw2 : Prepare.depositOne (partialData st2) w = Done (bind (partialData st2) (InstanceSlot sym0) nw2)).
                 { unfold Prepare.depositOne. fold s. unfold readLeaf. rewrite Hk, O2, Lx2.
                   cbn [fetch next]. rewrite <- Hla, Cond. unfold writeLeaf. rewrite Hk, O2, R2. reflexivity. }
                 pose proof (one_effect _ _ _ Hraw1) as Eff1.
                 pose proof (one_effect _ _ _ Hraw2) as Eff2.
                 assert (Hkeep1 : readLane (bind (partialData st1) (InstanceSlot sym0) nw1) la bi = readLane (partialData st1) la bi)
                   by (apply (proj2 Eff1 la bi); intros u [<-|[]]; exact Hncov).
                 assert (Hkeep2 : readLane (bind (partialData st2) (InstanceSlot sym0) nw2) la bi = readLane (partialData st2) la bi)
                   by (apply (proj2 Eff2 la bi); intros u [<-|[]]; exact Hncov).
                 (* Relate y1 to nw1 via canonicalValue_leaf *)
                 assert (Cnw1_raw : conforms l nw1 = true) by (eapply replaceLeaf_conforms; [exact C1 | exact R1]).
                 assert (Cnw2_raw : conforms l nw2 = true) by (eapply replaceLeaf_conforms; [exact C2 | exact R2]).
                 destruct (laneOffset_eq_pathOffset l nw1 pos bi (Z.of_N bit) Cnw1_raw Hlo)
                   as [offn1 [xn1 [Pn1 [Ln1 [Hbin1 [Heqn1 _]]]]]].
                 destruct (laneOffset_eq_pathOffset l nw2 pos bi (Z.of_N bit) Cnw2_raw Hlo)
                   as [offn2 [xn2 [Pn2 [Ln2 [Hbin2 [Heqn2 _]]]]]].
                 destruct (canonicalValue_leaf pos nw1 xn1 m1 offn1 Ln1 Pn1) as [yc1 [Lyc1 [Wyc1 Hyc1]]].
                 destruct (canonicalValue_leaf pos nw2 xn2 m2 offn2 Ln2 Pn2) as [yc2 [Lyc2 [Wyc2 Hyc2]]].
                 assert (yc1 = y1) by congruence. subst yc1.
                 assert (yc2 = y2) by congruence. subst yc2.
                 rewrite (Hyc1 bi Hbin1), (Hyc2 bi Hbin2).
                 replace (offn1 + Z.to_N bi)%N with bit by lia.
                 replace (offn2 + Z.to_N bi)%N with bit by lia.
                 rewrite Hmt, <- Hmeq, Hmt, !Bool.andb_true_r.
                 unfold readLane, readLeaf, la in Hkeep1, Hkeep2. cbn [slot positions] in Hkeep1, Hkeep2.
                 rewrite lookup_bind, Ln1, O1, Lo1 in Hkeep1.
                 rewrite lookup_bind, Ln2, O2, Lo2 in Hkeep2.
                 rewrite (proj2 (Z.leb_le 0 bi) ltac:(lia)),
                         (proj2 (Z.ltb_lt bi (Z.pos (szWidth xn1))) ltac:(lia)),
                         (proj2 (Z.ltb_lt bi (Z.pos (szWidth xo1))) ltac:(lia)) in Hkeep1.
                 rewrite (proj2 (Z.leb_le 0 bi) ltac:(lia)),
                         (proj2 (Z.ltb_lt bi (Z.pos (szWidth xn2))) ltac:(lia)),
                         (proj2 (Z.ltb_lt bi (Z.pos (szWidth xo2))) ltac:(lia)) in Hkeep2.
                 injection Hkeep1 as ->. injection Hkeep2 as ->.
                 rewrite <- Htbo1, <- Htbo2, Hboo1, Hboo2.
                 exact (Hvs Hmst1).
           ++ assert (W1 : linearWidth (canonicalValue nw1 m1) = sizeOf l)
                by (apply linearWidth_conforms_eq, canonicalValue_conforms; eapply replaceLeaf_conforms; [exact C1 | exact R1]).
              assert (W2 : linearWidth (canonicalValue nw2 m2) = sizeOf l)
                by (apply linearWidth_conforms_eq, canonicalValue_conforms; eapply replaceLeaf_conforms; [exact C2 | exact R2]).
              rewrite (linearValue_high _ bit ltac:(rewrite W1; lia)),
                      (linearValue_high _ bit ltac:(rewrite W2; lia)).
              reflexivity.
      * destruct (depositOne_other d e1 w pe1 (InstanceSlot sym0) Hd1 ltac:(unfold s in Hk; rewrite Hk; congruence)) as [L1' M1'].
        destruct (depositOne_other d e2 w pe2 (InstanceSlot sym0) Hd2 ltac:(unfold s in Hk; rewrite Hk; congruence)) as [L2' M2'].
        rewrite L1', L2', M1', M2'. exact (proj2 Ag sym0 bit Hin).
  - (* slot (leaf s) = LocalSlot sym: identical old1 = old2 and maskAt st1 = maskAt st2 *)
    destruct (proj1 AgSt sym) as [EqL EqM].
    rewrite O1 in EqL. rewrite O2 in EqL. injection EqL as <-.
    assert (Heqm : m1 = m2) by (unfold m1, m2; now rewrite EqM).
    assert (Hx : x1 = x2) by congruence. subst x2.
    assert (Heqnw : nw1 = nw2) by congruence.
    subst nw2.
    split.
    + intro i. destruct (symbol_id_eq_dec sym i) as [->|Ne].
      * unfold pe1, pe2. rewrite !bindPartial_data, !lookup_bind, !maskAt_bind_same, Heqm. auto.
      * destruct (depositOne_other d e1 w pe1 (LocalSlot i) Hd1 ltac:(unfold s in Hk; rewrite Hk; congruence)) as [L1' M1'].
        destruct (depositOne_other d e2 w pe2 (LocalSlot i) Hd2 ltac:(unfold s in Hk; rewrite Hk; congruence)) as [L2' M2'].
        rewrite L1', L2', M1', M2'. exact (proj1 Ag i).
    + intros sym0 bit Hin.
      destruct (depositOne_other d e1 w pe1 (InstanceSlot sym0) Hd1 ltac:(unfold s in Hk; rewrite Hk; discriminate)) as [L1' M1'].
      destruct (depositOne_other d e2 w pe2 (InstanceSlot sym0) Hd2 ltac:(unfold s in Hk; rewrite Hk; discriminate)) as [L2' M2'].
      rewrite L1', L2', M1', M2'. exact (proj2 Ag sym0 bit Hin).
Qed.

Lemma deposit_read_locality d spans ws :
  forall e1 e2,
    EnvValid d e1 -> EnvValid d e2 -> EnvAgreesOn d spans e1 e2 ->
    EnvPairResultAgrees d spans (deposit d e1 ws) (deposit d e2 ws).
Proof.
  induction ws as [|w ws IH]; intros e1 e2 Ev1 Ev2 Ag; cbn [deposit EnvPairResultAgrees]; [auto|].
  pose proof (depositOne_read_locality d spans e1 e2 w Ev1 Ev2 Ag) as H1.
  destruct (depositOne d e1 w) as [m1| | | |];
  destruct (depositOne d e2 w) as [m2| | | |];
    cbn [EnvPairResultAgrees next] in H1 |- *; try discriminate; try reflexivity.
  destruct H1 as [Em1 [Em2 Agm]]. exact (IH m1 m2 Em1 Em2 Agm).
Qed.

Lemma store_read_locality d spans e1 e2 a v :
  EnvValid d e1 -> EnvValid d e2 -> EnvAgreesOn d spans e1 e2 ->
  (forall l k, a = RootAt l k ->
    exists decl, table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d) = Some decl /\
                 shapeOf d (symbol_type decl) = Some l) ->
  EnvPairResultAgrees d spans (store d e1 a v) (store d e2 a v).
Proof.
  intros Ev1 Ev2 Ag Hroot. unfold EnvPairResultAgrees. destruct a as [l k|l b u|l bs]; cbn [store].
  - destruct (checked l v) as [x| | | |] eqn:Chk; cbn [next]; [|reflexivity..].
    apply checked_done in Chk as [<- Vf].
    destruct (Hroot l k eq_refl) as [decl [Td Sh]].
    pose proof (proj2 (conforms_exact l v) Vf) as Cv.
    split; [exact (envValid_bindFull d e1 k v decl l Ev1 Td Sh Cv)|].
    split; [exact (envValid_bindFull d e2 k v decl l Ev2 Td Sh Cv)|].
    destruct k as [sym|sym].
    + split.
      * intro i. unfold bindFull.
        rewrite !bindPartial_data, !lookup_other, !maskAt_bind_other by discriminate.
        exact (proj1 Ag i).
      * intros sym0 bit Hin. destruct (symbol_id_eq_dec sym sym0) as [->|Ne].
        -- unfold bindFull. rewrite !bindPartial_data, !lookup_bind, !maskAt_bind_same.
           split; [split; discriminate|]. intros v1 v2 [= <-] [= <-]. auto.
        -- unfold bindFull.
           rewrite !bindPartial_data, !lookup_other, !maskAt_bind_other by congruence.
           exact (proj2 Ag sym0 bit Hin).
    + exact (envAgreesOn_bindFull_local d spans e1 e2 sym v Ag).
  - destruct (prepare (Within l b u) v) as [ws| | | |]; cbn [next]; try reflexivity.
    exact (deposit_read_locality d spans ws e1 e2 Ev1 Ev2 Ag).
  - destruct (prepare (Joined l bs) v) as [ws| | | |]; cbn [next]; try reflexivity.
    exact (deposit_read_locality d spans ws e1 e2 Ev1 Ev2 Ag).
Qed.

(* ========================================================================= *)
(* 3. Read Locality: Expressions, Targets, ReadAddress, Statements, Drivers  *)
(* ========================================================================= *)

Definition EvalDesignCompat (d evalD : TypedDesign) : Prop :=
  (forall ty, shapeOf evalD ty = shapeOf d ty) /\
  (forall fi, locateField evalD fi = locateField d fi) /\
  (forall ty l w, locate evalD ty l w = locate d ty l w) /\
  (forall owner h env s,
    runWindow evalD owner (statementBody (runStmtPartial evalD owner h)) env s =
    runWindow d owner (statementBody (runStmtPartial d owner h)) env s).

Lemma evalCompat_refl d : EvalDesignCompat d d.
Proof.
  split; [intro; reflexivity |
  split; [intro; reflexivity |
  split; [intros; reflexivity | intros; reflexivity]]].
Qed.

Lemma evalCompat_fp d j : EvalDesignCompat d (footprintDesign d j).
Proof.
  split; [apply fp_shapeOf |
  split; [apply fp_locateField |
  split; [apply fp_locate | apply fp_windowAt]]].
Qed.

Lemma evalCompat_shapeOf d evalD :
  EvalDesignCompat d evalD ->
  forall ty, shapeOf evalD ty = shapeOf d ty.
Proof. intros [H _]. exact H. Qed.

Lemma evalCompat_locateField d evalD :
  EvalDesignCompat d evalD ->
  forall fi, locateField evalD fi = locateField d fi.
Proof. intros [_ [H _]]. exact H. Qed.

Lemma evalCompat_locate d evalD :
  EvalDesignCompat d evalD ->
  forall ty l w, locate evalD ty l w = locate d ty l w.
Proof. intros [_ [_ [H _]]]. exact H. Qed.

Lemma evalCompat_windowAt d evalD :
  EvalDesignCompat d evalD ->
  forall owner h env s,
    runWindow evalD owner (statementBody (runStmtPartial evalD owner h)) env s =
    runWindow d owner (statementBody (runStmtPartial d owner h)) env s.
Proof. intros [_ [_ [_ H]]]. exact H. Qed.

Lemma evalCompat_whole d evalD :
  EvalDesignCompat d evalD ->
  forall i ty, whole evalD i ty = whole d i ty.
Proof.
  intros C i ty. unfold whole, bitsIn. now rewrite (evalCompat_shapeOf d evalD C).
Qed.

Lemma evalPartial_conforms d owner run env x l pv :
  WF d ->
  WFExpr d x l ->
  evalPartial d owner run env x = Done pv ->
  conforms l (partialPayload pv) = true.
Proof.
  intros W Hwf Hev.
  assert (Hat : AtLayout d (exprType x) l) by (destruct x; exact (proj1 Hwf)).
  pose proof (shape_complete d (exprType x) l W Hat) as Sh.
  destruct x; cbn [evalPartial] in Hev; rewrite Sh in Hev; cbn [require next] in Hev;
    apply next_done in Hev as [v [_ Hev]];
    apply next_done in Hev as [cx [Hchk [= <-]]];
    apply checked_done in Hchk as [<- Vf];
    exact (proj2 (conforms_exact l (partialPayload v)) Vf).
Qed.

Lemma readAddressPartial_conforms env a pv :
  readAddressPartial env a = Done pv ->
  conforms (addressLayout a) (partialPayload pv) = true.
Proof.
  intro H. destruct a; cbn [readAddressPartial] in H;
    apply next_done in H as [p [_ H]];
    apply next_done in H as [cx [Hchk [= <-]]];
    apply checked_done in Hchk as [<- Vf];
    exact (proj2 (conforms_exact _ _) Vf).
Qed.

Definition FocusCoveredBy (spans : list Span) (a : Access) (Q : N -> Prop) : Prop :=
  (forall sp, In sp (Access.operands a) -> SpanCoveredBy spans sp) /\
  match baseSpan a with
  | None => True
  | Some sp =>
      if frozen a then
        (exists b, Q b) -> SpanCoveredBy spans sp
      else
        forall b, Q b -> (low sp + b < high sp)%N ->
          LaneInSpans spans (storage sp) (low sp + b)
  end.

Lemma focusCoveredBy_of_values spans a Q :
  (forall sp, In sp (values a) -> SpanCoveredBy spans sp) ->
  FocusCoveredBy spans a Q.
Proof.
  intro H. destruct a as [[sp|] fr ops]; cbn [values FocusCoveredBy baseSpan Access.operands frozen] in *.
  - split.
    + intros s Hs. apply H. now right.
    + destruct fr.
      * intros _. apply H. now left.
      * intros b _ Hlt. apply (H sp (or_introl eq_refl)). lia.
  - split; [exact H | exact I].
Qed.

Lemma storageRooted_baseSpan evalD ctx x :
  storageRooted x = false -> baseSpan (accessIn evalD ctx x) = None.
Proof.
  induction x; cbn [storageRooted accessIn baseSpan]; intros H; try reflexivity; try discriminate.
  - unfold selectAccessIn, narrow. rewrite (IHx H). reflexivity.
  - unfold narrow. rewrite (IHx H). reflexivity.
Qed.

Lemma narrow_operands a t extra probe :
  Access.operands (narrow a t extra probe) = Access.operands a ++ extra.
Proof.
  destruct a as [[sp|] fr ops]; destruct fr; unfold narrow; cbn [baseSpan frozen Access.operands]; try reflexivity.
  destruct (probe tt) as [[i n|j|j n]| | | |]; destruct t as [[p|r el]|]; reflexivity.
Qed.

Lemma select_bounds_fits d t base s out owner run env w u :
  WF d -> AtLayout d t base ->
  (match base, out with
   | Unpacked _ el, _ => ArrayResult el s out
   | Packed q, Packed p => SelectionOK d t q s p
   | _, _ => False end) ->
  runWindow d owner run env s = Done w ->
  locate d t base w = Done u ->
  FitsRegion base out u /\
  exists off len,
    SegmentOffset (Some base) u = Some (off, len) /\
    (sizeOf out <= len)%N /\ (off + len <= sizeOf base)%N.
Proof.
  intros W L S R Loc.
  pose proof (select_bounds dimension_bound d t base s out owner run env w u W L S R Loc) as B.
  destruct base as [q|r el], u as [i n|j|j n]; try contradiction.
  - destruct out as [p|]; [|contradiction].
    destruct B as [Hi [Hhi Hw]].
    split; [cbn [FitsRegion]; lia|].
    exists (Z.to_N i), (N.pos n). cbn [SegmentOffset sizeOf]. unfold width.
    split; [reflexivity | lia].
  - destruct B as [Hj ->].
    split; [cbn [FitsRegion]; auto|].
    exists (N.of_nat j * sizeOf el)%N, (sizeOf el). cbn [SegmentOffset sizeOf].
    split; [reflexivity|]. split; [lia | nia].
  - destruct out as [|r' el']; [contradiction|].
    destruct B as [Hjn [Her ->]].
    split; [cbn [FitsRegion]; auto|].
    exists (N.of_nat j * sizeOf el)%N, (N.of_nat n * sizeOf el)%N.
    cbn [SegmentOffset sizeOf]. rewrite Her.
    split; [reflexivity|]. split; [lia | nia].
Qed.

Lemma locateField_shape d fi u :
  locateField d fi = Done u -> exists off n, u = Lanes off n.
Proof.
  unfold locateField. intro H.
  apply next_done in H as [f [_ H]].
  apply next_done in H as [p [_ [= <-]]]. eauto.
Qed.

Lemma member_bounds_fits d t q fi p u :
  WF d -> AtLayout d t (Packed q) -> MemberOK d t fi p ->
  locateField d fi = Done u ->
  FitsRegion (Packed q) (Packed p) u /\
  exists off len,
    SegmentOffset (Some (Packed q)) u = Some (off, len) /\
    (sizeOf (Packed p) <= len)%N /\ (off + len <= sizeOf (Packed q))%N.
Proof.
  intros W L M H.
  destruct (locateField_shape d fi u H) as [off [n ->]].
  destruct (member_bound d t q fi p off n W L M H) as [-> [H0 Hhi]].
  split; [cbn [FitsRegion]; lia|].
  exists (Z.to_N off), (N.pos (packed_width p)).
  cbn [SegmentOffset sizeOf]. unfold width.
  split; [reflexivity | lia].
Qed.

Lemma evalPartial_read_locality d evalD (W : WF d)
    (Hcompat : EvalDesignCompat d evalD)
    owner h ctx spans e1 e2
    (Hwin : forall s w1 w2,
      runWindow evalD (ne_head (design_roots evalD))
        (statementBody (runStmtPartial evalD (ne_head (design_roots evalD))
          (List.length (function_table evalD) + 32)%nat))
        (fullEnv ctx) s = Done w1 ->
      runWindow d owner (statementBody (runStmtPartial d owner h)) e1 s = Done w2 ->
      w1 = w2)
    (Ev1 : EnvValid d e1) (Ev2 : EnvValid d e2)
    (Ag : EnvAgreesOn d spans e1 e2) :
  let run := statementBody (runStmtPartial d owner h) in
  (forall x l Q,
    WFExpr d x l ->
    (exists b0, Q b0 /\ (b0 < sizeOf l)%N) ->
    FocusCoveredBy spans (accessIn evalD ctx x) Q ->
    PartialResultAgrees Q (evalPartial d owner run e1 x) (evalPartial d owner run e2 x)) /\
  (forall xs,
    (WFArgs d xs \/ exists w, SeqWidth d xs w) ->
    (forall sp, In sp (argumentReadsIn evalD ctx xs) -> SpanCoveredBy spans sp) ->
    runArgs d owner run e1 xs = runArgs d owner run e2 xs) /\
  (forall s,
    IndexOK d s ->
    (forall sp, In sp (selectionReadsIn evalD ctx s) -> SpanCoveredBy spans sp) ->
    runWindow d owner run e1 s = runWindow d owner run e2 s).
Proof.
  set (run := statementBody (runStmtPartial d owner h)).
  apply (Expr_all_ind
    (fun x => forall l Q,
      WFExpr d x l ->
      (exists b0, Q b0 /\ (b0 < sizeOf l)%N) ->
      FocusCoveredBy spans (accessIn evalD ctx x) Q ->
      PartialResultAgrees Q (evalPartial d owner run e1 x) (evalPartial d owner run e2 x))
    (fun xs =>
      (WFArgs d xs \/ exists w, SeqWidth d xs w) ->
      (forall sp, In sp (argumentReadsIn evalD ctx xs) -> SpanCoveredBy spans sp) ->
      runArgs d owner run e1 xs = runArgs d owner run e2 xs)
    (fun s =>
      IndexOK d s ->
      (forall sp, In sp (selectionReadsIn evalD ctx s) -> SpanCoveredBy spans sp) ->
      runWindow d owner run e1 s = runWindow d owner run e2 s)).
  - (* EConstant *)
    intros ann c l Q _ _ _. apply partialResultAgrees_refl.
  - (* ERead *)
    intros ann i l Q Hwf [b0 [Qb0 Hb0]] [_ Hbase].
    cbn [accessIn baseSpan frozen] in Hbase.
    rewrite (evalCompat_whole d evalD Hcompat i (result_type ann)) in Hbase.
    destruct Hwf as [Hat [decl [InSym AtSym]]].
    assert (ShAnn : shapeOf d (result_type ann) = Some l)
      by exact (shape_complete d (result_type ann) l W Hat).
    assert (ShSym : shapeOf d (symbol_type decl) = Some l)
      by exact (shape_complete d (symbol_type decl) l W AtSym).
    pose proof (proj2 (lookup_spec symbol_id_eq_dec (symbol_table d) i decl
      (proj1 (proj2 (proj2 (proj1 W))))) InSym) as Td.
    cbn [evalPartial]. change (exprType (ERead ann i)) with (result_type ann).
    rewrite ShAnn. cbn [require next].
    rewrite Td. cbn [require next].
    destruct (static_value decl) as [c|]; [apply partialResultAgrees_refl|].
    destruct (slotOf owner i decl) as [k|] eqn:Sk; cbn [require next]; [|apply partialResultAgrees_refl].
    destruct k as [sym|sym].
    + pose proof (slotOf_instance_slot owner i decl sym Sk) as ->.
      assert (Hin0 : LaneInSpans spans i b0).
      { specialize (Hbase b0 Qb0). unfold whole, bitsIn in Hbase.
        cbn [storage low high] in Hbase. rewrite ShAnn, N.add_0_l in Hbase.
        exact (Hbase Hb0). }
      destruct (proj2 Ag i b0 Hin0) as [Hdom _].
      unfold partialLookup, fetch.
      destruct (lookup (partialData e1) (InstanceSlot i)) as [v1|] eqn:L1;
      destruct (lookup (partialData e2) (InstanceSlot i)) as [v2|] eqn:L2;
        cbn [option_map next PartialResultAgrees]; try reflexivity.
      * destruct Ev1 as [_ [Wt1 _]]. destruct Ev2 as [_ [Wt2 _]].
        pose proof (Wt1 (InstanceSlot i) v1 decl l L1 Td ShSym) as C1.
        pose proof (Wt2 (InstanceSlot i) v2 decl l L2 Td ShSym) as C2.
        unfold checked. cbn [partialPayload]. rewrite C1, C2. cbn [next PartialResultAgrees].
        split; [exact (sameShape_of_conforms l v1 v2 C1 C2)|].
        intros bit Bit Hq. cbn [partialPayload knownMask] in Bit |- *.
        rewrite (valueWidth_conforms l v1 C1) in Bit.
        assert (Hinb : LaneInSpans spans i bit).
        { specialize (Hbase bit Hq). unfold whole, bitsIn in Hbase.
          cbn [storage low high] in Hbase. rewrite ShAnn, N.add_0_l in Hbase.
          exact (Hbase Bit). }
        exact (proj2 (proj2 Ag i bit Hinb) v1 v2 L1 L2).
      * exfalso. pose proof (proj2 Hdom eq_refl). congruence.
      * exfalso. pose proof (proj1 Hdom eq_refl). congruence.
    + destruct (proj1 Ag sym) as [EqL EqM].
      unfold partialLookup, fetch. rewrite EqL, EqM. apply partialResultAgrees_refl.
  - (* EConvert *)
    intros ann cv x IH l Q Hwf _ [Hops _].
    destruct l as [p|]; [|cbn [WFExpr] in Hwf; destruct Hwf as [_ F]; contradiction].
    cbn [WFExpr] in Hwf. destruct Hwf as [_ [_ [_ [_ [q Hx]]]]].
    cbn [accessIn Access.operands] in Hops.
    pose proof (IH (Packed q) (fun _ => True) Hx
      (ex_intro _ 0%N (conj I (sizeOf_positive (Packed q))))
      (focusCoveredBy_of_values spans _ _ Hops)) as HxAg.
    cbn [evalPartial]. fold (evalPartial d owner run e1) (evalPartial d owner run e2).
    destruct (shapeOf d (exprType (EConvert ann cv x))) as [l0|]; cbn [require next]; [|apply partialResultAgrees_refl].
    assert (Hd : next (evalPartial d owner run e1 x) demand = next (evalPartial d owner run e2 x) demand)
      by exact (partialResultAgrees_demand _ _ HxAg).
    destruct (evalPartial d owner run e1 x) as [p1| | | |] eqn:E1;
    destruct (evalPartial d owner run e2 x) as [p2| | | |] eqn:E2;
      cbn [PartialResultAgrees next] in HxAg, Hd |- *; try discriminate; try reflexivity; try apply partialResultAgrees_refl.
    rewrite Hd. apply partialResultAgrees_refl.
  - (* EUnary *)
    intros ann op x IH l Q Hwf _ [Hops _].
    destruct l as [p|]; [|cbn [WFExpr] in Hwf; destruct Hwf as [_ F]; contradiction].
    cbn [WFExpr] in Hwf. destruct Hwf as [_ [q [Hx _]]].
    cbn [accessIn Access.operands] in Hops.
    pose proof (IH (Packed q) (fun _ => True) Hx
      (ex_intro _ 0%N (conj I (sizeOf_positive (Packed q))))
      (focusCoveredBy_of_values spans _ _ Hops)) as HxAg.
    cbn [evalPartial]. fold (evalPartial d owner run e1) (evalPartial d owner run e2).
    destruct (shapeOf d (exprType (EUnary ann op x))) as [l0|]; cbn [require next]; [|apply partialResultAgrees_refl].
    assert (Hd : next (evalPartial d owner run e1 x) demand = next (evalPartial d owner run e2 x) demand)
      by exact (partialResultAgrees_demand _ _ HxAg).
    destruct (evalPartial d owner run e1 x) as [p1| | | |] eqn:E1;
    destruct (evalPartial d owner run e2 x) as [p2| | | |] eqn:E2;
      cbn [PartialResultAgrees next] in HxAg, Hd |- *; try discriminate; try reflexivity; try apply partialResultAgrees_refl.
    rewrite Hd. apply partialResultAgrees_refl.
  - (* EBinary *)
    intros ann op x IHx y IHy l Q Hwf _ [Hops _].
    destruct l as [p|]; [|cbn [WFExpr] in Hwf; destruct Hwf as [_ F]; contradiction].
    cbn [WFExpr] in Hwf. destruct Hwf as [_ [q [r [Hx [Hy _]]]]].
    cbn [accessIn Access.operands] in Hops.
    pose proof (IHx (Packed q) (fun _ => True) Hx
      (ex_intro _ 0%N (conj I (sizeOf_positive (Packed q))))
      (focusCoveredBy_of_values spans _ _ (fun sp Hsp => Hops sp (in_or_app _ _ _ (or_introl Hsp))))) as HxAg.
    pose proof (IHy (Packed r) (fun _ => True) Hy
      (ex_intro _ 0%N (conj I (sizeOf_positive (Packed r))))
      (focusCoveredBy_of_values spans _ _ (fun sp Hsp => Hops sp (in_or_app _ _ _ (or_intror Hsp))))) as HyAg.
    cbn [evalPartial]. fold (evalPartial d owner run e1) (evalPartial d owner run e2).
    destruct (shapeOf d (exprType (EBinary ann op x y))) as [l0|]; cbn [require next]; [|apply partialResultAgrees_refl].
    assert (Hdx : next (evalPartial d owner run e1 x) demand = next (evalPartial d owner run e2 x) demand)
      by exact (partialResultAgrees_demand _ _ HxAg).
    destruct (evalPartial d owner run e1 x) as [px1| | | |];
    destruct (evalPartial d owner run e2 x) as [px2| | | |];
      cbn [PartialResultAgrees next] in HxAg, Hdx |- *; try discriminate; try reflexivity; try apply partialResultAgrees_refl.
    rewrite Hdx. destruct (demand px2) as [u| | | |]; cbn [next]; try apply partialResultAgrees_refl.
    destruct (packedValue u) as [a| | | |]; cbn [next]; try apply partialResultAgrees_refl.
    destruct (short op a) as [sb|]; [apply partialResultAgrees_refl|].
    destruct (packedAtb d (exprType x)) as [px|]; cbn [require next]; [|apply partialResultAgrees_refl].
    assert (Hdy : next (evalPartial d owner run e1 y) demand = next (evalPartial d owner run e2 y) demand)
      by exact (partialResultAgrees_demand _ _ HyAg).
    destruct (evalPartial d owner run e1 y) as [py1| | | |];
    destruct (evalPartial d owner run e2 y) as [py2| | | |];
      cbn [PartialResultAgrees next] in HyAg, Hdy |- *; try discriminate; try reflexivity; try apply partialResultAgrees_refl.
    rewrite Hdy. apply partialResultAgrees_refl.
  - (* EConditional *)
    intros ann c IHc x IHx y IHy l Q Hwf _ [Hops _].
    destruct l as [p|]; [|cbn [WFExpr] in Hwf; destruct Hwf as [_ F]; contradiction].
    cbn [WFExpr] in Hwf. destruct Hwf as [_ [b [q [r [Hc [Hx [Hy _]]]]]]].
    cbn [accessIn Access.operands] in Hops.
    pose proof (IHc (Packed b) (fun _ => True) Hc
      (ex_intro _ 0%N (conj I (sizeOf_positive (Packed b))))
      (focusCoveredBy_of_values spans _ _ (fun sp Hsp => Hops sp (in_or_app _ _ _ (or_introl Hsp))))) as HcAg.
    pose proof (IHx (Packed q) (fun _ => True) Hx
      (ex_intro _ 0%N (conj I (sizeOf_positive (Packed q))))
      (focusCoveredBy_of_values spans _ _ (fun sp Hsp => Hops sp (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_introl Hsp))))))) as HxAg.
    pose proof (IHy (Packed r) (fun _ => True) Hy
      (ex_intro _ 0%N (conj I (sizeOf_positive (Packed r))))
      (focusCoveredBy_of_values spans _ _ (fun sp Hsp => Hops sp (in_or_app _ _ _ (or_intror (in_or_app _ _ _ (or_intror Hsp))))))) as HyAg.
    cbn [evalPartial]. fold (evalPartial d owner run e1) (evalPartial d owner run e2).
    destruct (shapeOf d (exprType (EConditional ann c x y))) as [l0|]; cbn [require next]; [|apply partialResultAgrees_refl].
    assert (Hdc : next (evalPartial d owner run e1 c) demand = next (evalPartial d owner run e2 c) demand)
      by exact (partialResultAgrees_demand _ _ HcAg).
    destruct (evalPartial d owner run e1 c) as [pc1| | | |];
    destruct (evalPartial d owner run e2 c) as [pc2| | | |];
      cbn [PartialResultAgrees next] in HcAg, Hdc |- *; try discriminate; try reflexivity; try apply partialResultAgrees_refl.
    rewrite Hdc. destruct (demand pc2) as [u| | | |]; cbn [next]; try apply partialResultAgrees_refl.
    destruct (packedValue u) as [a| | | |]; cbn [next]; try apply partialResultAgrees_refl.
    destruct (nonzero a).
    + apply partialResultAgrees_checked.
      destruct (evalPartial d owner run e1 x), (evalPartial d owner run e2 x);
        cbn [PartialResultAgrees] in HxAg |- *; try discriminate; try exact HxAg.
      eapply partialValueAgreesOn_weaken; [intros; exact I | exact HxAg].
    + apply partialResultAgrees_checked.
      destruct (evalPartial d owner run e1 y), (evalPartial d owner run e2 y);
        cbn [PartialResultAgrees] in HyAg |- *; try discriminate; try exact HyAg.
      eapply partialValueAgreesOn_weaken; [intros; exact I | exact HyAg].
  - (* EConcat *)
    intros ann xs IHxs l Q Hwf _ [Hops _].
    destruct l as [p|]; [|cbn [WFExpr] in Hwf; destruct Hwf as [_ F]; contradiction].
    cbn [WFExpr] in Hwf. destruct Hwf as [_ [w [Sw _]]].
    cbn [accessIn Access.operands] in Hops.
    pose proof (IHxs (or_intror (ex_intro _ w Sw)) Hops) as Hargs.
    cbn [evalPartial]. fold (runArgs d owner run e1) (runArgs d owner run e2).
    rewrite Hargs. apply partialResultAgrees_refl.
  - (* EReplicate *)
    intros ann n x IHx l Q Hwf _ [Hops _].
    destruct l as [p|]; [|cbn [WFExpr] in Hwf; destruct Hwf as [_ F]; contradiction].
    cbn [WFExpr] in Hwf. destruct Hwf as [_ [q [Hx _]]].
    cbn [accessIn Access.operands] in Hops.
    pose proof (IHx (Packed q) (fun _ => True) Hx
      (ex_intro _ 0%N (conj I (sizeOf_positive (Packed q))))
      (focusCoveredBy_of_values spans _ _ Hops)) as HxAg.
    cbn [evalPartial]. fold (evalPartial d owner run e1) (evalPartial d owner run e2).
    destruct (shapeOf d (exprType (EReplicate ann n x))) as [l0|]; cbn [require next]; [|apply partialResultAgrees_refl].
    assert (Hdx : next (evalPartial d owner run e1 x) demand = next (evalPartial d owner run e2 x) demand)
      by exact (partialResultAgrees_demand _ _ HxAg).
    destruct (evalPartial d owner run e1 x) as [px1| | | |];
    destruct (evalPartial d owner run e2 x) as [px2| | | |];
      cbn [PartialResultAgrees next] in HxAg, Hdx |- *; try discriminate; try reflexivity; try apply partialResultAgrees_refl.
    rewrite Hdx. apply partialResultAgrees_refl.
  - (* ESelect *)
    intros ann x IHx s IHs l Q Hwf [b0 [Qb0 Hb0]] Hcov.
    cbn [WFExpr] in Hwf. destruct Hwf as [HatOut [Hidx [base [HxBase HselOk]]]].
    assert (HatBase : AtLayout d (exprType x) base) by (destruct x; exact (proj1 HxBase)).
    pose proof (shape_complete d (exprType x) base W HatBase) as ShBase.
    pose proof (shape_complete d (exprType (ESelect ann x s)) l W HatOut) as ShOut.
    cbn [accessIn] in Hcov.
    destruct Hcov as [Hops Hbase].
    unfold selectAccessIn in Hops, Hbase. cbv zeta in Hbase.
    rewrite narrow_operands in Hops.
    assert (HopsX : forall sp, In sp (Access.operands (accessIn evalD ctx x)) -> SpanCoveredBy spans sp)
      by (intros sp Hsp; exact (Hops sp (in_or_app _ _ _ (or_introl Hsp)))).
    assert (HopsS : forall sp, In sp (selectionReadsIn evalD ctx s) -> SpanCoveredBy spans sp)
      by (intros sp Hsp; exact (Hops sp (in_or_app _ _ _ (or_intror Hsp)))).
    pose proof (IHs Hidx HopsS) as HwinEq.
    cbn [evalPartial]. fold (evalPartial d owner run e1) (evalPartial d owner run e2)
      (runWindow d owner run e1) (runWindow d owner run e2).
    rewrite ShOut, ShBase, HwinEq. cbn [require next].
    destruct (storageRooted x) eqn:Hroot.
    + (* storageRooted x = true *)
      destruct (accessIn evalD ctx x) as [[spx|] frx opsx] eqn:Hax.
      * cbn [Access.operands] in HopsX.
        destruct frx eqn:Hfrx.
        -- (* already frozen *)
           cbn [narrow baseSpan frozen] in Hbase.
           pose proof (Hbase (ex_intro _ b0 Qb0)) as HcovSpx.
           assert (HcovX : FocusCoveredBy spans (Focus (Some spx) true opsx) (fun _ => True))
             by (split; [exact HopsX | cbn [baseSpan frozen]; intros _; exact HcovSpx]).
           pose proof (IHx base (fun _ => True) HxBase
             (ex_intro _ 0%N (conj I (sizeOf_positive base))) HcovX) as HxAg.
           destruct (evalPartial d owner run e1 x) as [raw1| | | |] eqn:Ex1;
           destruct (evalPartial d owner run e2 x) as [raw2| | | |] eqn:Ex2;
             cbn [PartialResultAgrees selectBase next] in HxAg |- *; try discriminate; try reflexivity.
           destruct (runWindow d owner run e2 s) as [w| | | |]; cbn [next PartialResultAgrees]; try reflexivity.
           destruct (locate d (exprType x) base w) as [u| | | |]; cbn [next PartialResultAgrees]; try reflexivity.
           apply partialResultAgrees_checked.
           pose proof (partialProject_agrees_all raw1 raw2 u HxAg) as Hproj.
           destruct (partialProject raw1 u), (partialProject raw2 u);
             cbn [PartialResultAgrees] in Hproj |- *; try discriminate; try exact Hproj.
           eapply partialValueAgreesOn_weaken; [intros; exact I | exact Hproj].
        -- (* unfrozen: check whether the static/contextual probe succeeded *)
           rewrite (evalCompat_shapeOf d evalD Hcompat), ShBase in Hbase.
           unfold narrow in Hbase. cbn [baseSpan frozen require next] in Hbase.
           match goal with
           | |- ?G => assert (Hfallback : SpanCoveredBy spans spx -> G)
           end.
           { intro HcovSpx.
             assert (HcovX : FocusCoveredBy spans (Focus (Some spx) false opsx) (fun _ => True)) by
               (split; [exact HopsX | cbn [baseSpan frozen]; intros b _ Hlt; apply HcovSpx; lia]).
             pose proof (IHx base (fun _ => True) HxBase
               (ex_intro _ 0%N (conj I (sizeOf_positive base))) HcovX) as HxAg.
             destruct (evalPartial d owner run e1 x) as [raw1| | | |];
             destruct (evalPartial d owner run e2 x) as [raw2| | | |];
               cbn [PartialResultAgrees selectBase next] in HxAg |- *; try discriminate; try reflexivity.
             destruct (runWindow d owner run e2 s) as [w| | | |]; cbn [next PartialResultAgrees]; try reflexivity.
             destruct (locate d (exprType x) base w) as [u| | | |]; cbn [next PartialResultAgrees]; try reflexivity.
             apply partialResultAgrees_checked.
             pose proof (partialProject_agrees_all raw1 raw2 u HxAg) as Hproj.
             destruct (partialProject raw1 u), (partialProject raw2 u);
               cbn [PartialResultAgrees] in Hproj |- *; try discriminate; try exact Hproj.
             eapply partialValueAgreesOn_weaken; [intros; exact I | exact Hproj]. }
           destruct (runWindow evalD (ne_head (design_roots evalD))
             (statementBody (runStmtPartial evalD (ne_head (design_roots evalD))
               (List.length (function_table evalD) + 32)%nat))
             (fullEnv ctx) s) as [w_plan| | | |] eqn:Hwp;
             cbn [next] in Hbase.
           2-5: cbn [baseSpan frozen] in Hbase; exact (Hfallback (Hbase (ex_intro _ b0 Qb0))).
           rewrite (evalCompat_locate d evalD Hcompat) in Hbase.
           destruct (locate d (exprType x) base w_plan) as [u_plan| | | |] eqn:Hlocp.
           2-5: cbn [baseSpan frozen] in Hbase; exact (Hfallback (Hbase (ex_intro _ b0 Qb0))).
           assert (Hwp_d : runWindow d (ne_head (design_roots evalD))
             (statementBody (runStmtPartial d (ne_head (design_roots evalD))
               (List.length (function_table evalD) + 32)%nat))
             (fullEnv ctx) s = Done w_plan)
             by (rewrite <- (evalCompat_windowAt d evalD Hcompat); exact Hwp).
           destruct (select_bounds_fits d (exprType x) base s l _ _ _ w_plan u_plan W HatBase HselOk Hwp_d Hlocp)
             as [Hfitp [off [len [Hseg [HlenOut HlenBase]]]]].
           assert (Hnarrow_cov : forall b, Q b -> (b < len)%N ->
             LaneInSpans spans (storage spx) (low spx + off + b)).
           { intros b Hb Hblt.
             destruct u_plan as [i n|j|j n], base as [q|r el]; cbn [SegmentOffset] in Hseg;
               try discriminate; injection Hseg as <- <-;
               cbn [baseSpan frozen storage low high] in Hbase;
               apply (Hbase b Hb); lia. }
           set (Qx := fun b : N => (off <= b)%N /\ (b - off < len)%N /\ Q (b - off)%N).
           assert (Hqx_inh : exists b', Qx b' /\ (b' < sizeOf base)%N).
           { exists (off + b0)%N. unfold Qx.
             replace (off + b0 - off)%N with b0 by lia. repeat split; try exact Qb0; lia. }
           assert (HcovX : FocusCoveredBy spans (Focus (Some spx) false opsx) Qx).
           { split; [exact HopsX|]. cbn [baseSpan frozen].
             intros b [Hge [Hlt Hq]] _.
             replace (low spx + b)%N with (low spx + off + (b - off))%N by lia.
             exact (Hnarrow_cov (b - off)%N Hq Hlt). }
           pose proof (IHx base Qx HxBase Hqx_inh HcovX) as HxAg.
           destruct (evalPartial d owner run e1 x) as [raw1| | | |] eqn:Ex1;
           destruct (evalPartial d owner run e2 x) as [raw2| | | |] eqn:Ex2;
             cbn [PartialResultAgrees selectBase next] in HxAg |- *; try discriminate; try reflexivity.
           destruct (runWindow d owner run e2 s) as [w| | | |] eqn:Ew2; cbn [next PartialResultAgrees]; try reflexivity.
           pose proof (Hwin s w_plan w Hwp HwinEq) as <-.
           rewrite Hlocp. cbn [next].
           apply partialResultAgrees_checked.
           pose proof (evalPartial_conforms d owner run e1 x base raw1 W HxBase Ex1) as Craw1.
           exact (partialProject_agrees_segment base l raw1 raw2 u_plan off len Q Craw1 Hfitp Hseg HxAg).
      * (* baseSpan = None even though storageRooted = true *)
        cbn [Access.operands] in HopsX.
        assert (HcovX : FocusCoveredBy spans (Focus None frx opsx) (fun _ => True))
          by (split; [exact HopsX | exact I]).
        pose proof (IHx base (fun _ => True) HxBase
          (ex_intro _ 0%N (conj I (sizeOf_positive base))) HcovX) as HxAg.
        destruct (evalPartial d owner run e1 x) as [raw1| | | |];
        destruct (evalPartial d owner run e2 x) as [raw2| | | |];
          cbn [PartialResultAgrees selectBase next] in HxAg |- *; try discriminate; try reflexivity.
        destruct (runWindow d owner run e2 s) as [w| | | |]; cbn [next PartialResultAgrees]; try reflexivity.
        destruct (locate d (exprType x) base w) as [u| | | |]; cbn [next PartialResultAgrees]; try reflexivity.
        apply partialResultAgrees_checked.
        pose proof (partialProject_agrees_all raw1 raw2 u HxAg) as Hproj.
        destruct (partialProject raw1 u), (partialProject raw2 u);
          cbn [PartialResultAgrees] in Hproj |- *; try discriminate; try exact Hproj.
        eapply partialValueAgreesOn_weaken; [intros; exact I | exact Hproj].
    + (* storageRooted x = false -> baseSpan (accessIn x) = None *)
      pose proof (storageRooted_baseSpan evalD ctx x Hroot) as Hnone.
      assert (HcovX : FocusCoveredBy spans (accessIn evalD ctx x) (fun _ => True))
        by (split; [exact HopsX | rewrite Hnone; exact I]).
      pose proof (IHx base (fun _ => True) HxBase
        (ex_intro _ 0%N (conj I (sizeOf_positive base))) HcovX) as HxAg.
      assert (Hdx : next (evalPartial d owner run e1 x) demand = next (evalPartial d owner run e2 x) demand)
        by exact (partialResultAgrees_demand _ _ HxAg).
      destruct (evalPartial d owner run e1 x) as [raw1| | | |];
      destruct (evalPartial d owner run e2 x) as [raw2| | | |];
        cbn [PartialResultAgrees selectBase next] in HxAg, Hdx |- *; try discriminate; try reflexivity.
      rewrite Hdx. apply partialResultAgrees_refl.
  - (* EMember *)
    intros ann x IHx fi l Q Hwf [b0 [Qb0 Hb0]] Hcov.
    destruct l as [p|]; [|cbn [WFExpr] in Hwf; destruct Hwf as [_ F]; contradiction].
    cbn [WFExpr] in Hwf. destruct Hwf as [HatOut [[q HxBase] Hmem]].
    assert (HatBase : AtLayout d (exprType x) (Packed q)) by (destruct x; exact (proj1 HxBase)).
    pose proof (shape_complete d (exprType (EMember ann x fi)) (Packed p) W HatOut) as ShOut.
    cbn [accessIn] in Hcov. destruct Hcov as [Hops Hbase].
    rewrite narrow_operands, app_nil_r in Hops.
    cbn [evalPartial]. fold (evalPartial d owner run e1) (evalPartial d owner run e2).
    rewrite ShOut. cbn [require next].
    destruct (storageRooted x) eqn:Hroot.
    + destruct (accessIn evalD ctx x) as [[spx|] frx opsx] eqn:Hax.
      * cbn [Access.operands] in Hops.
        destruct frx eqn:Hfrx.
        -- cbn [narrow baseSpan frozen] in Hbase.
           pose proof (Hbase (ex_intro _ b0 Qb0)) as HcovSpx.
           assert (HcovX : FocusCoveredBy spans (Focus (Some spx) true opsx) (fun _ => True))
             by (split; [exact Hops | cbn [baseSpan frozen]; intros _; exact HcovSpx]).
           pose proof (IHx (Packed q) (fun _ => True) HxBase
             (ex_intro _ 0%N (conj I (sizeOf_positive (Packed q)))) HcovX) as HxAg.
           destruct (evalPartial d owner run e1 x) as [raw1| | | |];
           destruct (evalPartial d owner run e2 x) as [raw2| | | |];
             cbn [PartialResultAgrees selectBase next] in HxAg |- *; try discriminate; try reflexivity.
           destruct (locateField d fi) as [u| | | |]; cbn [next PartialResultAgrees]; try reflexivity.
           apply partialResultAgrees_checked.
           pose proof (partialProject_agrees_all raw1 raw2 u HxAg) as Hproj.
           destruct (partialProject raw1 u), (partialProject raw2 u);
             cbn [PartialResultAgrees] in Hproj |- *; try discriminate; try exact Hproj.
           eapply partialValueAgreesOn_weaken; [intros; exact I | exact Hproj].
        -- destruct (locateField d fi) as [u| | | |] eqn:Hlf.
           2-5: unfold narrow in Hbase; rewrite (evalCompat_locateField d evalD Hcompat), Hlf in Hbase;
              cbn [baseSpan frozen] in Hbase;
              pose proof (Hbase (ex_intro _ b0 Qb0)) as HcovSpx;
              assert (HcovX : FocusCoveredBy spans (Focus (Some spx) false opsx) (fun _ => True)) by
                (split; [exact Hops | cbn [baseSpan frozen]; intros b _ Hlt; apply HcovSpx; lia]);
              pose proof (IHx (Packed q) (fun _ => True) HxBase
                (ex_intro _ 0%N (conj I (sizeOf_positive (Packed q)))) HcovX) as HxAg;
              destruct (evalPartial d owner run e1 x) as [raw1| | | |];
              destruct (evalPartial d owner run e2 x) as [raw2| | | |];
                cbn [PartialResultAgrees selectBase next] in HxAg |- *; try discriminate; reflexivity.
           destruct (member_bounds_fits d (exprType x) q fi p u W HatBase Hmem Hlf)
             as [Hfit [off [len [Hseg [HlenOut HlenBase]]]]].
           destruct (locateField_shape d fi u Hlf) as [offZ [n ->]].
           cbn [SegmentOffset] in Hseg. injection Hseg as <- <-.
           assert (Hlf' : locateField evalD fi = Done (Lanes offZ n))
             by (rewrite (evalCompat_locateField d evalD Hcompat); exact Hlf).
           unfold narrow in Hbase. rewrite Hlf' in Hbase. cbn [baseSpan frozen storage low high] in Hbase.
           set (Qx := fun b : N => (Z.to_N offZ <= b)%N /\ (b - Z.to_N offZ < N.pos n)%N /\ Q (b - Z.to_N offZ)%N).
           assert (Hqx_inh : exists b', Qx b' /\ (b' < sizeOf (Packed q))%N).
           { exists (Z.to_N offZ + b0)%N. unfold Qx.
             replace (Z.to_N offZ + b0 - Z.to_N offZ)%N with b0 by lia. repeat split; try exact Qb0; lia. }
           assert (HcovX : FocusCoveredBy spans (Focus (Some spx) false opsx) Qx).
           { split; [exact Hops|]. cbn [baseSpan frozen].
             intros b [Hge [Hlt Hq]] _.
             replace (low spx + b)%N with (low spx + Z.to_N offZ + (b - Z.to_N offZ))%N by lia.
             apply (Hbase (b - Z.to_N offZ)%N Hq). lia. }
           pose proof (IHx (Packed q) Qx HxBase Hqx_inh HcovX) as HxAg.
           destruct (evalPartial d owner run e1 x) as [raw1| | | |] eqn:Ex1;
           destruct (evalPartial d owner run e2 x) as [raw2| | | |] eqn:Ex2;
             cbn [PartialResultAgrees selectBase next] in HxAg |- *; try discriminate; try reflexivity.
           apply partialResultAgrees_checked.
           pose proof (evalPartial_conforms d owner run e1 x (Packed q) raw1 W HxBase Ex1) as Craw1.
           exact (partialProject_agrees_segment (Packed q) (Packed p) raw1 raw2 (Lanes offZ n) (Z.to_N offZ) (N.pos n) Q Craw1 Hfit eq_refl HxAg).
      * cbn [Access.operands] in Hops.
        assert (HcovX : FocusCoveredBy spans (Focus None frx opsx) (fun _ => True))
          by (split; [exact Hops | exact I]).
        pose proof (IHx (Packed q) (fun _ => True) HxBase
          (ex_intro _ 0%N (conj I (sizeOf_positive (Packed q)))) HcovX) as HxAg.
        destruct (evalPartial d owner run e1 x) as [raw1| | | |];
        destruct (evalPartial d owner run e2 x) as [raw2| | | |];
          cbn [PartialResultAgrees selectBase next] in HxAg |- *; try discriminate; try reflexivity.
        destruct (locateField d fi) as [u| | | |]; cbn [next PartialResultAgrees]; try reflexivity.
        apply partialResultAgrees_checked.
        pose proof (partialProject_agrees_all raw1 raw2 u HxAg) as Hproj.
        destruct (partialProject raw1 u), (partialProject raw2 u);
          cbn [PartialResultAgrees] in Hproj |- *; try discriminate; try exact Hproj.
        eapply partialValueAgreesOn_weaken; [intros; exact I | exact Hproj].
    + pose proof (storageRooted_baseSpan evalD ctx x Hroot) as Hnone.
      assert (HcovX : FocusCoveredBy spans (accessIn evalD ctx x) (fun _ => True))
        by (split; [exact Hops | rewrite Hnone; exact I]).
      pose proof (IHx (Packed q) (fun _ => True) HxBase
        (ex_intro _ 0%N (conj I (sizeOf_positive (Packed q)))) HcovX) as HxAg.
      assert (Hdx : next (evalPartial d owner run e1 x) demand = next (evalPartial d owner run e2 x) demand)
        by exact (partialResultAgrees_demand _ _ HxAg).
      destruct (evalPartial d owner run e1 x) as [raw1| | | |];
      destruct (evalPartial d owner run e2 x) as [raw2| | | |];
        cbn [PartialResultAgrees selectBase next] in HxAg, Hdx |- *; try discriminate; try reflexivity.
      rewrite Hdx. apply partialResultAgrees_refl.
  - (* ECall *)
    intros ann fn xs IHxs l Q Hwf _ [Hops _].
    cbn [WFExpr] in Hwf. destruct Hwf as [_ [_ HargsWf]].
    cbn [accessIn Access.operands] in Hops.
    pose proof (IHxs (or_introl HargsWf) Hops) as Hargs.
    cbn [evalPartial]. fold (runArgs d owner run e1) (runArgs d owner run e2).
    rewrite Hargs. apply partialResultAgrees_refl.
  - (* EBuiltinValue *)
    intros ann op x IHx l Q Hwf _ [Hops _].
    destruct l as [p|]; [|cbn [WFExpr] in Hwf; destruct Hwf as [_ F]; contradiction].
    cbn [WFExpr] in Hwf. destruct Hwf as [_ [q [Hx _]]].
    cbn [accessIn Access.operands] in Hops.
    pose proof (IHx (Packed q) (fun _ => True) Hx
      (ex_intro _ 0%N (conj I (sizeOf_positive (Packed q))))
      (focusCoveredBy_of_values spans _ _ Hops)) as HxAg.
    cbn [evalPartial]. fold (evalPartial d owner run e1) (evalPartial d owner run e2).
    destruct (shapeOf d (exprType (EBuiltinValue ann op x))) as [l0|]; cbn [require next]; [|apply partialResultAgrees_refl].
    assert (Hdx : next (evalPartial d owner run e1 x) demand = next (evalPartial d owner run e2 x) demand)
      by exact (partialResultAgrees_demand _ _ HxAg).
    destruct (evalPartial d owner run e1 x) as [px1| | | |];
    destruct (evalPartial d owner run e2 x) as [px2| | | |];
      cbn [PartialResultAgrees next] in HxAg, Hdx |- *; try discriminate; try reflexivity; try apply partialResultAgrees_refl.
    rewrite Hdx. apply partialResultAgrees_refl.
  - (* EAggregate *)
    intros ann form pl xs IHxs l Q Hwf _ [Hops _].
    cbn [WFExpr] in Hwf. destruct Hwf as [_ [_ HargsWf]].
    cbn [accessIn Access.operands] in Hops.
    pose proof (IHxs (or_introl HargsWf) Hops) as Hargs.
    cbn [evalPartial]. fold (runArgs d owner run e1) (runArgs d owner run e2).
    rewrite Hargs. apply partialResultAgrees_refl.
  - (* ENil *)
    intros _ _. reflexivity.
  - (* ECons *)
    intros x IHx rest IHrest Hwf Hops.
    cbn [argumentReadsIn] in Hops.
    assert (HxSp : forall sp, In sp (values (accessIn evalD ctx x)) -> SpanCoveredBy spans sp)
      by (intros sp Hsp; exact (Hops sp (in_or_app _ _ _ (or_introl Hsp)))).
    assert (HrSp : forall sp, In sp (argumentReadsIn evalD ctx rest) -> SpanCoveredBy spans sp)
      by (intros sp Hsp; exact (Hops sp (in_or_app _ _ _ (or_intror Hsp)))).
    assert (HxEx : exists lx, WFExpr d x lx /\ (WFArgs d rest \/ exists w, SeqWidth d rest w)).
    { destruct Hwf as [[[lx Hx] Hrest] | [w [q [n [Hx [Hrest _]]]]]].
      - exists lx. exact (conj Hx (or_introl Hrest)).
      - exists (Packed q). exact (conj Hx (or_intror (ex_intro _ n Hrest))). }
    destruct HxEx as [lx [Hx Hrest]].
    pose proof (IHx lx (fun _ => True) Hx
      (ex_intro _ 0%N (conj I (sizeOf_positive lx)))
      (focusCoveredBy_of_values spans _ _ HxSp)) as HxAg.
    assert (Hdx : next (evalPartial d owner run e1 x) demand = next (evalPartial d owner run e2 x) demand)
      by exact (partialResultAgrees_demand _ _ HxAg).
    cbn [runArgs]. fold (evalPartial d owner run e1) (evalPartial d owner run e2)
      (runArgs d owner run e1) (runArgs d owner run e2).
    destruct (evalPartial d owner run e1 x) as [px1| | | |];
    destruct (evalPartial d owner run e2 x) as [px2| | | |];
      cbn [PartialResultAgrees next] in HxAg, Hdx |- *; try discriminate; try reflexivity.
    rewrite Hdx. destruct (demand px2) as [a| | | |]; cbn [next]; try reflexivity.
    rewrite (IHrest Hrest HrSp). reflexivity.
  - (* ElementIndex *)
    intros x IHx [q Hx] Hops. cbn [selectionReadsIn] in Hops.
    pose proof (IHx (Packed q) (fun _ => True) Hx
      (ex_intro _ 0%N (conj I (sizeOf_positive (Packed q))))
      (focusCoveredBy_of_values spans _ _ Hops)) as HxAg.
    assert (Hdx : next (evalPartial d owner run e1 x) demand = next (evalPartial d owner run e2 x) demand)
      by exact (partialResultAgrees_demand _ _ HxAg).
    cbn [runWindow]. fold (evalPartial d owner run e1) (evalPartial d owner run e2).
    destruct (evalPartial d owner run e1 x) as [px1| | | |];
    destruct (evalPartial d owner run e2 x) as [px2| | | |];
      cbn [PartialResultAgrees next] in HxAg, Hdx |- *; try discriminate; try reflexivity.
    rewrite Hdx. reflexivity.
  - (* FixedPart *)
    intros r _ _. reflexivity.
  - (* IndexedPartUp *)
    intros x IHx n [q Hx] Hops. cbn [selectionReadsIn] in Hops.
    pose proof (IHx (Packed q) (fun _ => True) Hx
      (ex_intro _ 0%N (conj I (sizeOf_positive (Packed q))))
      (focusCoveredBy_of_values spans _ _ Hops)) as HxAg.
    assert (Hdx : next (evalPartial d owner run e1 x) demand = next (evalPartial d owner run e2 x) demand)
      by exact (partialResultAgrees_demand _ _ HxAg).
    cbn [runWindow]. fold (evalPartial d owner run e1) (evalPartial d owner run e2).
    destruct (evalPartial d owner run e1 x) as [px1| | | |];
    destruct (evalPartial d owner run e2 x) as [px2| | | |];
      cbn [PartialResultAgrees next] in HxAg, Hdx |- *; try discriminate; try reflexivity.
    rewrite Hdx. reflexivity.
  - (* IndexedPartDown *)
    intros x IHx n [q Hx] Hops. cbn [selectionReadsIn] in Hops.
    pose proof (IHx (Packed q) (fun _ => True) Hx
      (ex_intro _ 0%N (conj I (sizeOf_positive (Packed q))))
      (focusCoveredBy_of_values spans _ _ Hops)) as HxAg.
    assert (Hdx : next (evalPartial d owner run e1 x) demand = next (evalPartial d owner run e2 x) demand)
      by exact (partialResultAgrees_demand _ _ HxAg).
    cbn [runWindow]. fold (evalPartial d owner run e1) (evalPartial d owner run e2).
    destruct (evalPartial d owner run e1 x) as [px1| | | |];
    destruct (evalPartial d owner run e2 x) as [px2| | | |];
      cbn [PartialResultAgrees next] in HxAg, Hdx |- *; try discriminate; try reflexivity.
    rewrite Hdx. reflexivity.
Qed.

Lemma evalDemand_read_locality d evalD (W : WF d)
    (Hcompat : EvalDesignCompat d evalD)
    owner h ctx spans e1 e2
    (Hwin : forall s w1 w2,
      runWindow evalD (ne_head (design_roots evalD))
        (statementBody (runStmtPartial evalD (ne_head (design_roots evalD))
          (List.length (function_table evalD) + 32)%nat))
        (fullEnv ctx) s = Done w1 ->
      runWindow d owner (statementBody (runStmtPartial d owner h)) e1 s = Done w2 ->
      w1 = w2)
    (Ev1 : EnvValid d e1) (Ev2 : EnvValid d e2)
    (Ag : EnvAgreesOn d spans e1 e2)
    x l :
  WFExpr d x l ->
  (forall sp, In sp (readsIn evalD ctx x) -> SpanCoveredBy spans sp) ->
  evalDemand d owner (statementBody (runStmtPartial d owner h)) e1 x =
  evalDemand d owner (statementBody (runStmtPartial d owner h)) e2 x.
Proof.
  intros Hwf Hcov. unfold evalDemand.
  apply partialResultAgrees_demand.
  apply (proj1 (evalPartial_read_locality d evalD W Hcompat owner h ctx spans e1 e2 Hwin Ev1 Ev2 Ag)
    x l (fun _ => True) Hwf (ex_intro _ 0%N (conj I (sizeOf_positive l)))).
  apply focusCoveredBy_of_values. exact Hcov.
Qed.

Lemma runArgs_read_locality d evalD (W : WF d)
    (Hcompat : EvalDesignCompat d evalD)
    owner h ctx spans e1 e2
    (Hwin : forall s w1 w2,
      runWindow evalD (ne_head (design_roots evalD))
        (statementBody (runStmtPartial evalD (ne_head (design_roots evalD))
          (List.length (function_table evalD) + 32)%nat))
        (fullEnv ctx) s = Done w1 ->
      runWindow d owner (statementBody (runStmtPartial d owner h)) e1 s = Done w2 ->
      w1 = w2)
    (Ev1 : EnvValid d e1) (Ev2 : EnvValid d e2)
    (Ag : EnvAgreesOn d spans e1 e2)
    xs :
  (WFArgs d xs \/ exists w, SeqWidth d xs w) ->
  (forall sp, In sp (argumentReadsIn evalD ctx xs) -> SpanCoveredBy spans sp) ->
  runArgs d owner (statementBody (runStmtPartial d owner h)) e1 xs =
  runArgs d owner (statementBody (runStmtPartial d owner h)) e2 xs.
Proof.
  exact (proj1 (proj2 (evalPartial_read_locality d evalD W Hcompat owner h ctx spans e1 e2 Hwin Ev1 Ev2 Ag)) xs).
Qed.

Lemma runWindow_read_locality d evalD (W : WF d)
    (Hcompat : EvalDesignCompat d evalD)
    owner h ctx spans e1 e2
    (Hwin : forall s w1 w2,
      runWindow evalD (ne_head (design_roots evalD))
        (statementBody (runStmtPartial evalD (ne_head (design_roots evalD))
          (List.length (function_table evalD) + 32)%nat))
        (fullEnv ctx) s = Done w1 ->
      runWindow d owner (statementBody (runStmtPartial d owner h)) e1 s = Done w2 ->
      w1 = w2)
    (Ev1 : EnvValid d e1) (Ev2 : EnvValid d e2)
    (Ag : EnvAgreesOn d spans e1 e2)
    s :
  IndexOK d s ->
  (forall sp, In sp (selectionReadsIn evalD ctx s) -> SpanCoveredBy spans sp) ->
  runWindow d owner (statementBody (runStmtPartial d owner h)) e1 s =
  runWindow d owner (statementBody (runStmtPartial d owner h)) e2 s.
Proof.
  exact (proj2 (proj2 (evalPartial_read_locality d evalD W Hcompat owner h ctx spans e1 e2 Hwin Ev1 Ev2 Ag)) s).
Qed.

(* Static & contextual window agreement helpers *)

Lemma win_agrees_static d (W : WF d) owner h e1 :
  forall s w1 w2,
    runWindow d (ne_head (design_roots d))
      (statementBody (runStmtPartial d (ne_head (design_roots d))
        (List.length (function_table d) + 32)%nat))
      (fullEnv emptyEnv) s = Done w1 ->
    runWindow d owner (statementBody (runStmtPartial d owner h)) e1 s = Done w2 ->
    w1 = w2.
Proof.
  intros s w1 w2 H1 H2.
  exact (masked_static_window_unique d owner h e1 s w1 w2 W H1 H2).
Qed.

Lemma win_agrees_contextual d owner h ctx e1 :
  PartialContextExtends ctx e1 ->
  forall s w1 w2,
    runWindow (footprintDesign d owner) (ne_head (design_roots (footprintDesign d owner)))
      (statementBody (runStmtPartial (footprintDesign d owner)
        (ne_head (design_roots (footprintDesign d owner)))
        (List.length (function_table (footprintDesign d owner)) + 32)%nat))
      (fullEnv ctx) s = Done w1 ->
    runWindow d owner (statementBody (runStmtPartial d owner h)) e1 s = Done w2 ->
    w1 = w2.
Proof.
  intros Ext s w1 w2 H1 H2.
  cbn [design_roots ne_head function_table] in H1.
  rewrite fp_windowAt in H1.
  exact (masked_contextual_window_unique d owner
    (List.length (function_table d) + 32)%nat h ctx e1 s w1 w2 Ext H1 H2).
Qed.

(* Target resolution read locality *)

Lemma targetsIn_nonempty d evalD ctx o l shape :
  WFTarget d o l shape -> targetsIn evalD ctx l <> [].
Proof.
  revert shape.
  induction l as [a i|a y IH s|a y IH fi|a ys IH| |y IH ys T]
    using LValue_mut with (P0 := fun ys =>
      forall w, (0 < w)%N -> WritePaths d o ys -> SeqWidth d (targetViews ys) w ->
      targetListIn evalD ctx ys <> []); intros.
  - cbn [targetsIn]. discriminate.
  - cbn [targetsIn]. destruct H as [Wp [_ [_ [base [Hy _]]]]].
    intro Hm. apply map_eq_nil in Hm. exact (IH base (conj (writeAtom_writePath _ _ _ Wp) Hy) Hm).
  - cbn [targetsIn]. destruct shape as [p|]; [|destruct H as [_ [_ F]]; contradiction].
    destruct H as [Wp [_ [[q Hy] _]]].
    intro Hm. apply map_eq_nil in Hm. exact (IH (Packed q) (conj (writeAtom_writePath _ _ _ Wp) Hy) Hm).
  - cbn [targetsIn]. destruct shape as [p|]; [|destruct H as [_ [_ F]]; contradiction].
    destruct H as [Wp [_ [w [Sw Hw]]]].
    eapply IH; [|exact Wp|exact Sw]. unfold numeric, width in Hw. injection Hw as <- _. lia.
  - cbn [targetViews SeqWidth] in H1. lia.
  - cbn [targetListIn]. destruct H0 as [Wy _]. destruct H1 as [q [n [Hy _]]].
    intro Ha. apply app_eq_nil in Ha as [Hy0 _].
    exact (IH (Packed q) (conj Wy Hy) Hy0).
Qed.

Lemma resolvePartialTarget_read_locality d evalD (W : WF d)
    (Hcompat : EvalDesignCompat d evalD)
    owner h ctx spans e1 e2
    (Hwin : forall s w1 w2,
      runWindow evalD (ne_head (design_roots evalD))
        (statementBody (runStmtPartial evalD (ne_head (design_roots evalD))
          (List.length (function_table evalD) + 32)%nat))
        (fullEnv ctx) s = Done w1 ->
      runWindow d owner (statementBody (runStmtPartial d owner h)) e1 s = Done w2 ->
      w1 = w2)
    (Ev1 : EnvValid d e1) (Ev2 : EnvValid d e2)
    (Ag : EnvAgreesOn d spans e1 e2) :
  let run := statementBody (runStmtPartial d owner h) in
  (forall l shape,
    WFTarget d (InstanceOwner owner) l shape ->
    (forall sp, In sp (indicesIn evalD ctx l) -> SpanCoveredBy spans sp) ->
    resolvePartialTarget d owner run e1 l = resolvePartialTarget d owner run e2 l) /\
  (forall ls w,
    WritePaths d (InstanceOwner owner) ls ->
    SeqWidth d (targetViews ls) w ->
    (forall sp, In sp (flat_map Access.operands (targetListIn evalD ctx ls)) -> SpanCoveredBy spans sp) ->
    resolvePartialTargets d owner run e1 ls = resolvePartialTargets d owner run e2 ls).
Proof.
  set (run := statementBody (runStmtPartial d owner h)).
  apply (LValue_all_ind
    (fun l => forall shape,
      WFTarget d (InstanceOwner owner) l shape ->
      (forall sp, In sp (indicesIn evalD ctx l) -> SpanCoveredBy spans sp) ->
      resolvePartialTarget d owner run e1 l = resolvePartialTarget d owner run e2 l)
    (fun ls => forall w,
      WritePaths d (InstanceOwner owner) ls ->
      SeqWidth d (targetViews ls) w ->
      (forall sp, In sp (flat_map Access.operands (targetListIn evalD ctx ls)) -> SpanCoveredBy spans sp) ->
      resolvePartialTargets d owner run e1 ls = resolvePartialTargets d owner run e2 ls)).
  - intros ann i shape _ _. reflexivity.
  - intros ann y IHy s shape Hwf Hcov.
    destruct Hwf as [Wp [_ [Hidx [base [Hy _]]]]].
    assert (Hty : WFTarget d (InstanceOwner owner) y base)
      by exact (conj (writeAtom_writePath _ _ _ Wp) Hy).
    assert (Hne : targetsIn evalD ctx y <> []) by exact (targetsIn_nonempty d evalD ctx _ y base Hty).
    assert (HcovY : forall sp, In sp (indicesIn evalD ctx y) -> SpanCoveredBy spans sp).
    { intros sp Hsp. apply Hcov. unfold indicesIn in Hsp |- *. cbn [targetsIn].
      apply in_flat_map in Hsp as [a [Ha Hsp]].
      apply in_flat_map. exists (selectAccessIn evalD ctx a (exprType (targetView y)) s (selectionReadsIn evalD ctx s)).
      split; [apply (in_map (fun a => selectAccessIn evalD ctx a (exprType (targetView y)) s (selectionReadsIn evalD ctx s))); exact Ha | unfold selectAccessIn; rewrite narrow_operands; apply in_or_app; now left]. }
    assert (HcovS : forall sp, In sp (selectionReadsIn evalD ctx s) -> SpanCoveredBy spans sp).
    { intros sp Hsp. apply Hcov. unfold indicesIn. cbn [targetsIn].
      destruct (targetsIn evalD ctx y) as [|a0 rest] eqn:HtyL; [contradiction|].
      apply in_flat_map. exists (selectAccessIn evalD ctx a0 (exprType (targetView y)) s (selectionReadsIn evalD ctx s)).
      split; [cbn [map]; now left | unfold selectAccessIn; rewrite narrow_operands; apply in_or_app; now right]. }
    cbn [resolvePartialTarget]. fold (resolvePartialTarget d owner run e1) (resolvePartialTarget d owner run e2).
    rewrite (IHy base Hty HcovY).
    pose proof (runWindow_read_locality d evalD W Hcompat owner h ctx spans e1 e2 Hwin Ev1 Ev2 Ag s Hidx HcovS) as Hrw.
    fold run in Hrw. rewrite Hrw.
    reflexivity.
  - intros ann y IHy fi shape Hwf Hcov.
    destruct shape as [p|]; [|destruct Hwf as [_ [_ F]]; contradiction].
    destruct Hwf as [Wp [_ [[q Hy] _]]].
    assert (HcovY : forall sp, In sp (indicesIn evalD ctx y) -> SpanCoveredBy spans sp).
    { intros sp Hsp. apply Hcov. unfold indicesIn in Hsp |- *. cbn [targetsIn].
      apply in_flat_map in Hsp as [a [Ha Hsp]].
      apply in_flat_map. exists (narrow a None [] (fun _ => locateField evalD fi)).
      split; [apply (in_map (fun a => narrow a None [] (fun _ => locateField evalD fi))); exact Ha | rewrite narrow_operands, app_nil_r; exact Hsp]. }
    cbn [resolvePartialTarget]. fold (resolvePartialTarget d owner run e1) (resolvePartialTarget d owner run e2).
    rewrite (IHy (Packed q) (conj (writeAtom_writePath _ _ _ Wp) Hy) HcovY). reflexivity.
  - intros ann ys IHys shape Hwf Hcov.
    destruct shape as [p|]; [|destruct Hwf as [_ [_ F]]; contradiction].
    destruct Hwf as [Wp [_ [w [Sw _]]]].
    cbn [resolvePartialTarget]. fold (resolvePartialTargets d owner run e1) (resolvePartialTargets d owner run e2).
    rewrite (IHys w Wp Sw Hcov). reflexivity.
  - intros w _ _ _. reflexivity.
  - intros y IHy rest IHrest w [Wy Wrest] [q [n [Hy [Hrest _]]]] Hcov.
    cbn [targetListIn] in Hcov. rewrite flat_map_app in Hcov.
    cbn [resolvePartialTargets].
    fold (resolvePartialTarget d owner run e1) (resolvePartialTarget d owner run e2)
      (resolvePartialTargets d owner run e1) (resolvePartialTargets d owner run e2).
    rewrite (IHy (Packed q) (conj Wy Hy) (fun sp Hsp => Hcov sp (in_or_app _ _ _ (or_introl Hsp)))).
    rewrite (IHrest n Wrest Hrest (fun sp Hsp => Hcov sp (in_or_app _ _ _ (or_intror Hsp)))).
    reflexivity.
Qed.

(* ReadAddress read locality for CompoundRhs and SIncDec *)

Lemma readAddressPartial_read_locality d evalD (W : WF d)
    (Hcompat : EvalDesignCompat d evalD)
    owner h ctx spans e1 e2
    (Hwin : forall s w1 w2,
      runWindow evalD (ne_head (design_roots evalD))
        (statementBody (runStmtPartial evalD (ne_head (design_roots evalD))
          (List.length (function_table evalD) + 32)%nat))
        (fullEnv ctx) s = Done w1 ->
      runWindow d owner (statementBody (runStmtPartial d owner h)) e1 s = Done w2 ->
      w1 = w2)
    (Ev1 : EnvValid d e1) (Ev2 : EnvValid d e2)
    (Ag : EnvAgreesOn d spans e1 e2) :
  let run := statementBody (runStmtPartial d owner h) in
  (forall l shape addr Q,
    WFTarget d (InstanceOwner owner) l shape ->
    resolvePartialTarget d owner run e1 l = Done addr ->
    (exists b0, Q b0 /\ (b0 < sizeOf shape)%N) ->
    FocusCoveredBy spans (accessIn evalD ctx (targetView l)) Q ->
    PartialResultAgrees Q (readAddressPartial e1 addr) (readAddressPartial e2 addr)) /\
  (forall ls w addrs,
    WritePaths d (InstanceOwner owner) ls ->
    SeqWidth d (targetViews ls) w ->
    resolvePartialTargets d owner run e1 ls = Done addrs ->
    (forall sp, In sp (argumentReadsIn evalD ctx (targetViews ls)) -> SpanCoveredBy spans sp) ->
    readAddressesPartial e1 addrs = readAddressesPartial e2 addrs).
Proof.
  set (run := statementBody (runStmtPartial d owner h)).
  apply (LValue_all_ind
    (fun l => forall shape addr Q,
      WFTarget d (InstanceOwner owner) l shape ->
      resolvePartialTarget d owner run e1 l = Done addr ->
      (exists b0, Q b0 /\ (b0 < sizeOf shape)%N) ->
      FocusCoveredBy spans (accessIn evalD ctx (targetView l)) Q ->
      PartialResultAgrees Q (readAddressPartial e1 addr) (readAddressPartial e2 addr))
    (fun ls => forall w addrs,
      WritePaths d (InstanceOwner owner) ls ->
      SeqWidth d (targetViews ls) w ->
      resolvePartialTargets d owner run e1 ls = Done addrs ->
      (forall sp, In sp (argumentReadsIn evalD ctx (targetViews ls)) -> SpanCoveredBy spans sp) ->
      readAddressesPartial e1 addrs = readAddressesPartial e2 addrs)).
  - (* LSymbol *)
    intros ann i shape addr Q Hwf Hres [b0 [Qb0 Hb0]] [_ Hbase].
    pose proof (target_shape d owner run e1 _ _ shape addr (proj1 (proj1 W)) Hwf Hres) as Hsh.
    cbn [resolvePartialTarget] in Hres.
    apply next_done in Hres as [l0 [Hl0 Hres]]. apply require_done in Hl0.
    apply next_done in Hres as [k [Hdest [= <-]]].
    cbn [addressLayout] in Hsh. subst l0.
    apply destination_exact in Hdest as [decl [Td [_ [_ Sk]]]].
    destruct Hwf as [_ [Hat [decl0 [InSym AtSym]]]].
    pose proof (proj2 (lookup_spec symbol_id_eq_dec (symbol_table d) i decl0
      (proj1 (proj2 (proj2 (proj1 W))))) InSym) as Td0.
    assert (decl0 = decl) by congruence. subst decl0.
    pose proof (shape_complete d (symbol_type decl) shape W AtSym) as ShSym.
    pose proof (shape_complete d (result_type ann) shape W Hat) as ShAnn.
    cbn [targetView accessIn baseSpan frozen] in Hbase.
    rewrite (evalCompat_whole d evalD Hcompat i (result_type ann)) in Hbase.
    cbn [readAddressPartial addressLayout].
    destruct k as [sym|sym].
    + pose proof (slotOf_instance_slot owner i decl sym Sk) as ->.
      assert (Hin0 : LaneInSpans spans i b0).
      { specialize (Hbase b0 Qb0). unfold whole, bitsIn in Hbase.
        cbn [storage low high] in Hbase. rewrite ShAnn, N.add_0_l in Hbase.
        exact (Hbase Hb0). }
      destruct (proj2 Ag i b0 Hin0) as [Hdom _].
      unfold partialLookup, fetch.
      destruct (lookup (partialData e1) (InstanceSlot i)) as [v1|] eqn:L1;
      destruct (lookup (partialData e2) (InstanceSlot i)) as [v2|] eqn:L2;
        cbn [option_map next PartialResultAgrees]; try reflexivity.
      * destruct Ev1 as [_ [Wt1 _]]. destruct Ev2 as [_ [Wt2 _]].
        pose proof (Wt1 (InstanceSlot i) v1 decl shape L1 Td ShSym) as C1.
        pose proof (Wt2 (InstanceSlot i) v2 decl shape L2 Td ShSym) as C2.
        unfold checked. cbn [partialPayload]. rewrite C1, C2. cbn [next PartialResultAgrees].
        split; [exact (sameShape_of_conforms shape v1 v2 C1 C2)|].
        intros bit Bit Hq. cbn [partialPayload knownMask] in Bit |- *.
        rewrite (valueWidth_conforms shape v1 C1) in Bit.
        assert (Hinb : LaneInSpans spans i bit).
        { specialize (Hbase bit Hq). unfold whole, bitsIn in Hbase.
          cbn [storage low high] in Hbase. rewrite ShAnn, N.add_0_l in Hbase.
          exact (Hbase Bit). }
        exact (proj2 (proj2 Ag i bit Hinb) v1 v2 L1 L2).
      * exfalso. pose proof (proj2 Hdom eq_refl). congruence.
      * exfalso. pose proof (proj1 Hdom eq_refl). congruence.
    + destruct (proj1 Ag sym) as [EqL EqM].
      unfold partialLookup, fetch. rewrite EqL, EqM. apply partialResultAgrees_refl.
  - (* LSelect *)
    intros ann y IHy s shape addr Q Hwf Hres [b0 [Qb0 Hb0]] Hcov.
    pose proof (target_shape d owner run e1 _ _ shape addr (proj1 (proj1 W)) Hwf Hres) as Hsh.
    destruct Hwf as [Wp [HatOut [Hidx [base [HyBase HselOk]]]]].
    assert (Hty : WFTarget d (InstanceOwner owner) y base)
      by exact (conj (writeAtom_writePath _ _ _ Wp) HyBase).
    assert (HatBase : AtLayout d (targetType y) base) by exact (target_type_layout d _ y base Hty).
    pose proof (shape_complete d (targetType y) base W HatBase) as ShBase.
    cbn [resolvePartialTarget] in Hres.
    apply next_done in Hres as [l0 [_ Hres]].
    apply next_done in Hres as [b [Hb Hres]].
    apply next_done in Hres as [w [Hw Hres]].
    apply next_done in Hres as [u [Hloc [= <-]]].
    cbn [addressLayout] in Hsh. subst l0.
    pose proof (target_shape d owner run e1 _ y base b (proj1 (proj1 W)) Hty Hb) as HbSh.
    rewrite HbSh in Hloc.
    cbn [targetView accessIn] in Hcov. destruct Hcov as [Hops Hbase].
    unfold selectAccessIn in Hops, Hbase. cbv zeta in Hbase. rewrite narrow_operands in Hops.
    assert (HopsY : forall sp, In sp (Access.operands (accessIn evalD ctx (targetView y))) -> SpanCoveredBy spans sp)
      by (intros sp Hsp; exact (Hops sp (in_or_app _ _ _ (or_introl Hsp)))).
    cbn [readAddressPartial addressLayout].
    fold (readAddressPartial e1) (readAddressPartial e2).
    destruct (accessIn evalD ctx (targetView y)) as [[spy|] fry opsy] eqn:Hay.
    + cbn [Access.operands] in HopsY.
      destruct fry eqn:Hfry.
      * cbn [narrow baseSpan frozen] in Hbase.
        pose proof (Hbase (ex_intro _ b0 Qb0)) as HcovSpy.
        assert (HcovY : FocusCoveredBy spans (Focus (Some spy) true opsy) (fun _ => True))
          by (split; [exact HopsY | cbn [baseSpan frozen]; intros _; exact HcovSpy]).
        pose proof (IHy base b (fun _ => True) Hty Hb
          (ex_intro _ 0%N (conj I (sizeOf_positive base))) HcovY) as HyAg.
        destruct (readAddressPartial e1 b) as [p1| | | |];
        destruct (readAddressPartial e2 b) as [p2| | | |];
          cbn [PartialResultAgrees next] in HyAg |- *; try discriminate; try reflexivity.
        apply partialResultAgrees_checked.
        pose proof (partialProject_agrees_all p1 p2 u HyAg) as Hproj.
        destruct (partialProject p1 u), (partialProject p2 u);
          cbn [PartialResultAgrees] in Hproj |- *; try discriminate; try exact Hproj.
        eapply partialValueAgreesOn_weaken; [intros; exact I | exact Hproj].
      * rewrite (evalCompat_shapeOf d evalD Hcompat) in Hbase.
        change (exprType (targetView y)) with (targetType y) in Hbase.
        rewrite ShBase in Hbase.
        unfold narrow in Hbase. cbn [baseSpan frozen require next] in Hbase.
        match goal with
        | |- ?G => assert (Hfallback : SpanCoveredBy spans spy -> G)
        end.
        { intro HcovSpy.
          assert (HcovY : FocusCoveredBy spans (Focus (Some spy) false opsy) (fun _ => True)) by
            (split; [exact HopsY | cbn [baseSpan frozen]; intros b1 _ Hlt; apply HcovSpy; lia]).
          pose proof (IHy base b (fun _ => True) Hty Hb
            (ex_intro _ 0%N (conj I (sizeOf_positive base))) HcovY) as HyAg.
          destruct (readAddressPartial e1 b) as [p1| | | |];
          destruct (readAddressPartial e2 b) as [p2| | | |];
            cbn [PartialResultAgrees next] in HyAg |- *; try discriminate; try reflexivity.
          apply partialResultAgrees_checked.
          pose proof (partialProject_agrees_all p1 p2 u HyAg) as Hproj.
          destruct (partialProject p1 u), (partialProject p2 u);
            cbn [PartialResultAgrees] in Hproj |- *; try discriminate; try exact Hproj.
          eapply partialValueAgreesOn_weaken; [intros; exact I | exact Hproj]. }
        destruct (runWindow evalD (ne_head (design_roots evalD))
          (statementBody (runStmtPartial evalD (ne_head (design_roots evalD))
            (List.length (function_table evalD) + 32)%nat))
          (fullEnv ctx) s) as [w_plan| | | |] eqn:Hwp;
          cbn [next] in Hbase.
        2-5: cbn [baseSpan frozen] in Hbase; exact (Hfallback (Hbase (ex_intro _ b0 Qb0))).
        rewrite (evalCompat_locate d evalD Hcompat) in Hbase.
        change (exprType (targetView y)) with (targetType y) in Hbase.
        destruct (locate d (targetType y) base w_plan) as [u_plan| | | |] eqn:Hlocp.
        2-5: cbn [baseSpan frozen] in Hbase; exact (Hfallback (Hbase (ex_intro _ b0 Qb0))).
        pose proof (Hwin s w_plan w Hwp Hw) as <-.
        assert (HuEq : u_plan = u) by congruence. subst u_plan.
        destruct (select_bounds_fits d (targetType y) base s shape _ _ _ w_plan u W HatBase HselOk Hw Hloc)
          as [Hfit [off [len [Hseg [HlenOut HlenBase]]]]].
        assert (Hnarrow_cov : forall b1, Q b1 -> (b1 < len)%N ->
          LaneInSpans spans (storage spy) (low spy + off + b1)).
        { intros b1 Hb1 Hblt.
          destruct u as [i n|j|j n], base as [q|r el]; cbn [SegmentOffset] in Hseg;
            try discriminate; injection Hseg as <- <-;
            cbn [baseSpan frozen storage low high] in Hbase;
            apply (Hbase b1 Hb1); lia. }
        set (Qy := fun b1 : N => (off <= b1)%N /\ (b1 - off < len)%N /\ Q (b1 - off)%N).
        assert (Hqy_inh : exists b', Qy b' /\ (b' < sizeOf base)%N).
        { exists (off + b0)%N. unfold Qy.
          replace (off + b0 - off)%N with b0 by lia. repeat split; try exact Qb0; lia. }
        assert (HcovY : FocusCoveredBy spans (Focus (Some spy) false opsy) Qy).
        { split; [exact HopsY|]. cbn [baseSpan frozen].
          intros b1 [Hge [Hlt Hq]] _.
          replace (low spy + b1)%N with (low spy + off + (b1 - off))%N by lia.
          exact (Hnarrow_cov (b1 - off)%N Hq Hlt). }
        pose proof (IHy base b Qy Hty Hb Hqy_inh HcovY) as HyAg.
        destruct (readAddressPartial e1 b) as [p1| | | |] eqn:Er1;
        destruct (readAddressPartial e2 b) as [p2| | | |] eqn:Er2;
          cbn [PartialResultAgrees next] in HyAg |- *; try discriminate; try reflexivity.
        apply partialResultAgrees_checked.
        pose proof (readAddressPartial_conforms e1 b p1 Er1) as Cp1.
        rewrite HbSh in Cp1.
        exact (partialProject_agrees_segment base shape p1 p2 u off len Q Cp1 Hfit Hseg HyAg).
    + cbn [Access.operands] in HopsY.
      assert (HcovY : FocusCoveredBy spans (Focus None fry opsy) (fun _ => True))
        by (split; [exact HopsY | exact I]).
      pose proof (IHy base b (fun _ => True) Hty Hb
        (ex_intro _ 0%N (conj I (sizeOf_positive base))) HcovY) as HyAg.
      destruct (readAddressPartial e1 b) as [p1| | | |];
      destruct (readAddressPartial e2 b) as [p2| | | |];
        cbn [PartialResultAgrees next] in HyAg |- *; try discriminate; try reflexivity.
      apply partialResultAgrees_checked.
      pose proof (partialProject_agrees_all p1 p2 u HyAg) as Hproj.
      destruct (partialProject p1 u), (partialProject p2 u);
        cbn [PartialResultAgrees] in Hproj |- *; try discriminate; try exact Hproj.
      eapply partialValueAgreesOn_weaken; [intros; exact I | exact Hproj].
  - (* LMember *)
    intros ann y IHy fi shape addr Q Hwf Hres [b0 [Qb0 Hb0]] Hcov.
    pose proof (target_shape d owner run e1 _ _ shape addr (proj1 (proj1 W)) Hwf Hres) as Hsh.
    destruct shape as [p|]; [|destruct Hwf as [_ [_ F]]; contradiction].
    destruct Hwf as [Wp [_ [[q HyBase] Hmem]]].
    assert (Hty : WFTarget d (InstanceOwner owner) y (Packed q))
      by exact (conj (writeAtom_writePath _ _ _ Wp) HyBase).
    assert (HatBase : AtLayout d (targetType y) (Packed q)) by exact (target_type_layout d _ y _ Hty).
    cbn [resolvePartialTarget] in Hres.
    apply next_done in Hres as [l0 [_ Hres]].
    apply next_done in Hres as [b [Hb Hres]].
    apply next_done in Hres as [u [Hlf [= <-]]].
    cbn [addressLayout] in Hsh. subst l0.
    pose proof (target_shape d owner run e1 _ y (Packed q) b (proj1 (proj1 W)) Hty Hb) as HbSh.
    cbn [targetView accessIn] in Hcov. destruct Hcov as [Hops Hbase].
    rewrite narrow_operands, app_nil_r in Hops.
    cbn [readAddressPartial addressLayout].
    fold (readAddressPartial e1) (readAddressPartial e2).
    destruct (accessIn evalD ctx (targetView y)) as [[spy|] fry opsy] eqn:Hay.
    + cbn [Access.operands] in Hops.
      destruct fry eqn:Hfry.
      * cbn [narrow baseSpan frozen] in Hbase.
        pose proof (Hbase (ex_intro _ b0 Qb0)) as HcovSpy.
        assert (HcovY : FocusCoveredBy spans (Focus (Some spy) true opsy) (fun _ => True))
          by (split; [exact Hops | cbn [baseSpan frozen]; intros _; exact HcovSpy]).
        pose proof (IHy (Packed q) b (fun _ => True) Hty Hb
          (ex_intro _ 0%N (conj I (sizeOf_positive (Packed q)))) HcovY) as HyAg.
        destruct (readAddressPartial e1 b) as [p1| | | |];
        destruct (readAddressPartial e2 b) as [p2| | | |];
          cbn [PartialResultAgrees next] in HyAg |- *; try discriminate; try reflexivity.
        apply partialResultAgrees_checked.
        pose proof (partialProject_agrees_all p1 p2 u HyAg) as Hproj.
        destruct (partialProject p1 u), (partialProject p2 u);
          cbn [PartialResultAgrees] in Hproj |- *; try discriminate; try exact Hproj.
        eapply partialValueAgreesOn_weaken; [intros; exact I | exact Hproj].
      * destruct (member_bounds_fits d (targetType y) q fi p u W HatBase Hmem Hlf)
          as [Hfit [off [len [Hseg [HlenOut HlenBase]]]]].
        destruct (locateField_shape d fi u Hlf) as [offZ [n ->]].
        cbn [SegmentOffset] in Hseg. injection Hseg as <- <-.
        unfold narrow in Hbase. rewrite (evalCompat_locateField d evalD Hcompat), Hlf in Hbase.
        cbn [baseSpan frozen storage low high] in Hbase.
        set (Qy := fun b1 : N => (Z.to_N offZ <= b1)%N /\ (b1 - Z.to_N offZ < N.pos n)%N /\ Q (b1 - Z.to_N offZ)%N).
        assert (Hqy_inh : exists b', Qy b' /\ (b' < sizeOf (Packed q))%N).
        { exists (Z.to_N offZ + b0)%N. unfold Qy.
          replace (Z.to_N offZ + b0 - Z.to_N offZ)%N with b0 by lia. repeat split; try exact Qb0; lia. }
        assert (HcovY : FocusCoveredBy spans (Focus (Some spy) false opsy) Qy).
        { split; [exact Hops|]. cbn [baseSpan frozen].
          intros b1 [Hge [Hlt Hq]] _.
          replace (low spy + b1)%N with (low spy + Z.to_N offZ + (b1 - Z.to_N offZ))%N by lia.
          apply (Hbase (b1 - Z.to_N offZ)%N Hq). lia. }
        pose proof (IHy (Packed q) b Qy Hty Hb Hqy_inh HcovY) as HyAg.
        destruct (readAddressPartial e1 b) as [p1| | | |] eqn:Er1;
        destruct (readAddressPartial e2 b) as [p2| | | |] eqn:Er2;
          cbn [PartialResultAgrees next] in HyAg |- *; try discriminate; try reflexivity.
        apply partialResultAgrees_checked.
        pose proof (readAddressPartial_conforms e1 b p1 Er1) as Cp1.
        rewrite HbSh in Cp1.
        exact (partialProject_agrees_segment (Packed q) (Packed p) p1 p2 (Lanes offZ n) (Z.to_N offZ) (N.pos n) Q Cp1 Hfit eq_refl HyAg).
    + cbn [Access.operands] in Hops.
      assert (HcovY : FocusCoveredBy spans (Focus None fry opsy) (fun _ => True))
        by (split; [exact Hops | exact I]).
      pose proof (IHy (Packed q) b (fun _ => True) Hty Hb
        (ex_intro _ 0%N (conj I (sizeOf_positive (Packed q)))) HcovY) as HyAg.
      destruct (readAddressPartial e1 b) as [p1| | | |];
      destruct (readAddressPartial e2 b) as [p2| | | |];
        cbn [PartialResultAgrees next] in HyAg |- *; try discriminate; try reflexivity.
      apply partialResultAgrees_checked.
      pose proof (partialProject_agrees_all p1 p2 u HyAg) as Hproj.
      destruct (partialProject p1 u), (partialProject p2 u);
        cbn [PartialResultAgrees] in Hproj |- *; try discriminate; try exact Hproj.
      eapply partialValueAgreesOn_weaken; [intros; exact I | exact Hproj].
  - (* LConcat *)
    intros ann ys IHys shape addr Q Hwf Hres _ [Hops _].
    destruct shape as [p|]; [|destruct Hwf as [_ [_ F]]; contradiction].
    destruct Hwf as [Wp [_ [w [Sw _]]]].
    cbn [resolvePartialTarget] in Hres.
    apply next_done in Hres as [l0 [_ Hres]].
    apply next_done in Hres as [bs [Hbs [= <-]]].
    cbn [targetView accessIn Access.operands] in Hops.
    cbn [readAddressPartial addressLayout].
    fold (readAddressesPartial e1) (readAddressesPartial e2).
    rewrite (IHys w bs Wp Sw Hbs Hops). apply partialResultAgrees_refl.
  - (* LNil *)
    intros w addrs _ _ Hres _. cbn [resolvePartialTargets] in Hres.
    injection Hres as <-. reflexivity.
  - (* LCons *)
    intros y IHy rest IHrest w addrs [Wy Wrest] [q [n [Hy [Hrest _]]]] Hres Hcov.
    cbn [resolvePartialTargets] in Hres.
    apply next_done in Hres as [a [Ha Hres]].
    apply next_done in Hres as [tail [Htail [= <-]]].
    cbn [targetViews argumentReadsIn] in Hcov.
    assert (HcovY : forall sp, In sp (values (accessIn evalD ctx (targetView y))) -> SpanCoveredBy spans sp)
      by (intros sp Hsp; exact (Hcov sp (in_or_app _ _ _ (or_introl Hsp)))).
    assert (HcovR : forall sp, In sp (argumentReadsIn evalD ctx (targetViews rest)) -> SpanCoveredBy spans sp)
      by (intros sp Hsp; exact (Hcov sp (in_or_app _ _ _ (or_intror Hsp)))).
    pose proof (IHy (Packed q) a (fun _ => True) (conj Wy Hy) Ha
      (ex_intro _ 0%N (conj I (sizeOf_positive (Packed q))))
      (focusCoveredBy_of_values spans _ _ HcovY)) as HyAg.
    assert (Hdy : next (readAddressPartial e1 a) demand = next (readAddressPartial e2 a) demand)
      by exact (partialResultAgrees_demand _ _ HyAg).
    cbn [readAddressesPartial]. fold (readAddressesPartial e1) (readAddressesPartial e2).
    destruct (readAddressPartial e1 a) as [p1| | | |];
    destruct (readAddressPartial e2 a) as [p2| | | |];
      cbn [PartialResultAgrees next] in HyAg, Hdy |- *; try discriminate; try reflexivity.
    rewrite Hdy. destruct (demand p2) as [v| | | |]; cbn [next]; try reflexivity.
    rewrite (IHrest n tail Wrest Hrest Htail HcovR). reflexivity.
Qed.

Lemma readAddress_read_locality d evalD (W : WF d)
    (Hcompat : EvalDesignCompat d evalD)
    owner h ctx spans e1 e2
    (Hwin : forall s w1 w2,
      runWindow evalD (ne_head (design_roots evalD))
        (statementBody (runStmtPartial evalD (ne_head (design_roots evalD))
          (List.length (function_table evalD) + 32)%nat))
        (fullEnv ctx) s = Done w1 ->
      runWindow d owner (statementBody (runStmtPartial d owner h)) e1 s = Done w2 ->
      w1 = w2)
    (Ev1 : EnvValid d e1) (Ev2 : EnvValid d e2)
    (Ag : EnvAgreesOn d spans e1 e2)
    l shape addr :
  WFTarget d (InstanceOwner owner) l shape ->
  resolvePartialTarget d owner (statementBody (runStmtPartial d owner h)) e1 l = Done addr ->
  (forall sp, In sp (readsIn evalD ctx (targetView l)) -> SpanCoveredBy spans sp) ->
  readAddress e1 addr = readAddress e2 addr.
Proof.
  intros Hwf Hres Hcov. unfold readAddress.
  apply partialResultAgrees_demand.
  eapply (proj1 (readAddressPartial_read_locality d evalD W Hcompat owner h ctx spans e1 e2 Hwin Ev1 Ev2 Ag));
    [exact Hwf | exact Hres | exists 0%N; exact (conj I (sizeOf_positive shape))|].
  apply focusCoveredBy_of_values. exact Hcov.
Qed.

(* Compound RHS & CapturePartialWrite read locality *)

Lemma capturedView_readsIn_incl evalD ctx ann old x sp :
  In sp (readsIn evalD ctx old) ->
  In sp (readsIn evalD ctx (capturedView ann old x)).
Proof.
  induction x; cbn [capturedView conversionView readsIn accessIn values baseSpan Access.operands];
    [auto | exact IHx].
Qed.

Lemma compoundView_old_readsIn_incl evalD ctx ann old c sp :
  In sp (readsIn evalD ctx old) ->
  In sp (readsIn evalD ctx (compoundView ann old c)).
Proof.
  induction c; cbn [compoundView conversionView readsIn accessIn values baseSpan Access.operands].
  - intro H. apply in_or_app. left. apply capturedView_readsIn_incl. exact H.
  - exact IHc.
Qed.

Lemma runCompound_read_locality d evalD (W : WF d)
    (Hcompat : EvalDesignCompat d evalD)
    owner h ctx spans e1 e2
    (Hwin : forall s w1 w2,
      runWindow evalD (ne_head (design_roots evalD))
        (statementBody (runStmtPartial evalD (ne_head (design_roots evalD))
          (List.length (function_table evalD) + 32)%nat))
        (fullEnv ctx) s = Done w1 ->
      runWindow d owner (statementBody (runStmtPartial d owner h)) e1 s = Done w2 ->
      w1 = w2)
    (Ev1 : EnvValid d e1) (Ev2 : EnvValid d e2)
    (Ag : EnvAgreesOn d spans e1 e2)
    ann oldE oldV c l :
  WFExpr d (compoundView ann oldE c) l ->
  (forall sp, In sp (readsIn evalD ctx (compoundView ann oldE c)) -> SpanCoveredBy spans sp) ->
  runCompound d owner (statementBody (runStmtPartial d owner h)) e1 oldV c =
  runCompound d owner (statementBody (runStmtPartial d owner h)) e2 oldV c.
Proof.
  revert l. induction c as [ann0 op x y | cv inner IH]; intros l Hwf Hcov;
    cbn [compoundView conversionView WFExpr readsIn accessIn values baseSpan Access.operands] in Hwf, Hcov;
    cbn [runCompound].
  - destruct l as [p|]; [|destruct Hwf as [_ F]; contradiction].
    destruct Hwf as [_ [q [r [_ [Hy _]]]]].
    assert (HcovY : forall sp, In sp (readsIn evalD ctx y) -> SpanCoveredBy spans sp)
      by (intros sp Hsp; exact (Hcov sp (in_or_app _ _ _ (or_intror Hsp)))).
    rewrite (evalDemand_read_locality d evalD W Hcompat owner h ctx spans e1 e2 Hwin Ev1 Ev2 Ag y (Packed r) Hy HcovY).
    reflexivity.
  - destruct l as [p|]; [|destruct Hwf as [_ F]; contradiction].
    destruct Hwf as [_ [_ [_ [_ [q Hinner]]]]].
    unfold castResult. rewrite (IH (Packed q) Hinner Hcov). reflexivity.
Qed.

Lemma capturePartialWrite_read_locality d evalD (W : WF d)
    (Hcompat : EvalDesignCompat d evalD)
    owner h ctx spans e1 e2
    (Hwin : forall s w1 w2,
      runWindow evalD (ne_head (design_roots evalD))
        (statementBody (runStmtPartial evalD (ne_head (design_roots evalD))
          (List.length (function_table evalD) + 32)%nat))
        (fullEnv ctx) s = Done w1 ->
      runWindow d owner (statementBody (runStmtPartial d owner h)) e1 s = Done w2 ->
      w1 = w2)
    (Ev1 : EnvValid d e1) (Ev2 : EnvValid d e2)
    (Ag : EnvAgreesOn d spans e1 e2)
    stmt scope :
  WFStmt d (InstanceOwner owner) scope stmt ->
  (forall site, In site (sites stmt) ->
    forall sp, In sp (contextSiteReads evalD site ctx) -> SpanCoveredBy spans sp) ->
  capturePartialWrite d owner (statementBody (runStmtPartial d owner h)) e1 stmt =
  capturePartialWrite d owner (statementBody (runStmtPartial d owner h)) e2 stmt.
Proof.
  intros Hwf Hsites.
  destruct stmt as [| | |a|ann tgt op form cv| | | | | |];
    cbn [capturePartialWrite]; try reflexivity.
  - cbn [WFStmt] in Hwf. destruct Hwf as [_ [_ [l [Htgt Hrhs]]]].
    assert (Hidx : forall sp, In sp (indicesIn evalD ctx (assignment_target a)) -> SpanCoveredBy spans sp)
      by (apply (Hsites (Store (assignment_kind a) (assignment_target a))); now left).
    assert (Hobs : forall sp, In sp (readsIn evalD ctx (rhsView a)) -> SpanCoveredBy spans sp)
      by (apply (Hsites (Observe (rhsView a))); right; now left).
    rewrite (proj1 (resolvePartialTarget_read_locality d evalD W Hcompat owner h ctx spans e1 e2 Hwin Ev1 Ev2 Ag)
      (assignment_target a) l Htgt Hidx).
    destruct (resolvePartialTarget d owner _ e2 (assignment_target a)) as [addr| | | |] eqn:Hres2;
      cbn [next]; try reflexivity.
    assert (Hres1 : resolvePartialTarget d owner (statementBody (runStmtPartial d owner h)) e1 (assignment_target a) = Done addr).
    { rewrite (proj1 (resolvePartialTarget_read_locality d evalD W Hcompat owner h ctx spans e1 e2 Hwin Ev1 Ev2 Ag)
        (assignment_target a) l Htgt Hidx). exact Hres2. }
    unfold runRhs, rhsView in Hrhs, Hobs |- *.
    destruct (assignment_rhs a) as [x|c].
    + rewrite (evalDemand_read_locality d evalD W Hcompat owner h ctx spans e1 e2 Hwin Ev1 Ev2 Ag x l Hrhs Hobs).
      reflexivity.
    + assert (Hold : forall sp, In sp (readsIn evalD ctx (targetView (assignment_target a))) -> SpanCoveredBy spans sp)
        by (intros sp Hsp; apply Hobs, compoundView_old_readsIn_incl; exact Hsp).
      rewrite (readAddress_read_locality d evalD W Hcompat owner h ctx spans e1 e2 Hwin Ev1 Ev2 Ag
        (assignment_target a) l addr Htgt Hres1 Hold).
      rewrite (runCompound_read_locality d evalD W Hcompat owner h ctx spans e1 e2 Hwin Ev1 Ev2 Ag
        (assignment_ann a) (targetView (assignment_target a)) (readAddress e2 addr) c l Hrhs Hobs).
      reflexivity.
  - cbn [WFStmt] in Hwf. destruct Hwf as [_ [_ [_ [_ [_ [_ [l [Htgt Htv]]]]]]]].
    assert (Hidx : forall sp, In sp (indicesIn evalD ctx tgt) -> SpanCoveredBy spans sp)
      by (apply (Hsites (Store Blocking tgt)); now left).
    assert (Hobs : forall sp, In sp (readsIn evalD ctx (targetView tgt)) -> SpanCoveredBy spans sp)
      by (apply (Hsites (Observe (targetView tgt))); right; now left).
    rewrite (proj1 (resolvePartialTarget_read_locality d evalD W Hcompat owner h ctx spans e1 e2 Hwin Ev1 Ev2 Ag)
      tgt l Htgt Hidx).
    destruct (resolvePartialTarget d owner _ e2 tgt) as [addr| | | |] eqn:Hres2;
      cbn [next]; try reflexivity.
    assert (Hres1 : resolvePartialTarget d owner (statementBody (runStmtPartial d owner h)) e1 tgt = Done addr).
    { rewrite (proj1 (resolvePartialTarget_read_locality d evalD W Hcompat owner h ctx spans e1 e2 Hwin Ev1 Ev2 Ag)
        tgt l Htgt Hidx). exact Hres2. }
    unfold runUpdate.
    rewrite (readAddress_read_locality d evalD W Hcompat owner h ctx spans e1 e2 Hwin Ev1 Ev2 Ag
      tgt l addr Htgt Hres1 Hobs).
    reflexivity.
Qed.

(* Choice / Control read locality *)

Definition TestWF (d : TypedDesign) (t : Test) : Prop :=
  match t with
  | Guard x => Integral d x
  | Labels ls => Forall (fun l => match l with ValueLabel x => Integral d x | MaskLabel _ => True end) (items ls)
  end.

Lemma alternatives_testWF d o k s :
  WFStmt d o k s -> Forall (fun ts => TestWF d (fst ts)) (fst (alternatives s)).
Proof.
  revert s. fix IH 1. intros s Hwf.
  destruct s as [| | | | |a [| | |] x yes no| | | | |]; try apply Forall_nil.
  cbn [WFStmt] in Hwf. destruct Hwf as [Hx [_ Hno]].
  cbn [alternatives prependTest fst]. constructor; [exact Hx|].
  destruct no as [z|]; [exact (IH z Hno) | apply Forall_nil].
Qed.

Lemma branches_testWF d o k x yes no :
  Integral d x ->
  (match no with None => True | Some z => WFStmt d o k z end) ->
  Forall (fun ts => TestWF d (fst ts)) (fst (branches x yes no)).
Proof.
  intros Hx Hno. unfold branches, prependTest. cbn [fst].
  constructor; [exact Hx|].
  destruct no as [z|]; [exact (alternatives_testWF d o k z Hno) | apply Forall_nil].
Qed.

Lemma cases_testWF d mode p arms :
  WFLabels d mode p arms ->
  Forall (fun ts => TestWF d (fst ts)) (fst (cases arms)).
Proof.
  induction arms as [|a ls body tail IH|a body tail IH]; cbn [WFLabels cases fst]; intro H.
  - constructor.
  - destruct H as [Hls Htl]. constructor; [|exact (IH Htl)].
    cbn [TestWF]. eapply Forall_impl; [|exact Hls].
    intros [x|m] Hl; [|exact I].
    destruct mode; cbn [WFLabel] in Hl; [destruct Hl as [q [Hq _]]; exists q; exact Hq | contradiction].
  - exact (IH H).
Qed.

Definition PlannedReadsCovered (d : TypedDesign) (owner : InstanceId)
    (spans : list Span) (site : Site) (actual : PartialEnv) : Prop :=
  exists ctx,
    PartialContextExtends ctx actual /\
    forall sp, In sp (contextSiteReads (footprintDesign d owner) site ctx) ->
      SpanCoveredBy spans sp.

Lemma choosePartial_read_locality d (W : WF d) owner h spans e1 e2 sel q xs fb found :
  EnvValid d e1 -> EnvValid d e2 -> EnvAgreesOn d spans e1 e2 ->
  Forall (fun ts => TestWF d (fst ts)) xs ->
  Forall (fun ts => forall site, In site (TestSites (fst ts)) ->
    PlannedReadsCovered d owner spans site e1) xs ->
  choosePartial d owner (statementBody (runStmtPartial d owner h)) e1 sel q xs fb found =
  choosePartial d owner (statementBody (runStmtPartial d owner h)) e2 sel q xs fb found.
Proof.
  intros Ev1 Ev2 Ag Hwf Hcov. revert found.
  induction xs as [|[t s] rest IH]; intro found; cbn [choosePartial]; [reflexivity|].
  inversion Hwf as [|? ? Htwf Hrwf]; subst.
  inversion Hcov as [|? ? Htcov Hrcov]; subst.
  cbn [fst] in Htwf, Htcov.
  assert (Htest : runTest d owner (statementBody (runStmtPartial d owner h)) e1 sel t =
                  runTest d owner (statementBody (runStmtPartial d owner h)) e2 sel t).
  { destruct sel as [[mode a]|], t as [x|ls]; cbn [runTest]; try reflexivity.
    - cbn [TestWF] in Htwf. cbn [TestSites] in Htcov.
      clear IH Hwf Hcov Hrwf Hrcov.
      induction (items ls) as [|lbl tail IHl]; cbn [runItem]; [reflexivity|].
      inversion Htwf as [|? ? Hlwf Htlwf]; subst.
      assert (Hlbl : runLabel d owner (statementBody (runStmtPartial d owner h)) e1 mode a lbl =
                     runLabel d owner (statementBody (runStmtPartial d owner h)) e2 mode a lbl).
      { destruct mode, lbl as [x|m]; cbn [runLabel]; try reflexivity.
        destruct Hlwf as [p Hp].
        destruct (Htcov (Observe x) ltac:(cbn [flat_map]; now left)) as [ctx [Ext Hsp]].
        rewrite (evalDemand_read_locality d (footprintDesign d owner) W (evalCompat_fp d owner)
          owner h ctx spans e1 e2 (win_agrees_contextual d owner h ctx e1 Ext) Ev1 Ev2 Ag
          x (Packed p) Hp Hsp).
        reflexivity. }
      rewrite Hlbl.
      destruct (runLabel d owner _ e2 mode a lbl) as [hit| | | |]; cbn [next]; try reflexivity.
      destruct hit; [reflexivity|].
      apply IHl; [exact Htlwf|].
      intros site Hsite. apply Htcov. cbn [flat_map]. apply in_or_app. now right.
    - destruct Htwf as [p Hp].
      destruct (Htcov (Observe x) (or_introl eq_refl)) as [ctx [Ext Hsp]].
      rewrite (evalDemand_read_locality d (footprintDesign d owner) W (evalCompat_fp d owner)
        owner h ctx spans e1 e2 (win_agrees_contextual d owner h ctx e1 Ext) Ev1 Ev2 Ag
        x (Packed p) Hp Hsp).
      reflexivity. }
  rewrite Htest.
  destruct (runTest d owner _ e2 sel t) as [hit| | | |]; cbn [next]; try reflexivity.
  destruct hit; [destruct (exclusive q); [destruct found; [reflexivity | exact (IH Hrwf Hrcov (Some s))] | reflexivity]
               | exact (IH Hrwf Hrcov found)].
Qed.

(* VisitPartial read locality for SForeach *)

Lemma visitPartial_read_locality d spans dims j e1 e2 :
  EnvValid d e1 -> EnvValid d e2 -> EnvAgreesOn d spans e1 e2 ->
  match visitPartial d dims j e1, visitPartial d dims j e2 with
  | Some m1, Some m2 => EnvValid d m1 /\ EnvValid d m2 /\ EnvAgreesOn d spans m1 m2
  | None, None => True
  | _, _ => False
  end.
Proof.
  revert j e1 e2. induction dims as [|dim tail IH]; intros j e1 e2 Ev1 Ev2 Ag;
    cbn [visitPartial]; [auto|].
  destruct (iterator_symbol dim) as [i|]; [|exact (IH j e1 e2 Ev1 Ev2 Ag)].
  destruct (table_lookup symbol_id_eq_dec i (symbol_table d)) as [decl|] eqn:Td; [|exact I].
  destruct (packedAtb d (symbol_type decl)) as [p|] eqn:Pp; [|exact I].
  assert (Sh : shapeOf d (symbol_type decl) = Some (Packed p)).
  { unfold packedAtb, shapeOf in Pp |- *.
    destruct (layoutOf d (List.length (type_table d)) (symbol_type decl)) as [[p0|]|]; try discriminate.
    injection Pp as <-. reflexivity. }
  assert (Cf : conforms (Packed p) (VBits (number (packed_width p) (indexAt (foreach_range dim) (N.div j (visits tail))))) = true)
    by (cbn [conforms]; apply Pos.eqb_refl).
  apply IH.
  - exact (envValid_bindFull d e1 (LocalSlot i) _ decl (Packed p) Ev1 Td Sh Cf).
  - exact (envValid_bindFull d e2 (LocalSlot i) _ decl (Packed p) Ev2 Td Sh Cf).
  - exact (envAgreesOn_bindFull_local d spans e1 e2 i _ Ag).
Qed.

(* Root slot layout helper for store_read_locality after resolvePartialTarget *)

Lemma resolved_root_decl d (W : WF d) owner run e target shape l k :
  WFTarget d (InstanceOwner owner) target shape ->
  resolvePartialTarget d owner run e target = Done (RootAt l k) ->
  exists decl,
    table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d) = Some decl /\
    shapeOf d (symbol_type decl) = Some l.
Proof.
  intros Hwf Hres.
  pose proof (target_shape d owner run e _ target shape (RootAt l k) (proj1 (proj1 W)) Hwf Hres) as Hsh.
  cbn [addressLayout] in Hsh. subst shape.
  destruct target as [ann i| | |]; cbn [resolvePartialTarget] in Hres;
    try (repeat (apply next_done in Hres as [? [_ Hres]]); discriminate).
  apply next_done in Hres as [l0 [Hl0 Hres]]. apply require_done in Hl0.
  apply next_done in Hres as [k0 [Hdest [= <- <-]]].
  apply destination_exact in Hdest as [decl [Td [_ [_ Sk]]]].
  destruct Hwf as [_ [_ [decl0 [InSym AtSym]]]].
  pose proof (proj2 (lookup_spec symbol_id_eq_dec (symbol_table d) i decl0
    (proj1 (proj2 (proj2 (proj1 W))))) InSym) as Td0.
  assert (decl0 = decl) by congruence. subst decl0.
  rewrite (slotOf_slotSymbol owner i decl k0 Sk).
  exists decl. exact (conj Td (shape_complete d (symbol_type decl) l0 W AtSym)).
Qed.

(* Statement & Activation read locality *)

Definition StmtResultAgrees (d : TypedDesign) (spans : list Span)
    (r1 r2 : Result (PartialExit * (Writes * Writes))) : Prop :=
  match r1, r2 with
  | Done (PFellThrough e1, ws1), Done (PFellThrough e2, ws2) =>
      ws1 = ws2 /\ EnvValid d e1 /\ EnvValid d e2 /\ EnvAgreesOn d spans e1 e2
  | _, _ => r1 = r2
  end.

Lemma followedBy_read_locality d spans (a1 a2 b1 b2 : Command) e1 e2 :
  StmtResultAgrees d spans (a1 e1) (a2 e2) ->
  (forall m1 m2 bs ns,
    a1 e1 = Done (PFellThrough m1, (bs, ns)) ->
    EnvValid d m1 -> EnvValid d m2 -> EnvAgreesOn d spans m1 m2 ->
    StmtResultAgrees d spans (b1 m1) (b2 m2)) ->
  StmtResultAgrees d spans (followedBy a1 b1 e1) (followedBy a2 b2 e2).
Proof.
  intros Ha Hb. unfold followedBy.
  destruct (a1 e1) as [[[v1|m1] [bs1 ns1]]| | | |] eqn:Ea1;
  destruct (a2 e2) as [[[v2|m2] [bs2 ns2]]| | | |] eqn:Ea2;
    cbn [StmtResultAgrees next fst snd] in Ha |- *; try discriminate; try exact Ha; try reflexivity.
  destruct Ha as [Ews [Em1 [Em2 Agm]]]. injection Ews as <- <-.
  pose proof (Hb m1 m2 bs1 ns1 eq_refl Em1 Em2 Agm) as Hbr.
  destruct (b1 m1) as [[[vr1|mr1] [br1 nr1]]| | | |];
  destruct (b2 m2) as [[[vr2|mr2] [br2 nr2]]| | | |];
    cbn [StmtResultAgrees next fst snd] in Hbr |- *; try discriminate; try reflexivity.
  - injection Hbr as -> -> ->. reflexivity.
  - destruct Hbr as [Ewsr [Emr1 [Emr2 Agmr]]]. injection Ewsr as -> ->. auto.
Qed.

Theorem masked_statement_entry_reads d (W : WF d) owner spans h :
  forall s e1 e2,
    MaskedStatementEntry d owner (PlannedReadsCovered d owner spans) h s e1 ->
    EnvValid d e1 -> EnvValid d e2 ->
    EnvAgreesOn d spans e1 e2 ->
    StmtResultAgrees d spans (runStmtPartial d owner h s e1) (runStmtPartial d owner h s e2).
Proof.
  induction h as [|n IH]; intros s e1 e2 Entry Ev1 Ev2 Ag; [reflexivity|].
  cbn [MaskedStatementEntry] in Entry. destruct Entry as [[scope Hwf] Entry].
  assert (Hseq : forall xs p1 p2,
    MaskedSeqEntry (runStmtPartial d owner n)
      (MaskedStatementEntry d owner (PlannedReadsCovered d owner spans) n) xs p1 ->
    EnvValid d p1 -> EnvValid d p2 -> EnvAgreesOn d spans p1 p2 ->
    StmtResultAgrees d spans (runSeq (runStmtPartial d owner n) xs p1)
                             (runSeq (runStmtPartial d owner n) xs p2)).
  { induction xs as [|hd tl IHxs]; intros p1 p2 S0 Ep1 Ep2 Agp; cbn [runSeq skip StmtResultAgrees]; [auto|].
    apply followedBy_read_locality.
    - exact (IH hd p1 p2 (S0 hd tl p1 (masked_seq_prefix_here _ _ _)) Ep1 Ep2 Agp).
    - intros m1 m2 bs ns R1 Em1 Em2 Agm. apply (IHxs m1 m2); [|exact Em1 | exact Em2 | exact Agm].
      intros s' tl' cur' Pref. apply (S0 s' tl' cur').
      assert (Hprepend : forall a b c d0,
        MaskedSeqPrefix (runStmtPartial d owner n) a b c d0 ->
        forall h0, runStmtPartial d owner n h0 p1 = Done (PFellThrough b, (bs, ns)) ->
        MaskedSeqPrefix (runStmtPartial d owner n) (SCons h0 a) p1 c d0).
      { clear. intros a b c d0 P0.
        induction P0 as [xs' pe'|xs' pe' s0 tl0 cur0 aft0 b0 n0 P0' IHP St].
        - intros h0 Rh. eapply masked_seq_prefix_step; [apply masked_seq_prefix_here | exact Rh].
        - intros h0 Rh. eapply masked_seq_prefix_step; [exact (IHP h0 Rh) | exact St]. }
      exact (Hprepend tl m1 (SCons s' tl') cur' Pref hd R1). }
  assert (Hiter : forall test body k j p1 p2,
    (forall j' c1 c2, MaskedLoopPrefix test body j p1 j' c1 ->
       EnvValid d c1 -> EnvValid d c2 -> EnvAgreesOn d spans c1 c2 ->
       match test j' c1, test j' c2 with
       | Done (Some st1), Done (Some st2) =>
           EnvValid d st1 /\ EnvValid d st2 /\ EnvAgreesOn d spans st1 st2 /\
           StmtResultAgrees d spans (body st1) (body st2)
       | r1, r2 => r1 = r2
       end) ->
    EnvValid d p1 -> EnvValid d p2 -> EnvAgreesOn d spans p1 p2 ->
    StmtResultAgrees d spans (iterate test body k j p1) (iterate test body k j p2)).
  { intros test body k. induction k as [|k' IHk]; intros j p1 p2 Hstep Ep1 Ep2 Agp; cbn [iterate].
    - pose proof (Hstep j p1 p2 (masked_loop_prefix_here _ _ _ _) Ep1 Ep2 Agp) as Ht.
      destruct (test j p1) as [[st1|]| | | |]; destruct (test j p2) as [[st2|]| | | |];
        cbn [next skip StmtResultAgrees] in Ht |- *; try discriminate; try reflexivity; auto.
    - pose proof (Hstep j p1 p2 (masked_loop_prefix_here _ _ _ _) Ep1 Ep2 Agp) as Ht.
      destruct (test j p1) as [[st1|]| | | |] eqn:T1;
      destruct (test j p2) as [[st2|]| | | |] eqn:T2;
        cbn [next skip StmtResultAgrees] in Ht |- *; try discriminate; try reflexivity; [|auto].
      destruct Ht as [Est1 [Est2 [Agst Hbody]]].
      apply followedBy_read_locality; [exact Hbody|].
      intros m1 m2 bs ns Rb1 Em1 Em2 Agm.
      apply (IHk (N.succ j) m1 m2); [|exact Em1 | exact Em2 | exact Agm].
      intros j' c1 c2 Pref Ec1 Ec2 Agc. apply (Hstep j' c1 c2); [|exact Ec1 | exact Ec2 | exact Agc].
      assert (Hprepend : forall j0 q0 j1 q1,
        MaskedLoopPrefix test body j0 q0 j1 q1 ->
        forall jp qp st0 b0 n0,
          j0 = N.succ jp ->
          test jp qp = Done (Some st0) ->
          body st0 = Done (PFellThrough q0, (b0, n0)) ->
          MaskedLoopPrefix test body jp qp j1 q1).
      { clear. intros j0 q0 j1 q1 P0.
        induction P0 as [ja pa|ja pa jb cb sb ab bb nb P0' IHP S1 S2].
        - intros jp qp st0 b0 n0 -> T0 B0.
          eapply masked_loop_prefix_step; [apply masked_loop_prefix_here | exact T0 | exact B0].
        - intros jp qp st0 b0 n0 Ej T0 B0.
          eapply masked_loop_prefix_step; [exact (IHP jp qp st0 b0 n0 Ej T0 B0) | exact S1 | exact S2]. }
      exact (Hprepend (N.succ j) m1 j' c1 Pref j p1 st1 bs ns eq_refl T1 Rb1). }
  assert (Hbranch : forall sel q cs,
    Forall (fun ts => TestWF d (fst ts)) (fst cs) ->
    MaskedChoiceEntry (PlannedReadsCovered d owner spans)
      (MaskedStatementEntry d owner (PlannedReadsCovered d owner spans) n) cs e1 ->
    StmtResultAgrees d spans
      (branch d owner (statementBody (runStmtPartial d owner n)) (runStmtPartial d owner n) sel q cs e1)
      (branch d owner (statementBody (runStmtPartial d owner n)) (runStmtPartial d owner n) sel q cs e2)).
  { intros sel q cs Htwf [Arms Fb]. unfold branch.
    assert (Htcov : Forall (fun ts => forall site, In site (TestSites (fst ts)) ->
      PlannedReadsCovered d owner spans site e1) (fst cs))
      by (eapply Forall_impl; [|exact Arms]; intros ts [H _]; exact H).
    rewrite (choosePartial_read_locality d W owner n spans e1 e2 sel q (fst cs) (snd cs) None Ev1 Ev2 Ag Htwf Htcov).
    destruct (choosePartial d owner _ e2 sel q (fst cs) (snd cs) None) as [[ch|]| | | |] eqn:Hch;
      cbn [next skip StmtResultAgrees]; try reflexivity; [|auto].
    assert (Hch1 : choosePartial d owner (statementBody (runStmtPartial d owner n)) e1 sel q (fst cs) (snd cs) None = Done (Some ch)).
    { rewrite (choosePartial_read_locality d W owner n spans e1 e2 sel q (fst cs) (snd cs) None Ev1 Ev2 Ag Htwf Htcov). exact Hch. }
    assert (Hmem : snd cs = Some ch \/ exists t, In (t, ch) (fst cs)).
    { clear -Hch1.
      assert (K : forall xs fb found,
        choosePartial d owner (statementBody (runStmtPartial d owner n)) e1 sel q xs fb found = Done (Some ch) ->
        found = Some ch \/ fb = Some ch \/ exists t, In (t, ch) xs).
      { induction xs as [|[t0 s0] rest IHc]; intros fb found H; cbn [choosePartial] in H.
        - destruct found; [left; congruence|]. destruct fb; [right; left; congruence|].
          destruct (totalChoice q); discriminate.
        - apply next_done in H as [b [_ H]].
          destruct b.
          + destruct (exclusive q).
            * destruct found; [discriminate|].
              destruct (IHc fb (Some s0) H) as [E|[E|[t' It]]].
              -- injection E as <-. right; right. exists t0. now left.
              -- right; left; exact E.
              -- right; right. exists t'. now right.
            * injection H as <-. right; right. exists t0. now left.
          + destruct (IHc fb found H) as [E|[E|[t' It]]];
              [left; exact E | right; left; exact E | right; right; exists t'; now right]. }
      destruct (K (fst cs) (snd cs) None Hch1) as [Bad|Rest]; [discriminate | exact Rest]. }
    destruct Hmem as [Hfb | [t InT]].
    - rewrite Hfb in Fb. exact (IH ch e1 e2 Fb Ev1 Ev2 Ag).
    - rewrite Forall_forall in Arms. exact (IH ch e1 e2 (proj2 (Arms (t, ch) InT)) Ev1 Ev2 Ag). }
  assert (Hissue : forall stmt kind,
    (match stmt with
     | SAssign a => exists shape, WFTarget d (InstanceOwner owner) (assignment_target a) shape
     | SIncDec _ tgt _ _ _ => exists shape, WFTarget d (InstanceOwner owner) tgt shape
     | _ => False end) ->
    WFStmt d (InstanceOwner owner) scope stmt ->
    (forall site, In site (sites stmt) -> PlannedReadsCovered d owner spans site e1) ->
    StmtResultAgrees d spans
      (issueWrite d owner (statementBody (runStmtPartial d owner n)) e1 stmt kind)
      (issueWrite d owner (statementBody (runStmtPartial d owner n)) e2 stmt kind)).
  { intros stmt kind HtgtEx HwfS Hsite. unfold issueWrite.
    assert (Hcap : capturePartialWrite d owner (statementBody (runStmtPartial d owner n)) e1 stmt =
                   capturePartialWrite d owner (statementBody (runStmtPartial d owner n)) e2 stmt).
    { destruct stmt as [| | |sa|ann0 tgt0 op0 form0 cv0| | | | | |]; try contradiction.
      - cbn [WFStmt] in HwfS. destruct HwfS as [_ [_ [l [Htgt Hrhs]]]].
        destruct (Hsite (Store (assignment_kind sa) (assignment_target sa)) (or_introl eq_refl)) as [ctxT [ExtT HspT]].
        destruct (Hsite (Observe (rhsView sa)) (or_intror (or_introl eq_refl))) as [ctxR [ExtR HspR]].
        cbn [capturePartialWrite].
        rewrite (proj1 (resolvePartialTarget_read_locality d (footprintDesign d owner) W (evalCompat_fp d owner)
          owner n ctxT spans e1 e2 (win_agrees_contextual d owner n ctxT e1 ExtT) Ev1 Ev2 Ag)
          (assignment_target sa) l Htgt HspT).
        destruct (resolvePartialTarget d owner _ e2 (assignment_target sa)) as [addr| | | |] eqn:Hr2;
          cbn [next]; try reflexivity.
        assert (Hr1 : resolvePartialTarget d owner (statementBody (runStmtPartial d owner n)) e1 (assignment_target sa) = Done addr).
        { rewrite (proj1 (resolvePartialTarget_read_locality d (footprintDesign d owner) W (evalCompat_fp d owner)
            owner n ctxT spans e1 e2 (win_agrees_contextual d owner n ctxT e1 ExtT) Ev1 Ev2 Ag)
            (assignment_target sa) l Htgt HspT). exact Hr2. }
        unfold runRhs, rhsView in Hrhs, HspR |- *.
        destruct (assignment_rhs sa) as [x|c].
        + rewrite (evalDemand_read_locality d (footprintDesign d owner) W (evalCompat_fp d owner)
            owner n ctxR spans e1 e2 (win_agrees_contextual d owner n ctxR e1 ExtR) Ev1 Ev2 Ag x l Hrhs HspR).
          reflexivity.
        + assert (Hold : forall sp, In sp (readsIn (footprintDesign d owner) ctxR (targetView (assignment_target sa))) -> SpanCoveredBy spans sp)
            by (intros sp Hsp; apply HspR, compoundView_old_readsIn_incl; exact Hsp).
          rewrite (readAddress_read_locality d (footprintDesign d owner) W (evalCompat_fp d owner)
            owner n ctxR spans e1 e2 (win_agrees_contextual d owner n ctxR e1 ExtR) Ev1 Ev2 Ag
            (assignment_target sa) l addr Htgt Hr1 Hold).
          rewrite (runCompound_read_locality d (footprintDesign d owner) W (evalCompat_fp d owner)
            owner n ctxR spans e1 e2 (win_agrees_contextual d owner n ctxR e1 ExtR) Ev1 Ev2 Ag
            (assignment_ann sa) (targetView (assignment_target sa)) (readAddress e2 addr) c l Hrhs HspR).
          reflexivity.
      - cbn [WFStmt] in HwfS. destruct HwfS as [_ [_ [_ [_ [_ [_ [l [Htgt _]]]]]]]].
        destruct (Hsite (Store Blocking tgt0) (or_introl eq_refl)) as [ctxT [ExtT HspT]].
        destruct (Hsite (Observe (targetView tgt0)) (or_intror (or_introl eq_refl))) as [ctxR [ExtR HspR]].
        cbn [capturePartialWrite].
        rewrite (proj1 (resolvePartialTarget_read_locality d (footprintDesign d owner) W (evalCompat_fp d owner)
          owner n ctxT spans e1 e2 (win_agrees_contextual d owner n ctxT e1 ExtT) Ev1 Ev2 Ag)
          tgt0 l Htgt HspT).
        destruct (resolvePartialTarget d owner _ e2 tgt0) as [addr| | | |] eqn:Hr2;
          cbn [next]; try reflexivity.
        assert (Hr1 : resolvePartialTarget d owner (statementBody (runStmtPartial d owner n)) e1 tgt0 = Done addr).
        { rewrite (proj1 (resolvePartialTarget_read_locality d (footprintDesign d owner) W (evalCompat_fp d owner)
            owner n ctxT spans e1 e2 (win_agrees_contextual d owner n ctxT e1 ExtT) Ev1 Ev2 Ag)
            tgt0 l Htgt HspT). exact Hr2. }
        unfold runUpdate.
        rewrite (readAddress_read_locality d (footprintDesign d owner) W (evalCompat_fp d owner)
          owner n ctxR spans e1 e2 (win_agrees_contextual d owner n ctxR e1 ExtR) Ev1 Ev2 Ag
          tgt0 l addr Htgt Hr1 HspR).
        reflexivity. }
    rewrite Hcap.
    destruct (capturePartialWrite d owner _ e2 stmt) as [[a v]| | | |] eqn:Hc2;
      cbn [next fst snd StmtResultAgrees]; try reflexivity.
    destruct kind; [|cbn [StmtResultAgrees]; exact (conj eq_refl (conj Ev1 (conj Ev2 Ag)))].
    assert (Hroot : forall l0 k0, a = RootAt l0 k0 ->
      exists decl, table_lookup symbol_id_eq_dec (slotSymbol k0) (symbol_table d) = Some decl /\
                   shapeOf d (symbol_type decl) = Some l0).
    { intros l0 k0 ->.
      destruct stmt as [| | |sa|ann0 tgt0 op0 form0 cv0| | | | | |]; try contradiction;
        cbn [capturePartialWrite] in Hc2;
        apply next_done in Hc2 as [a0 [Hr Hc2]]; apply next_done in Hc2 as [v0 [_ [= Ha _]]];
        subst a0; destruct HtgtEx as [shape Htgt];
        exact (resolved_root_decl d W owner _ e2 _ shape l0 k0 Htgt Hr). }
    pose proof (store_read_locality d spans e1 e2 a v Ev1 Ev2 Ag Hroot) as Hst.
    destruct (store d e1 a v) as [m1| | | |]; destruct (store d e2 a v) as [m2| | | |];
      cbn [EnvPairResultAgrees next StmtResultAgrees] in Hst |- *; try discriminate; try reflexivity.
    destruct Hst as [Em1 [Em2 Agm]]. exact (conj eq_refl (conj Em1 (conj Em2 Agm))). }
  destruct s as [ann | ann sc nm xs | ann sym init | a | ann target op form conv
    | ann q x yes no | ann mode q x arms
    | ann sc init stop steps loop | ann sc arr dims loop | ann x loop | ann value];
    cbn [MaskedStatementEntry] in Entry;
    cbn [runStmtPartial execute].
  - cbn [skip StmtResultAgrees]. auto.
  - exact (Hseq xs e1 e2 Entry Ev1 Ev2 Ag).
  - (* SDeclare *)
    unfold declareLocal. cbn [WFStmt] in Hwf. destruct Hwf as [decl [InSym [_ [_ [_ [_ Hinit]]]]]].
    pose proof (proj2 (lookup_spec symbol_id_eq_dec (symbol_table d) sym decl
      (proj1 (proj2 (proj2 (proj1 W))))) InSym) as Td.
    rewrite Td. cbn [require next].
    destruct (symbol_lifetime decl) eqn:Hlt.
    + destruct init; cbn [next skip StmtResultAgrees]; [reflexivity | auto].
    + destruct init as [x|]; cbn [next skip StmtResultAgrees].
      * destruct Hinit as [_ [Hsame [lx Hx]]].
        destruct (Entry (Observe x) (or_introl eq_refl)) as [ctx [Ext Hsp]].
        pose proof (envValid_forgetPartial d e1 sym Ev1) as Ef1.
        pose proof (envValid_forgetPartial d e2 sym Ev2) as Ef2.
        pose proof (envAgreesOn_forgetPartial d spans e1 e2 sym Ag) as Agf.
        rewrite (evalDemand_read_locality d (footprintDesign d owner) W (evalCompat_fp d owner)
          owner n ctx spans (forgetPartial e1 sym) (forgetPartial e2 sym)
          (win_agrees_contextual d owner n ctx (forgetPartial e1 sym) Ext) Ef1 Ef2 Agf x lx Hx Hsp).
        destruct (evalDemand d owner _ (forgetPartial e2 sym) x) as [v| | | |] eqn:Hev;
          cbn [next skip StmtResultAgrees]; try reflexivity.
        assert (Hev' : evalDemand d owner (statementBody (runStmtPartial d owner n)) (forgetPartial e2 sym) x = Done v)
          by exact Hev.
        unfold evalDemand in Hev'. apply next_done in Hev' as [pv [Epv Hdem]].
        apply demand_sound in Hdem as [_ ->].
        pose proof (evalPartial_conforms d owner _ (forgetPartial e2 sym) x lx pv W Hx Epv) as Cpv.
        destruct Hsame as [h1 [h2 [l0 [AtSym AtX]]]].
        assert (HatX : AtLayout d (exprType x) lx) by (destruct x; exact (proj1 Hx)).
        destruct HatX as [hx Hhx].
        assert (l0 = lx) by exact (unique_layout d h2 hx _ l0 lx (proj1 (proj1 W)) AtX Hhx).
        subst l0.
        assert (ShSym : shapeOf d (symbol_type decl) = Some lx)
          by exact (shape_complete d (symbol_type decl) lx W (ex_intro _ h1 AtSym)).
        split; [reflexivity|].
        split; [exact (envValid_bindFull d _ (LocalSlot sym) _ decl lx Ef1 Td ShSym Cpv)|].
        split; [exact (envValid_bindFull d _ (LocalSlot sym) _ decl lx Ef2 Td ShSym Cpv)|].
        exact (envAgreesOn_bindFull_local d spans _ _ sym _ Agf).
      * split; [reflexivity|].
        split; [exact (envValid_forgetPartial d e1 sym Ev1)|].
        split; [exact (envValid_forgetPartial d e2 sym Ev2)|].
        exact (envAgreesOn_forgetPartial d spans e1 e2 sym Ag).
  - (* SAssign *)
    destruct (rhsFormb a); [|reflexivity].
    apply (Hissue (SAssign a) (assignment_kind a)); [|exact Hwf | exact Entry].
    cbn [WFStmt] in Hwf. destruct Hwf as [_ [_ [l [Htgt _]]]]. exists l. exact Htgt.
  - (* SIncDec *)
    apply (Hissue (SIncDec ann target op form conv) Blocking); [|exact Hwf | exact Entry].
    cbn [WFStmt] in Hwf. destruct Hwf as [_ [_ [_ [_ [_ [_ [l [Htgt _]]]]]]]]. exists l. exact Htgt.
  - (* SIf *)
    cbn [WFStmt] in Hwf. destruct Hwf as [Hx [_ Hno]].
    exact (Hbranch None q (branches x yes no) (branches_testWF d (InstanceOwner owner) scope x yes no Hx Hno) Entry).
  - (* SCase *)
    cbn [WFStmt] in Hwf. destruct Hwf as [[_ [_ [p [Hx Hlabs]]]] _].
    destruct Entry as [[ctx [Ext Hsp]] Echoice].
    rewrite (evalDemand_read_locality d (footprintDesign d owner) W (evalCompat_fp d owner)
      owner n ctx spans e1 e2 (win_agrees_contextual d owner n ctx e1 Ext) Ev1 Ev2 Ag x (Packed p) Hx Hsp).
    destruct (evalDemand d owner _ e2 x) as [v| | | |]; cbn [next StmtResultAgrees]; try reflexivity.
    destruct (packedValue v) as [bits| | | |]; cbn [next StmtResultAgrees]; try reflexivity.
    exact (Hbranch (Some (mode, bits)) q (cases arms) (cases_testWF d mode p arms Hlabs) Echoice).
  - (* SFor *)
    cbn [WFStmt] in Hwf. destruct Hwf as [_ [_ [Hstop _]]].
    destruct Entry as [Einit Eloop].
    apply followedBy_read_locality; [exact (Hseq init e1 e2 Einit Ev1 Ev2 Ag)|].
    intros m1 m2 bs ns Rinit Em1 Em2 Agm.
    pose proof (Eloop m1 bs ns Rinit) as Loop.
    apply Hiter; [|exact Em1 | exact Em2 | exact Agm].
    intros j' c1 c2 Pref Ec1 Ec2 Agc.
    destruct (Loop j' c1 Pref) as [HstopCov HbodyEntry].
    unfold forTest. destruct stop as [x|].
    + destruct Hstop as [p Hx].
      destruct (HstopCov (Observe x) (or_introl eq_refl)) as [ctx [Ext Hsp]].
      rewrite (evalDemand_read_locality d (footprintDesign d owner) W (evalCompat_fp d owner)
        owner n ctx spans c1 c2 (win_agrees_contextual d owner n ctx c1 Ext) Ec1 Ec2 Agc x (Packed p) Hx Hsp).
      destruct (evalDemand d owner _ c2 x) as [v| | | |] eqn:Evx; cbn [next]; try reflexivity.
      destruct (packedValue v) as [bits| | | |] eqn:Epv; cbn [next]; try reflexivity.
      destruct (nonzero bits) eqn:Hnz; [|reflexivity].
      assert (Hft : forTest d owner (statementBody (runStmtPartial d owner n)) (Some x) j' c1 = Done (Some c1)).
      { unfold forTest.
        rewrite (evalDemand_read_locality d (footprintDesign d owner) W (evalCompat_fp d owner)
          owner n ctx spans c1 c2 (win_agrees_contextual d owner n ctx c1 Ext) Ec1 Ec2 Agc x (Packed p) Hx Hsp).
        rewrite Evx; cbn [next]; rewrite Epv; cbn [next]; rewrite Hnz; reflexivity. }
      destruct (HbodyEntry c1 Hft) as [Ebody Esteps].
      split; [exact Ec1|]. split; [exact Ec2|]. split; [exact Agc|].
      apply followedBy_read_locality; [exact (IH loop c1 c2 Ebody Ec1 Ec2 Agc)|].
      intros a1 a2 bb nb Rbody Ea1 Ea2 Aga.
      exact (Hseq steps a1 a2 (Esteps a1 bb nb Rbody) Ea1 Ea2 Aga).
    + destruct (HbodyEntry c1 eq_refl) as [Ebody Esteps].
      split; [exact Ec1|]. split; [exact Ec2|]. split; [exact Agc|].
      apply followedBy_read_locality; [exact (IH loop c1 c2 Ebody Ec1 Ec2 Agc)|].
      intros a1 a2 bb nb Rbody Ea1 Ea2 Aga.
      exact (Hseq steps a1 a2 (Esteps a1 bb nb Rbody) Ea1 Ea2 Aga).
  - (* SForeach *)
    apply Hiter; [|exact Ev1 | exact Ev2 | exact Ag].
    intros j' c1 c2 Pref Ec1 Ec2 Agc.
    destruct (Entry j' c1 Pref) as [_ HbodyEntry].
    unfold eachTest. destruct (N.ltb j' (visits dims)) eqn:Hlt; [|reflexivity].
    pose proof (visitPartial_read_locality d spans dims j' c1 c2 Ec1 Ec2 Agc) as Hvp.
    destruct (visitPartial d dims j' c1) as [st1|] eqn:V1;
    destruct (visitPartial d dims j' c2) as [st2|] eqn:V2;
      cbn [require next]; try contradiction; [|reflexivity].
    destruct Hvp as [Est1 [Est2 Agst]].
    assert (Het : eachTest d dims j' c1 = Done (Some st1))
      by (unfold eachTest; rewrite Hlt, V1; reflexivity).
    split; [exact Est1|]. split; [exact Est2|]. split; [exact Agst|].
    exact (IH loop st1 st2 (HbodyEntry st1 Het) Est1 Est2 Agst).
  - (* SRepeat *)
    cbn [WFStmt] in Hwf. destruct Hwf as [[p Hx] _].
    destruct Entry as [[ctx [Ext Hsp]] Eloop].
    pose proof (evalDemand_read_locality d (footprintDesign d owner) W (evalCompat_fp d owner)
      owner n ctx spans e1 e2 (win_agrees_contextual d owner n ctx e1 Ext) Ev1 Ev2 Ag x (Packed p) Hx Hsp) as Heqx.
    rewrite <- Heqx.
    destruct (evalDemand d owner _ e1 x) as [v| | | |] eqn:Evx; cbn [next StmtResultAgrees]; try reflexivity.
    destruct (asIndex d (exprType x) v) as [cnt| | | |] eqn:Hcnt; cbn [next StmtResultAgrees]; try reflexivity.
    pose proof (Eloop v cnt eq_refl Hcnt) as Loop.
    apply Hiter; [|exact Ev1 | exact Ev2 | exact Ag].
    intros j' c1 c2 Pref Ec1 Ec2 Agc.
    destruct (Loop j' c1 Pref) as [_ HbodyEntry].
    unfold repeatTest. destruct (N.ltb j' (Z.to_N cnt)) eqn:Hlt; [|reflexivity].
    assert (Hrt : repeatTest (Z.to_N cnt) j' c1 = Done (Some c1))
      by (unfold repeatTest; rewrite Hlt; reflexivity).
    split; [exact Ec1|]. split; [exact Ec2|]. split; [exact Agc|].
    exact (IH loop c1 c2 (HbodyEntry c1 Hrt) Ec1 Ec2 Agc).
  - (* SReturn: unreachable for InstanceOwner *)
    cbn [WFStmt ReturnOK] in Hwf. contradiction.
Qed.

Definition ActivateResultAgrees (d : TypedDesign) (spans : list Span)
    (r1 r2 : Result (PartialEnv * Writes * Writes)) : Prop :=
  match r1, r2 with
  | Done ((a1, bs1), ns1), Done ((a2, bs2), ns2) =>
      bs1 = bs2 /\ ns1 = ns2 /\ EnvValid d a1 /\ EnvValid d a2 /\ EnvAgreesOn d spans a1 a2
  | _, _ => r1 = r2
  end.

Theorem activate_read_locality d (W : WF d) id height p e1 e2 :
  In (id, p) (process_table d) ->
  EnvValid d e1 -> EnvValid d e2 ->
  EnvAgreesOn d (bodyReads d p) e1 e2 ->
  ActivateResultAgrees d (bodyReads d p) (activate d height p e1) (activate d height p e2).
Proof.
  intros Mem Ev1 Ev2 Ag.
  pose proof (wf_process_stmt d id p W Mem) as WFproc.
  pose proof (masked_process_context_entry d W p height (freshPartial e1) WFproc) as Entry.
  assert (Entry' : MaskedStatementEntry d (process_owner p)
    (PlannedReadsCovered d (process_owner p) (bodyReads d p)) height (process_body p) (freshPartial e1)).
  { eapply statement_entry_mono; [|exact Entry].
    intros site actual [contexts [planned [HinC [HinP Ext]]]].
    exists planned. split; [exact Ext|].
    intros sp Hsp bit Hbit. exists sp. split.
    - eapply body_reads_context_site; [exact HinC | exact HinP | exact Hsp].
    - exact (conj eq_refl Hbit). }
  pose proof (masked_statement_entry_reads d W (process_owner p) (bodyReads d p) height
    (process_body p) (freshPartial e1) (freshPartial e2) Entry'
    (envValid_freshPartial d e1 Ev1) (envValid_freshPartial d e2 Ev2)
    (envAgreesOn_freshPartial d (bodyReads d p) e1 e2 Ag)) as Hres.
  unfold activate.
  destruct (runStmtPartial d (process_owner p) height (process_body p) (freshPartial e1))
    as [[[v1|a1] [bs1 ns1]]| | | |];
  destruct (runStmtPartial d (process_owner p) height (process_body p) (freshPartial e2))
    as [[[v2|a2] [bs2 ns2]]| | | |];
    cbn [StmtResultAgrees ActivateResultAgrees next fst snd] in Hres |- *;
    try discriminate; try reflexivity.
  destruct Hres as [Ews [Ea1 [Ea2 Aga]]]. injection Ews as <- <-. auto.
Qed.

Theorem activateFootprintChecked_read_locality d (W : WF d) id height p e1 e2 :
  In (id, p) (process_table d) ->
  EnvValid d e1 -> EnvValid d e2 ->
  EnvAgreesOn d (bodyReads d p) e1 e2 ->
  ActivateResultAgrees d (bodyReads d p)
    (activateFootprintChecked d height p e1)
    (activateFootprintChecked d height p e2).
Proof.
  intros Mem Ev1 Ev2 Ag.
  pose proof (activate_read_locality d W id height p e1 e2 Mem Ev1 Ev2 Ag) as Hact.
  unfold activateFootprintChecked.
  destruct (activate d height p e1) as [[[a1 bs1] ns1]| | | |];
  destruct (activate d height p e2) as [[[a2 bs2] ns2]| | | |];
    cbn [ActivateResultAgrees next fst snd] in Hact |- *;
    try discriminate; try reflexivity.
  destruct Hact as [<- [<- [Ea1 [Ea2 Aga]]]].
  destruct (activationLogsCheck d p bs1 ns1); cbn [ActivateResultAgrees]; [auto | reflexivity].
Qed.

(* ReadSpan helpers for indices d l and portSpan d p *)

Lemma target_read_span d (W : WF d) o l shape :
  WFTarget d o l shape -> Forall (ReadSpan d) (indices d l).
Proof.
  intros [_ Hwf].
  assert (H : forall a, In a (targets d l) -> Forall (ReadSpan d) (Access.operands a)).
  { revert shape Hwf.
    induction l as [ann i|ann y IH s|ann y IH fi|ann ys IH| |y IH ys T]
      using LValue_mut with (P0 := fun ys =>
        forall w, SeqWidth d (targetViews ys) w ->
        forall a, In a (targetList d ys) -> Forall (ReadSpan d) (Access.operands a)); intros.
    - destruct H as [<-|[]]. constructor.
    - apply in_map_iff in H as [b [<- Hb]].
      cbn [targetView WFExpr] in Hwf. destruct Hwf as [_ [Hidx [base [Hy _]]]].
      unfold selectAccess. rewrite narrow_operands. apply Forall_app. split.
      + exact (IH base Hy b Hb).
      + destruct s; cbn [selectionReads IndexOK] in Hidx |- *; try constructor;
          destruct Hidx as [q Hx]; exact (reads_read_span d _ (Packed q) W Hx).
    - apply in_map_iff in H as [b [<- Hb]].
      destruct shape as [p|]; [|cbn [targetView WFExpr] in Hwf; destruct Hwf as [_ F]; contradiction].
      cbn [targetView WFExpr] in Hwf. destruct Hwf as [_ [[q Hy] _]].
      rewrite narrow_operands, app_nil_r. exact (IH (Packed q) Hy b Hb).
    - destruct shape as [p|]; [|cbn [targetView WFExpr] in Hwf; destruct Hwf as [_ F]; contradiction].
      cbn [targetView WFExpr] in Hwf. destruct Hwf as [_ [w [Sw _]]].
      exact (IH w Sw a H).
    - contradiction.
    - cbn [targetList] in H0. apply in_app_or in H0 as [Hy|Hr];
        cbn [targetViews SeqWidth] in H; destruct H as [q [n [HyW [HrW _]]]];
        [exact (IH (Packed q) HyW a Hy) | exact (T n HrW a Hr)]. }
  unfold indices. apply Forall_forall. intros sp Hsp.
  apply in_flat_map in Hsp as [a [Ha Hsp]].
  pose proof (H a Ha) as Fa. rewrite Forall_forall in Fa. exact (Fa sp Hsp).
Qed.

Lemma portSpan_read_span d (W : WF d) id p :
  WFPort d id p -> ReadSpan d (portSpan d p).
Proof.
  intros [_ [decl [InSym [_ [_ [h1 [h2 [l [AtP AtS]]]]]]]]].
  pose proof (proj2 (lookup_spec symbol_id_eq_dec (symbol_table d) (port_internal p) decl
    (proj1 (proj2 (proj2 (proj1 W))))) InSym) as Td.
  pose proof (shape_complete d (port_type p) l W (ex_intro _ h1 AtP)) as ShP.
  pose proof (shape_complete d (symbol_type decl) l W (ex_intro _ h2 AtS)) as ShS.
  exists decl, l. unfold portSpan, whole, bitsIn. cbn [storage low high].
  rewrite ShP. split; [exact Td|]. split; [exact ShS|].
  pose proof (sizeOf_positive l). lia.
Qed.

Lemma accessIn_emptyEnv_eq d x : accessIn d emptyEnv x = access d x.
Proof.
  induction x using Expr_mut with
    (P0 := fun xs => argumentReadsIn d emptyEnv xs = argumentReads d xs)
    (P1 := fun s => selectionReadsIn d emptyEnv s = selectionReads d s);
    cbn [accessIn access argumentReadsIn argumentReads selectionReadsIn selectionReads];
    rewrite ?IHx, ?IHx1, ?IHx2, ?IHx3, ?IHx0; reflexivity.
Qed.

Lemma readsIn_emptyEnv_eq d x : readsIn d emptyEnv x = reads d x.
Proof. unfold readsIn, reads. now rewrite accessIn_emptyEnv_eq. Qed.

Lemma targetsIn_emptyEnv_eq d l : targetsIn d emptyEnv l = Access.targets d l.
Proof.
  induction l using LValue_mut with
    (P0 := fun ls => targetListIn d emptyEnv ls = targetList d ls);
    cbn [targetsIn Access.targets targetListIn targetList]; rewrite ?IHl, ?IHl0; try reflexivity.
Qed.

Lemma indicesIn_emptyEnv_eq d l : indicesIn d emptyEnv l = indices d l.
Proof. unfold indicesIn, indices. now rewrite targetsIn_emptyEnv_eq. Qed.

Lemma wf_arm_labels_observe d mode p arms :
  WFLabels d mode p arms ->
  forall x, In (Observe x)
    (flat_map (fun l => match l with ValueLabel e => [Observe e] | _ => [] end)
      (match arms with CANil => [] | CADefault _ _ _ => [] | CACons _ ls _ _ => items ls end)) ->
  exists l, WFExpr d x l.
Proof.
  destruct arms as [|a ls s rest|a s rest]; [intros _ x [] | | intros _ x []].
  intros [Hls _] x Hx.
  apply in_flat_map in Hx as [lab [Hlab Hin]].
  destruct lab as [e|m]; [|contradiction].
  destruct Hin as [E|[]]. injection E as <-.
  rewrite Forall_forall in Hls. pose proof (Hls (ValueLabel e) Hlab) as Hl.
  destruct mode; cbn [WFLabel] in Hl; [destruct Hl as [q [Hq _]]; exists (Packed q); exact Hq | contradiction].
Qed.

Fixpoint wf_observe_site d o scope s {struct s} :
  WFStmt d o scope s -> forall x, In (Observe x) (sites s) -> exists l, WFExpr d x l
with wf_seq_observe_site d o scope header xs {struct xs} :
  WFSeq d o scope header xs -> forall x, In (Observe x) (seqSites xs) -> exists l, WFExpr d x l
with wf_arm_observe_site d o scope arms {struct arms} :
  (forall mode p, WFLabels d mode p arms -> True) ->
  WFArms d o scope arms ->
  (forall e, In (Observe e) (armSites arms) ->
    (exists mode p, WFLabels d mode p arms) -> exists l, WFExpr d e l).
Proof.
  - destruct s as [a|a j name xs|a i init|a|a l op form cv|a q x yes no|
      a mode q x arms|a j init stop steps loop|a j x dims loop|a x loop|a x];
      cbn [WFStmt sites]; intros Wf e Hin.
    + contradiction.
    + destruct Wf as [_ Wxs]. exact (wf_seq_observe_site d o j None xs Wxs e Hin).
    + destruct init as [x|]; cbn [optSite] in Hin; [|contradiction].
      destruct Hin as [E|[]]. injection E as <-.
      destruct Wf as [decl [_ [_ [_ [_ [_ [_ [_ [lx Hx]]]]]]]]]. exists lx. exact Hx.
    + destruct Hin as [E|[E|[]]]; [discriminate|]. injection E as <-.
      destruct Wf as [_ [_ [l [_ Hrhs]]]]. exists l. exact Hrhs.
    + destruct Hin as [E|[E|[]]]; [discriminate|]. injection E as <-.
      destruct Wf as [_ [_ [_ [[p Hp] _]]]]. exists (Packed p). exact Hp.
    + destruct Wf as [[p Hp] [Hy Hn]]. destruct Hin as [E|Hin].
      * injection E as <-. exists (Packed p). exact Hp.
      * apply in_app_or in Hin as [Hin|Hin].
        -- exact (wf_observe_site d o scope yes Hy e Hin).
        -- destruct no as [z|]; [exact (wf_observe_site d o scope z Hn e Hin) | contradiction].
    + destruct Wf as [[_ [_ [p [Hp Hlabs]]]] Warms]. destruct Hin as [E|Hin].
      * injection E as <-. exists (Packed p). exact Hp.
      * exact (wf_arm_observe_site d o scope arms (fun _ _ _ => I) Warms e Hin (ex_intro _ mode (ex_intro _ p Hlabs))).
    + destruct Wf as [_ [Wi [Ws [Wst Wb]]]].
      apply in_app_or in Hin as [Hin|Hin]; [exact (wf_seq_observe_site d o j (Some true) init Wi e Hin)|].
      apply in_app_or in Hin as [Hin|Hin].
      * destruct stop as [x|]; cbn [optSite] in Hin; [|contradiction].
        destruct Hin as [E|[]]. injection E as <-. destruct Ws as [p Hp]. exists (Packed p). exact Hp.
      * apply in_app_or in Hin as [Hin|Hin];
          [exact (wf_seq_observe_site d o j (Some false) steps Wst e Hin)
          |exact (wf_observe_site d o j loop Wb e Hin)].
    + destruct Wf as [_ [Harr [_ [_ Wb]]]]. destruct Hin as [E|Hin].
      * injection E as <-. exact Harr.
      * exact (wf_observe_site d o j loop Wb e Hin).
    + destruct Wf as [[p Hp] Wb]. destruct Hin as [E|Hin].
      * injection E as <-. exists (Packed p). exact Hp.
      * exact (wf_observe_site d o scope loop Wb e Hin).
    + destruct o, x; cbn [ReturnOK optSite] in Wf, Hin; try contradiction.
      destruct Hin as [E|[]]. injection E as <-.
      destruct Wf as [fn [_ [_ [lx Hx]]]]. exists lx. exact Hx.
  - destruct xs as [|hd tl]; cbn [WFSeq seqSites]; intros Wf e Hin; [contradiction|].
    destruct Wf as [_ [Whd Wtl]]. apply in_app_or in Hin as [Hin|Hin];
      [exact (wf_observe_site d o scope hd Whd e Hin) | exact (wf_seq_observe_site d o scope header tl Wtl e Hin)].
  - destruct arms as [|a ls s rest|a s rest]; cbn [WFArms armSites]; intros _ Warms e Hin [mode [p Hlabs]];
      [contradiction| |].
    + destruct Warms as [Ws Wr]. destruct Hlabs as [Hls Hlr].
      apply in_app_or in Hin as [Hin|Hin].
      * exact (wf_arm_labels_observe d mode p (CACons a ls s rest) (conj Hls Hlr) e Hin).
      * apply in_app_or in Hin as [Hin|Hin].
        -- exact (wf_observe_site d o scope s Ws e Hin).
        -- exact (wf_arm_observe_site d o scope rest (fun _ _ _ => I) Wr e Hin (ex_intro _ mode (ex_intro _ p Hlr))).
    + destruct Warms as [Ws Wr]. apply in_app_or in Hin as [Hin|Hin].
      * exact (wf_observe_site d o scope s Ws e Hin).
      * exact (wf_arm_observe_site d o scope rest (fun _ _ _ => I) Wr e Hin (ex_intro _ mode (ex_intro _ p Hlabs))).
Qed.

(* Top-level runDriver & isolatedEdge read locality *)

Theorem runDriver_read_locality d clocks h drv s1 s2 :
  StaticValid d ->
  In drv (enumerateDrivers d clocks (fun _ => false)) ->
  EventStateFit d s1 ->
  EventStateFit d s2 ->
  (forall path sym bit, DriverReadLane d drv path sym bit -> ~ ChangedLane s1 s2 path sym bit) ->
  runDriver d clocks emptyComb h drv (fullOf s1) =
  runDriver d clocks emptyComb h drv (fullOf s2).
Proof.
  intros Valid InDrv Fit1 Fit2 NoCh.
  pose proof (proj1 Valid) as W.
  pose proof (eventStateFit_sameSkeleton d s1 s2 Fit1 Fit2) as Sk.
  pose proof (enumerateDrivers_static_origin d Valid clocks (fun _ => false) drv InDrv) as Orig.
  unfold runDriver.
  rewrite !partialNode_fullOf.
  destruct (descend (driver_path drv) s1) as [n1|] eqn:D1;
  destruct (descend (driver_path drv) s2) as [n2|] eqn:D2;
    cbn [next]; try reflexivity;
    try (exfalso; destruct (proj1 (Sk (driver_path drv)) (ex_intro _ n1 D1)); congruence);
    try (exfalso; destruct (proj2 (Sk (driver_path drv)) (ex_intro _ n2 D2)); congruence).
  pose proof (eventStateFit_node_props d s1 (driver_path drv) (fullEnv (enter n1)) W Fit1
    ltac:(rewrite partialNode_fullOf, D1; reflexivity)) as Ev1.
  pose proof (eventStateFit_node_props d s2 (driver_path drv) (fullEnv (enter n2)) W Fit2
    ltac:(rewrite partialNode_fullOf, D2; reflexivity)) as Ev2.
  destruct (driver_body drv) as [owner c|id|parent child id binding|parent child id binding|parent child] eqn:Hbody;
    cbn [StaticDriverOrigin] in Orig.
  - (* ContinuousDriver *)
    destruct Orig as [-> [[row InCont] [[ltgt Htgt] [Hsame _]]]].
    assert (HvalWf : exists lv, WFExpr d (continuous_value c) lv).
    { destruct (enumerateDrivers_origin d clocks (fun _ => false) drv InDrv) as [e [_ [Ee Eb]]].
      rewrite Hbody in Eb.
      inversion Eb as [c0 HinC | | child0 sub0 a0 b0 _ _ _ _ Hass0 |]; subst.
      - pose proof (origin_item d Valid _ e (ContinuousItem c) Ee HinC) as [_ [Harr _]]. exact Harr.
      - unfold associationDriver in Hass0.
        destruct (table_lookup port_id_eq_dec (associated_port a0) (port_table d)) as [p0|]; [|contradiction].
        destruct (port_direction p0), (association_binding a0); try contradiction;
          try (destruct (memberb symbol_id_eq_dec (port_internal p0) clocks); [contradiction|]);
          destruct Hass0 as [E|[]]; discriminate. }
    destruct HvalWf as [lv Hval].
    set (spAll := reads d (continuous_value c) ++ indices d (continuous_target c)).
    assert (Hspan : Forall (ReadSpan d) spAll)
      by (apply Forall_app; split; [exact (reads_read_span d _ lv W Hval) | exact (target_read_span d W _ _ ltgt Htgt)]).
    assert (Ag : EnvAgreesOn d spAll (fullEnv (enter n1)) (fullEnv (enter n2))).
    { apply (envAgreesOn_of_fullOf d s1 s2 (driver_path drv) n1 n2 spAll W Fit1 Fit2 D1 D2 Hspan).
      intros sym bit [sp [Hsp Hcov]]. apply NoCh.
      unfold DriverReadLane, DriverReadSpans. rewrite Hbody.
      exists sp. split; [apply in_map; exact Hsp | exact Hcov]. }
    assert (HcovIdx : forall sp, In sp (indicesIn d emptyEnv (continuous_target c)) -> SpanCoveredBy spAll sp).
    { rewrite indicesIn_emptyEnv_eq. intros sp Hsp bit Hbit.
      exists sp. split; [apply in_or_app; now right | exact (conj eq_refl Hbit)]. }
    assert (HcovVal : forall sp, In sp (readsIn d emptyEnv (continuous_value c)) -> SpanCoveredBy spAll sp).
    { rewrite readsIn_emptyEnv_eq. intros sp Hsp bit Hbit.
      exists sp. split; [apply in_or_app; now left | exact (conj eq_refl Hbit)]. }
    unfold resolveTarget, runExpr.
    rewrite (proj1 (resolvePartialTarget_read_locality d d W (evalCompat_refl d)
      (last (driver_path drv) (rootInstance d)) h emptyEnv spAll _ _
      (win_agrees_static d W _ h _) Ev1 Ev2 Ag) (continuous_target c) ltgt Htgt HcovIdx).
    rewrite (evalDemand_read_locality d d W (evalCompat_refl d)
      (last (driver_path drv) (rootInstance d)) h emptyEnv spAll _ _
      (win_agrees_static d W _ h _) Ev1 Ev2 Ag (continuous_value c) lv Hval HcovVal).
    destruct (resolvePartialTarget d _ _ (fullEnv (enter n2)) (continuous_target c)) as [a| | | |] eqn:Ha;
      cbn [next]; try reflexivity.
    destruct (evalDemand d _ _ (fullEnv (enter n2)) (continuous_value c)) as [v| | | |];
      cbn [next]; try reflexivity.
    pose proof (store_read_locality d spAll _ _ a v Ev1 Ev2 Ag
      (fun l0 k0 E => resolved_root_decl d W _ _ (fullEnv (enter n2)) _ ltgt l0 k0 Htgt
        ltac:(rewrite <- E; exact Ha))) as Hst.
    destruct (store d (fullEnv (enter n1)) a v), (store d (fullEnv (enter n2)) a v);
      cbn [EnvPairResultAgrees next] in Hst |- *; try discriminate; reflexivity.
  - (* ProcessDriver *)
    destruct Orig as [p [InProc [_ _]]].
    pose proof (proj2 (lookup_spec process_id_eq_dec (process_table d) id p
      (origin_process_unique d Valid)) InProc) as Tp.
    rewrite Tp. cbn [require next].
    pose proof (wf_process_stmt d id p W InProc) as HwfP.
    pose proof (body_reads_read_span d (process_owner p) (process_scope p) p W HwfP
      (wf_observe_site d (InstanceOwner (process_owner p)) (process_scope p) (process_body p) HwfP)) as Hspan.
    assert (Ag : EnvAgreesOn d (bodyReads d p) (fullEnv (enter n1)) (fullEnv (enter n2))).
    { apply (envAgreesOn_of_fullOf d s1 s2 (driver_path drv) n1 n2 (bodyReads d p) W Fit1 Fit2 D1 D2 Hspan).
      intros sym bit [sp [Hsp Hcov]]. apply NoCh.
      unfold DriverReadLane, DriverReadSpans. rewrite Hbody, Tp.
      exists sp. split; [apply in_map; exact Hsp | exact Hcov]. }
    unfold processEffect.
    pose proof (activateFootprintChecked_read_locality d W id h p _ _ InProc Ev1 Ev2 Ag) as Hact.
    destruct (activateFootprintChecked d h p (fullEnv (enter n1))) as [[[a1 bs1] ns1]| | | |];
    destruct (activateFootprintChecked d h p (fullEnv (enter n2))) as [[[a2 bs2] ns2]| | | |];
      cbn [ActivateResultAgrees next] in Hact |- *; try discriminate; try reflexivity.
    destruct Hact as [-> [-> _]]. reflexivity.
  - (* InputDriver *)
    destruct Orig as [-> [_ [sub [a [p [_ [_ [_ [_ [_ [Tp [Hpo [Hdir [HwfP [Hbind _]]]]]]]]]]]]]]].
    rewrite Tp. cbn [require next].
    destruct (shapeOf d (port_type p)) as [l|]; cbn [require next]; [|reflexivity].
    unfold BindingOK in Hbind. rewrite Hdir in Hbind.
    destruct binding as [x|x| | |]; try contradiction.
    + (* InputValue *)
      destruct Hbind as [[_ [lx Hx]] _].
      pose proof (reads_read_span d x lx W Hx) as Hspan.
      assert (Ag : EnvAgreesOn d (reads d x) (fullEnv (enter n1)) (fullEnv (enter n2))).
      { apply (envAgreesOn_of_fullOf d s1 s2 (driver_path drv) n1 n2 (reads d x) W Fit1 Fit2 D1 D2 Hspan).
        intros sym bit [sp [Hsp Hcov]]. apply NoCh.
        unfold DriverReadLane, DriverReadSpans. rewrite Hbody.
        exists sp. split; [apply in_map; exact Hsp | exact Hcov]. }
      unfold runExpr.
      rewrite (evalDemand_read_locality d d W (evalCompat_refl d)
        (last (driver_path drv) (rootInstance d)) h emptyEnv (reads d x) _ _
        (win_agrees_static d W _ h _) Ev1 Ev2 Ag x lx Hx
        (fun sp Hsp bit Hbit => ex_intro _ sp (conj (eq_rect _ (In sp) Hsp _ (readsIn_emptyEnv_eq d x)) (conj eq_refl Hbit)))).
      reflexivity.
    + (* InputDefault *)
      destruct Hbind as [[_ [lx Hx]] _].
      rewrite !partialNode_fullOf.
      destruct (descend (driver_path drv ++ [child]) s1) as [sc1|] eqn:Dc1;
      destruct (descend (driver_path drv ++ [child]) s2) as [sc2|] eqn:Dc2;
        cbn [next]; try reflexivity;
        try (exfalso; destruct (proj1 (Sk (driver_path drv ++ [child])) (ex_intro _ sc1 Dc1)); congruence);
        try (exfalso; destruct (proj2 (Sk (driver_path drv ++ [child])) (ex_intro _ sc2 Dc2)); congruence).
      pose proof (eventStateFit_node_props d s1 (driver_path drv ++ [child]) (fullEnv (enter sc1)) W Fit1
        ltac:(rewrite partialNode_fullOf, Dc1; reflexivity)) as Esc1.
      pose proof (eventStateFit_node_props d s2 (driver_path drv ++ [child]) (fullEnv (enter sc2)) W Fit2
        ltac:(rewrite partialNode_fullOf, Dc2; reflexivity)) as Esc2.
      pose proof (reads_read_span d x lx W Hx) as Hspan.
      assert (Ag : EnvAgreesOn d (reads d x) (fullEnv (enter sc1)) (fullEnv (enter sc2))).
      { apply (envAgreesOn_of_fullOf d s1 s2 (driver_path drv ++ [child]) sc1 sc2 (reads d x) W Fit1 Fit2 Dc1 Dc2 Hspan).
        intros sym bit [sp [Hsp Hcov]]. apply NoCh.
        unfold DriverReadLane, DriverReadSpans. rewrite Hbody.
        exists sp. split; [apply in_map; exact Hsp | exact Hcov]. }
      unfold runExpr.
      rewrite (evalDemand_read_locality d d W (evalCompat_refl d)
        child h emptyEnv (reads d x) _ _
        (win_agrees_static d W _ h _) Esc1 Esc2 Ag x lx Hx
        (fun sp Hsp bit Hbit => ex_intro _ sp (conj (eq_rect _ (In sp) Hsp _ (readsIn_emptyEnv_eq d x)) (conj eq_refl Hbit)))).
      reflexivity.
    + (* RoutedClock: impossible in enumerateDrivers *)
      destruct (enumerateDrivers_origin d clocks (fun _ => false) drv InDrv) as [e [_ [_ Eb]]].
      rewrite Hbody in Eb.
      inversion Eb as [| |child0 sub0 a0 b0 _ _ _ _ Hass0 |]; subst.
      unfold associationDriver in Hass0.
      destruct (table_lookup port_id_eq_dec (associated_port a0) (port_table d)) as [p0|]; [|contradiction].
      destruct (port_direction p0), (association_binding a0); try contradiction;
        try (destruct (memberb symbol_id_eq_dec (port_internal p0) clocks); [contradiction|]);
        destruct Hass0 as [E|[]]; discriminate.
  - (* OutputDriver *)
    destruct Orig as [-> [_ [sub [a [p [_ [_ [_ [_ [_ [Tp [Hpo [Hdir [HwfP [Hbind [_ HtgtEx]]]]]]]]]]]]]]]].
    rewrite Tp. cbn [require next].
    rewrite !partialNode_fullOf.
    destruct (descend (driver_path drv ++ [child]) s1) as [sc1|] eqn:Dc1;
    destruct (descend (driver_path drv ++ [child]) s2) as [sc2|] eqn:Dc2;
      cbn [next]; try reflexivity;
      try (exfalso; destruct (proj1 (Sk (driver_path drv ++ [child])) (ex_intro _ sc1 Dc1)); congruence);
      try (exfalso; destruct (proj2 (Sk (driver_path drv ++ [child])) (ex_intro _ sc2 Dc2)); congruence).
    pose proof (eventStateFit_node_props d s1 (driver_path drv ++ [child]) (fullEnv (enter sc1)) W Fit1
      ltac:(rewrite partialNode_fullOf, Dc1; reflexivity)) as Esc1.
    pose proof (eventStateFit_node_props d s2 (driver_path drv ++ [child]) (fullEnv (enter sc2)) W Fit2
      ltac:(rewrite partialNode_fullOf, Dc2; reflexivity)) as Esc2.
    pose proof (portSpan_read_span d W id p HwfP) as HpsSpan.
    assert (AgSub : EnvAgreesOn d [portSpan d p] (fullEnv (enter sc1)) (fullEnv (enter sc2))).
    { apply (envAgreesOn_of_fullOf d s1 s2 (driver_path drv ++ [child]) sc1 sc2 [portSpan d p]
        W Fit1 Fit2 Dc1 Dc2 (Forall_cons _ HpsSpan (Forall_nil _))).
      intros sym bit [sp [[<-|[]] Hcov]]. apply NoCh.
      unfold DriverReadLane, DriverReadSpans. rewrite Hbody, Tp.
      exists (portSpan d p). split; [now left | exact Hcov]. }
    assert (HreadEq : readPartial (fullEnv (enter sc1)) (InstanceSlot (port_internal p)) =
                      readPartial (fullEnv (enter sc2)) (InstanceSlot (port_internal p))).
    { destruct HpsSpan as [decl [l [Td [Sh Hbound]]]].
      unfold portSpan, whole in Td. cbn [storage] in Td.
      assert (ShP : shapeOf d (port_type p) = Some l).
      { destruct HwfP as [_ [decl' [InSym' [_ [_ [h1 [h2 [l' [AtP AtS]]]]]]]]].
        pose proof (proj2 (lookup_spec symbol_id_eq_dec (symbol_table d) (port_internal p) decl'
          (proj1 (proj2 (proj2 (proj1 W))))) InSym') as Td'.
        assert (decl' = decl) by congruence. subst decl'.
        pose proof (shape_complete d (symbol_type decl) l' W (ex_intro _ h2 AtS)) as Sh'.
        assert (l' = l) by congruence. subst l'.
        exact (shape_complete d (port_type p) l W (ex_intro _ h1 AtP)). }
      assert (Hin0 : LaneInSpans [portSpan d p] (port_internal p) 0%N).
      { exists (portSpan d p). split; [now left|]. unfold SpanCoversLane, portSpan, whole, bitsIn. cbn [storage low high].
        rewrite ShP. pose proof (sizeOf_positive l). split; [reflexivity | lia]. }
      destruct (proj2 AgSub (port_internal p) 0%N Hin0) as [Hdom _].
      unfold readPartial, partialLookup, fetch.
      destruct (lookup (partialData (fullEnv (enter sc1))) (InstanceSlot (port_internal p))) as [v1|] eqn:L1;
      destruct (lookup (partialData (fullEnv (enter sc2))) (InstanceSlot (port_internal p))) as [v2|] eqn:L2;
        cbn [option_map next]; try reflexivity.
      - destruct Esc1 as [_ [Wt1 _]]. destruct Esc2 as [_ [Wt2 _]].
        pose proof (Wt1 (InstanceSlot (port_internal p)) v1 decl l L1 Td Sh) as C1.
        pose proof (Wt2 (InstanceSlot (port_internal p)) v2 decl l L2 Td Sh) as C2.
        apply partialValueAgreesOn_demand.
        split; [exact (sameShape_of_conforms l v1 v2 C1 C2)|].
        intros bit Bit _. cbn [partialPayload knownMask] in Bit |- *.
        rewrite (valueWidth_conforms l v1 C1) in Bit.
        assert (Hinb : LaneInSpans [portSpan d p] (port_internal p) bit).
        { exists (portSpan d p). split; [now left|]. unfold SpanCoversLane, portSpan, whole, bitsIn. cbn [storage low high].
          rewrite ShP. split; [reflexivity | lia]. }
        exact (proj2 (proj2 AgSub (port_internal p) bit Hinb) v1 v2 L1 L2).
      - exfalso. pose proof (proj2 Hdom eq_refl). congruence.
      - exfalso. pose proof (proj1 Hdom eq_refl). congruence. }
    rewrite HreadEq.
    destruct (readPartial (fullEnv (enter sc2)) (InstanceSlot (port_internal p))) as [val| | | |];
      cbn [next]; try reflexivity.
    destruct binding as [| |tgt ctxOut| |]; cbn [captureOutput]; try reflexivity.
    destruct (HtgtEx tgt ctxOut eq_refl) as [ltgt Htgt].
    pose proof (target_read_span d W _ tgt ltgt Htgt) as Hspan.
    assert (AgPar : EnvAgreesOn d (indices d tgt) (fullEnv (enter n1)) (fullEnv (enter n2))).
    { apply (envAgreesOn_of_fullOf d s1 s2 (driver_path drv) n1 n2 (indices d tgt) W Fit1 Fit2 D1 D2 Hspan).
      intros sym bit [sp [Hsp Hcov]]. apply NoCh.
      unfold DriverReadLane, DriverReadSpans. rewrite Hbody, Tp.
      exists sp. split; [right; apply in_map; exact Hsp | exact Hcov]. }
    unfold resolveTarget.
    rewrite (proj1 (resolvePartialTarget_read_locality d d W (evalCompat_refl d)
      (last (driver_path drv) (rootInstance d)) h emptyEnv (indices d tgt) _ _
      (win_agrees_static d W _ h _) Ev1 Ev2 AgPar) tgt ltgt Htgt
      (fun sp Hsp bit Hbit => ex_intro _ sp (conj (eq_rect _ (In sp) Hsp _ (indicesIn_emptyEnv_eq d tgt)) (conj eq_refl Hbit)))).
    destruct (resolvePartialTarget d _ _ (fullEnv (enter n2)) tgt) as [addr| | | |] eqn:Ha;
      cbn [next]; try reflexivity.
    destruct (runOutput d val ctxOut) as [vo| | | |]; cbn [next]; try reflexivity.
    pose proof (store_read_locality d (indices d tgt) _ _ addr vo Ev1 Ev2 AgPar
      (fun l0 k0 E => resolved_root_decl d W _ _ (fullEnv (enter n2)) _ ltgt l0 k0 Htgt
        ltac:(rewrite <- E; exact Ha))) as Hst.
    destruct (store d (fullEnv (enter n1)) addr vo), (store d (fullEnv (enter n2)) addr vo);
      cbn [EnvPairResultAgrees next] in Hst |- *; try discriminate; reflexivity.
  - (* ExternalDriver: impossible when external = fun _ => false *)
    destruct Orig as [_ [Hext _]]. discriminate.
Qed.

Theorem isolatedEdge_read_locality d h id p path s1 s2 n1 n2 :
  WF d ->
  In (id, p) (process_table d) ->
  EventStateFit d s1 ->
  EventStateFit d s2 ->
  descend path s1 = Some n1 ->
  descend path s2 = Some n2 ->
  (forall q sym bit, EdgeReadLane d path p q sym bit -> ~ ChangedLane s1 s2 q sym bit) ->
  isolatedEdge d h (fullEnv (enter n1)) p =
  isolatedEdge d h (fullEnv (enter n2)) p.
Proof.
  intros W InProc Fit1 Fit2 D1 D2 NoCh.
  pose proof (eventStateFit_node_props d s1 path (fullEnv (enter n1)) W Fit1
    ltac:(rewrite partialNode_fullOf, D1; reflexivity)) as Ev1.
  pose proof (eventStateFit_node_props d s2 path (fullEnv (enter n2)) W Fit2
    ltac:(rewrite partialNode_fullOf, D2; reflexivity)) as Ev2.
  pose proof (wf_process_stmt d id p W InProc) as HwfP.
  pose proof (body_reads_read_span d (process_owner p) (process_scope p) p W HwfP
    (wf_observe_site d (InstanceOwner (process_owner p)) (process_scope p) (process_body p) HwfP)) as Hspan.
  assert (Ag : EnvAgreesOn d (bodyReads d p) (fullEnv (enter n1)) (fullEnv (enter n2))).
  { apply (envAgreesOn_of_fullOf d s1 s2 path n1 n2 (bodyReads d p) W Fit1 Fit2 D1 D2 Hspan).
    intros sym bit [sp [Hsp Hcov]]. apply NoCh.
    split; [reflexivity | exists sp; exact (conj Hsp Hcov)]. }
  unfold isolatedEdge.
  pose proof (activateFootprintChecked_read_locality d W id h p _ _ InProc Ev1 Ev2 Ag) as Hact.
  destruct (activateFootprintChecked d h p (fullEnv (enter n1))) as [[[a1 bs1] ns1]| | | |];
  destruct (activateFootprintChecked d h p (fullEnv (enter n2))) as [[[a2 bs2] ns2]| | | |];
    cbn [ActivateResultAgrees next fst snd] in Hact |- *; try discriminate; try reflexivity.
  destruct Hact as [-> [-> _]]. reflexivity.
Qed.

Theorem isolatedEdge_of_stateMatches_and_unchanged d h id p path settled ep s_pre s_now n_now bs ns :
  WF d ->
  In (id, p) (process_table d) ->
  StateMatches d settled s_pre ->
  EventStateFit d s_now ->
  partialNode path settled = Done ep ->
  descend path s_now = Some n_now ->
  isolatedEdge d h ep p = Done (bs, ns) ->
  (forall q sym bit, EdgeReadLane d path p q sym bit -> ~ ChangedLane s_pre s_now q sym bit) ->
  isolatedEdge d h (fullEnv (enter n_now)) p = Done (bs, ns).
Proof.
  intros W InProc Hmatch FitNow Hpn DnNow Hie NoCh.
  destruct Hmatch as [FitPre [SkPre ExtPre]] eqn:Hm.
  pose proof (eventStateFit_sameSkeleton d s_pre s_now FitPre FitNow) as SkPN.
  destruct (proj2 (SkPN path) (ex_intro _ n_now DnNow)) as [n_pre DnPre].
  assert (Hgrowth : ContextualStorageLe d ep (fullEnv (enter n_pre))).
  { pose proof (stateMatches_node_growth d settled s_pre Hmatch path) as Hng.
    destruct (Hng ep Hpn) as [e_pre [HpnPre Hle]].
    rewrite partialNode_fullOf, DnPre in HpnPre. injection HpnPre as <-. exact Hle. }
  assert (HiePre : isolatedEdge d h (fullEnv (enter n_pre)) p = Done (bs, ns)).
  { unfold isolatedEdge in Hie |- *.
    apply next_done in Hie as [[[aft bs'] ns'] [Hact [= <- <-]]].
    destruct (checked_activation_growth d h p ep (fullEnv (enter n_pre)) aft bs' ns' Hgrowth Hact)
      as [aft' [Hact' _]].
    rewrite Hact'. reflexivity. }
  rewrite <- HiePre. symmetry.
  exact (isolatedEdge_read_locality d h id p path s_pre s_now n_pre n_now W InProc FitPre FitNow DnPre DnNow NoCh).
Qed.


(* ========================================================================= *)
(* 4a. WriteTargetsFit Bridges and Write Footprints                          *)
(* ========================================================================= *)

Lemma pathOwner_last d path owner :
  PathOwner d path owner -> last path (rootInstance d) = owner.
Proof.
  unfold PathOwner. intro H.
  assert (Hlast : forall (l : list InstanceId) x y, l <> [] -> last l x = last l y).
  { induction l as [|a [|b tl] IH]; intros x y Hne; try contradiction; [reflexivity|].
    cbn [last]. apply IH. discriminate. }
  assert (G : forall root p o, Selected d root p o -> last p root = o).
  { clear -d Hlast. intros root p o S. induction S as [i|i e j rest k _ _ S' IH].
    - reflexivity.
    - destruct rest as [|r rs]; [cbn; inversion S'; reflexivity|].
      rewrite (Hlast (j :: r :: rs) i j ltac:(discriminate)). exact IH. }
  exact (G (rootInstance d) path owner H).
Qed.

Lemma slotLayout_declared_static d (W : WF d) owner sym l :
  SlotLayout d owner (InstanceSlot sym) l ->
  exists decl,
    DeclaredStaticSymbol d owner sym decl /\
    shapeOf d (symbol_type decl) = Some l.
Proof.
  intros [s [decl [Td [So At]]]].
  pose proof (slotOf_instance_symbol owner s decl sym So) as ->.
  assert (Hst : Storage d decl).
  { destruct W as [_ [_ [_ [_ [_ [_ [Ds _]]]]]]].
    rewrite Forall_forall in Ds.
    exact (proj1 (proj2 (Ds (sym, decl) (lookup_in _ _ _ _ Td)))). }
  exists decl. split; [|exact (shape_complete d (symbol_type decl) l W At)].
  unfold DeclaredStaticSymbol.
  pose proof So as So'. unfold slotOf in So'.
  destruct (value_role decl) eqn:Hr, (symbol_owner decl) eqn:Ho; try discriminate;
    try match type of So' with context [instance_id_eq_dec ?a ?b] =>
      destruct (instance_id_eq_dec a b); try discriminate end;
    unfold Storage in Hst; rewrite Hr in Hst;
    repeat match goal with H : _ /\ _ |- _ => destruct H end;
    repeat split; assumption.
Qed.

Lemma resolved_traceSegment_slotLayout d (W : WF d) owner run env l :
  forall shape a,
    WFTarget d (InstanceOwner owner) l shape ->
    resolvePartialTarget d owner run env l = Done a ->
    forall path lo n seg,
      traceSegment a path lo n = Some seg ->
      exists ls, SlotLayout d owner (slot (leaf seg)) ls.
Proof.
  induction l as [ann i|ann y IH s|ann y IH fi|ann ys IH| |y IH ys T]
    using LValue_mut with (P0 := fun _ => True); try exact I.
  - intros shape a Hwf Hres path lo n seg Htr.
    pose proof (target_shape d owner run env _ _ shape a (proj1 (proj1 W)) Hwf Hres) as Hsh.
    cbn [resolvePartialTarget] in Hres.
    apply next_done in Hres as [l0 [_ Hres]].
    apply next_done in Hres as [k [Hdest [= <-]]].
    cbn [addressLayout] in Hsh. subst l0.
    cbn [traceSegment] in Htr. injection Htr as <-. cbn [leaf slot].
    apply destination_exact in Hdest.
    exists shape.
    exact (proj1 (target_root_info d W (fun t z => shape_complete d t z W) owner ann i shape k _ Hwf Hdest)).
  - intros shape a Hwf Hres path lo n seg Htr.
    destruct Hwf as [Wp [_ [_ [base [Hy _]]]]].
    cbn [resolvePartialTarget] in Hres.
    apply next_done in Hres as [l0 [_ Hres]].
    apply next_done in Hres as [b [Hb Hres]].
    apply next_done in Hres as [w [_ Hres]].
    apply next_done in Hres as [u [_ [= <-]]].
    cbn [traceSegment] in Htr. destruct u as [off len|idx|idx cnt].
    + exact (IH base b (conj (writeAtom_writePath _ _ _ Wp) Hy) Hb _ _ _ _ Htr).
    + exact (IH base b (conj (writeAtom_writePath _ _ _ Wp) Hy) Hb _ _ _ _ Htr).
    + destruct path as [|j rest]; [discriminate|].
      destruct (Nat.ltb j cnt); [exact (IH base b (conj (writeAtom_writePath _ _ _ Wp) Hy) Hb _ _ _ _ Htr) | discriminate].
  - intros shape a Hwf Hres path lo n seg Htr.
    destruct shape as [p|]; [|destruct Hwf as [_ [_ F]]; contradiction].
    destruct Hwf as [Wp [_ [[q Hy] _]]].
    cbn [resolvePartialTarget] in Hres.
    apply next_done in Hres as [l0 [_ Hres]].
    apply next_done in Hres as [b [Hb Hres]].
    apply next_done in Hres as [u [_ [= <-]]].
    cbn [traceSegment] in Htr. destruct u as [off len|idx|idx cnt].
    + exact (IH (Packed q) b (conj (writeAtom_writePath _ _ _ Wp) Hy) Hb _ _ _ _ Htr).
    + exact (IH (Packed q) b (conj (writeAtom_writePath _ _ _ Wp) Hy) Hb _ _ _ _ Htr).
    + destruct path as [|j rest]; [discriminate|].
      destruct (Nat.ltb j cnt); [exact (IH (Packed q) b (conj (writeAtom_writePath _ _ _ Wp) Hy) Hb _ _ _ _ Htr) | discriminate].
  - intros shape a Hwf Hres path lo n seg Htr.
    cbn [resolvePartialTarget] in Hres.
    apply next_done in Hres as [l0 [_ Hres]].
    apply next_done in Hres as [bs [_ [= <-]]].
    cbn [traceSegment] in Htr. discriminate.
Qed.

Lemma resolved_segments_slotLayout d (W : WF d) owner run env :
  (forall l shape a,
    WFTarget d (InstanceOwner owner) l shape ->
    resolvePartialTarget d owner run env l = Done a ->
    forall ss, segments a = Done ss ->
    forall seg, In seg ss -> exists ls, SlotLayout d owner (slot (leaf seg)) ls) /\
  (forall ls w aa,
    WritePaths d (InstanceOwner owner) ls ->
    SeqWidth d (targetViews ls) w ->
    resolvePartialTargets d owner run env ls = Done aa ->
    forall ss, segmentsAll aa = Done ss ->
    forall seg, In seg ss -> exists ls0, SlotLayout d owner (slot (leaf seg)) ls0).
Proof.
  apply (LValue_all_ind
    (fun l => forall shape a,
      WFTarget d (InstanceOwner owner) l shape ->
      resolvePartialTarget d owner run env l = Done a ->
      forall ss, segments a = Done ss ->
      forall seg, In seg ss -> exists ls, SlotLayout d owner (slot (leaf seg)) ls)
    (fun ls => forall w aa,
      WritePaths d (InstanceOwner owner) ls ->
      SeqWidth d (targetViews ls) w ->
      resolvePartialTargets d owner run env ls = Done aa ->
      forall ss, segmentsAll aa = Done ss ->
      forall seg, In seg ss -> exists ls0, SlotLayout d owner (slot (leaf seg)) ls0)).
  - intros ann i shape a Hwf Hres ss Hs seg InS.
    pose proof (resolved_traceSegment_slotLayout d W owner run env (LSymbol ann i) shape a Hwf Hres) as Htr.
    cbn [resolvePartialTarget] in Hres.
    apply next_done in Hres as [l0 [_ Hres]].
    apply next_done in Hres as [k [_ [= <-]]].
    cbn [segments] in Hs. unfold singleSegment in Hs.
    destruct l0 as [p|]; [|discriminate].
    apply next_done in Hs as [s0 [Ts [= <-]]]. apply require_done in Ts.
    destruct InS as [<-|[]]. exact (Htr _ _ _ _ Ts).
  - intros ann y _ s shape a Hwf Hres ss Hs seg InS.
    pose proof (resolved_traceSegment_slotLayout d W owner run env (LSelect ann y s) shape a Hwf Hres) as Htr.
    cbn [resolvePartialTarget] in Hres.
    apply next_done in Hres as [l0 [_ Hres]].
    apply next_done in Hres as [b [_ Hres]].
    apply next_done in Hres as [w [_ Hres]].
    apply next_done in Hres as [u [_ [= <-]]].
    cbn [segments] in Hs. unfold singleSegment in Hs.
    destruct l0 as [p|]; [|discriminate].
    apply next_done in Hs as [s0 [Ts [= <-]]]. apply require_done in Ts.
    destruct InS as [<-|[]]. exact (Htr _ _ _ _ Ts).
  - intros ann y _ fi shape a Hwf Hres ss Hs seg InS.
    pose proof (resolved_traceSegment_slotLayout d W owner run env (LMember ann y fi) shape a Hwf Hres) as Htr.
    cbn [resolvePartialTarget] in Hres.
    apply next_done in Hres as [l0 [_ Hres]].
    apply next_done in Hres as [b [_ Hres]].
    apply next_done in Hres as [u [_ [= <-]]].
    cbn [segments] in Hs. unfold singleSegment in Hs.
    destruct l0 as [p|]; [|discriminate].
    apply next_done in Hs as [s0 [Ts [= <-]]]. apply require_done in Ts.
    destruct InS as [<-|[]]. exact (Htr _ _ _ _ Ts).
  - intros ann ys IHys shape a Hwf Hres ss Hs seg InS.
    destruct shape as [p|]; [|destruct Hwf as [_ [_ F]]; contradiction].
    destruct Hwf as [Wp [_ [w [Sw _]]]].
    cbn [resolvePartialTarget] in Hres.
    apply next_done in Hres as [l0 [_ Hres]].
    apply next_done in Hres as [bs [Hbs [= <-]]].
    cbn [segments] in Hs. exact (IHys w bs Wp Sw Hbs ss Hs seg InS).
  - intros w aa _ _ Hres ss Hs seg InS.
    cbn [resolvePartialTargets] in Hres. injection Hres as <-.
    cbn [segmentsAll] in Hs. injection Hs as <-. contradiction.
  - intros y IHy rest IHrest w aa [Wy Wrest] [q [n [Hy [Hrest _]]]] Hres ss Hs seg InS.
    cbn [resolvePartialTargets] in Hres.
    apply next_done in Hres as [a [Ha Hres]].
    apply next_done in Hres as [tl [Htl [= <-]]].
    cbn [segmentsAll] in Hs.
    apply next_done in Hs as [s1 [Hs1 Hs]].
    apply next_done in Hs as [s2 [Hs2 [= <-]]].
    apply in_app_or in InS as [In1|In2].
    + exact (IHy (Packed q) a (conj Wy Hy) Ha s1 Hs1 seg In1).
    + exact (IHrest n tl Wrest Hrest Htl s2 Hs2 seg In2).
Qed.

Lemma resolved_writeTargetsFit d (W : WF d) owner run env l shape a v :
  WFTarget d (InstanceOwner owner) l shape ->
  resolvePartialTarget d owner run env l = Done a ->
  WriteTargetsFit d owner a v.
Proof.
  intros Hwf Hres.
  destruct a as [l0 k|l0 b u|l0 bs] eqn:Ea.
  - cbn [WriteTargetsFit].
    destruct l as [ann i| | |]; cbn [resolvePartialTarget] in Hres;
      try (repeat (apply next_done in Hres as [? [_ Hres]]); discriminate).
    pose proof (target_shape d owner run env _ _ shape (RootAt l0 k) (proj1 (proj1 W)) Hwf Hres) as Hsh.
    cbn [addressLayout] in Hsh. subst shape.
    apply next_done in Hres as [l1 [_ Hres]].
    apply next_done in Hres as [k0 [Hdest [= <- <-]]].
    apply destination_exact in Hdest.
    exact (proj1 (target_root_info d W (fun t z => shape_complete d t z W) owner ann i l1 k0 _ Hwf Hdest)).
  - cbn [WriteTargetsFit]. intros pieces Hprep p InP.
    unfold prepare in Hprep. destruct (conforms (addressLayout (Within l0 b u)) v); [|discriminate].
    apply next_done in Hprep as [ws [Hws Hsep]].
    destruct (separateb (map region ws)); [|discriminate]. injection Hsep as <-.
    destruct v as [x|xs].
    + apply next_done in Hws as [ss [Hss Hsp]].
      exact (proj1 (resolved_segments_slotLayout d W owner run env) l shape _ Hwf Hres ss Hss
        (region p) (splitPacked_regions_in x ss _ ws Hsp p InP)).
    + destruct (collect_in _ _ _ _ Hws InP) as [entry [_ Hap]].
      unfold arrayPiece in Hap. apply next_done in Hap as [seg [Htr [= <-]]].
      apply require_done in Htr.
      exact (resolved_traceSegment_slotLayout d W owner run env l shape _ Hwf Hres _ _ _ _ Htr).
  - cbn [WriteTargetsFit]. intros pieces Hprep p InP.
    unfold prepare in Hprep. destruct (conforms (addressLayout (Joined l0 bs)) v); [|discriminate].
    apply next_done in Hprep as [ws [Hws Hsep]].
    destruct (separateb (map region ws)); [|discriminate]. injection Hsep as <-.
    destruct v as [x|xs].
    + apply next_done in Hws as [ss [Hss Hsp]].
      exact (proj1 (resolved_segments_slotLayout d W owner run env) l shape _ Hwf Hres ss Hss
        (region p) (splitPacked_regions_in x ss _ ws Hsp p InP)).
    + destruct (collect_in _ _ _ _ Hws InP) as [entry [_ Hap]].
      unfold arrayPiece in Hap. apply next_done in Hap as [seg [Htr [= <-]]].
      apply require_done in Htr.
      exact (resolved_traceSegment_slotLayout d W owner run env l shape _ Hwf Hres _ _ _ _ Htr).
Qed.

Lemma alternatives_wf d o k s :
  WFStmt d o k s ->
  Forall (fun ts => WFStmt d o k (snd ts)) (fst (alternatives s)) /\
  match snd (alternatives s) with Some z => WFStmt d o k z | None => True end.
Proof.
  revert s. fix IH 1. intros s Hwf.
  destruct s as [| | | | |a [| | |] x yes no| | | | |];
    try solve [cbn [alternatives fst snd]; split; [apply Forall_nil | exact Hwf]].
  cbn [WFStmt] in Hwf. destruct Hwf as [_ [Hyes Hno]].
  cbn [alternatives prependTest fst snd]. destruct no as [z|].
  - destruct (IH z Hno) as [Ha Hf]. split; [constructor; [exact Hyes | exact Ha] | exact Hf].
  - split; [constructor; [exact Hyes | apply Forall_nil] | exact I].
Qed.

Lemma branches_wf d o k x yes no :
  WFStmt d o k yes ->
  (match no with Some z => WFStmt d o k z | None => True end) ->
  Forall (fun ts => WFStmt d o k (snd ts)) (fst (branches x yes no)) /\
  match snd (branches x yes no) with Some z => WFStmt d o k z | None => True end.
Proof.
  intros Hyes Hno. unfold branches, prependTest. cbn [fst snd].
  destruct no as [z|].
  - destruct (alternatives_wf d o k z Hno) as [Ha Hf].
    split; [constructor; [exact Hyes | exact Ha] | exact Hf].
  - split; [constructor; [exact Hyes | apply Forall_nil] | exact I].
Qed.

Lemma cases_wf d o k arms :
  WFArms d o k arms ->
  Forall (fun ts => WFStmt d o k (snd ts)) (fst (cases arms)) /\
  match snd (cases arms) with Some z => WFStmt d o k z | None => True end.
Proof.
  induction arms as [|a ls body tail IH|a body tail IH]; cbn [WFArms cases fst snd]; intro H.
  - split; [apply Forall_nil | exact I].
  - destruct H as [Hb Ht]. destruct (IH Ht) as [Ha Hf].
    split; [constructor; [exact Hb | exact Ha] | exact Hf].
  - destruct H as [Hb Ht]. destruct (IH Ht) as [Ha _].
    split; [exact Ha | exact Hb].
Qed.

Lemma runStmtPartial_writeTargetsFit d (W : WF d) owner h :
  forall s scope e ex bs ns,
    WFStmt d (InstanceOwner owner) scope s ->
    runStmtPartial d owner h s e = Done (ex, (bs, ns)) ->
    Forall (fun w => WriteTargetsFit d owner (fst w) (snd w)) bs /\
    Forall (fun w => WriteTargetsFit d owner (fst w) (snd w)) ns.
Proof.
  induction h as [|n IH]; intros s scope e ex bs ns Hwf Hrun; [discriminate|].
  assert (Hfollowed : forall (a b : Command) e0 ex0 bs0 ns0,
    (forall ex1 bs1 ns1, a e0 = Done (ex1, (bs1, ns1)) ->
      Forall (fun w => WriteTargetsFit d owner (fst w) (snd w)) bs1 /\
      Forall (fun w => WriteTargetsFit d owner (fst w) (snd w)) ns1) ->
    (forall m1 bs1 ns1 ex2 bs2 ns2,
      a e0 = Done (PFellThrough m1, (bs1, ns1)) ->
      b m1 = Done (ex2, (bs2, ns2)) ->
      Forall (fun w => WriteTargetsFit d owner (fst w) (snd w)) bs2 /\
      Forall (fun w => WriteTargetsFit d owner (fst w) (snd w)) ns2) ->
    followedBy a b e0 = Done (ex0, (bs0, ns0)) ->
    Forall (fun w => WriteTargetsFit d owner (fst w) (snd w)) bs0 /\
    Forall (fun w => WriteTargetsFit d owner (fst w) (snd w)) ns0).
  { intros a b e0 ex0 bs0 ns0 Ha Hb Hf. unfold followedBy in Hf.
    apply next_done in Hf as [[ex1 [bs1 ns1]] [Ra Hf]]. cbn [fst snd] in Hf.
    destruct ex1 as [v1|m1].
    - injection Hf as <- <- <-. exact (Ha _ _ _ Ra).
    - apply next_done in Hf as [[ex2 [bs2 ns2]] [Rb [= <- <- <-]]].
      destruct (Ha _ _ _ Ra) as [Fb1 Fn1].
      destruct (Hb m1 bs1 ns1 ex2 bs2 ns2 Ra Rb) as [Fb2 Fn2].
      split; apply Forall_app; auto. }
  assert (Hseq : forall xs sc hdr e0 ex0 bs0 ns0,
    WFSeq d (InstanceOwner owner) sc hdr xs ->
    runSeq (runStmtPartial d owner n) xs e0 = Done (ex0, (bs0, ns0)) ->
    Forall (fun w => WriteTargetsFit d owner (fst w) (snd w)) bs0 /\
    Forall (fun w => WriteTargetsFit d owner (fst w) (snd w)) ns0).
  { induction xs as [|hd tl IHxs]; intros sc hdr e0 ex0 bs0 ns0 Wxs Rxs; cbn [runSeq skip] in Rxs.
    - injection Rxs as <- <- <-. split; constructor.
    - destruct Wxs as [_ [Whd Wtl]].
      eapply Hfollowed; [| |exact Rxs].
      + intros ex1 bs1 ns1 Rhd. exact (IH hd sc e0 ex1 bs1 ns1 Whd Rhd).
      + intros m1 bs1 ns1 ex2 bs2 ns2 _ Rtl. exact (IHxs sc hdr m1 ex2 bs2 ns2 Wtl Rtl). }
  assert (Hiter : forall test (body : Command) k j e0 ex0 bs0 ns0,
    (forall st ex1 bs1 ns1, body st = Done (ex1, (bs1, ns1)) ->
      Forall (fun w => WriteTargetsFit d owner (fst w) (snd w)) bs1 /\
      Forall (fun w => WriteTargetsFit d owner (fst w) (snd w)) ns1) ->
    iterate test body k j e0 = Done (ex0, (bs0, ns0)) ->
    Forall (fun w => WriteTargetsFit d owner (fst w) (snd w)) bs0 /\
    Forall (fun w => WriteTargetsFit d owner (fst w) (snd w)) ns0).
  { intros test body k. induction k as [|k' IHk]; intros j e0 ex0 bs0 ns0 Hbody R; cbn [iterate] in R;
      apply next_done in R as [[st|] [_ R]]; cbn [skip] in R; try discriminate.
    - injection R as <- <- <-. split; constructor.
    - eapply Hfollowed; [| |exact R].
      + intros ex1 bs1 ns1 Rb. exact (Hbody st ex1 bs1 ns1 Rb).
      + intros m1 bs1 ns1 ex2 bs2 ns2 _ Rrec. exact (IHk (N.succ j) m1 ex2 bs2 ns2 Hbody Rrec).
    - injection R as <- <- <-. split; constructor. }
  assert (Hbranch : forall sel q cs sc e0 ex0 bs0 ns0,
    Forall (fun ts => WFStmt d (InstanceOwner owner) sc (snd ts)) (fst cs) ->
    (match snd cs with Some z => WFStmt d (InstanceOwner owner) sc z | None => True end) ->
    branch d owner (statementBody (runStmtPartial d owner n)) (runStmtPartial d owner n) sel q cs e0 = Done (ex0, (bs0, ns0)) ->
    Forall (fun w => WriteTargetsFit d owner (fst w) (snd w)) bs0 /\
    Forall (fun w => WriteTargetsFit d owner (fst w) (snd w)) ns0).
  { intros sel q cs sc e0 ex0 bs0 ns0 Harms Hfb Rb. unfold branch in Rb.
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
      + rewrite HfbEq in Hfb. exact (IH ch sc e0 ex0 bs0 ns0 Hfb Rb).
      + rewrite Forall_forall in Harms. exact (IH ch sc e0 ex0 bs0 ns0 (Harms (t, ch) InT) Rb).
    - injection Rb as <- <- <-. split; constructor. }
  destruct s as [ann | ann sc nm xs | ann sym init | a | ann target op form conv
    | ann q x yes no | ann mode q x arms
    | ann sc init stop steps loop | ann sc arr dims loop | ann x loop | ann value];
    cbn [WFStmt] in Hwf; cbn [runStmtPartial execute] in Hrun.
  - cbn [skip] in Hrun. injection Hrun as <- <- <-. split; constructor.
  - destruct Hwf as [_ Wxs]. exact (Hseq xs sc None e ex bs ns Wxs Hrun).
  - apply next_done in Hrun as [m [_ [= <- <- <-]]]. split; constructor.
  - destruct Hwf as [_ [_ [l [Htgt _]]]].
    destruct (rhsFormb a); [|discriminate].
    unfold issueWrite in Hrun.
    apply next_done in Hrun as [[addr val] [Hcap Hrun]].
    cbn [capturePartialWrite] in Hcap.
    apply next_done in Hcap as [a0 [Hr Hcap]].
    apply next_done in Hcap as [v0 [_ [= <- <-]]].
    pose proof (resolved_writeTargetsFit d W owner _ e (assignment_target a) l a0 v0 Htgt Hr) as Wtf.
    destruct (assignment_kind a).
    + apply next_done in Hrun as [aft [_ [= <- <- <-]]].
      split; [destruct (sharedAddress a0); [constructor; [exact Wtf | constructor] | constructor] | constructor].
    + injection Hrun as <- <- <-. split; [constructor | constructor; [exact Wtf | constructor]].
  - destruct Hwf as [_ [_ [_ [_ [_ [_ [l [Htgt _]]]]]]]].
    unfold issueWrite in Hrun.
    apply next_done in Hrun as [[addr val] [Hcap Hrun]].
    cbn [capturePartialWrite] in Hcap.
    apply next_done in Hcap as [a0 [Hr Hcap]].
    apply next_done in Hcap as [v0 [_ [= <- <-]]].
    pose proof (resolved_writeTargetsFit d W owner _ e target l a0 v0 Htgt Hr) as Wtf.
    apply next_done in Hrun as [aft [_ [= <- <- <-]]].
    split; [destruct (sharedAddress a0); [constructor; [exact Wtf | constructor] | constructor] | constructor].
  - destruct Hwf as [_ [Hyes Hno]].
    destruct (branches_wf d (InstanceOwner owner) scope x yes no Hyes Hno) as [Ha Hf].
    exact (Hbranch None q (branches x yes no) scope e ex bs ns Ha Hf Hrun).
  - destruct Hwf as [_ Warms].
    apply next_done in Hrun as [v [_ Hrun]].
    apply next_done in Hrun as [bits [_ Hrun]].
    destruct (cases_wf d (InstanceOwner owner) scope arms Warms) as [Ha Hf].
    exact (Hbranch (Some (mode, bits)) q (cases arms) scope e ex bs ns Ha Hf Hrun).
  - destruct Hwf as [_ [Winit [_ [Wsteps Wloop]]]].
    eapply Hfollowed; [| |exact Hrun].
    + intros ex1 bs1 ns1 Ri. exact (Hseq init sc (Some true) e ex1 bs1 ns1 Winit Ri).
    + intros m1 bs1 ns1 ex2 bs2 ns2 _ Rl.
      eapply Hiter; [|exact Rl].
      intros st ex3 bs3 ns3 Rb.
      eapply Hfollowed; [| |exact Rb].
      * intros ex4 bs4 ns4 Rloop. exact (IH loop sc st ex4 bs4 ns4 Wloop Rloop).
      * intros m4 bs4 ns4 ex5 bs5 ns5 _ Rst. exact (Hseq steps sc (Some false) m4 ex5 bs5 ns5 Wsteps Rst).
  - destruct Hwf as [_ [_ [_ [_ Wloop]]]].
    eapply Hiter; [|exact Hrun].
    intros st ex1 bs1 ns1 Rloop. exact (IH loop sc st ex1 bs1 ns1 Wloop Rloop).
  - destruct Hwf as [_ Wloop].
    apply next_done in Hrun as [v [_ Hrun]].
    apply next_done in Hrun as [cnt [_ Hrun]].
    eapply Hiter; [|exact Hrun].
    intros st ex1 bs1 ns1 Rloop. exact (IH loop scope st ex1 bs1 ns1 Wloop Rloop).
  - destruct value; cbn [ReturnOK] in Hwf; contradiction.
Qed.

Lemma activate_writeTargetsFit d (W : WF d) id h p e after bs ns :
  In (id, p) (process_table d) ->
  activate d h p e = Done ((after, bs), ns) ->
  Forall (fun w => WriteTargetsFit d (process_owner p) (fst w) (snd w)) bs /\
  Forall (fun w => WriteTargetsFit d (process_owner p) (fst w) (snd w)) ns.
Proof.
  intros InProc Hact. unfold activate in Hact.
  apply next_done in Hact as [[[v|a] [bs0 ns0]] [Hrun Hres]]; cbn [fst snd] in Hres; [discriminate|].
  injection Hres as <- <- <-.
  exact (runStmtPartial_writeTargetsFit d W (process_owner p) h (process_body p)
    (process_scope p) (freshPartial e) (PFellThrough a) bs0 ns0
    (wf_process_stmt d id p W InProc) Hrun).
Qed.

Lemma activateFootprintChecked_writeTargetsFit d (W : WF d) id h p e after bs ns :
  In (id, p) (process_table d) ->
  activateFootprintChecked d h p e = Done ((after, bs), ns) ->
  Forall (fun w => WriteTargetsFit d (process_owner p) (fst w) (snd w)) bs /\
  Forall (fun w => WriteTargetsFit d (process_owner p) (fst w) (snd w)) ns.
Proof.
  intros InProc Hact.
  apply activation_checked_log_footprints in Hact as [Ha _].
  exact (activate_writeTargetsFit d W id h p e after bs ns InProc Ha).
Qed.

Theorem isolatedEdge_writeTargetsFit d (W : WF d) id h p path ep bs ns :
  In (id, p) (process_table d) ->
  PathOwner d path (process_owner p) ->
  isolatedEdge d h ep p = Done (bs, ns) ->
  (forall owner a v, PathOwner d path owner -> In (a, v) bs -> WriteTargetsFit d owner a v) /\
  (forall owner a v, PathOwner d path owner -> In (a, v) ns -> WriteTargetsFit d owner a v).
Proof.
  intros InProc Hpo Hie. unfold isolatedEdge in Hie.
  apply next_done in Hie as [[[aft bs0] ns0] [Hact [= <- <-]]].
  destruct (activateFootprintChecked_writeTargetsFit d W id h p ep aft bs0 ns0 InProc Hact) as [Fb Fn].
  rewrite Forall_forall in Fb, Fn.
  split; intros owner a v Hpo' Hin;
    pose proof (pathOwner_last d path (process_owner p) Hpo) as Hl1;
    pose proof (pathOwner_last d path owner Hpo') as Hl2;
    assert (HeqO : owner = process_owner p) by congruence; rewrite HeqO;
    [exact (Fb (a, v) Hin) | exact (Fn (a, v) Hin)].
Qed.

Theorem runDriver_writeTargetsFit d clocks h drv s eff :
  StaticValid d ->
  In drv (enumerateDrivers d clocks (fun _ => false)) ->
  runDriver d clocks emptyComb h drv (fullOf s) = Done eff ->
  forall w owner, In w eff -> PathOwner d (write_path w) owner ->
    WriteTargetsFit d owner (write_address w) (write_value w).
Proof.
  intros Valid InDrv Hrun w owner Hin Hpo.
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
    destruct Hin as [<-|[]]. cbn [write_path write_address write_value] in Hpo |- *.
    rewrite <- (pathOwner_last d (driver_path drv) owner Hpo).
    exact (resolved_writeTargetsFit d W _ _ env (continuous_target c) ltgt a v Htgt Hr).
  - destruct Orig as [p [InProc [Hown _]]].
    pose proof (proj2 (lookup_spec process_id_eq_dec (process_table d) id p
      (origin_process_unique d Valid)) InProc) as Tp.
    rewrite Tp in Hrun. cbn [require next] in Hrun.
    unfold processEffect in Hrun.
    apply next_done in Hrun as [[[aft bs] ns] [Hact Heff]].
    destruct ns; [|discriminate]. injection Heff as <-.
    apply in_map_iff in Hin as [[a v] [<- Hin]].
    cbn [write_path write_address write_value] in Hpo |- *.
    pose proof (pathOwner_last d (driver_path drv) owner Hpo) as Hl.
    rewrite Hl in Hown. subst owner.
    destruct (activateFootprintChecked_writeTargetsFit d W id h p env aft bs [] InProc Hact) as [Fb _].
    rewrite Forall_forall in Fb. exact (Fb (a, v) Hin).
  - destruct Orig as [-> [_ [sub [a [p [_ [_ [_ [_ [_ [Tp [HpoChild [Hdir [HwfP _]]]]]]]]]]]]]].
    rewrite Tp in Hrun. cbn [require next] in Hrun.
    apply next_done in Hrun as [l [Hl Hrun]]. apply require_done in Hl.
    apply next_done in Hrun as [val [Hval Hrun]].
    apply next_done in Hrun as [v [_ Heff]]. injection Heff as <-.
    destruct Hin as [<-|[]]. cbn [write_path write_address write_value WriteTargetsFit] in Hpo |- *.
    pose proof (pathOwner_last d (driver_path drv ++ [child]) owner Hpo) as HlLast.
    rewrite last_last in HlLast. subst owner.
    destruct HwfP as [_ [decl [InSym [HsymOwn [Hrole [h1 [h2 [l' [AtP AtS]]]]]]]]].
    pose proof (proj2 (lookup_spec symbol_id_eq_dec (symbol_table d) (port_internal p) decl
      (proj1 (proj2 (proj2 (proj1 W))))) InSym) as Td.
    pose proof (shape_complete d (port_type p) l' W (ex_intro _ h1 AtP)) as ShP.
    assert (l' = l) by congruence. subst l'.
    exists (port_internal p), decl. split; [exact Td|].
    split; [unfold slotOf; rewrite Hrole, Hdir, HsymOwn, HpoChild; destruct (instance_id_eq_dec child child); [reflexivity | congruence]
           |exact (ex_intro _ h2 AtS)].
  - destruct Orig as [-> [_ [sub [a [p [_ [_ [_ [_ [_ [Tp [_ [_ [_ [_ [_ HtgtEx]]]]]]]]]]]]]]]].
    rewrite Tp in Hrun. cbn [require next] in Hrun.
    apply next_done in Hrun as [subEnv [_ Hrun]].
    apply next_done in Hrun as [val [_ Hrun]].
    apply next_done in Hrun as [wo [Hcap Heff]]. injection Heff as <-.
    destruct binding as [| |tgt ctxOut| |]; cbn [captureOutput] in Hcap;
      try discriminate; [|injection Hcap as <-; contradiction].
    destruct (HtgtEx tgt ctxOut eq_refl) as [ltgt Htgt].
    unfold resolveTarget in Hcap.
    apply next_done in Hcap as [addr [Hr Hcap]].
    apply next_done in Hcap as [vo [_ Hcap]].
    apply next_done in Hcap as [_ [_ [= <-]]].
    destruct Hin as [<-|[]]. cbn [write_path write_address write_value] in Hpo |- *.
    rewrite <- (pathOwner_last d (driver_path drv) owner Hpo).
    exact (resolved_writeTargetsFit d W _ _ env tgt ltgt addr vo Htgt Hr).
  - destruct Orig as [_ [Hext _]]. discriminate.
Qed.

(* ---- Write footprint (ChangedLane -> CoveredLane) ---- *)

Definition FullInstanceMasks (e : PartialEnv) : Prop :=
  forall sym v b,
    lookup (partialData e) (InstanceSlot sym) = Some v ->
    (b < valueWidth v)%N ->
    N.testbit (maskAt e (InstanceSlot sym)) b = true.

Definition AllDeclaredAt (d : TypedDesign) (owner : InstanceId) (e : Env) : Prop :=
  forall sym decl l,
    DeclaredStaticSymbol d owner sym decl ->
    shapeOf d (symbol_type decl) = Some l ->
    exists v, lookup e (InstanceSlot sym) = Some v.

Definition slotBitObs (e : Env) (sym : SymbolId) (bit : N) : option bool :=
  match lookup e (InstanceSlot sym) with
  | None => None
  | Some v => if N.ltb bit (linearWidth v) then Some (N.testbit (linearValue v) bit) else None
  end.

Lemma fullInstanceMasks_fullEnv e : FullInstanceMasks (fullEnv e).
Proof.
  intros sym v b Lk Hb. unfold maskAt, fullEnv, maskEntry in Lk |- *. cbn [partialData partialMasks] in Lk |- *.
  rewrite Lk, PositiveMap.gempty. unfold fullMask.
  exact (N.ones_spec_low (valueWidth v) b Hb).
Qed.

Lemma allDeclaredAt_enter d s path owner n :
  AllDeclaredPresent d s ->
  PathOwner d path owner ->
  descend path s = Some n ->
  AllDeclaredAt d owner (enter n).
Proof.
  intros Decl Hpo Dn sym decl l Hds Sh.
  exact (Decl path owner n sym decl l Hpo Dn Hds Sh).
Qed.

Lemma slotBitObs_enter s path n sym bit :
  descend path s = Some n ->
  laneObservation (fullOf s) path (symbolKey sym) bit = slotBitObs (enter n) sym bit.
Proof.
  intro Dn. rewrite laneObservation_fullOf_lookup.
  unfold lookupEventValue, slotBitObs. rewrite Dn.
  cbn [lookup enter own]. reflexivity.
Qed.

Lemma covers_dec (seg : Segment) (la : LeafAddr) (bi : Z) :
  {Covers seg la bi} + {~ Covers seg la bi}.
Proof.
  unfold Covers, bitLimit.
  destruct (leaf seg) as [s1 p1], la as [s2 p2].
  destruct (lane_slot_dec s1 s2) as [Es|Ns];
    [|right; intros [E _]; injection E; congruence].
  destruct (list_eq_dec Nat.eq_dec p1 p2) as [Ep|Np];
    [|right; intros [E _]; injection E; congruence].
  destruct (Z_le_gt_dec (startBit seg) bi) as [Hlo|Hlo];
    [|right; intros [_ [H _]]; lia].
  destruct (Z_lt_ge_dec bi (startBit seg + Z.pos (spanWidth seg))) as [Hhi|Hhi];
    [|right; intros [_ [_ H]]; lia].
  left. subst. split; [reflexivity | lia].
Qed.

Lemma depositOne_changed_lane d (W : WF d) owner e w pe l_w :
  EnvFits d owner (partialData e) ->
  FullInstanceMasks e ->
  AllDeclaredAt d owner (partialData e) ->
  SlotLayout d owner (slot (leaf (region w))) l_w ->
  depositOne d e w = Done pe ->
  EnvFits d owner (partialData pe) /\
  FullInstanceMasks pe /\
  AllDeclaredAt d owner (partialData pe) /\
  forall sym bit,
    slotBitObs (partialData e) sym bit <> slotBitObs (partialData pe) sym bit ->
    exists pos bi,
      Covers (region w) (Build_LeafAddr (InstanceSlot sym) pos) bi /\
      laneCoordinate d (Build_LeafAddr (InstanceSlot sym) pos) bi = Some (Z.of_N bit).
Proof.
  intros Env Fm Decl SLw D.
  pose proof (depositOne_preserves_envFits d owner e w pe Env (ex_intro _ l_w SLw) D) as Env'.
  apply depositOne_lane_exact in D as (st & old & off & raw & v & A & O & P & Dep & Vr & Eff & E).
  cbn zeta in E. subst pe.
  destruct (slot (leaf (region w))) as [symW|symW] eqn:Hk.
  - (* InstanceSlot symW: allocateSlot is a no-op because symW is already declared *)
    destruct (slotLayout_declared_static d W owner symW l_w SLw)
      as [declW [HdsW ShW]].
    assert (HstEq : st = e).
    { unfold allocateSlot in A.
      destruct (Decl symW declW l_w HdsW ShW) as [v0 Lv0].
      rewrite Lv0 in A. injection A as <-. reflexivity. }
    subst st.
    destruct (Env (InstanceSlot symW) old O) as [l0 [SL0 Vf0]].
    assert (HlEq : l0 = l_w).
    { destruct SL0 as [s0 [d0 [Td0 [So0 At0]]]].
      pose proof (slotOf_instance_symbol owner s0 d0 symW So0) as ->.
      destruct HdsW as [TdW _]. assert (d0 = declW) by congruence. subst d0.
      pose proof (shape_complete d (symbol_type declW) l0 W At0) as Sh0. congruence. }
    subst l0.
    pose proof (proj2 (conforms_exact l_w old) Vf0) as Cold.
    pose proof (proj1 (deposited _ _ _) Dep) as [xold [Lxold [Wlen [Bnds [Usub Rwl]]]]].
    unfold writeLeaf in Rwl. rewrite Hk, O in Rwl.
    destruct (replaceLeaf (positions (leaf (region w)))
      (insertBits xold (startBit (region w)) (payload w)) old) as [nw|] eqn:Rnw;
      cbn [option_map] in Rwl; [|discriminate].
    injection Rwl as <-. cbn [lookup own] in Vr. rewrite PositiveMap.gss in Vr. injection Vr as <-.
    pose proof (replaceLeaf_conforms l_w _ _ old nw Cold Rnw) as Cnw.
    set (m' := N.lor (maskAt e (InstanceSlot symW))
      (N.shiftl (N.ones (N.pos (spanWidth (region w)))) (off + Z.to_N (startBit (region w))))).
    set (vc := canonicalValue nw m').
    pose proof (canonicalValue_conforms l_w nw m' Cnw) as Cvc.
    assert (HvwOld : valueWidth old = sizeOf l_w) by exact (valueWidth_conforms l_w old Cold).
    assert (HvwVc : valueWidth vc = sizeOf l_w) by exact (valueWidth_conforms l_w vc Cvc).
    assert (HlwOld : linearWidth old = sizeOf l_w) by exact (linearWidth_conforms_eq l_w old Cold).
    assert (HlwVc : linearWidth vc = sizeOf l_w) by exact (linearWidth_conforms_eq l_w vc Cvc).
    assert (Fm' : FullInstanceMasks (bindPartial e (InstanceSlot symW) vc m')).
    { intros sym u b Lk Hb. rewrite bindPartial_data in Lk.
      destruct (symbol_id_eq_dec symW sym) as [->|Ne].
      - rewrite lookup_bind in Lk. injection Lk as <-.
        rewrite maskAt_bind_same. unfold m'. rewrite N.lor_spec.
        rewrite (Fm sym old b O ltac:(lia)). reflexivity.
      - rewrite lookup_other in Lk by congruence.
        rewrite maskAt_bind_other by congruence. exact (Fm sym u b Lk Hb). }
    assert (Decl' : AllDeclaredAt d owner (partialData (bindPartial e (InstanceSlot symW) vc m'))).
    { intros sym decl l Hds Sh. rewrite bindPartial_data.
      destruct (symbol_id_eq_dec symW sym) as [->|Ne].
      - rewrite lookup_bind. exists vc. reflexivity.
      - rewrite lookup_other by congruence. exact (Decl sym decl l Hds Sh). }
    repeat split; [exact Env' | exact Fm' | exact Decl'|].
    intros sym bit Hdiff.
    unfold slotBitObs in Hdiff. rewrite bindPartial_data in Hdiff.
    destruct (symbol_id_eq_dec symW sym) as [->|Ne].
    2: { rewrite lookup_other in Hdiff by congruence. contradiction. }
    rewrite O, lookup_bind in Hdiff.
    rewrite HlwOld, HlwVc in Hdiff.
    destruct (N.ltb bit (sizeOf l_w)) eqn:Hlt; [|contradiction].
    apply N.ltb_lt in Hlt.
    destruct (laneOffset_exists_for_bit l_w bit Hlt) as [pos [bi Hlo]].
    assert (Hcoord : laneCoordinate d (Build_LeafAddr (InstanceSlot sym) pos) bi = Some (Z.of_N bit)).
    { unfold laneCoordinate. cbn [slot positions]. destruct HdsW as [TdW _]. rewrite TdW, ShW. exact Hlo. }
    destruct (laneOffset_eq_pathOffset l_w old pos bi (Z.of_N bit) Cold Hlo)
      as [offo [xo [Po [Lo [Hbio [Heqo Htbo]]]]]].
    destruct (laneOffset_eq_pathOffset l_w nw pos bi (Z.of_N bit) Cnw Hlo)
      as [offn [xn [Pn [Ln [Hbin [Heqn Htbn]]]]]].
    destruct (laneOffset_eq_pathOffset l_w vc pos bi (Z.of_N bit) Cvc Hlo)
      as [offc [xc [Pc [Lc [Hbic [Heqc Htbc]]]]]].
    destruct (canonicalValue_leaf pos nw xn m' offn Ln Pn) as [yc [Lyc [Wyc Hyc]]].
    unfold vc in Lc. assert (yc = xc) by congruence. subst yc.
    assert (HbitEq : (offc + Z.to_N bi = bit)%N) by lia.
    assert (HbitOld : (offo + Z.to_N bi = bit)%N) by lia.
    assert (HbitNw : (offn + Z.to_N bi = bit)%N) by lia.
    assert (HmBit : N.testbit m' bit = true).
    { unfold m'. rewrite N.lor_spec.
      rewrite (Fm sym old bit O ltac:(lia)). reflexivity. }
    assert (HtestDiff : Z.testbit (Zmod.unsigned (szValue xo)) bi <>
                        Z.testbit (Zmod.unsigned (szValue xn)) bi).
    { intro Heq. apply Hdiff. f_equal.
      rewrite <- HbitOld at 1. rewrite Htbo.
      rewrite <- HbitEq at 1. rewrite Htbc, (Hyc bi Hbin), HbitNw, HmBit, Bool.andb_true_r.
      exact Heq. }
    (* If (Build_LeafAddr (InstanceSlot sym) pos, bi) were NOT covered by region w,
       then Eff would equate readLane after with readLane before! *)
    destruct (covers_dec (region w) (Build_LeafAddr (InstanceSlot sym) pos) bi) as [Hcov|Hncov].
    + exists pos, bi. exact (conj Hcov Hcoord).
    + exfalso.
      pose proof (proj2 Eff (Build_LeafAddr (InstanceSlot sym) pos) bi
        ltac:(intros u [<-|[]]; exact Hncov)) as Hkeep.
      unfold readLane, readLeaf in Hkeep. cbn [slot positions lookup own] in Hkeep.
      rewrite PositiveMap.gss in Hkeep.
      change (PositiveMap.find (symbolKey sym) (own (partialData e))) with (lookup (partialData e) (InstanceSlot sym)) in Hkeep.
      rewrite O, Ln, Lo in Hkeep.
      rewrite (proj2 (Z.leb_le 0 bi) ltac:(lia)),
              (proj2 (Z.ltb_lt bi (Z.pos (szWidth xn))) ltac:(lia)),
              (proj2 (Z.ltb_lt bi (Z.pos (szWidth xo))) ltac:(lia)) in Hkeep.
      injection Hkeep as Heq. exact (HtestDiff (eq_sym Heq)).
  - (* LocalSlot symW: no InstanceSlot changes at all *)
    assert (HinstAlloc : forall sym,
      lookup (partialData st) (InstanceSlot sym) = lookup (partialData e) (InstanceSlot sym) /\
      maskAt st (InstanceSlot sym) = maskAt e (InstanceSlot sym)).
    { intro sym. unfold allocateSlot in A. cbn [slotSymbol] in A.
      destruct (lookup (partialData e) (LocalSlot symW)); cbn [next] in A; [injection A as <-; auto|].
      destruct (table_lookup symbol_id_eq_dec symW (symbol_table d)) as [decl0|]; cbn [require next] in A; [|discriminate].
      destruct (shapeOf d (symbol_type decl0)) as [l0|]; cbn [require next] in A; [|discriminate].
      injection A as Hst. subst st.
      unfold bindPartial, maskAt, maskEntry. cbn [partialData partialMasks lookup own].
      split; reflexivity. }
    set (mL := N.lor (maskAt st (LocalSlot symW))
      (N.shiftl (N.ones (N.pos (spanWidth (region w)))) (off + Z.to_N (startBit (region w))))).
    assert (Fm' : FullInstanceMasks (bindPartial st (LocalSlot symW) (canonicalValue v mL) mL)).
    { intros sym u b Lk Hb.
      rewrite bindPartial_data, lookup_other in Lk by discriminate.
      rewrite maskAt_bind_other by discriminate.
      destruct (HinstAlloc sym) as [HL HM]. rewrite HL in Lk. rewrite HM. exact (Fm sym u b Lk Hb). }
    assert (Decl' : AllDeclaredAt d owner (partialData (bindPartial st (LocalSlot symW) (canonicalValue v mL) mL))).
    { intros sym decl l Hds Sh. rewrite bindPartial_data, lookup_other by discriminate.
      destruct (HinstAlloc sym) as [HL _]. rewrite HL. exact (Decl sym decl l Hds Sh). }
    repeat split; [exact Env' | exact Fm' | exact Decl'|].
    intros sym bit Hdiff. exfalso. apply Hdiff.
    unfold slotBitObs. rewrite bindPartial_data, lookup_other by discriminate.
    destruct (HinstAlloc sym) as [HL _]. now rewrite HL.
Qed.


Lemma deposit_changed_lane d (W : WF d) owner ws :
  forall e pe,
    EnvFits d owner (partialData e) ->
    FullInstanceMasks e ->
    AllDeclaredAt d owner (partialData e) ->
    (forall w, In w ws -> exists l_w, SlotLayout d owner (slot (leaf (region w))) l_w) ->
    deposit d e ws = Done pe ->
    EnvFits d owner (partialData pe) /\
    FullInstanceMasks pe /\
    AllDeclaredAt d owner (partialData pe) /\
    forall sym bit,
      slotBitObs (partialData e) sym bit <> slotBitObs (partialData pe) sym bit ->
      exists w pos bi,
        In w ws /\
        Covers (region w) (Build_LeafAddr (InstanceSlot sym) pos) bi /\
        laneCoordinate d (Build_LeafAddr (InstanceSlot sym) pos) bi = Some (Z.of_N bit).
Proof.
  induction ws as [|w rest IH]; intros e pe Env Fm Decl Hsl D; cbn [deposit] in D.
  - injection D as <-. repeat split; try assumption. intros sym bit H. contradiction.
  - apply next_done in D as [mid [D1 Drest]].
    destruct (Hsl w (or_introl eq_refl)) as [l_w SLw].
    destruct (depositOne_changed_lane d W owner e w mid l_w Env Fm Decl SLw D1)
      as [Emid [Fmid [Dmid Ch1]]].
    destruct (IH mid pe Emid Fmid Dmid (fun u Hu => Hsl u (or_intror Hu)) Drest)
      as [Epe [Fpe [Dpe ChR]]].
    repeat split; [exact Epe | exact Fpe | exact Dpe|].
    intros sym bit Hdiff.
    destruct (option_eq_dec Bool.bool_dec
      (slotBitObs (partialData e) sym bit) (slotBitObs (partialData mid) sym bit)) as [Heq|Hne].
    + rewrite Heq in Hdiff.
      destruct (ChR sym bit Hdiff) as [u [pos [bi [InU [Cov Coord]]]]].
      exists u, pos, bi. exact (conj (or_intror InU) (conj Cov Coord)).
    + destruct (Ch1 sym bit Hne) as [pos [bi [Cov Coord]]].
      exists w, pos, bi. exact (conj (or_introl eq_refl) (conj Cov Coord)).
Qed.

Lemma spanLane_to_laneInSpans d spans sym pos bi bit :
  (exists sp, In sp spans /\ SpanLane d sp (Build_LeafAddr (InstanceSlot sym) pos) bi) ->
  laneCoordinate d (Build_LeafAddr (InstanceSlot sym) pos) bi = Some (Z.of_N bit) ->
  LaneInSpans spans sym bit.
Proof.
  intros [sp [InSp [Hsl [n [Hcoord Hbnd]]]]] Hc.
  cbn [slot] in Hsl. injection Hsl as Hsym.
  assert (n = Z.of_N bit) by congruence. subst n.
  exists sp. split; [exact InSp|]. split; [symmetry; exact Hsym | lia].
Qed.

Lemma store_changed_lane d (W : WF d) owner spans e a v pe :
  EnvFits d owner (partialData e) ->
  FullInstanceMasks e ->
  AllDeclaredAt d owner (partialData e) ->
  WriteTargetsFit d owner a v ->
  (forall sym pos bi,
    WriteTarget (a, v) (Build_LeafAddr (InstanceSlot sym) pos) bi ->
    exists sp, In sp spans /\ SpanLane d sp (Build_LeafAddr (InstanceSlot sym) pos) bi) ->
  store d e a v = Done pe ->
  EnvFits d owner (partialData pe) /\
  FullInstanceMasks pe /\
  AllDeclaredAt d owner (partialData pe) /\
  forall sym bit,
    slotBitObs (partialData e) sym bit <> slotBitObs (partialData pe) sym bit ->
    LaneInSpans spans sym bit.
Proof.
  intros Env Fm Decl Wtf Hcov St.
  destruct a as [l k|l b u|l bs]; cbn [store] in St.
  - (* RootAt l k *)
    apply next_done in St as [x [Hchk [= <-]]].
    apply checked_done in Hchk as [<- Vf].
    cbn [WriteTargetsFit] in Wtf.
    pose proof (proj2 (conforms_exact l v) Vf) as Cv.
    assert (Env' : EnvFits d owner (partialData (bindFull e k v))).
    { intros a0 val Lk. unfold bindFull in Lk. rewrite bindPartial_data in Lk.
      destruct (lane_slot_dec k a0) as [<-|Ne].
      - rewrite lookup_bind in Lk. injection Lk as <-. exists l. exact (conj Wtf Vf).
      - rewrite lookup_other in Lk by exact Ne. exact (Env a0 val Lk). }
    destruct k as [symW|symW].
    + destruct (slotLayout_declared_static d W owner symW l Wtf) as [declW [HdsW ShW]].
      assert (Fm' : FullInstanceMasks (bindFull e (InstanceSlot symW) v)).
      { intros sym u b Lk Hb. unfold bindFull in Lk |- *. rewrite bindPartial_data in Lk.
        destruct (symbol_id_eq_dec symW sym) as [->|Ne].
        - rewrite lookup_bind in Lk. injection Lk as <-.
          rewrite maskAt_bind_same. unfold fullMask. exact (N.ones_spec_low _ b Hb).
        - rewrite lookup_other in Lk by congruence.
          rewrite maskAt_bind_other by congruence. exact (Fm sym u b Lk Hb). }
      assert (Decl' : AllDeclaredAt d owner (partialData (bindFull e (InstanceSlot symW) v))).
      { intros sym decl l0 Hds Sh. unfold bindFull. rewrite bindPartial_data.
        destruct (symbol_id_eq_dec symW sym) as [->|Ne].
        - rewrite lookup_bind. exists v. reflexivity.
        - rewrite lookup_other by congruence. exact (Decl sym decl l0 Hds Sh). }
      repeat split; [exact Env' | exact Fm' | exact Decl'|].
      intros sym bit Hdiff.
      unfold slotBitObs, bindFull in Hdiff. rewrite bindPartial_data in Hdiff.
      destruct (symbol_id_eq_dec symW sym) as [->|Ne].
      2: { rewrite lookup_other in Hdiff by congruence. contradiction. }
      destruct (Decl sym declW l HdsW ShW) as [old Lold].
      destruct (Env (InstanceSlot sym) old Lold) as [l0 [SL0 Vf0]].
      assert (HlEq : l0 = l).
      { destruct SL0 as [s0 [d0 [Td0 [So0 At0]]]].
        pose proof (slotOf_instance_symbol owner s0 d0 sym So0) as ->.
        destruct HdsW as [TdW _]. assert (d0 = declW) by congruence. subst d0.
        pose proof (shape_complete d (symbol_type declW) l0 W At0) as Sh0. congruence. }
      subst l0.
      pose proof (linearWidth_conforms_eq l old (proj2 (conforms_exact l old) Vf0)) as HlwOld.
      pose proof (linearWidth_conforms_eq l v Cv) as HlwV.
      rewrite Lold, lookup_bind, HlwOld, HlwV in Hdiff.
      destruct (N.ltb bit (sizeOf l)) eqn:Hlt; [|contradiction].
      apply N.ltb_lt in Hlt.
      destruct (laneOffset_exists_for_bit l bit Hlt) as [pos [bi Hlo]].
      assert (Hwt : WriteTarget (RootAt l (InstanceSlot sym), v) (Build_LeafAddr (InstanceSlot sym) pos) bi)
        by (cbn [WriteTarget fst snd slot positions]; split; [reflexivity | exists (Z.of_N bit); exact Hlo]).
      assert (Hcoord : laneCoordinate d (Build_LeafAddr (InstanceSlot sym) pos) bi = Some (Z.of_N bit)).
      { unfold laneCoordinate. cbn [slot positions]. destruct HdsW as [TdW _]. rewrite TdW, ShW. exact Hlo. }
      exact (spanLane_to_laneInSpans d spans sym pos bi bit (Hcov sym pos bi Hwt) Hcoord).
    + assert (Fm' : FullInstanceMasks (bindFull e (LocalSlot symW) v)).
      { intros sym u b Lk Hb. unfold bindFull in Lk |- *.
        rewrite bindPartial_data, lookup_other in Lk by discriminate.
        rewrite maskAt_bind_other by discriminate. exact (Fm sym u b Lk Hb). }
      assert (Decl' : AllDeclaredAt d owner (partialData (bindFull e (LocalSlot symW) v))).
      { intros sym decl l0 Hds Sh. unfold bindFull. rewrite bindPartial_data, lookup_other by discriminate.
        exact (Decl sym decl l0 Hds Sh). }
      repeat split; [exact Env' | exact Fm' | exact Decl'|].
      intros sym bit Hdiff. exfalso. apply Hdiff.
      unfold slotBitObs, bindFull. rewrite bindPartial_data, lookup_other by discriminate. reflexivity.
  - (* Within l b u *)
    apply next_done in St as [pieces [Hprep Hdep]].
    destruct (deposit_changed_lane d W owner pieces e pe Env Fm Decl (Wtf pieces Hprep) Hdep)
      as [Env' [Fm' [Decl' Ch]]].
    repeat split; [exact Env' | exact Fm' | exact Decl'|].
    intros sym bit Hdiff.
    destruct (Ch sym bit Hdiff) as [w [pos [bi [InW [Cov Coord]]]]].
    assert (Hwt : WriteTarget (Within l b u, v) (Build_LeafAddr (InstanceSlot sym) pos) bi)
      by (cbn [WriteTarget fst snd]; exists pieces, w; exact (conj Hprep (conj InW Cov))).
    exact (spanLane_to_laneInSpans d spans sym pos bi bit (Hcov sym pos bi Hwt) Coord).
  - (* Joined l bs *)
    apply next_done in St as [pieces [Hprep Hdep]].
    destruct (deposit_changed_lane d W owner pieces e pe Env Fm Decl (Wtf pieces Hprep) Hdep)
      as [Env' [Fm' [Decl' Ch]]].
    repeat split; [exact Env' | exact Fm' | exact Decl'|].
    intros sym bit Hdiff.
    destruct (Ch sym bit Hdiff) as [w [pos [bi [InW [Cov Coord]]]]].
    assert (Hwt : WriteTarget (Joined l bs, v) (Build_LeafAddr (InstanceSlot sym) pos) bi)
      by (cbn [WriteTarget fst snd]; exists pieces, w; exact (conj Hprep (conj InW Cov))).
    exact (spanLane_to_laneInSpans d spans sym pos bi bit (Hcov sym pos bi Hwt) Coord).
Qed.

Lemma commitWrites_changed_lane d (W : WF d) owner spans ws :
  forall e pe,
    EnvFits d owner (partialData e) ->
    FullInstanceMasks e ->
    AllDeclaredAt d owner (partialData e) ->
    (forall a v, In (a, v) ws -> WriteTargetsFit d owner a v) ->
    LogCovered d spans ws ->
    commitWrites d e ws = Done pe ->
    forall sym bit,
      slotBitObs (partialData e) sym bit <> slotBitObs (partialData pe) sym bit ->
      LaneInSpans spans sym bit.
Proof.
  induction ws as [|[a v] rest IH]; intros e pe Env Fm Decl Hwtf Hcov C; cbn [commitWrites] in C.
  - injection C as <-. intros sym bit H. contradiction.
  - apply next_done in C as [mid [St Crest]].
    assert (Hcov1 : forall sym pos bi,
      WriteTarget (a, v) (Build_LeafAddr (InstanceSlot sym) pos) bi ->
      exists sp, In sp spans /\ SpanLane d sp (Build_LeafAddr (InstanceSlot sym) pos) bi).
    { intros sym pos bi Hwt. exact (Hcov _ _ (ex_intro _ (a, v) (conj (or_introl eq_refl) Hwt))). }
    assert (HcovR : LogCovered d spans rest).
    { intros la bi [w [InW Hwt]]. exact (Hcov la bi (ex_intro _ w (conj (or_intror InW) Hwt))). }
    destruct (store_changed_lane d W owner spans e a v mid Env Fm Decl
      (Hwtf a v (or_introl eq_refl)) Hcov1 St) as [Emid [Fmid [Dmid Ch1]]].
    intros sym bit Hdiff.
    destruct (option_eq_dec Bool.bool_dec
      (slotBitObs (partialData e) sym bit) (slotBitObs (partialData mid) sym bit)) as [Heq|Hne].
    + rewrite Heq in Hdiff.
      exact (IH mid pe Emid Fmid Dmid (fun a0 v0 H => Hwtf a0 v0 (or_intror H)) HcovR Crest sym bit Hdiff).
    + exact (Ch1 sym bit Hne).
Qed.

Lemma slotBitObs_enter_save n env sym bit :
  slotBitObs (enter (save n env)) sym bit = slotBitObs env sym bit.
Proof. unfold slotBitObs, enter, save. destruct n; reflexivity. Qed.

Lemma applyWriteEvent_changed_lane d (W : WF d) spans s w s' :
  EventStateFit d s ->
  AllDeclaredPresent d s ->
  (forall owner, PathOwner d (write_path w) owner ->
    WriteTargetsFit d owner (write_address w) (write_value w)) ->
  (forall sym pos bi,
    WriteTarget (write_address w, write_value w) (Build_LeafAddr (InstanceSlot sym) pos) bi ->
    exists sp, In sp spans /\ SpanLane d sp (Build_LeafAddr (InstanceSlot sym) pos) bi) ->
  applyWriteEvent d s w = Done s' ->
  forall q sym bit,
    ChangedLane s s' q sym bit ->
    q = write_path w /\ LaneInSpans spans sym bit.
Proof.
  intros Fit Decl Wtf Hcov Happ q sym bit Hch.
  destruct (list_eq_dec instance_id_eq_dec q (write_path w)) as [->|Ne].
  - split; [reflexivity|].
    unfold applyWriteEvent in Happ.
    destruct (descend (write_path w) s) as [n1|] eqn:D1; cbn [require next] in Happ; [|discriminate].
    destruct (store d (fullEnv (enter n1)) (write_address w) (write_value w)) as [after| | | |] eqn:St;
      cbn [next] in Happ; [|discriminate..].
    destruct (updateAt_descend_same (write_path w) (fun n => save n (partialData after))
      s n1 s' Happ D1) as [n2 [<- D2]].
    destruct (eventStateFit_descend_owner d s (write_path w) n1 Fit D1) as [owner [Hpo Env]].
    destruct (store_changed_lane d W owner spans (fullEnv (enter n1))
      (write_address w) (write_value w) after Env (fullInstanceMasks_fullEnv _)
      (allDeclaredAt_enter d s (write_path w) owner n1 Decl Hpo D1)
      (Wtf owner Hpo) Hcov St) as [_ [_ [_ Ch]]].
    apply Ch.
    unfold ChangedLane in Hch.
    rewrite (slotBitObs_enter s (write_path w) n1 sym bit D1),
            (slotBitObs_enter s' (write_path w) (save n1 (partialData after)) sym bit D2),
            slotBitObs_enter_save in Hch.
    exact Hch.
  - exfalso. apply Hch.
    rewrite !laneObservation_fullOf_lookup. unfold lookupEventValue.
    pose proof (applyWriteEvent_skeleton d s w s' Happ) as Sk.
    destruct (descend q s) as [n1|] eqn:D1; destruct (descend q s') as [n2|] eqn:D2;
      try reflexivity;
      try (exfalso; destruct (proj1 (Sk q) (ex_intro _ n1 D1)); congruence);
      try (exfalso; destruct (proj2 (Sk q) (ex_intro _ n2 D2)); congruence).
    rewrite (applyWriteEvent_other_vars d s w s' q n1 n2 Happ Ne D1 D2). reflexivity.
Qed.

Lemma applyWritesAtPath_changed_lane d (W : WF d) path spans s ws s' :
  EventStateFit d s ->
  AllDeclaredPresent d s ->
  (forall owner a v, PathOwner d path owner -> In (a, v) ws -> WriteTargetsFit d owner a v) ->
  LogCovered d spans ws ->
  applyWritesAtPath d path s ws = Done s' ->
  forall q sym bit,
    ChangedLane s s' q sym bit ->
    q = path /\ LaneInSpans spans sym bit.
Proof.
  intros Fit Decl Wtf Hcov Happ q sym bit Hch.
  destruct (list_eq_dec instance_id_eq_dec q path) as [->|Ne].
  - split; [reflexivity|].
    unfold applyWritesAtPath in Happ.
    destruct (descend path s) as [n1|] eqn:D1; cbn [require next] in Happ; [|discriminate].
    destruct (commitWrites d (fullEnv (enter n1)) ws) as [after| | | |] eqn:Cm;
      cbn [next] in Happ; [|discriminate..].
    destruct (updateAt_descend_same path (fun n => save n (partialData after))
      s n1 s' Happ D1) as [n2 [<- D2]].
    destruct (eventStateFit_descend_owner d s path n1 Fit D1) as [owner [Hpo Env]].
    apply (commitWrites_changed_lane d W owner spans ws (fullEnv (enter n1)) after
      Env (fullInstanceMasks_fullEnv _) (allDeclaredAt_enter d s path owner n1 Decl Hpo D1)
      (fun a v H => Wtf owner a v Hpo H) Hcov Cm sym bit).
    unfold ChangedLane in Hch.
    rewrite (slotBitObs_enter s path n1 sym bit D1),
            (slotBitObs_enter s' path (save n1 (partialData after)) sym bit D2),
            slotBitObs_enter_save in Hch.
    exact Hch.
  - exfalso. apply Hch.
    rewrite !laneObservation_fullOf_lookup. unfold lookupEventValue.
    pose proof (applyWritesAtPath_skeleton d path s ws s' Happ) as Sk.
    destruct (descend q s) as [n1|] eqn:D1; destruct (descend q s') as [n2|] eqn:D2;
      try reflexivity;
      try (exfalso; destruct (proj1 (Sk q) (ex_intro _ n1 D1)); congruence);
      try (exfalso; destruct (proj2 (Sk q) (ex_intro _ n2 D2)); congruence).
    rewrite (applyWritesAtPath_other_vars d path s ws s' q n1 n2 Happ Ne D1 D2). reflexivity.
Qed.

Lemma applyEffectEvent_changed_lane d (W : WF d) eff (P : list InstanceId -> SymbolId -> N -> Prop) :
  forall s s',
    EventStateFit d s ->
    AllDeclaredPresent d s ->
    (forall w owner, In w eff -> PathOwner d (write_path w) owner ->
      WriteTargetsFit d owner (write_address w) (write_value w)) ->
    (forall w, In w eff -> exists spans,
      (forall sym pos bi,
        WriteTarget (write_address w, write_value w) (Build_LeafAddr (InstanceSlot sym) pos) bi ->
        exists sp, In sp spans /\ SpanLane d sp (Build_LeafAddr (InstanceSlot sym) pos) bi) /\
      (forall sym bit, LaneInSpans spans sym bit -> P (write_path w) sym bit)) ->
    applyEffectEvent d s eff = Done s' ->
    forall q sym bit, ChangedLane s s' q sym bit -> P q sym bit.
Proof.
  induction eff as [|w rest IH]; intros s s' Fit Decl Wtf Hcov Happ q sym bit Hch;
    cbn [applyEffectEvent] in Happ.
  - injection Happ as <-. exfalso. exact (Hch eq_refl).
  - apply next_done in Happ as [mid [Hw Hrest]].
    destruct (Hcov w (or_introl eq_refl)) as [spans [HspW Hp]].
    pose proof (applyWriteEvent_preserves_fit d s w mid Fit
      (fun o Ho => Wtf w o (or_introl eq_refl) Ho) Hw) as FitMid.
    pose proof (applyWriteEvent_preserves_allDeclared d s w mid Decl Hw) as DeclMid.
    destruct (option_eq_dec Bool.bool_dec
      (laneObservation (fullOf s) q (symbolKey sym) bit)
      (laneObservation (fullOf mid) q (symbolKey sym) bit)) as [Heq|Hne].
    + apply (IH mid s' FitMid DeclMid
        (fun u o Hu Ho => Wtf u o (or_intror Hu) Ho)
        (fun u Hu => Hcov u (or_intror Hu)) Hrest q sym bit).
      unfold ChangedLane in Hch |- *. congruence.
    + destruct (applyWriteEvent_changed_lane d W spans s w mid Fit Decl
        (fun o Ho => Wtf w o (or_introl eq_refl) Ho) HspW Hw q sym bit Hne) as [-> Hin].
      exact (Hp sym bit Hin).
Qed.

Lemma bodyWrites_blocking_incl_all d p sp :
  In sp (bodyWrites d true p) -> In sp (bodyWrites d false p).
Proof.
  unfold bodyWrites. intro H.
  apply in_flat_map in H as [[site envs] [Hs H]].
  apply in_flat_map in H as [ctx [Hc H]].
  apply in_flat_map. exists (site, envs). split; [exact Hs|].
  apply in_flat_map. exists ctx. split; [exact Hc|].
  destruct site as [e|[|] l]; cbn [fst contextSiteWrites] in H |- *; try contradiction; exact H.
Qed.

Lemma edgeBlockLane_incl_edgeWriteLane d epath p q sym bit :
  EdgeBlockLane d epath p q sym bit -> EdgeWriteLane d epath p q sym bit.
Proof.
  intros [-> [sp [Hsp Hcov]]].
  split; [reflexivity | exists sp; exact (conj (bodyWrites_blocking_incl_all d p sp Hsp) Hcov)].
Qed.

Theorem isolatedEdge_block_footprint d (W : WF d) id h p path ep s s' bs ns :
  In (id, p) (process_table d) ->
  PathOwner d path (process_owner p) ->
  EventStateFit d s ->
  AllDeclaredPresent d s ->
  isolatedEdge d h ep p = Done (bs, ns) ->
  applyWritesAtPath d path s bs = Done s' ->
  forall q sym bit, ChangedLane s s' q sym bit -> EdgeBlockLane d path p q sym bit.
Proof.
  intros InProc Hpo Fit Decl Hie Happ q sym bit Hch.
  destruct (isolatedEdge_writeTargetsFit d W id h p path ep bs ns InProc Hpo Hie) as [WtfB _].
  unfold isolatedEdge in Hie.
  apply next_done in Hie as [[[aft bs0] ns0] [Hact [= <- <-]]].
  destruct (activation_checked_log_footprints d h p ep aft bs0 ns0 Hact) as [_ [CovB _]].
  exact (applyWritesAtPath_changed_lane d W path (bodyWrites d true p) s bs0 s'
    Fit Decl WtfB CovB Happ q sym bit Hch).
Qed.

Theorem isolatedEdge_nba_footprint d (W : WF d) id h p path ep s s' bs ns :
  In (id, p) (process_table d) ->
  PathOwner d path (process_owner p) ->
  EventStateFit d s ->
  AllDeclaredPresent d s ->
  isolatedEdge d h ep p = Done (bs, ns) ->
  applyWritesAtPath d path s ns = Done s' ->
  forall q sym bit, ChangedLane s s' q sym bit -> EdgeWriteLane d path p q sym bit.
Proof.
  intros InProc Hpo Fit Decl Hie Happ q sym bit Hch.
  destruct (isolatedEdge_writeTargetsFit d W id h p path ep bs ns InProc Hpo Hie) as [_ WtfN].
  unfold isolatedEdge in Hie.
  apply next_done in Hie as [[[aft bs0] ns0] [Hact [= <- <-]]].
  destruct (activation_checked_log_footprints d h p ep aft bs0 ns0 Hact) as [_ [_ CovN]].
  exact (applyWritesAtPath_changed_lane d W path (bodyWrites d false p) s ns0 s'
    Fit Decl WtfN CovN Happ q sym bit Hch).
Qed.

Theorem runDriver_write_footprint d clocks h drv s eff s' :
  StaticValid d ->
  In drv (enumerateDrivers d clocks (fun _ => false)) ->
  EventStateFit d s ->
  AllDeclaredPresent d s ->
  runDriver d clocks emptyComb h drv (fullOf s) = Done eff ->
  applyEffectEvent d s eff = Done s' ->
  forall q sym bit, ChangedLane s s' q sym bit -> DriverWriteLane d drv q sym bit.
Proof.
  intros Valid InDrv Fit Decl Hrun Happ q sym bit Hch.
  pose proof (proj1 Valid) as W.
  pose proof (runDriver_writeTargetsFit d clocks h drv s eff Valid InDrv Hrun) as Wtf.
  pose proof (enumerateDrivers_static_origin d Valid clocks (fun _ => false) drv InDrv) as Orig.
  eapply (applyEffectEvent_changed_lane d W eff (DriverWriteLane d drv) s s' Fit Decl Wtf);
    [|exact Happ | exact Hch].
  unfold runDriver in Hrun.
  apply next_done in Hrun as [env [_ Hrun]].
  destruct (driver_body drv) as [own c|id|parent child id binding|parent child id binding|parent child] eqn:Hbody;
    cbn [StaticDriverOrigin] in Orig.
  - (* ContinuousDriver *)
    destruct Orig as [-> [_ [[ltgt Htgt] _]]].
    unfold resolveTarget, runExpr in Hrun.
    apply next_done in Hrun as [a [Hr Hrun]].
    apply next_done in Hrun as [v [_ Hrun]].
    apply next_done in Hrun as [_ [_ [= <-]]].
    intros w [<-|[]]. exists (writes d (continuous_target c)). split.
    + intros sym0 pos bi Hwt.
      destruct (masked_resolved_target_covered d W (last (driver_path drv) (rootInstance d))
        h env (continuous_target c) ltgt a v (Build_LeafAddr (InstanceSlot sym0) pos) bi Htgt Hr Hwt)
        as [[i [decl [Hk _]]]|Cov].
      * cbn [slot] in Hk. discriminate.
      * exact Cov.
    + intros sym0 bit0 [sp [InSp Hc]].
      unfold DriverWriteLane, DriverWriteSpans. rewrite Hbody.
      exists sp. split; [apply in_map; exact InSp | exact Hc].
  - (* ProcessDriver *)
    destruct Orig as [p [InProc _]].
    pose proof (proj2 (lookup_spec process_id_eq_dec (process_table d) id p
      (origin_process_unique d Valid)) InProc) as Tp.
    rewrite Tp in Hrun. cbn [require next] in Hrun.
    unfold processEffect in Hrun.
    apply next_done in Hrun as [[[aft bs] ns] [Hact Heff]].
    destruct ns; [|discriminate]. injection Heff as <-.
    destruct (activation_checked_log_footprints d h p env aft bs [] Hact) as [_ [CovB _]].
    intros w Hin. apply in_map_iff in Hin as [[a v] [<- Hin]].
    exists (bodyWrites d false p). split.
    + intros sym0 pos bi Hwt.
      destruct (CovB _ _ (ex_intro _ (a, v) (conj Hin Hwt))) as [sp [InSp Sl]].
      exists sp. exact (conj (bodyWrites_blocking_incl_all d p sp InSp) Sl).
    + intros sym0 bit0 [sp [InSp Hc]].
      unfold DriverWriteLane, DriverWriteSpans. rewrite Hbody, Tp.
      exists sp. split; [apply in_map; exact InSp | exact Hc].
  - (* InputDriver *)
    destruct Orig as [-> [_ [sub [a [p [_ [_ [_ [_ [_ [Tp [_ [_ [HwfP _]]]]]]]]]]]]]].
    rewrite Tp in Hrun. cbn [require next] in Hrun.
    apply next_done in Hrun as [l [Hl Hrun]]. apply require_done in Hl.
    apply next_done in Hrun as [val [Hval Hrun]].
    apply next_done in Hrun as [v [_ Heff]]. injection Heff as <-.
    destruct binding as [x|x| | |]; try discriminate;
      intros w [<-|[]]; exists [portSpan d p]; split.
    all: try (intros sym0 bit0 [sp [[<-|[]] Hc]];
      unfold DriverWriteLane, DriverWriteSpans; rewrite Hbody, Tp;
      exists (portSpan d p); split; [now left | exact Hc]).
    all: intros sym0 pos bi Hwt;
      destruct HwfP as [_ [decl [InSym [_ [_ [h1 [h2 [l' [AtP AtS]]]]]]]]];
      pose proof (proj2 (lookup_spec symbol_id_eq_dec (symbol_table d) (port_internal p) decl
        (proj1 (proj2 (proj2 (proj1 W))))) InSym) as Td;
      pose proof (shape_complete d (port_type p) l' W (ex_intro _ h1 AtP)) as ShP;
      pose proof (shape_complete d (symbol_type decl) l' W (ex_intro _ h2 AtS)) as ShS;
      assert (l' = l) by congruence; subst l';
      exists (portSpan d p); split; [now left|];
      exact (whole_root_target_covered d (port_internal p) decl l (port_type p) v _ bi Td ShS ShP Hwt).
  - (* OutputDriver *)
    destruct Orig as [-> [_ [sub [a [p [_ [_ [_ [_ [_ [Tp [_ [_ [_ [_ [_ HtgtEx]]]]]]]]]]]]]]]].
    rewrite Tp in Hrun. cbn [require next] in Hrun.
    apply next_done in Hrun as [subEnv [_ Hrun]].
    apply next_done in Hrun as [val [_ Hrun]].
    apply next_done in Hrun as [wo [Hcap Heff]]. injection Heff as <-.
    destruct binding as [| |tgt ctxOut| |]; cbn [captureOutput] in Hcap;
      try discriminate; [|injection Hcap as <-; intros w []].
    destruct (HtgtEx tgt ctxOut eq_refl) as [ltgt Htgt].
    unfold resolveTarget in Hcap.
    apply next_done in Hcap as [addr [Hr Hcap]].
    apply next_done in Hcap as [vo [_ Hcap]].
    apply next_done in Hcap as [_ [_ [= <-]]].
    intros w [<-|[]]. exists (writes d tgt). split.
    + intros sym0 pos bi Hwt.
      destruct (masked_resolved_target_covered d W (last (driver_path drv) (rootInstance d))
        h env tgt ltgt addr vo (Build_LeafAddr (InstanceSlot sym0) pos) bi Htgt Hr Hwt)
        as [[i [decl [Hk _]]]|Cov].
      * cbn [slot] in Hk. discriminate.
      * exact Cov.
    + intros sym0 bit0 [sp [InSp Hc]].
      unfold DriverWriteLane, DriverWriteSpans. rewrite Hbody.
      exists sp. split; [apply in_map; exact InSp | exact Hc].
  - destruct Orig as [_ [Hext _]]. discriminate.
Qed.

(* ========================================================================= *)
(* 4b. Hierarchy Path Uniqueness, Flow Coverage, Disjointness, Race Lifting  *)
(* ========================================================================= *)

Lemma selected_app d a p1 b p2 c :
  Selected d a p1 b -> Selected d b p2 c -> Selected d a (p1 ++ p2) c.
Proof.
  intros S1 S2. induction S1 as [i|i e j rest k Ee Hin S1' IH]; cbn [app].
  - exact S2.
  - exact (Below d i e j (rest ++ p2) c Ee Hin (IH S2)).
Qed.

Theorem enumerationPath_selected d external path owner :
  EnumerationPath d external path owner ->
  PathOwner d path owner.
Proof.
  intro H. induction H as [|path owner e child Ep IH Ee Hin _].
  - exact (Here d (rootInstance d)).
  - exact (selected_app d (rootInstance d) path owner [child] child IH
      (Below d owner e child [] child Ee Hin (Here d child))).
Qed.

Lemma selected_parent_step d (W : WF d) root path owner :
  Selected d root path owner ->
  (path = [] /\ root = owner) \/
  exists prefix prev e_o,
    path = prefix ++ [owner] /\
    Selected d root prefix prev /\
    entry d owner = Some e_o /\
    instance_parent e_o = Some prev.
Proof.
  intro S. induction S as [i|i e j rest k Ee Hin S' IH].
  - left. auto.
  - assert (Hpar : exists e_j, entry d j = Some e_j /\ instance_parent e_j = Some i).
    { assert (Ui : UniqueKeys (instance_table d)) by (unfold WF, WFTables in W; tauto).
      destruct W as [_ [_ [[_ [_ [Insts _]]] _]]].
      rewrite Forall_forall in Insts.
      pose proof (Insts (i, e) (lookup_in _ _ _ _ Ee)) as [_ [_ [_ [Hch _]]]].
      rewrite Forall_forall in Hch.
      destruct (Hch j Hin) as [e_j [InJ ParJ]].
      exists e_j. split; [exact (proj2 (lookup_spec instance_id_eq_dec _ _ _ Ui) InJ) | exact ParJ]. }
    destruct IH as [[-> ->] | [pref [prev [e_k [-> [Sprev [Ek Park]]]]]]].
    + right. destruct Hpar as [e_j [Ej Parj]].
      exists [], i, e_j. repeat split; try assumption. exact (Here d i).
    + right. exists (j :: pref), prev, e_k.
      repeat split; try assumption.
      exact (Below d i e j pref prev Ee Hin Sprev).
Qed.

Lemma root_instance_parent_none d (W : WF d) :
  exists e_r, entry d (rootInstance d) = Some e_r /\ instance_parent e_r = None.
Proof.
  assert (Ui : UniqueKeys (instance_table d)) by (unfold WF, WFTables in W; tauto).
  destruct W as [_ [_ [[_ [Roots _]] _]]].
  rewrite Forall_forall in Roots.
  assert (InR : In (rootInstance d) (roots d)).
  { unfold rootInstance, roots. destruct (design_roots d); cbn; now left. }
  destruct (Roots (rootInstance d) InR) as [e_r [InE Par]].
  exists e_r. split; [exact (proj2 (lookup_spec instance_id_eq_dec _ _ _ Ui) InE) | exact Par].
Qed.

Theorem unique_instance_path d (W : WF d) p1 p2 owner :
  PathOwner d p1 owner ->
  PathOwner d p2 owner ->
  p1 = p2.
Proof.
  revert p2 owner. induction p1 as [|x xs IH] using rev_ind; intros p2 owner S1 S2.
  - destruct (selected_parent_step d W _ _ _ S1) as [[_ <-] | [pref [_ [_ [Habs _]]]]].
    2: { destruct pref; discriminate. }
    destruct (selected_parent_step d W _ _ _ S2) as [[-> _] | [_ [prev [e_o [_ [_ [Eo Par]]]]]]];
      [reflexivity|].
    destruct (root_instance_parent_none d W) as [e_r [Er ParR]].
    assert (e_o = e_r) by congruence. congruence.
  - destruct (selected_parent_step d W _ _ _ S1) as [[Habs _] | [pref1 [prev1 [e1 [Heq1 [Sprev1 [E1 Par1]]]]]]].
    { destruct xs; discriminate. }
    apply app_inj_tail in Heq1 as [Hpref1 Hx]. subst pref1 x.
    destruct (selected_parent_step d W _ _ _ S2) as [[-> HeqR] | [pref2 [prev2 [e2 [-> [Sprev2 [E2 Par2]]]]]]].
    + subst owner. destruct (root_instance_parent_none d W) as [e_r [Er ParR]].
      assert (e1 = e_r) by congruence. congruence.
    + assert (e1 = e2) by congruence. subst e2.
      assert (prev1 = prev2) by congruence. subst prev2.
      f_equal. exact (IH pref2 prev1 Sprev1 Sprev2).
Qed.

(* ---- Flow coverage & Influence propagation ---- *)

Lemma combProcess_edgeProcess_false p :
  combProcess p = true -> edgeProcess p = false.
Proof.
  unfold combProcess, edgeProcess. destruct (process_keyword p); congruence.
Qed.

Theorem comb_driver_flow_covered d clocks drv :
  StaticValid d ->
  In drv (enumerateDrivers d clocks (fun _ => false)) ->
  forall q sp_w, In (q, sp_w) (DriverWriteSpans d drv) ->
    exists f,
      In f (combFlows d) /\
      In sp_w (sinks f) /\
      (forall q' sp_r, In (q', sp_r) (DriverReadSpans d drv) -> In sp_r (sources f)).
Proof.
  intros Valid InDrv q sp_w HinW.
  pose proof (enumerateDrivers_static_origin d Valid clocks (fun _ => false) drv InDrv) as Orig.
  unfold DriverWriteSpans in HinW. unfold DriverReadSpans.
  destruct (driver_body drv) as [owner c|id|parent child id binding|parent child id binding|parent child] eqn:Hbody;
    cbn [StaticDriverOrigin] in Orig.
  - (* ContinuousDriver *)
    destruct Orig as [_ [[row InCont] _]].
    apply in_map_iff in HinW as [sp [Heq InSp]]. injection Heq as _ <-.
    exists (Flow (reads d (continuous_value c) ++ indices d (continuous_target c))
                 (writes d (continuous_target c))).
    repeat split.
    + unfold combFlows. apply in_or_app. right. apply in_or_app. left.
      apply in_map_iff. exists (row, c). auto.
    + exact InSp.
    + intros q' sp_r HinR. apply in_map_iff in HinR as [sr [HeqR InSr]].
      injection HeqR as _ <-. exact InSr.
  - (* ProcessDriver *)
    destruct Orig as [p [InProc [_ Hcomb]]].
    pose proof (proj2 (lookup_spec process_id_eq_dec (process_table d) id p
      (origin_process_unique d Valid)) InProc) as Tp.
    rewrite Tp in HinW |- *.
    apply in_map_iff in HinW as [sp [Heq InSp]]. injection Heq as _ <-.
    exists (Flow (bodyReads d p) (bodyWrites d false p)).
    repeat split.
    + unfold combFlows. apply in_or_app. left.
      apply in_flat_map. exists (id, p). split; [exact InProc|].
      cbn [snd]. rewrite (combProcess_edgeProcess_false p Hcomb). now left.
    + exact InSp.
    + intros q' sp_r HinR. apply in_map_iff in HinR as [sr [HeqR InSr]].
      injection HeqR as _ <-. exact InSr.
  - (* InputDriver *)
    destruct Orig as [_ [_ [sub [a [p [_ [_ [_ [_ [_ [Tp [_ [_ [_ [_ InConn]]]]]]]]]]]]]]].
    rewrite Tp in HinW.
    destruct binding as [x|x| | |]; try contradiction.
    all: destruct HinW as [Heq|[]]; injection Heq as _ <-;
      exists (Flow (reads d x) [portSpan d p]); repeat split;
      [unfold combFlows; apply in_or_app; right; apply in_or_app; right;
       apply in_flat_map; eexists; split; [exact InConn | now left]
      |now left
      |intros q' sp_r HinR; apply in_map_iff in HinR as [sr [HeqR InSr]];
       injection HeqR as _ <-; exact InSr].
  - (* OutputDriver *)
    destruct Orig as [_ [_ [sub [a [p [_ [_ [_ [_ [_ [Tp [_ [_ [_ [_ [InConn _]]]]]]]]]]]]]]]].
    rewrite Tp.
    destruct binding as [| |tgt ctxOut| |]; try contradiction.
    apply in_map_iff in HinW as [sp [Heq InSp]]. injection Heq as _ <-.
    exists (Flow (portSpan d p :: indices d tgt) (writes d tgt)).
    repeat split.
    + unfold combFlows. apply in_or_app. right. apply in_or_app. right.
      apply in_flat_map. exists (id, p, OutputValue tgt ctxOut). split; [exact InConn | now left].
    + exact InSp.
    + intros q' sp_r HinR. destruct HinR as [HeqR | HinR].
      * injection HeqR as _ <-. now left.
      * apply in_map_iff in HinR as [sr [HeqR InSr]]. injection HeqR as _ <-. right. exact InSr.
  - destruct Orig as [_ [Hext _]]. discriminate.
Qed.

Lemma spanCoversLane_overlaps sp1 sp2 sym bit :
  SpanCoversLane sp1 sym bit ->
  SpanCoversLane sp2 sym bit ->
  Overlaps sp1 sp2.
Proof.
  intros [S1 B1] [S2 B2]. unfold Overlaps. split; [congruence | lia].
Qed.

Theorem comb_driver_influences_step d clocks drv seed sp_in q sym bit q' sym' bit' :
  StaticValid d ->
  In drv (enumerateDrivers d clocks (fun _ => false)) ->
  Influences (combFlows d) seed sp_in ->
  DriverReadLane d drv q sym bit ->
  SpanCoversLane sp_in sym bit ->
  DriverWriteLane d drv q' sym' bit' ->
  exists sp_out,
    Influences (combFlows d) seed sp_out /\
    SpanCoversLane sp_out sym' bit'.
Proof.
  intros Valid InDrv Hinf [sp_r [HinR HcovR]] HcovIn [sp_w [HinW HcovW]].
  destruct (comb_driver_flow_covered d clocks drv Valid InDrv q' sp_w HinW) as [f [InF [InSk Hsrc]]].
  exists sp_w. split; [|exact HcovW].
  eapply Via; [exact Hinf | exact InF | exact (Hsrc q sp_r HinR) | | exact InSk].
  exact (spanCoversLane_overlaps sp_in sp_r sym bit HcovIn HcovR).
Qed.

(* ---- Disjointness Helpers ---- *)

Lemma distinctSymbols_NoDup ids :
  distinctSymbols ids = true -> NoDup ids.
Proof.
  induction ids as [|i rest IH]; intro H; [constructor|].
  cbn [distinctSymbols] in H. apply andb_true_iff in H as [Hni Hrest].
  constructor; [|exact (IH Hrest)].
  intro Hin. unfold memberb in Hni.
  destruct (in_dec symbol_id_eq_dec i rest); [discriminate | contradiction].
Qed.

Lemma NoDup_flat_map_neq {A B} (f : A -> list B) (xs : list A) (x1 x2 : A) (y : B) :
  NoDup (flat_map f xs) ->
  In x1 xs -> In x2 xs -> x1 <> x2 ->
  In y (f x1) -> In y (f x2) -> False.
Proof.
  induction xs as [|hd tl IH]; intros Hnd I1 I2 Ne Y1 Y2; [contradiction|].
  cbn [flat_map] in Hnd.
  assert (Hsplit : forall (l1 l2 : list B),
    NoDup (l1 ++ l2) ->
    NoDup l1 /\ NoDup l2 /\ forall z, In z l1 -> ~ In z l2).
  { clear. induction l1 as [|a l1 IHl]; intros l2 H; cbn [app] in H.
    - repeat split; [constructor | exact H | intros z []].
    - inversion H as [|? ? Hni Hnd']; subst.
      destruct (IHl l2 Hnd') as [N1 [N2 Disj]].
      repeat split; [constructor; [intro Ha; apply Hni, in_or_app; now left | exact N1]
                    |exact N2
                    |intros z [<-|Hz] Hz2; [apply Hni, in_or_app; now right | exact (Disj z Hz Hz2)]]. }
  destruct (Hsplit (f hd) (flat_map f tl) Hnd) as [_ [Ntl Disj]].
  destruct I1 as [<-|I1], I2 as [<-|I2].
  - exact (Ne eq_refl).
  - exact (Disj y Y1 (proj2 (in_flat_map f tl y) (ex_intro _ x2 (conj I2 Y2)))).
  - exact (Disj y Y2 (proj2 (in_flat_map f tl y) (ex_intro _ x1 (conj I1 Y1)))).
  - exact (IH Ntl I1 I2 Ne Y1 Y2).
Qed.

Lemma nth_error_combine_seq {A} (xs : list A) start n x :
  In (n, x) (combine (seq start (List.length xs)) xs) ->
  nth_error xs (n - start) = Some x /\ (start <= n)%nat.
Proof.
  revert start n. induction xs as [|hd tl IH]; intros start n H; [contradiction|].
  cbn [List.length seq combine] in H. destruct H as [Heq|H].
  - injection Heq as <- <-. rewrite Nat.sub_diag. split; [reflexivity | lia].
  - destruct (IH (S start) n H) as [Hnth Hge].
    destruct (n - start)%nat as [|k] eqn:Hd; [lia|].
    assert (Hk : (n - S start = k)%nat) by lia.
    rewrite <- Hk. cbn [nth_error]. split; [exact Hnth | lia].
Qed.

Lemma origin_continuous_exact d owner e c :
  entry d owner = Some e ->
  In (ContinuousItem c) (instance_items e) ->
  exists idx,
    nth_error (instance_items e) idx = Some (ContinuousItem c) /\
    In (ContinuousRow owner idx (occurrence (continuous_ann c)), c) (continuousItems d).
Proof.
  intros Ee Hin.
  destruct (origin_indexed_member (instance_items e) (ContinuousItem c) 0 Hin) as [idx Hidx].
  destruct (nth_error_combine_seq (instance_items e) 0 idx (ContinuousItem c) Hidx) as [Hnth _].
  rewrite Nat.sub_0_r in Hnth. exists idx. split; [exact Hnth|].
  unfold continuousItems. apply in_flat_map. exists (owner, e).
  split; [exact (lookup_in _ _ _ _ Ee)|]. cbn [fst snd].
  apply in_flat_map. exists (idx, ContinuousItem c). split; [exact Hidx | now left].
Qed.

Lemma driver_write_entity_or_input d clocks drv path sym bit :
  StaticValid d ->
  In drv (enumerateDrivers d clocks (fun _ => false)) ->
  DriverWriteLane d drv path sym bit ->
  (exists ent sp xs,
     In (ent, xs) (drivers d) /\
     In sp xs /\
     SpanCoversLane sp sym bit /\
     (exists decl, In (sym, decl) (symbol_table d) /\ Writable (value_role decl)) /\
     match driver_body drv with
     | ContinuousDriver owner c =>
         exists e idx,
           entry d owner = Some e /\
           nth_error (instance_items e) idx = Some (ContinuousItem c) /\
           ent = ContinuousRow owner idx (occurrence (continuous_ann c))
     | ProcessDriver id => ent = ProcRow id
     | OutputDriver _ _ id _ => ent = PortRow id
     | _ => False
     end) \/
  (exists parent child id binding sub a p decl,
     driver_body drv = InputDriver parent child id binding /\
     (match binding with InputValue _ | InputDefault _ => True | _ => False end) /\
     path = driver_path drv ++ [child] /\
     entry d child = Some sub /\
     instance_parent sub = Some parent /\
     In a (associations sub) /\
     associated_port a = id /\
     association_binding a = binding /\
     table_lookup port_id_eq_dec id (port_table d) = Some p /\
     port_owner p = child /\
     port_direction p = PortInput /\
     port_internal p = sym /\
     In (id, p, binding) (connections d) /\
     In (sym, decl) (symbol_table d) /\
     value_role decl = InputStorage).
Proof.
  intros Valid InDrv [sp [HinW Hcov]].
  pose proof (proj1 Valid) as W.
  pose proof (enumerateDrivers_static_origin d Valid clocks (fun _ => false) drv InDrv) as Orig.
  destruct (enumerateDrivers_origin d clocks (fun _ => false) drv InDrv) as [e_orig [Ep [Ee Eb]]].
  unfold DriverWriteSpans in HinW.
  destruct (driver_body drv) as [owner c|id|parent child id binding|parent child id binding|parent child] eqn:Hbody;
    cbn [StaticDriverOrigin] in Orig.
  - (* ContinuousDriver *)
    left. destruct Orig as [Hown [_ [[ltgt Htgt] _]]]. subst owner.
    apply in_map_iff in HinW as [sp0 [Heq InSp]]. injection Heq as _ ->.
    assert (HinC : In (ContinuousItem c) (instance_items e_orig)).
    { inversion Eb as [c0 HinC0 | | child0 sub0 a0 b0 _ _ _ _ Hass0 |]; subst; [exact HinC0|].
      unfold associationDriver in Hass0.
      destruct (table_lookup port_id_eq_dec (associated_port a0) (port_table d)) as [p0|]; [|contradiction].
      destruct (port_direction p0), (association_binding a0); try contradiction;
        try (destruct (memberb symbol_id_eq_dec (port_internal p0) clocks); [contradiction|]);
        destruct Hass0 as [E|[]]; discriminate. }
    destruct (origin_continuous_exact d _ e_orig c Ee HinC) as [idx [Hnth InCont]].
    destruct (comb_writes_writable d _ (continuous_target c) sp (proj1 Htgt) InSp) as [decl [InSym Hwr]].
    destruct Hcov as [Hst Hbnd].
    exists (ContinuousRow (last (driver_path drv) (rootInstance d)) idx (occurrence (continuous_ann c))),
           sp, (writes d (continuous_target c)).
    repeat split.
    + unfold drivers. apply in_or_app. right. apply in_or_app. left.
      apply in_map_iff. exists (ContinuousRow (last (driver_path drv) (rootInstance d)) idx (occurrence (continuous_ann c)), c).
      auto.
    + exact InSp.
    + exact Hst.
    + exact (proj1 Hbnd).
    + exact (proj2 Hbnd).
    + exists decl. rewrite <- Hst. exact (conj InSym Hwr).
    + exists e_orig, idx. repeat split; assumption.
  - (* ProcessDriver *)
    left. destruct Orig as [p [InProc _]].
    pose proof (proj2 (lookup_spec process_id_eq_dec (process_table d) id p
      (origin_process_unique d Valid)) InProc) as Tp.
    rewrite Tp in HinW.
    apply in_map_iff in HinW as [sp0 [Heq InSp]]. injection Heq as _ ->.
    destruct (comb_body_writable d id p sp W InProc InSp) as [decl [InSym Hwr]].
    destruct Hcov as [Hst Hbnd].
    exists (ProcRow id), sp, (bodyWrites d false p).
    repeat split.
    + unfold drivers. apply in_or_app. left.
      apply in_map_iff. exists (id, p). auto.
    + exact InSp.
    + exact Hst.
    + exact (proj1 Hbnd).
    + exact (proj2 Hbnd).
    + exists decl. rewrite <- Hst. exact (conj InSym Hwr).
  - (* InputDriver *)
    right.
    destruct Orig as [Hpar [_ [sub [a [p [Esub [Hpsub [InA [Hapid [Habind [Tp [Hpo [Hdir [HwfP [_ InConn]]]]]]]]]]]]]]].
    subst parent. rewrite Tp in HinW.
    destruct binding as [x|x| | |]; try contradiction;
      destruct HinW as [Heq|[]]; injection Heq as <- <-;
      destruct Hcov as [Hst _]; unfold portSpan, whole in Hst; cbn [storage] in Hst;
      destruct HwfP as [_ [decl [InSym [_ [Hrole _]]]]];
      rewrite Hdir in Hrole;
      exists (last (driver_path drv) (rootInstance d)), child, id; eexists; exists sub, a, p, decl;
      repeat split; try assumption; try reflexivity; try exact I;
      rewrite <- Hst; exact InSym.
  - (* OutputDriver *)
    left.
    destruct Orig as [Hpar [_ [sub [a [p [Esub [Hpsub [InA [Hapid [Habind [Tp [Hpo [Hdir [HwfP [_ [InConn HtgtEx]]]]]]]]]]]]]]]].
    destruct binding as [| |tgt ctxOut| |]; try contradiction.
    apply in_map_iff in HinW as [sp0 [Heq InSp]]. injection Heq as _ ->.
    destruct (HtgtEx tgt ctxOut eq_refl) as [ltgt Htgt].
    destruct (comb_writes_writable d _ tgt sp (proj1 Htgt) InSp) as [decl [InSym Hwr]].
    destruct Hcov as [Hst Hbnd].
    exists (PortRow id), sp, (writes d tgt).
    repeat split.
    + unfold drivers. apply in_or_app. right. apply in_or_app. right.
      apply in_flat_map. exists (id, p, OutputValue tgt ctxOut). split; [exact InConn | now left].
    + exact InSp.
    + exact Hst.
    + exact (proj1 Hbnd).
    + exact (proj2 Hbnd).
    + exists decl. rewrite <- Hst. exact (conj InSym Hwr).
  - destruct Orig as [_ [Hext _]]. discriminate.
Qed.

Lemma NoDup_map_inj {A B} (f : A -> B) (xs : list A) (x1 x2 : A) :
  NoDup (map f xs) -> In x1 xs -> In x2 xs -> f x1 = f x2 -> x1 = x2.
Proof.
  induction xs as [|hd tl IH]; intros Hnd I1 I2 Hf; [contradiction|].
  cbn [map] in Hnd. inversion Hnd as [|? ? Hni Hnd']; subst.
  destruct I1 as [<-|I1], I2 as [<-|I2].
  - reflexivity.
  - exfalso. apply Hni. rewrite Hf. apply in_map. exact I2.
  - exfalso. apply Hni. rewrite <- Hf. apply in_map. exact I1.
  - exact (IH Hnd' I1 I2 Hf).
Qed.

Theorem comb_drivers_write_disjoint d clocks drv1 drv2 :
  StaticValid d ->
  uniqueInputTargets d = true ->
  In drv1 (enumerateDrivers d clocks (fun _ => false)) ->
  In drv2 (enumerateDrivers d clocks (fun _ => false)) ->
  drv1 <> drv2 ->
  forall path sym bit,
    DriverWriteLane d drv1 path sym bit ->
    ~ DriverWriteLane d drv2 path sym bit.
Proof.
  intros Valid Huniq In1 In2 Ne path sym bit W1 W2.
  pose proof (proj1 Valid) as W.
  assert (Hexcl : ExclusiveDrivers d) by (destruct Valid as [_ [_ [_ [_ [Ex _]]]]]; exact Ex).
  destruct (driver_write_entity_or_input d clocks drv1 path sym bit Valid In1 W1) as [E1 | I1];
  destruct (driver_write_entity_or_input d clocks drv2 path sym bit Valid In2 W2) as [E2 | I2].
  - (* Both are entity drivers in (drivers d) *)
    destruct E1 as [ent1 [sp1 [xs1 [InD1 [InS1 [Cov1 [_ Hent1]]]]]]].
    destruct E2 as [ent2 [sp2 [xs2 [InD2 [InS2 [Cov2 [_ Hent2]]]]]]].
    destruct (entity_eq_dec ent1 ent2) as [HeqEnt | HneEnt].
    2: { exact (Hexcl ent1 ent2 xs1 xs2 InD1 InD2 HneEnt sp1 sp2 InS1 InS2
           (spanCoversLane_overlaps sp1 sp2 sym bit Cov1 Cov2)). }
    (* ent1 = ent2 -> must be the same drv1 = drv2 *)
    apply Ne.
    destruct (enumerateDrivers_origin d clocks (fun _ => false) drv1 In1) as [eo1 [Ep1 [Ee1 _]]].
    destruct (enumerateDrivers_origin d clocks (fun _ => false) drv2 In2) as [eo2 [Ep2 [Ee2 _]]].
    pose proof (enumerationPath_selected d _ _ _ Ep1) as Po1.
    pose proof (enumerationPath_selected d _ _ _ Ep2) as Po2.
    pose proof (enumerateDrivers_static_origin d Valid clocks (fun _ => false) drv1 In1) as Or1.
    pose proof (enumerateDrivers_static_origin d Valid clocks (fun _ => false) drv2 In2) as Or2.
    destruct drv1 as [p1 b1], drv2 as [p2 b2]; cbn [driver_path driver_body] in *.
    destruct b1 as [o1 c1|id1| |pa1 ch1 id1 bd1|], b2 as [o2 c2|id2| |pa2 ch2 id2 bd2|];
      try contradiction; rewrite <- HeqEnt in Hent2.
    + destruct Hent1 as [e1 [idx1 [Ee1' [Hnth1 ->]]]].
      destruct Hent2 as [e2 [idx2 [Ee2' [Hnth2 HeqE]]]].
      injection HeqE as Ho Hidx _. subst o2 idx2.
      assert (e1 = e2) by congruence. subst e2.
      assert (c1 = c2) by (rewrite Hnth1 in Hnth2; injection Hnth2; auto). subst c2.
      destruct Or1 as [Ho1 _]. destruct Or2 as [Ho2 _]. subst o1.
      rewrite Ho2 in Po1.
      pose proof (unique_instance_path d W p1 p2 _ Po1 Po2) as ->. reflexivity.
    + destruct Hent1 as [? [? [_ [_ ->]]]]. discriminate.
    + destruct Hent1 as [? [? [_ [_ ->]]]]. discriminate.
    + destruct Hent2 as [? [? [_ [_ H]]]]. rewrite Hent1 in H. discriminate.
    + rewrite Hent1 in Hent2. injection Hent2 as ->.
      destruct Or1 as [pr1 [InP1 [Ho1 _]]]. destruct Or2 as [pr2 [InP2 [Ho2 _]]].
      pose proof (proj2 (lookup_spec process_id_eq_dec _ _ _ (origin_process_unique d Valid)) InP1) as Tp1.
      pose proof (proj2 (lookup_spec process_id_eq_dec _ _ _ (origin_process_unique d Valid)) InP2) as Tp2.
      assert (pr1 = pr2) by congruence. subst pr2.
      rewrite <- Ho1 in Po1. rewrite <- Ho2 in Po2.
      pose proof (unique_instance_path d W p1 p2 _ Po1 Po2) as ->. reflexivity.
    + rewrite Hent1 in Hent2. discriminate.
    + destruct Hent2 as [? [? [_ [_ H]]]]. rewrite Hent1 in H. discriminate.
    + rewrite Hent1 in Hent2. discriminate.
    + rewrite Hent1 in Hent2. injection Hent2 as ->.
      destruct Or1 as [Hpa1 [_ [sub1 [a1 [pr1 [Esub1 [Hps1 [InA1 [Haid1 [Hab1 [Tp1 [Hpo1 _]]]]]]]]]]]].
      destruct Or2 as [Hpa2 [_ [sub2 [a2 [pr2 [Esub2 [Hps2 [InA2 [Haid2 [Hab2 [Tp2 [Hpo2 _]]]]]]]]]]]].
      assert (pr1 = pr2) by congruence. subst pr2.
      assert (ch1 = ch2) by congruence. subst ch2.
      assert (sub1 = sub2) by congruence. subst sub2.
      rewrite <- Hpa1 in Po1. rewrite <- Hpa2 in Po2.
      assert (HpaEq : pa1 = pa2) by congruence. rewrite <- HpaEq in Po2 |- *.
      pose proof (unique_instance_path d W p1 p2 _ Po1 Po2) as ->.
      pose proof (origin_instance d Valid ch1 sub1 Esub1) as [_ [HndP [_ [Hw _]]]].
      unfold Wiring in Hw. rewrite Hps1 in Hw. destruct Hw as [Hmap _].
      rewrite <- Hmap in HndP.
      pose proof (NoDup_map_inj associated_port (associations sub1) a1 a2 HndP InA1 InA2 ltac:(congruence)) as <-.
      congruence.
  - (* E1 writable, I2 InputStorage -> contradiction *)
    destruct E1 as (_ & _ & _ & _ & _ & _ & (decl1 & InS1 & Hwr) & _).
    destruct I2 as (_ & _ & _ & _ & _ & _ & _ & decl2 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & InS2 & Hrole).
    pose proof (proj2 (lookup_spec symbol_id_eq_dec _ _ _ (proj1 (proj2 (proj2 (proj1 W))))) InS1) as T1.
    pose proof (proj2 (lookup_spec symbol_id_eq_dec _ _ _ (proj1 (proj2 (proj2 (proj1 W))))) InS2) as T2.
    assert (decl1 = decl2) by congruence. subst decl2.
    rewrite Hrole in Hwr. inversion Hwr.
  - (* I1 InputStorage, E2 writable -> contradiction *)
    destruct E2 as (_ & _ & _ & _ & _ & _ & (decl2 & InS2 & Hwr) & _).
    destruct I1 as (_ & _ & _ & _ & _ & _ & _ & decl1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & InS1 & Hrole).
    pose proof (proj2 (lookup_spec symbol_id_eq_dec _ _ _ (proj1 (proj2 (proj2 (proj1 W))))) InS1) as T1.
    pose proof (proj2 (lookup_spec symbol_id_eq_dec _ _ _ (proj1 (proj2 (proj2 (proj1 W))))) InS2) as T2.
    assert (decl1 = decl2) by congruence. subst decl2.
    rewrite Hrole in Hwr. inversion Hwr.
  - (* Both InputDriver *)
    destruct I1 as (pa1 & ch1 & id1 & bd1 & sub1 & a1 & pr1 & _ & Hb1 & Hbd1 & Hpath1 & Esub1 & Hps1 & InA1 & Haid1 & Hab1 & Tp1 & Hpo1 & Hdir1 & Hsym1 & InC1 & _).
    destruct I2 as (pa2 & ch2 & id2 & bd2 & sub2 & a2 & pr2 & _ & Hb2 & Hbd2 & Hpath2 & Esub2 & Hps2 & InA2 & Haid2 & Hab2 & Tp2 & Hpo2 & Hdir2 & Hsym2 & InC2 & _).
    destruct (port_id_eq_dec id1 id2) as [<-|HneId].
    + apply Ne.
      rewrite Hpath1 in Hpath2. apply app_inj_tail in Hpath2 as [Hdp <-].
      assert (sub1 = sub2) by congruence. subst sub2.
      assert (pa1 = pa2) by congruence. subst pa2.
      pose proof (origin_instance d Valid ch1 sub1 Esub1) as [_ [HndP [_ [Hw _]]]].
      unfold Wiring in Hw. rewrite Hps1 in Hw. destruct Hw as [Hmap _].
      rewrite <- Hmap in HndP.
      pose proof (NoDup_map_inj associated_port (associations sub1) a1 a2 HndP InA1 InA2 ltac:(congruence)) as <-.
      assert (bd1 = bd2) by congruence. subst bd2.
      destruct drv1, drv2; cbn in *; congruence.
    + unfold uniqueInputTargets in Huniq.
      apply distinctSymbols_NoDup in Huniq.
      eapply (NoDup_flat_map_neq _ (connections d) (id1, pr1, bd1) (id2, pr2, bd2) sym Huniq InC1 InC2).
      * intro E. apply HneId. congruence.
      * cbn [fst snd]. rewrite Hdir1. destruct bd1; try contradiction; rewrite Hsym1; now left.
      * cbn [fst snd]. rewrite Hdir2. destruct bd2; try contradiction; rewrite Hsym2; now left.
Qed.

Theorem comb_write_disjoint_root_inputs d clocks drv sym bit :
  StaticValid d ->
  In drv (enumerateDrivers d clocks (fun _ => false)) ->
  DriverWriteLane d drv [] sym bit ->
  ~ InputKey d clocks (rootInstance d) sym.
Proof.
  intros Valid InDrv Hw.
  destruct (driver_write_entity_or_input d clocks drv [] sym bit Valid InDrv Hw) as [E | I].
  - destruct E as (_ & _ & _ & _ & _ & _ & (decl & InSym & Hwr) & _).
    exact (comb_writable_not_input d clocks (rootInstance d) sym decl (proj1 Valid) InSym Hwr).
  - destruct I as (_ & child & _ & _ & _ & _ & _ & _ & _ & _ & Hpath & _).
    destruct (driver_path drv); discriminate.
Qed.

Lemma spanMask_testbit sym sp bit :
  N.testbit (spanMask sym sp) bit = true ->
  SpanCoversLane sp sym bit.
Proof.
  unfold spanMask, InitialBase.sameSymbol, lowOnes.
  destruct (symbol_id_eq_dec (storage sp) sym) as [Hst|Hne]; [|rewrite N.bits_0; discriminate].
  intro H.
  destruct (N.ltb_spec bit (low sp)) as [Hlt|Hge].
  - rewrite N.shiftl_spec_low in H by exact Hlt. discriminate.
  - rewrite N.shiftl_spec_high in H by lia.
    destruct (N.ltb_spec (bit - low sp) (high sp - low sp)) as [Hlt'|Hge'].
    + split; [exact Hst | lia].
    + rewrite N.ones_spec_high in H by exact Hge'. discriminate.
Qed.

Lemma spansMask_testbit sym ps bit :
  N.testbit (spansMask sym ps) bit = true ->
  exists sp, In sp ps /\ SpanCoversLane sp sym bit.
Proof.
  induction ps as [|sp rest IH]; cbn [spansMask fold_right]; intro H.
  - rewrite N.bits_0 in H. discriminate.
  - rewrite N.lor_spec in H. apply orb_true_iff in H as [H1|H2].
    + exists sp. split; [now left | exact (spanMask_testbit sym sp bit H1)].
    + destruct (IH H2) as [sp0 [In0 Cov0]]. exists sp0. split; [now right | exact Cov0].
Qed.

Theorem comb_write_disjoint_persistent d clocks drv path owner sym bit :
  StaticValid d ->
  In drv (enumerateDrivers d clocks (fun _ => false)) ->
  DriverWriteLane d drv path sym bit ->
  N.testbit (persistentMask d owner sym) bit = false.
Proof.
  intros Valid InDrv Hw.
  pose proof (proj1 Valid) as W.
  assert (Hexcl : ExclusiveDrivers d) by (destruct Valid as [_ [_ [_ [_ [Ex _]]]]]; exact Ex).
  destruct Hw as [sp_w [HinW HcovW]] eqn:Ehw.
  assert (Hw' : DriverWriteLane d drv path sym bit) by (exists sp_w; exact (conj HinW HcovW)).
  destruct (comb_driver_flow_covered d clocks drv Valid InDrv path sp_w HinW) as [f [InF [InSk _]]].
  assert (Hcw : CombWritten d sym).
  { exists f, sp_w. repeat split; [exact InF | exact InSk | exact (proj1 HcovW)]. }
  assert (Hwb : writtenb (combWrittenMap d) sym = true)
    by (apply combWrittenMap_exact; exact Hcw).
  unfold persistentMask.
  destruct (maskedFlopsKeyb d owner sym); [|apply N.bits_0].
  rewrite Hwb.
  destruct (N.testbit (N.land (edgeMask d owner sym) (symbolFullMask d sym)) bit) eqn:Hb; [|reflexivity].
  exfalso. rewrite N.land_spec in Hb. apply andb_true_iff in Hb as [Hedge _].
  unfold edgeMask in Hedge.
  apply spansMask_testbit in Hedge as [sp_e [HinE HcovE]].
  apply in_flat_map in HinE as [[id_e p_e] [InEdge HinSpE]].
  cbn [snd] in HinSpE.
  destruct (sameInstance (process_owner p_e) owner); [|contradiction].
  unfold edgeRows in InEdge. apply filter_In in InEdge as [InProcE HedgeP]. cbn [snd] in HedgeP.
  pose proof (spanCoversLane_overlaps sp_w sp_e sym bit HcovW HcovE) as Hov.
  assert (InDrvE : In (ProcRow id_e, bodyWrites d false p_e) (drivers d)).
  { unfold drivers. apply in_or_app. left. apply in_map_iff. exists (id_e, p_e). auto. }
  destruct (driver_write_entity_or_input d clocks drv path sym bit Valid InDrv Hw') as [E | I].
  - destruct E as [ent [sp1 [xs [InD [InS [Cov1 [_ Hent]]]]]]].
    pose proof (spanCoversLane_overlaps sp1 sp_e sym bit Cov1 HcovE) as Hov1.
    assert (HneEnt : ent <> ProcRow id_e).
    { pose proof (enumerateDrivers_static_origin d Valid clocks (fun _ => false) drv InDrv) as Orig.
      destruct (driver_body drv) as [own c|id_c| | |]; try contradiction.
      - destruct Hent as [? [? [_ [_ ->]]]]. discriminate.
      - subst ent. intro Heq. injection Heq as ->.
        destruct Orig as [p_c [InProcC [_ HcombC]]].
        pose proof (proj2 (lookup_spec process_id_eq_dec _ _ _ (origin_process_unique d Valid)) InProcC) as Tc.
        pose proof (proj2 (lookup_spec process_id_eq_dec _ _ _ (origin_process_unique d Valid)) InProcE) as Te.
        assert (p_c = p_e) by congruence. subst p_e.
        rewrite (combProcess_edgeProcess_false p_c HcombC) in HedgeP. discriminate.
      - subst ent. discriminate. }
    exact (Hexcl ent (ProcRow id_e) xs (bodyWrites d false p_e) InD InDrvE HneEnt sp1 sp_e InS HinSpE Hov1).
  - destruct I as (_ & _ & _ & _ & _ & _ & _ & decl1 & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & _ & InS1 & Hrole).
    destruct (comb_body_writable d id_e p_e sp_e W InProcE HinSpE) as [decl2 [InS2 Hwr]].
    destruct HcovE as [HstE _]. rewrite HstE in InS2.
    pose proof (proj2 (lookup_spec symbol_id_eq_dec _ _ _ (proj1 (proj2 (proj2 (proj1 W))))) InS1) as T1.
    pose proof (proj2 (lookup_spec symbol_id_eq_dec _ _ _ (proj1 (proj2 (proj2 (proj1 W))))) InS2) as T2.
    assert (decl1 = decl2) by congruence. subst decl2.
    rewrite Hrole in Hwr. inversion Hwr.
Qed.

Theorem edge_processes_write_disjoint d id1 p1 id2 p2 :
  StaticValid d ->
  In (id1, p1) (edgeRows d) ->
  In (id2, p2) (edgeRows d) ->
  id1 <> id2 ->
  forall path1 path2 q sym bit,
    EdgeWriteLane d path1 p1 q sym bit ->
    ~ EdgeWriteLane d path2 p2 q sym bit.
Proof.
  intros Valid In1 In2 Ne path1 path2 q sym bit [_ [sp1 [InS1 Cov1]]] [_ [sp2 [InS2 Cov2]]].
  assert (Hexcl : ExclusiveDrivers d) by (destruct Valid as [_ [_ [_ [_ [Ex _]]]]]; exact Ex).
  unfold edgeRows in In1, In2.
  apply filter_In in In1 as [InP1 _]. apply filter_In in In2 as [InP2 _].
  eapply (Hexcl (ProcRow id1) (ProcRow id2) (bodyWrites d false p1) (bodyWrites d false p2)).
  - unfold drivers. apply in_or_app. left. apply in_map_iff. exists (id1, p1). auto.
  - unfold drivers. apply in_or_app. left. apply in_map_iff. exists (id2, p2). auto.
  - congruence.
  - exact InS1.
  - exact InS2.
  - exact (spanCoversLane_overlaps sp1 sp2 sym bit Cov1 Cov2).
Qed.

Theorem edge_write_disjoint_root_inputs d clocks id p path q sym bit :
  StaticValid d ->
  In (id, p) (edgeRows d) ->
  EdgeWriteLane d path p q sym bit ->
  ~ InputKey d clocks (rootInstance d) sym.
Proof.
  intros Valid InE [_ [sp [InS [Hst _]]]].
  unfold edgeRows in InE. apply filter_In in InE as [InP _].
  destruct (comb_body_writable d id p sp (proj1 Valid) InP InS) as [decl [InSym Hwr]].
  rewrite Hst in InSym.
  exact (comb_writable_not_input d clocks (rootInstance d) sym decl (proj1 Valid) InSym Hwr).
Qed.

(* ---- NoCrossEdgeRace Lifting ---- *)

Theorem no_cross_edge_race_lifts d id1 p1 id2 p2 :
  StaticValid d ->
  In (id1, p1) (edgeRows d) ->
  In (id2, p2) (edgeRows d) ->
  id1 <> id2 ->
  (forall path1 q sym bit,
     EdgeBlockLane d path1 p1 q sym bit ->
     exists sp, Influences (combFlows d) (bodyWrites d true p1) sp /\ SpanCoversLane sp sym bit) /\
  (forall sp path2 q sym bit,
     Influences (combFlows d) (bodyWrites d true p1) sp ->
     SpanCoversLane sp sym bit ->
     ~ EdgeReadLane d path2 p2 q sym bit).
Proof.
  intros Valid In1 In2 Ne.
  assert (Hrace : NoCrossEdgeRace d) by (destruct Valid as [_ [_ [_ [_ [_ [Nr _]]]]]]; exact Nr).
  split.
  - intros path1 q sym bit [_ [sp [InS Cov]]].
    exists sp. split; [exact (Direct (combFlows d) (bodyWrites d true p1) sp InS) | exact Cov].
  - intros sp path2 q sym bit Hinf Cov [_ [sp2 [InS2 Cov2]]].
    eapply (Hrace id1 id2 (bodyWrites d true p1) (bodyReads d p2) sp sp2).
    + unfold blockers. apply in_map_iff. exists (id1, p1). auto.
    + unfold observers. apply in_map_iff. exists (id2, p2). auto.
    + exact Ne.
    + exact Hinf.
    + exact InS2.
    + exact (spanCoversLane_overlaps sp sp2 sym bit Cov Cov2).
Qed.

(* ---- NoDup for enumerateDrivers ---- *)

Lemma NoDup_app {A} (l1 l2 : list A) :
  NoDup l1 -> NoDup l2 -> (forall x, In x l1 -> ~ In x l2) -> NoDup (l1 ++ l2).
Proof.
  induction l1 as [|a tl IH]; intros N1 N2 Disj; cbn [app]; [exact N2|].
  inversion N1 as [|? ? Hni N1']; subst.
  constructor.
  - intro Hin. apply in_app_or in Hin as [H1|H2]; [exact (Hni H1) | exact (Disj a (or_introl eq_refl) H2)].
  - exact (IH N1' N2 (fun x Hx => Disj x (or_intror Hx))).
Qed.

Lemma NoDup_flat_map_disjoint {A B} (f : A -> list B) (xs : list A) :
  NoDup xs ->
  (forall x, In x xs -> NoDup (f x)) ->
  (forall x1 x2 y, In x1 xs -> In x2 xs -> x1 <> x2 -> In y (f x1) -> ~ In y (f x2)) ->
  NoDup (flat_map f xs).
Proof.
  induction xs as [|hd tl IH]; intros Nxs Nf Disj; cbn [flat_map]; [constructor|].
  inversion Nxs as [|? ? Hni Ntl]; subst.
  apply NoDup_app.
  - exact (Nf hd (or_introl eq_refl)).
  - exact (IH Ntl (fun x Hx => Nf x (or_intror Hx))
      (fun x1 x2 y I1 I2 => Disj x1 x2 y (or_intror I1) (or_intror I2))).
  - intros y Hy1 Hy2. apply in_flat_map in Hy2 as [x2 [Ix2 Hy2]].
    apply (Disj hd x2 y (or_introl eq_refl) (or_intror Ix2)); [|exact Hy1 | exact Hy2].
    intro E. subst x2. exact (Hni Ix2).
Qed.

Lemma NoDup_map_of_inj {A B} (f : A -> B) (xs : list A) :
  NoDup xs -> (forall x y, In x xs -> In y xs -> f x = f y -> x = y) -> NoDup (map f xs).
Proof.
  induction xs as [|hd tl IH]; intros N Inj; cbn [map]; [constructor|].
  inversion N as [|? ? Hni Ntl]; subst.
  constructor.
  - intro Hin. apply in_map_iff in Hin as [y [Hy Iy]].
    pose proof (Inj y hd (or_intror Iy) (or_introl eq_refl) Hy) as ->. exact (Hni Iy).
  - exact (IH Ntl (fun x y Ix Iy => Inj x y (or_intror Ix) (or_intror Iy))).
Qed.

Lemma enumerateAt_driver_path_prefix d clocks external fuel path owner drv :
  In drv (enumerateAt d clocks external fuel path owner) ->
  exists suf, driver_path drv = path ++ suf.
Proof.
  revert path owner drv. induction fuel as [|n IH]; intros path owner drv Hin;
    cbn [enumerateAt] in Hin; [contradiction|].
  destruct (entry d owner) as [e|]; [|contradiction].
  apply in_app_or in Hin as [Hin|Hin].
  - apply in_map_iff in Hin as [b [<- _]]. exists []. cbn. now rewrite app_nil_r.
  - apply in_flat_map in Hin as [j [_ Hin]].
    destruct (external j).
    + destruct Hin as [<-|[]]. exists []. cbn. now rewrite app_nil_r.
    + apply in_app_or in Hin as [Hin|Hin].
      * apply in_map_iff in Hin as [b [<- _]]. exists []. cbn. now rewrite app_nil_r.
      * destruct (IH (path ++ [j]) j drv Hin) as [suf Hsuf].
        exists (j :: suf). rewrite Hsuf, <- app_assoc. reflexivity.
Qed.

Lemma enumerateAt_NoDup d clocks fuel :
  StaticValid d ->
  (forall i e, entry d i = Some e -> NoDup (instance_items e)) ->
  forall path owner, NoDup (enumerateAt d clocks (fun _ => false) fuel path owner).
Proof.
  intros Valid Hitems. induction fuel as [|n IH]; intros path owner; cbn [enumerateAt]; [constructor|].
  destruct (entry d owner) as [e|] eqn:Ee; [|constructor].
  pose proof (origin_instance d Valid owner e Ee) as Hwfi.
  assert (HndCh : NoDup (selected_children e)).
  { destruct (proj1 Valid) as [_ [_ [[_ [_ [Insts _]]] _]]].
    rewrite Forall_forall in Insts.
    exact (proj1 (proj2 (proj2 (Insts (owner, e) (lookup_in _ _ _ _ Ee))))). }
  apply NoDup_app.
  - (* Items of e *)
    apply NoDup_map_of_inj; [|intros x y _ _ E; injection E; auto].
    apply NoDup_flat_map_disjoint; [exact (Hitems owner e Ee)| |].
    + intros it _. destruct it as [c|id|a]; try apply NoDup_nil.
      * constructor; [intros [] | constructor].
      * destruct (table_lookup process_id_eq_dec id (process_table d)) as [p|]; [|apply NoDup_nil].
        destruct (combProcess p); [constructor; [intros [] | constructor] | apply NoDup_nil].
    + intros it1 it2 b _ _ Ne H1 H2.
      destruct it1 as [c1|id1|a1], it2 as [c2|id2|a2]; try contradiction.
      * destruct H1 as [<-|[]], H2 as [E|[]]; injection E as ->; exact (Ne eq_refl).
      * destruct H1 as [<-|[]].
        destruct (table_lookup process_id_eq_dec id2 (process_table d)); [|contradiction].
        destruct (combProcess _); [destruct H2 as [E|[]]; discriminate | contradiction].
      * destruct H2 as [<-|[]].
        destruct (table_lookup process_id_eq_dec id1 (process_table d)); [|contradiction].
        destruct (combProcess _); [destruct H1 as [E|[]]; discriminate | contradiction].
      * destruct (table_lookup process_id_eq_dec id1 (process_table d)); [|contradiction].
        destruct (combProcess _); [|contradiction].
        destruct (table_lookup process_id_eq_dec id2 (process_table d)); [|contradiction].
        destruct (combProcess _); [|contradiction].
        destruct H1 as [<-|[]], H2 as [E|[]]; injection E as ->; exact (Ne eq_refl).
  - (* Children of e *)
    apply NoDup_flat_map_disjoint; [exact HndCh| |].
    + intros j Hj. apply NoDup_app.
      * apply NoDup_map_of_inj; [|intros x y _ _ E; injection E; auto].
        destruct (entry d j) as [sub|] eqn:Esub; [|constructor].
        destruct (origin_child d Valid owner e j Ee Hj) as [sub' [Esub' Hpar]].
        assert (sub' = sub) by congruence. subst sub'.
        pose proof (origin_instance d Valid j sub Esub) as [_ [HndP [_ [Hw _]]]].
        unfold Wiring in Hw. rewrite Hpar in Hw. destruct Hw as [Hmap _].
        rewrite <- Hmap in HndP.
        assert (HndA : NoDup (associations sub)).
        { clear -HndP. induction (associations sub) as [|a tl IHa]; [constructor|].
          cbn [map] in HndP. inversion HndP as [|? ? Hni Hnd']; subst.
          constructor; [intro Hin; apply Hni; apply in_map; exact Hin | exact (IHa Hnd')]. }
        apply NoDup_flat_map_disjoint; [exact HndA| |].
        -- intros a _. unfold associationDriver.
           destruct (table_lookup port_id_eq_dec (associated_port a) (port_table d)) as [p|]; [|apply NoDup_nil].
           destruct (port_direction p), (association_binding a); try apply NoDup_nil;
             try (constructor; [intros [] | apply NoDup_nil]);
             (destruct (memberb symbol_id_eq_dec (port_internal p) clocks);
              [apply NoDup_nil | constructor; [intros [] | apply NoDup_nil]]).
        -- intros a1 a2 b Ia1 Ia2 NeA H1 H2.
           assert (HidNe : associated_port a1 <> associated_port a2).
           { intro Heq. apply NeA. exact (NoDup_map_inj associated_port (associations sub) a1 a2 HndP Ia1 Ia2 Heq). }
           unfold associationDriver in H1, H2.
           destruct (table_lookup port_id_eq_dec (associated_port a1) (port_table d)) as [p1|]; [|contradiction].
           destruct (table_lookup port_id_eq_dec (associated_port a2) (port_table d)) as [p2|]; [|contradiction].
           destruct (port_direction p1), (association_binding a1); try contradiction;
             try (destruct (memberb symbol_id_eq_dec (port_internal p1) clocks); [contradiction|]);
             destruct H1 as [<-|[]];
             destruct (port_direction p2), (association_binding a2); try contradiction;
             try (destruct (memberb symbol_id_eq_dec (port_internal p2) clocks); [contradiction|]);
             destruct H2 as [E|[]]; try discriminate; congruence.
      * exact (IH (path ++ [j]) j).
      * intros drv H1 H2.
        apply in_map_iff in H1 as [b [<- _]].
        destruct (enumerateAt_driver_path_prefix d clocks (fun _ => false) n (path ++ [j]) j _ H2) as [suf Hsuf].
        cbn [driver_path] in Hsuf.
        apply (f_equal (@List.length InstanceId)) in Hsuf.
        rewrite !length_app in Hsuf. cbn [List.length] in Hsuf. lia.
    + intros j1 j2 drv Hj1 Hj2 NeJ H1 H2.
      apply in_app_or in H1 as [H1|H1]; apply in_app_or in H2 as [H2|H2].
      * apply in_map_iff in H1 as [b1 [<- Hb1]]. apply in_map_iff in H2 as [b2 [Heq Hb2]].
        injection Heq as <-.
        destruct (entry d j1) as [sub1|] eqn:Es1; [|contradiction].
        destruct (entry d j2) as [sub2|] eqn:Es2; [|contradiction].
        apply in_flat_map in Hb1 as [a1 [Ia1 Hb1]].
        apply in_flat_map in Hb2 as [a2 [Ia2 Hb2]].
        destruct (origin_child d Valid owner e j1 Ee Hj1) as [s1 [Es1' Hp1]].
        destruct (origin_child d Valid owner e j2 Ee Hj2) as [s2 [Es2' Hp2]].
        assert (s1 = sub1) by congruence. assert (s2 = sub2) by congruence. subst s1 s2.
        unfold associationDriver in Hb1, Hb2.
        destruct (table_lookup port_id_eq_dec (associated_port a1) (port_table d)) as [p1|] eqn:Tp1; [|contradiction].
        destruct (table_lookup port_id_eq_dec (associated_port a2) (port_table d)) as [p2|] eqn:Tp2; [|contradiction].
        destruct (origin_association d Valid owner j1 sub1 a1 p1 Es1 Hp1 Ia1 Tp1) as [Ho1 _].
        destruct (origin_association d Valid owner j2 sub2 a2 p2 Es2 Hp2 Ia2 Tp2) as [Ho2 _].
        destruct (port_direction p1), (association_binding a1); try contradiction;
          try (destruct (memberb symbol_id_eq_dec (port_internal p1) clocks); [contradiction|]);
          destruct Hb1 as [<-|[]];
          destruct (port_direction p2), (association_binding a2); try contradiction;
          try (destruct (memberb symbol_id_eq_dec (port_internal p2) clocks); [contradiction|]);
          destruct Hb2 as [E|[]]; try discriminate; congruence.
      * apply in_map_iff in H1 as [b1 [<- _]].
        destruct (enumerateAt_driver_path_prefix d clocks (fun _ => false) n (path ++ [j2]) j2 _ H2) as [suf Hsuf].
        cbn [driver_path] in Hsuf.
        apply (f_equal (@List.length InstanceId)) in Hsuf.
        rewrite !length_app in Hsuf. cbn [List.length] in Hsuf. lia.
      * apply in_map_iff in H2 as [b2 [<- _]].
        destruct (enumerateAt_driver_path_prefix d clocks (fun _ => false) n (path ++ [j1]) j1 _ H1) as [suf Hsuf].
        cbn [driver_path] in Hsuf.
        apply (f_equal (@List.length InstanceId)) in Hsuf.
        rewrite !length_app in Hsuf. cbn [List.length] in Hsuf. lia.
      * destruct (enumerateAt_driver_path_prefix d clocks (fun _ => false) n (path ++ [j1]) j1 _ H1) as [s1 Hs1].
        destruct (enumerateAt_driver_path_prefix d clocks (fun _ => false) n (path ++ [j2]) j2 _ H2) as [s2 Hs2].
        rewrite Hs1 in Hs2. rewrite <- !app_assoc in Hs2.
        apply app_inv_head in Hs2. cbn [app] in Hs2. injection Hs2 as Ej _. exact (NeJ Ej).
  - (* Items of e vs Children of e *)
    intros drv H1 H2.
    apply in_map_iff in H1 as [b1 [<- Hb1]].
    apply in_flat_map in H2 as [j [_ H2]].
    apply in_app_or in H2 as [H2|H2].
    + apply in_map_iff in H2 as [b2 [Heq Hb2]]. injection Heq as <-.
      apply in_flat_map in Hb1 as [it [_ Hb1]].
      destruct (entry d j) as [sub|]; [|contradiction].
      apply in_flat_map in Hb2 as [a [_ Hb2]].
      unfold associationDriver in Hb2.
      destruct (table_lookup port_id_eq_dec (associated_port a) (port_table d)) as [p|]; [|contradiction].
      destruct it as [c|id|?]; try contradiction;
        [destruct Hb1 as [<-|[]]
        |destruct (table_lookup process_id_eq_dec id (process_table d)); [|contradiction];
         destruct (combProcess _); [destruct Hb1 as [<-|[]] | contradiction]];
        destruct (port_direction p), (association_binding a); try contradiction;
        try (destruct (memberb symbol_id_eq_dec (port_internal p) clocks); [contradiction|]);
        destruct Hb2 as [E|[]]; discriminate.
    + destruct (enumerateAt_driver_path_prefix d clocks (fun _ => false) n (path ++ [j]) j _ H2) as [suf Hsuf].
      cbn [driver_path] in Hsuf.
      apply (f_equal (@List.length InstanceId)) in Hsuf.
      rewrite !length_app in Hsuf. cbn [List.length] in Hsuf. lia.
Qed.

Theorem enumerateDrivers_NoDup d clocks :
  StaticValid d ->
  (forall i e, entry d i = Some e -> NoDup (instance_items e)) ->
  NoDup (enumerateDrivers d clocks (fun _ => false)).
Proof.
  intros Valid Hitems. unfold enumerateDrivers.
  exact (enumerateAt_NoDup d clocks _ Valid Hitems [] (rootInstance d)).
Qed.
