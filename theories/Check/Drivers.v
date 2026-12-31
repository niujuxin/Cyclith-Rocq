From Stdlib Require Import FMapPositive.
Require Export Cyclith.Check.SyncBoundary.
Import ListNotations.

Definition portSpan d p := whole d (port_internal p) (port_type p).
Definition drivers d :=
  map (fun r => (ProcRow (fst r),bodyWrites d false (snd r))) (process_table d) ++
  map (fun r => (fst r,writes d (continuous_target (snd r)))) (continuousItems d) ++
  flat_map (fun r => match snd r with
    | OutputValue l _ => [(PortRow (fst (fst r)),writes d l)] | _ => [] end) (connections d).
Definition Disjoint xs ys := forall a b, In a xs -> In b ys -> ~ Overlaps a b.
Definition ExclusiveDrivers d := forall i j xs ys, In (i,xs) (drivers d) ->
  In (j,ys) (drivers d) -> i <> j -> Disjoint xs ys.
Definition clash (fail : Span -> Span -> Diagnostic) xs ys :=
  inspect (fun a => match find (overlaps a) ys with
    | Some b => Err (fail a b) | None => Ok end) xs.
Lemma clash_sound fail xs ys : clash fail xs ys = Ok -> Disjoint xs ys.
Proof.
  intros H a b A B C. pose proof (inspect_sound _ _ H a A) as K. cbn beta in K.
  destruct (find (overlaps a) ys) eqn:F; [discriminate|].
  apply overlaps_spec in C. rewrite (find_none _ _ F b B) in C. discriminate.
Qed.
Fixpoint pairwise (ds : list (Entity * list Span)) := match ds with
  | [] => Ok | (i,xs) :: tail => inspect (fun r =>
      clash (DriverOverlapError i (fst r)) xs (snd r)) tail ;; pairwise tail end.

Definition entity_eq_dec : forall a b : Entity, {a = b} + {a <> b}.
Proof.
  decide equality;
    auto using type_id_eq_dec, field_id_eq_dec, symbol_id_eq_dec, scope_id_eq_dec,
      definition_id_eq_dec, function_id_eq_dec, package_id_eq_dec, process_id_eq_dec,
      port_id_eq_dec, instance_id_eq_dec, occurrence_id_eq_dec, Nat.eq_dec.
Defined.

(* Single-pass footprint-backed views. Under UniqueKeys (process_table d),
   designFootprints d matches every row verbatim; ProcessFootprintEntry lists
   match unconditionally without requiring UniqueKeys. *)
Definition ProcessFootprintEntry := (ProcessId * Process * ProcessFootprint)%type.
Definition processFootprintEntries (d : TypedDesign) : list ProcessFootprintEntry :=
  map (fun r => (fst r, snd r, processFootprint d (snd r))) (process_table d).

Definition driversWith (fps : PositiveMap.t ProcessFootprint) (d : TypedDesign) :=
  map (fun r => (ProcRow (fst r), snd (fst (lookupFootprint fps d (fst r) (snd r))))) (process_table d) ++
  map (fun r => (fst r, writes d (continuous_target (snd r)))) (continuousItems d) ++
  flat_map (fun r => match snd r with
    | OutputValue l _ => [(PortRow (fst (fst r)), writes d l)] | _ => [] end) (connections d).

Definition driversWithEntries (d : TypedDesign) (entries : list ProcessFootprintEntry) :=
  map (fun e => (ProcRow (fst (fst e)), snd (fst (snd e)))) entries ++
  map (fun r => (fst r, writes d (continuous_target (snd r)))) (continuousItems d) ++
  flat_map (fun r => match snd r with
    | OutputValue l _ => [(PortRow (fst (fst r)), writes d l)] | _ => [] end) (connections d).

Lemma driversWith_eq d :
  UniqueKeys (process_table d) -> driversWith (designFootprints d) d = drivers d.
Proof.
  intro U. unfold driversWith, drivers. f_equal. apply map_ext_in.
  intros [id p] M. simpl. now rewrite (lookupFootprint_writes_all d id p U M).
Qed.

Lemma driversWithEntries_eq d :
  driversWithEntries d (processFootprintEntries d) = drivers d.
Proof.
  unfold driversWithEntries, processFootprintEntries, drivers. f_equal.
  rewrite map_map. apply map_ext. intros [id p]. simpl.
  now rewrite processFootprint_writes_all.
Qed.

(* SymbolId-bucketed driver overlap checking: O(D * S * log V + sum deg^2)
   instead of O(D^2 * S^2). *)
Definition DriverBucket := PositiveMap.t (list (Entity * Span)).

Definition checkDriverSpan (seen : DriverBucket) (i : Entity) (a : Span) : Verdict :=
  match PositiveMap.find (tblSymbolKey (storage a)) seen with
  | None => Ok
  | Some entries =>
    match find (fun jb => if entity_eq_dec (fst jb) i then false else overlaps (snd jb) a) entries with
    | Some (j, b) => Err (DriverOverlapError j i b a)
    | None => Ok
    end
  end.

Definition addDriverSpan (seen : DriverBucket) (i : Entity) (a : Span) : DriverBucket :=
  let k := tblSymbolKey (storage a) in
  let prev := match PositiveMap.find k seen with Some es => es | None => [] end in
  PositiveMap.add k ((i, a) :: prev) seen.

Definition addDriverSpans (seen : DriverBucket) (i : Entity) (xs : list Span) : DriverBucket :=
  fold_left (fun acc a => addDriverSpan acc i a) xs seen.

Definition DriverBucketCovers (seen : DriverBucket) (prev : list (Entity * list Span)) : Prop :=
  forall j ys b, In (j, ys) prev -> In b ys ->
    exists es, PositiveMap.find (tblSymbolKey (storage b)) seen = Some es /\ In (j, b) es.

Lemma addDriverSpan_preserves seen i a j b :
  (exists es, PositiveMap.find (tblSymbolKey (storage b)) seen = Some es /\ In (j, b) es) ->
  exists es, PositiveMap.find (tblSymbolKey (storage b)) (addDriverSpan seen i a) = Some es /\ In (j, b) es.
Proof.
  unfold addDriverSpan. intros [es [F M]].
  destruct (Pos.eq_dec (tblSymbolKey (storage b)) (tblSymbolKey (storage a))) as [E|D].
  - exists ((i, a) :: es). rewrite E, PositiveMap.gss.
    rewrite <- E, F. split; [reflexivity|now right].
  - exists es. rewrite PositiveMap.gso by congruence. exact (conj F M).
Qed.

Lemma addDriverSpan_self seen i a :
  exists es, PositiveMap.find (tblSymbolKey (storage a)) (addDriverSpan seen i a) = Some es /\ In (i, a) es.
Proof.
  unfold addDriverSpan.
  set (prev := match PositiveMap.find (tblSymbolKey (storage a)) seen with Some es => es | None => [] end).
  exists ((i, a) :: prev). rewrite PositiveMap.gss. split; [reflexivity|now left].
Qed.

Lemma addDriverSpans_preserves xs seen i j b :
  (exists es, PositiveMap.find (tblSymbolKey (storage b)) seen = Some es /\ In (j, b) es) ->
  exists es, PositiveMap.find (tblSymbolKey (storage b)) (addDriverSpans seen i xs) = Some es /\ In (j, b) es.
Proof.
  revert seen. induction xs as [|a xs IH]; intros seen H; cbn [addDriverSpans fold_left]; [exact H|].
  apply IH. exact (addDriverSpan_preserves seen i a j b H).
Qed.

Lemma addDriverSpans_self xs seen i a :
  In a xs ->
  exists es, PositiveMap.find (tblSymbolKey (storage a)) (addDriverSpans seen i xs) = Some es /\ In (i, a) es.
Proof.
  revert seen. induction xs as [|x xs IH]; intros seen M; [contradiction|].
  cbn [addDriverSpans fold_left]. destruct M as [<-|M].
  - apply addDriverSpans_preserves. exact (addDriverSpan_self seen i x).
  - exact (IH _ M).
Qed.

Lemma checkDriverSpan_sound seen i a :
  checkDriverSpan seen i a = Ok ->
  forall j b, j <> i ->
    (exists es, PositiveMap.find (tblSymbolKey (storage b)) seen = Some es /\ In (j, b) es) ->
    ~ Overlaps b a.
Proof.
  unfold checkDriverSpan. intros H j b Ne [es [F M]] Ov.
  destruct Ov as [EqS [L1 L2]]. rewrite EqS in F. rewrite F in H.
  destruct (find _ es) as [[j0 b0]|] eqn:Fn; [discriminate|].
  pose proof (find_none _ _ Fn (j, b) M) as Nf. cbn [fst snd] in Nf.
  destruct (entity_eq_dec j i); [contradiction|].
  pose proof (proj2 (overlaps_spec b a) (conj EqS (conj L1 L2))) as Ob.
  rewrite Ob in Nf. discriminate.
Qed.

Fixpoint pairwiseBucketLoop (seen : DriverBucket) (ds : list (Entity * list Span)) : Verdict :=
  match ds with
  | [] => Ok
  | (i, xs) :: tail =>
    inspect (checkDriverSpan seen i) xs ;;
    pairwiseBucketLoop (addDriverSpans seen i xs) tail
  end.

Lemma pairwiseBucketLoop_sound ds :
  forall seen prev,
  DriverBucketCovers seen prev ->
  (forall i j xs ys, In (i, xs) prev -> In (j, ys) prev -> i <> j -> Disjoint xs ys) ->
  pairwiseBucketLoop seen ds = Ok ->
  forall i j xs ys, In (i, xs) (prev ++ ds) -> In (j, ys) (prev ++ ds) -> i <> j -> Disjoint xs ys.
Proof.
  induction ds as [|[k zs] tail IH]; intros seen prev Cov PrevOk H.
  - rewrite app_nil_r. exact PrevOk.
  - cbn [pairwiseBucketLoop] in H. apply sequence_ok in H as [Chk Rest].
    assert (Prev' : forall i j xs ys, In (i, xs) (prev ++ [(k, zs)]) ->
      In (j, ys) (prev ++ [(k, zs)]) -> i <> j -> Disjoint xs ys).
    { intros i j xs ys Hi Hj Ne a b Ha Hb Ov.
      apply in_app_or in Hi; apply in_app_or in Hj.
      destruct Hi as [Hi|Hi], Hj as [Hj|Hj].
      - exact (PrevOk i j xs ys Hi Hj Ne a b Ha Hb Ov).
      - cbn [In] in Hj. destruct Hj as [Ej|[]]. inversion Ej; subst j ys.
        pose proof (inspect_sound _ _ Chk b Hb) as Kb.
        exact (checkDriverSpan_sound seen k b Kb i a Ne (Cov i xs a Hi Ha) Ov).
      - cbn [In] in Hi. destruct Hi as [Ei|[]]. inversion Ei; subst i xs.
        pose proof (inspect_sound _ _ Chk a Ha) as Ka.
        apply (checkDriverSpan_sound seen k a Ka j b (not_eq_sym Ne) (Cov j ys b Hj Hb)).
        destruct Ov as [EqS [L1 L2]]. exact (conj (eq_sym EqS) (conj L2 L1)).
      - cbn [In] in Hi, Hj. destruct Hi as [Ei|[]], Hj as [Ej|[]].
        inversion Ei; inversion Ej; congruence. }
    assert (Cov' : DriverBucketCovers (addDriverSpans seen k zs) (prev ++ [(k, zs)])).
    { intros j ys b Hj Hb. apply in_app_or in Hj. destruct Hj as [Hj|Hj].
      - exact (addDriverSpans_preserves zs seen k j b (Cov j ys b Hj Hb)).
      - cbn [In] in Hj. destruct Hj as [Ej|[]]. inversion Ej; subst j ys.
        exact (addDriverSpans_self zs seen k b Hb). }
    replace (prev ++ (k, zs) :: tail) with ((prev ++ [(k, zs)]) ++ tail) by (rewrite <- app_assoc; reflexivity).
    exact (IH (addDriverSpans seen k zs) (prev ++ [(k, zs)]) Cov' Prev' Rest).
Qed.

Definition checkDriversFrom (ds : list (Entity * list Span)) : Verdict :=
  pairwiseBucketLoop (PositiveMap.empty (list (Entity * Span))) ds.

Lemma checkDriversFrom_sound ds :
  checkDriversFrom ds = Ok ->
  forall i j xs ys, In (i, xs) ds -> In (j, ys) ds -> i <> j -> Disjoint xs ys.
Proof.
  unfold checkDriversFrom. intro H.
  exact (pairwiseBucketLoop_sound ds (PositiveMap.empty _) []
    (fun _ _ _ F _ => False_rect _ F) (fun _ _ _ _ F _ _ => False_rect _ F) H).
Qed.

Definition checkDriversWith (fps : PositiveMap.t ProcessFootprint) (d : TypedDesign) :=
  checkDriversFrom (driversWith fps d).

Lemma checkDriversWith_sound d :
  UniqueKeys (process_table d) ->
  checkDriversWith (designFootprints d) d = Ok -> ExclusiveDrivers d.
Proof.
  intros U H. unfold checkDriversWith in H. rewrite (driversWith_eq d U) in H.
  exact (checkDriversFrom_sound (drivers d) H).
Qed.

Definition checkDrivers d :=
  checkDriversFrom (driversWithEntries d (processFootprintEntries d)).

Theorem checkDrivers_sound d : checkDrivers d = Ok -> ExclusiveDrivers d.
Proof.
  unfold checkDrivers. rewrite driversWithEntries_eq.
  exact (checkDriversFrom_sound (drivers d)).
Qed.

(* A combinational transfer relates source regions to affected destinations.
   Continuous statements and port transfers are separate even within one
   instance. A procedural block conservatively includes control dependence. *)
Record Transfer := Flow { sources : list Span; sinks : list Span }.
Definition combFlows d :=
  flat_map (fun r => let p := snd r in if edgeProcess p then []
    else [Flow (bodyReads d p) (bodyWrites d false p)]) (process_table d) ++
  map (fun r => let c := snd r in Flow
    (reads d (continuous_value c) ++ indices d (continuous_target c))
    (writes d (continuous_target c))) (continuousItems d) ++
  flat_map (fun r => let pin := portSpan d (snd (fst r)) in match snd r with
    | OutputValue l _ => [Flow (pin :: indices d l) (writes d l)]
    | InputValue x | InputDefault x => [Flow (reads d x) [pin]]
    | _ => [] end) (connections d).
Definition edgeRows d := filter (fun r => edgeProcess (snd r)) (process_table d).
Definition blockers d := map (fun r => (fst r,bodyWrites d true (snd r))) (edgeRows d).
Definition observers d := map (fun r => (fst r,bodyReads d (snd r))) (edgeRows d).
Inductive Influences (flows : list Transfer) (seed : list Span) : Span -> Prop :=
  | Direct s : In s seed -> Influences flows seed s
  | Via s f x y : Influences flows seed s -> In f flows -> In x (sources f) ->
      Overlaps s x -> In y (sinks f) -> Influences flows seed y.
Definition NoCrossEdgeRace d := forall i j xs ys a b,
  In (i,xs) (blockers d) -> In (j,ys) (observers d) -> i <> j ->
  Influences (combFlows d) xs a -> In b ys -> ~ Overlaps a b.

(* Explore forwards from blocking writes only. Consume each reached flow
   once, even on cyclic designs. A frontier with no outgoing edge is closed. *)
Definition reached xs f := existsb (fun a => existsb (overlaps a) (sources f)) xs.
Fixpoint propagate n xs fs := match n with
  | O => xs ++ flat_map sinks fs
  | S m => let '(active,rest) := partition (reached xs) fs in match active with
    | [] => xs | _ => propagate m (flat_map sinks active ++ xs) rest end end.
Lemma partition_cases {A} (p : A -> bool) fs yes no : partition p fs = (yes,no) ->
  forall f, In f fs -> In f yes \/ (In f no /\ p f = false).
Proof.
  revert yes no. induction fs as [|a fs IH]; cbn [partition In]; [tauto|].
  destruct (partition p fs) as [u v]. specialize (IH u v eq_refl).
  intros yes no. destruct (p a) eqn:E; intros H f M; inversion H; subst;
    cbn [In]; destruct M as [<-|M]; try specialize (IH _ M); intuition.
Qed.
Lemma propagate_sound n xs fs flows seed :
  (forall s, In s seed -> In s xs) ->
  (forall f, In f flows -> In f fs \/ incl (sinks f) xs) ->
  forall s, Influences flows seed s -> In s (propagate n xs fs).
Proof.
  revert xs fs. induction n as [|n IH]; intros xs fs S F; cbn [propagate].
  - intros s H. apply in_or_app. inversion H; subst; auto.
    destruct (F _ H1); [right; apply in_flat_map; eauto|left; auto].
  - destruct (partition (reached xs) fs) as [active rest] eqn:E.
    destruct active as [|a active].
    + intros s H. induction H as [s M|s f x y _ IHs M X O Y]; auto.
      destruct (F _ M) as [K|K]; [|now apply K].
      destruct (partition_cases _ _ _ _ E f K) as [[]|[_ B]].
      assert (reached xs f = true).
      { apply existsb_exists. exists s. split; auto. apply existsb_exists.
        exists x. split; auto. now apply overlaps_spec. }
      congruence.
    + apply IH.
      * intros s M. apply in_or_app; auto.
      * intros f M. destruct (F f M) as [K|K].
        -- destruct (partition_cases _ _ _ _ E f K) as [A|[B _]]; auto.
           right. intros s L. apply in_or_app. left. apply in_flat_map. eauto.
        -- right. intros s L. apply in_or_app. right. auto.
Qed.
Definition combFlowsWith (fps : PositiveMap.t ProcessFootprint) (d : TypedDesign) :=
  flat_map (fun r => let p := snd r in if edgeProcess p then []
    else let pf := lookupFootprint fps d (fst r) p in
         [Flow (fst (fst pf)) (snd (fst pf))]) (process_table d) ++
  map (fun r => let c := snd r in Flow
    (reads d (continuous_value c) ++ indices d (continuous_target c))
    (writes d (continuous_target c))) (continuousItems d) ++
  flat_map (fun r => let pin := portSpan d (snd (fst r)) in match snd r with
    | OutputValue l _ => [Flow (pin :: indices d l) (writes d l)]
    | InputValue x | InputDefault x => [Flow (reads d x) [pin]]
    | _ => [] end) (connections d).

Definition combFlowsWithEntries (d : TypedDesign) (entries : list ProcessFootprintEntry) :=
  flat_map (fun e => let p := snd (fst e) in if edgeProcess p then []
    else let pf := snd e in [Flow (fst (fst pf)) (snd (fst pf))]) entries ++
  map (fun r => let c := snd r in Flow
    (reads d (continuous_value c) ++ indices d (continuous_target c))
    (writes d (continuous_target c))) (continuousItems d) ++
  flat_map (fun r => let pin := portSpan d (snd (fst r)) in match snd r with
    | OutputValue l _ => [Flow (pin :: indices d l) (writes d l)]
    | InputValue x | InputDefault x => [Flow (reads d x) [pin]]
    | _ => [] end) (connections d).

Lemma combFlowsWith_eq d :
  UniqueKeys (process_table d) -> combFlowsWith (designFootprints d) d = combFlows d.
Proof.
  intro U. unfold combFlowsWith, combFlows. f_equal.
  assert (H : forall ps, (forall r, In r ps -> In r (process_table d)) ->
    flat_map (fun r => let p := snd r in if edgeProcess p then []
      else let pf := lookupFootprint (designFootprints d) d (fst r) p in
           [Flow (fst (fst pf)) (snd (fst pf))]) ps =
    flat_map (fun r => let p := snd r in if edgeProcess p then []
      else [Flow (bodyReads d p) (bodyWrites d false p)]) ps).
  { induction ps as [|[id p] tail IH]; intros Sub; [reflexivity|].
    cbn [flat_map fst snd].
    destruct (edgeProcess p); [exact (IH (fun r Hr => Sub r (or_intror Hr)))|].
    cbn [app]. f_equal; [|exact (IH (fun r Hr => Sub r (or_intror Hr)))].
    rewrite (lookupFootprint_reads d id p U (Sub _ (or_introl eq_refl))),
            (lookupFootprint_writes_all d id p U (Sub _ (or_introl eq_refl))).
    reflexivity. }
  exact (H (process_table d) (fun _ Hr => Hr)).
Qed.

Lemma combFlowsWithEntries_eq d :
  combFlowsWithEntries d (processFootprintEntries d) = combFlows d.
Proof.
  unfold combFlowsWithEntries, processFootprintEntries, combFlows. f_equal.
  induction (process_table d) as [|[id p] tail IH]; [reflexivity|].
  cbn [map flat_map fst snd].
  destruct (edgeProcess p); [exact IH|].
  cbn [app]. f_equal; [|exact IH].
  now rewrite processFootprint_reads, processFootprint_writes_all.
Qed.

Definition blockersWith (fps : PositiveMap.t ProcessFootprint) (d : TypedDesign) :=
  map (fun r => (fst r, snd (lookupFootprint fps d (fst r) (snd r)))) (edgeRows d).

Definition observersWith (fps : PositiveMap.t ProcessFootprint) (d : TypedDesign) :=
  map (fun r => (fst r, fst (fst (lookupFootprint fps d (fst r) (snd r))))) (edgeRows d).

Definition blockersWithEntries (entries : list ProcessFootprintEntry) :=
  flat_map (fun e => if edgeProcess (snd (fst e)) then [(fst (fst e), snd (snd e))] else []) entries.

Definition observersWithEntries (entries : list ProcessFootprintEntry) :=
  flat_map (fun e => if edgeProcess (snd (fst e)) then [(fst (fst e), fst (fst (snd e)))] else []) entries.

Lemma blockersWith_eq d :
  UniqueKeys (process_table d) -> blockersWith (designFootprints d) d = blockers d.
Proof.
  intro U. unfold blockersWith, blockers. apply map_ext_in.
  intros [id p] M. apply filter_In in M as [M _]. simpl.
  now rewrite (lookupFootprint_writes_blocking d id p U M).
Qed.

Lemma observersWith_eq d :
  UniqueKeys (process_table d) -> observersWith (designFootprints d) d = observers d.
Proof.
  intro U. unfold observersWith, observers. apply map_ext_in.
  intros [id p] M. apply filter_In in M as [M _]. simpl.
  now rewrite (lookupFootprint_reads d id p U M).
Qed.

Lemma blockersWithEntries_eq d :
  blockersWithEntries (processFootprintEntries d) = blockers d.
Proof.
  unfold blockersWithEntries, processFootprintEntries, blockers, edgeRows.
  induction (process_table d) as [|[id p] tail IH]; simpl; [reflexivity|].
  destruct (edgeProcess p); simpl; [rewrite processFootprint_writes_blocking; f_equal|]; exact IH.
Qed.

Lemma observersWithEntries_eq d :
  observersWithEntries (processFootprintEntries d) = observers d.
Proof.
  unfold observersWithEntries, processFootprintEntries, observers, edgeRows.
  induction (process_table d) as [|[id p] tail IH]; simpl; [reflexivity|].
  destruct (edgeProcess p); simpl; [rewrite processFootprint_reads; f_equal|]; exact IH.
Qed.

(* Frontier-deduplicated race propagation using PositiveMap buckets.
   Only newly discovered distinct spans form the next round's frontier, and
   each flow's sources are checked against the frontier map in O(log V). *)
Definition SpanMap := PositiveMap.t (list Span).

Definition spanEqb (a b : Span) : bool :=
  (low a =? low b)%N && (high a =? high b)%N.

Lemma spanEqb_eq a b :
  storage a = storage b -> (spanEqb a b = true <-> a = b).
Proof.
  destruct a as [sa la ha], b as [sb lb hb]; simpl. intro Es. subst sb.
  unfold spanEqb. simpl. rewrite andb_true_iff, !N.eqb_eq.
  split; [intros [-> ->]; reflexivity|intro E; inversion E; auto].
Qed.

Definition InSpanMap (m : SpanMap) (s : Span) : Prop :=
  exists xs, PositiveMap.find (tblSymbolKey (storage s)) m = Some xs /\ In s xs.

Definition spanInMap (m : SpanMap) (s : Span) : bool :=
  match PositiveMap.find (tblSymbolKey (storage s)) m with
  | None => false
  | Some xs => existsb (spanEqb s) xs
  end.

Lemma spanInMap_spec m s :
  (forall sym xs x, PositiveMap.find (tblSymbolKey sym) m = Some xs -> In x xs -> storage x = sym) ->
  (spanInMap m s = true <-> InSpanMap m s).
Proof.
  intro Inv. unfold spanInMap, InSpanMap.
  destruct (PositiveMap.find (tblSymbolKey (storage s)) m) as [xs|] eqn:F.
  - rewrite existsb_exists. split.
    + intros [x [Mx Ex]]. pose proof (Inv (storage s) xs x F Mx) as EqS.
      apply (spanEqb_eq s x (eq_sym EqS)) in Ex. subst x.
      exists xs. exact (conj eq_refl Mx).
    + intros [xs0 [E Mx]]. inversion E; subst xs0.
      exists s. split; [exact Mx|].
      exact (proj2 (spanEqb_eq s s eq_refl) eq_refl).
  - split; [discriminate|]. intros [xs [E _]]. discriminate.
Qed.

Definition SpanMapWf (m : SpanMap) : Prop :=
  forall sym xs x, PositiveMap.find (tblSymbolKey sym) m = Some xs -> In x xs -> storage x = sym.

Lemma emptySpanMap_wf : SpanMapWf (PositiveMap.empty (list Span)).
Proof. intros sym xs x F. rewrite PositiveMap.gempty in F. discriminate. Qed.

Definition addSpanToMap (m : SpanMap) (s : Span) : SpanMap :=
  let k := tblSymbolKey (storage s) in
  let prev := match PositiveMap.find k m with Some xs => xs | None => [] end in
  PositiveMap.add k (s :: prev) m.

Lemma addSpanToMap_wf m s : SpanMapWf m -> SpanMapWf (addSpanToMap m s).
Proof.
  intros Wf sym xs x F Mx. unfold addSpanToMap in F.
  destruct (Pos.eq_dec (tblSymbolKey sym) (tblSymbolKey (storage s))) as [E|D].
  - rewrite E, PositiveMap.gss in F. inversion F; subst xs.
    apply tblSymbolKey_inj in E.
    destruct Mx as [<-|Mx]; [symmetry; exact E|].
    destruct (PositiveMap.find (tblSymbolKey (storage s)) m) as [prev|] eqn:Fp; [|contradiction].
    rewrite <- E in Fp. exact (Wf sym prev x Fp Mx).
  - rewrite PositiveMap.gso in F by congruence. exact (Wf sym xs x F Mx).
Qed.

Lemma addSpanToMap_preserves m s t :
  InSpanMap m t -> InSpanMap (addSpanToMap m s) t.
Proof.
  intros [xs [F M]]. unfold InSpanMap, addSpanToMap.
  destruct (Pos.eq_dec (tblSymbolKey (storage t)) (tblSymbolKey (storage s))) as [E|D].
  - exists (s :: xs). rewrite E, PositiveMap.gss, <- E, F. split; [reflexivity|now right].
  - exists xs. rewrite PositiveMap.gso by congruence. exact (conj F M).
Qed.

Lemma addSpanToMap_self m s : InSpanMap (addSpanToMap m s) s.
Proof.
  unfold InSpanMap, addSpanToMap.
  set (prev := match PositiveMap.find (tblSymbolKey (storage s)) m with Some xs => xs | None => [] end).
  exists (s :: prev). rewrite PositiveMap.gss. split; [reflexivity|now left].
Qed.

Fixpoint addFreshSpans (closed : SpanMap) (frontier : list Span) (fmap : SpanMap)
    (candidates : list Span) : SpanMap * list Span * SpanMap :=
  match candidates with
  | [] => (closed, frontier, fmap)
  | s :: rest =>
    if spanInMap closed s then
      addFreshSpans closed frontier fmap rest
    else
      addFreshSpans (addSpanToMap closed s) (s :: frontier) (addSpanToMap fmap s) rest
  end.

Lemma addFreshSpans_spec candidates :
  forall closed frontier fmap closed' frontier' fmap',
  SpanMapWf closed ->
  (forall s, InSpanMap fmap s <-> In s frontier) ->
  addFreshSpans closed frontier fmap candidates = (closed', frontier', fmap') ->
  SpanMapWf closed' /\
  (forall s, InSpanMap fmap' s <-> In s frontier') /\
  (forall s, InSpanMap closed s -> InSpanMap closed' s) /\
  (forall s, In s frontier -> In s frontier') /\
  (forall s, In s candidates -> InSpanMap closed' s) /\
  (forall s, InSpanMap closed' s -> InSpanMap closed s \/ In s frontier').
Proof.
  induction candidates as [|a rest IH]; intros closed frontier fmap closed' frontier' fmap' Wf Fm H.
  - cbn [addFreshSpans] in H. inversion H; subst.
    refine (conj Wf (conj Fm (conj (fun s Ms => Ms) (conj (fun s Ms => Ms)
      (conj (fun s Ms => False_rect _ Ms) (fun s Ms => or_introl Ms)))))).
  - cbn [addFreshSpans] in H. destruct (spanInMap closed a) eqn:Ex.
    + apply (spanInMap_spec closed a Wf) in Ex.
      destruct (IH _ _ _ _ _ _ Wf Fm H) as [Wf' [Fm' [Pres [Fpres [All Back]]]]].
      refine (conj Wf' (conj Fm' (conj Pres (conj Fpres (conj _ Back))))).
      intros s [<-|Ms]; [exact (Pres a Ex)|exact (All s Ms)].
    + assert (Wf1 : SpanMapWf (addSpanToMap closed a)) by exact (addSpanToMap_wf closed a Wf).
      assert (Fm1 : forall s, InSpanMap (addSpanToMap fmap a) s <-> In s (a :: frontier)).
      { intro s. split.
        - intros [xs [F Mx]]. unfold addSpanToMap in F.
          destruct (Pos.eq_dec (tblSymbolKey (storage s)) (tblSymbolKey (storage a))) as [E|D].
          + rewrite E, PositiveMap.gss in F. inversion F; subst xs.
            destruct Mx as [<-|Mx]; [now left|].
            destruct (PositiveMap.find (tblSymbolKey (storage a)) fmap) as [prev|] eqn:Fp; [|contradiction].
            right. apply Fm. exists prev. rewrite E. exact (conj Fp Mx).
          + rewrite PositiveMap.gso in F by congruence.
            right. apply Fm. exists xs. exact (conj F Mx).
        - intros [<-|Ms]; [exact (addSpanToMap_self fmap a)|].
          apply addSpanToMap_preserves. exact (proj2 (Fm s) Ms). }
      destruct (IH _ _ _ _ _ _ Wf1 Fm1 H) as [Wf' [Fm' [Pres [Fpres [All Back]]]]].
      refine (conj Wf' (conj Fm' (conj _ (conj _ (conj _ _))))).
      * intros s Ms. exact (Pres s (addSpanToMap_preserves closed a s Ms)).
      * intros s Ms. exact (Fpres s (or_intror Ms)).
      * intros s [<-|Ms]; [exact (Pres a (addSpanToMap_self closed a))|exact (All s Ms)].
      * intros s Ms. destruct (Back s Ms) as [In1|Inf]; [|now right].
        unfold InSpanMap, addSpanToMap in In1.
        destruct (Pos.eq_dec (tblSymbolKey (storage s)) (tblSymbolKey (storage a))) as [E|D].
        -- destruct In1 as [xs [F Mx]]. rewrite E, PositiveMap.gss in F. inversion F; subst xs.
           destruct Mx as [<-|Mx]; [right; exact (Fpres a (or_introl eq_refl))|].
           destruct (PositiveMap.find (tblSymbolKey (storage a)) closed) as [prev|] eqn:Fp; [|contradiction].
           left. exists prev. rewrite E. exact (conj Fp Mx).
        -- destruct In1 as [xs [F Mx]]. rewrite PositiveMap.gso in F by congruence.
           left. exists xs. exact (conj F Mx).
Qed.

Definition reachedFast (fmap : SpanMap) (f : Transfer) : bool :=
  existsb (fun x =>
    match PositiveMap.find (tblSymbolKey (storage x)) fmap with
    | None => false
    | Some ys => existsb (fun a => overlaps a x) ys
    end) (sources f).

Lemma reachedFast_false fmap f s x :
  reachedFast fmap f = false ->
  InSpanMap fmap s ->
  In x (sources f) ->
  ~ Overlaps s x.
Proof.
  intros R [ys [F Ms]] Mx Ov. unfold reachedFast in R.
  assert (H : existsb (fun x0 => match PositiveMap.find (tblSymbolKey (storage x0)) fmap with
    | None => false | Some ys0 => existsb (fun a => overlaps a x0) ys0 end) (sources f) = true).
  { apply existsb_exists. exists x. split; [exact Mx|].
    destruct Ov as [EqS [L1 L2]]. rewrite <- EqS, F.
    apply existsb_exists. exists s. split; [exact Ms|].
    exact (proj2 (overlaps_spec s x) (conj EqS (conj L1 L2))). }
  congruence.
Qed.

Fixpoint propagateFast (n : nat) (closed : SpanMap) (frontier : list Span)
    (fmap : SpanMap) (fs : list Transfer) : SpanMap :=
  match n with
  | O =>
    let '(c', _, _) := addFreshSpans closed [] (PositiveMap.empty _) (flat_map sinks fs) in c'
  | S m =>
    let '(active, rest) := partition (reachedFast fmap) fs in
    match active with
    | [] => closed
    | _ =>
      let '(closed', newF, newFMap) :=
        addFreshSpans closed [] (PositiveMap.empty _) (flat_map sinks active) in
      match newF with
      | [] => closed'
      | _ => propagateFast m closed' newF newFMap rest
      end
    end
  end.

Lemma empty_fmap_iff s : InSpanMap (PositiveMap.empty (list Span)) s <-> In s [].
Proof. split; [intros [xs [F _]]; rewrite PositiveMap.gempty in F; discriminate|contradiction]. Qed.

Lemma partition_in_no {A} (p : A -> bool) fs yes no f :
  partition p fs = (yes, no) -> In f no -> In f fs /\ p f = false.
Proof.
  revert yes no. induction fs as [|a fs IH]; cbn [partition In]; intros yes no P M.
  - inversion P; subst. contradiction.
  - destruct (partition p fs) as [u v].
    destruct (p a) eqn:E; inversion P; subst.
    + destruct (IH _ _ eq_refl M) as [InFs Pf]. exact (conj (or_intror InFs) Pf).
    + destruct M as [<-|M]; [exact (conj (or_introl eq_refl) E)|].
      destruct (IH _ _ eq_refl M) as [InFs Pf]. exact (conj (or_intror InFs) Pf).
Qed.

Lemma propagateFast_sound n flows seed :
  forall closed frontier fmap fs,
  SpanMapWf closed ->
  (forall s, InSpanMap fmap s <-> In s frontier) ->
  (forall s, In s seed -> InSpanMap closed s) ->
  (forall f, In f flows -> In f fs \/ (forall y, In y (sinks f) -> InSpanMap closed y)) ->
  (forall s, InSpanMap closed s ->
    In s frontier \/ forall f x, In f fs -> In x (sources f) -> ~ Overlaps s x) ->
  forall s, Influences flows seed s -> InSpanMap (propagateFast n closed frontier fmap fs) s.
Proof.
  induction n as [|m IH]; intros closed frontier fmap fs Wf Fm Seed Fcov Closed s Inf.
  - cbn [propagateFast].
    destruct (addFreshSpans closed [] (PositiveMap.empty _) (flat_map sinks fs))
      as [[c' f'] fm'] eqn:A.
    destruct (addFreshSpans_spec _ _ _ _ _ _ _ Wf empty_fmap_iff A)
      as [_ [_ [Pres [_ [All _]]]]].
    induction Inf as [s Hs|s f x y _ _ Hf Hx Ov Hy].
    + exact (Pres s (Seed s Hs)).
    + destruct (Fcov f Hf) as [InF|Done].
      * apply All. apply in_flat_map. exists f. exact (conj InF Hy).
      * exact (Pres y (Done y Hy)).
  - cbn [propagateFast].
    destruct (partition (reachedFast fmap) fs) as [active rest] eqn:P.
    destruct active as [|a active].
    + induction Inf as [s Hs|s f x y _ IHs Hf Hx Ov Hy].
      * exact (Seed s Hs).
      * destruct (Fcov f Hf) as [InF|Done]; [|exact (Done y Hy)].
        destruct (partition_cases _ _ _ _ P f InF) as [[]|[_ Rfalse]].
        destruct (Closed s IHs) as [Inf|NoOv].
        -- exfalso. exact (reachedFast_false fmap f s x Rfalse (proj2 (Fm s) Inf) Hx Ov).
        -- exfalso. exact (NoOv f x InF Hx Ov).
    + destruct (addFreshSpans closed [] (PositiveMap.empty _) (flat_map sinks (a :: active)))
        as [[c' newF] newFMap] eqn:A.
      destruct (addFreshSpans_spec _ _ _ _ _ _ _ Wf empty_fmap_iff A)
        as [Wf' [Fm' [Pres [_ [All Back]]]]].
      assert (Seed' : forall t, In t seed -> InSpanMap c' t) by (intros t Ht; exact (Pres t (Seed t Ht))).
      assert (Fcov' : forall f, In f flows -> In f rest \/ (forall y, In y (sinks f) -> InSpanMap c' y)).
      { intros f Hf. destruct (Fcov f Hf) as [InF|Done].
        - destruct (partition_cases _ _ _ _ P f InF) as [Act|[Rst _]].
          + right. intros y Hy. apply All. apply in_flat_map. exists f. exact (conj Act Hy).
          + left. exact Rst.
        - right. intros y Hy. exact (Pres y (Done y Hy)). }
      assert (Closed' : forall t, InSpanMap c' t ->
        In t newF \/ forall f x, In f rest -> In x (sources f) -> ~ Overlaps t x).
      { intros t Ht. destruct (Back t Ht) as [InOld|InNew]; [|now left].
        right. intros f x Rst Hx Ov.
        destruct (partition_in_no (reachedFast fmap) fs (a :: active) rest f P Rst) as [InF Rfalse].
        destruct (Closed t InOld) as [InFront|NoOv].
        - exact (reachedFast_false fmap f t x Rfalse (proj2 (Fm t) InFront) Hx Ov).
        - exact (NoOv f x InF Hx Ov). }
      destruct newF as [|nf nfs].
      * induction Inf as [t Ht|t f x y _ IHt Hf Hx Ov Hy].
        -- exact (Seed' t Ht).
        -- destruct (Fcov' f Hf) as [Rst|Done]; [|exact (Done y Hy)].
           destruct (Closed' t IHt) as [[]|NoOv]. exfalso. exact (NoOv f x Rst Hx Ov).
      * exact (IH c' (nf :: nfs) newFMap rest Wf' Fm' Seed' Fcov' Closed' s Inf).
Qed.

Definition clashMap (fail : Span -> Span -> Diagnostic) (closed : SpanMap) (ys : list Span) :=
  inspect (fun b =>
    match PositiveMap.find (tblSymbolKey (storage b)) closed with
    | None => Ok
    | Some xs => match find (fun a => overlaps a b) xs with
      | Some a => Err (fail a b)
      | None => Ok end
    end) ys.

Lemma clashMap_sound fail closed ys :
  clashMap fail closed ys = Ok ->
  forall a b, InSpanMap closed a -> In b ys -> ~ Overlaps a b.
Proof.
  intros H a b [xs [F Ma]] Mb Ov.
  pose proof (inspect_sound _ _ H b Mb) as Kb. cbn beta in Kb.
  destruct Ov as [EqS [L1 L2]]. rewrite EqS in F. rewrite F in Kb.
  destruct (find _ xs) eqn:Fn; [discriminate|].
  pose proof (find_none _ _ Fn a Ma) as Nf. cbn beta in Nf.
  pose proof (proj2 (overlaps_spec a b) (conj EqS (conj L1 L2))) as Ob.
  rewrite Ob in Nf. discriminate.
Qed.

Definition checkRacesFrom (fs : list Transfer) (blks obs : list (ProcessId * list Span)) :=
  inspect (fun r =>
    match snd r with
    | [] => Ok
    | xs =>
      let '(initClosed, initF, initFMap) :=
        addFreshSpans (PositiveMap.empty _) [] (PositiveMap.empty _) xs in
      let closure := propagateFast (List.length fs) initClosed initF initFMap fs in
      inspect (fun q => if process_id_eq_dec (fst r) (fst q) then Ok else
        clashMap (CrossEdgeRaceError (fst r) (fst q)) closure (snd q)) obs
    end) blks.

Lemma checkRacesFrom_sound fs blks obs :
  checkRacesFrom fs blks obs = Ok ->
  forall i j xs ys a b,
    In (i, xs) blks -> In (j, ys) obs -> i <> j ->
    Influences fs xs a -> In b ys -> ~ Overlaps a b.
Proof.
  intros H i j xs ys a b I J N A B.
  destruct xs as [|x0 xs'].
  { exfalso. clear - A. induction A; [contradiction|exact IHA]. }
  pose proof (inspect_sound _ _ H (i, x0 :: xs') I) as K. cbn [fst snd] in K.
  destruct (addFreshSpans (PositiveMap.empty _) [] (PositiveMap.empty _) (x0 :: xs'))
    as [[initC initF] initFM] eqn:Init.
  pose proof (inspect_sound _ _ K (j, ys) J) as T. cbn [fst snd] in T.
  destruct (process_id_eq_dec i j); [contradiction|].
  destruct (addFreshSpans_spec (x0 :: xs') (PositiveMap.empty _) [] (PositiveMap.empty _)
    initC initF initFM emptySpanMap_wf empty_fmap_iff Init)
    as [Wf [Fm [_ [_ [Seed Back]]]]].
  eapply (clashMap_sound _ _ _ T a b); [|exact B].
  eapply propagateFast_sound; eauto.
  intros s Hs. left. destruct (Back s Hs) as [[zs [Fz _]]|InF];
    [rewrite PositiveMap.gempty in Fz; discriminate|exact InF].
Qed.

Definition checkRacesWith (fps : PositiveMap.t ProcessFootprint) (d : TypedDesign) :=
  checkRacesFrom (combFlowsWith fps d) (blockersWith fps d) (observersWith fps d).

Lemma checkRacesWith_sound d :
  UniqueKeys (process_table d) ->
  checkRacesWith (designFootprints d) d = Ok -> NoCrossEdgeRace d.
Proof.
  intros U H. unfold checkRacesWith in H.
  rewrite (combFlowsWith_eq d U), (blockersWith_eq d U), (observersWith_eq d U) in H.
  exact (checkRacesFrom_sound (combFlows d) (blockers d) (observers d) H).
Qed.

Definition checkRaces d :=
  let entries := processFootprintEntries d in
  checkRacesFrom (combFlowsWithEntries d entries) (blockersWithEntries entries) (observersWithEntries entries).

Theorem checkRaces_sound d : checkRaces d = Ok -> NoCrossEdgeRace d.
Proof.
  unfold checkRaces. cbn zeta.
  rewrite combFlowsWithEntries_eq, blockersWithEntries_eq, observersWithEntries_eq.
  exact (checkRacesFrom_sound (combFlows d) (blockers d) (observers d)).
Qed.
