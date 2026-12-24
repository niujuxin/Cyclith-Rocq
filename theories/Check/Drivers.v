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
Definition checkDrivers d := pairwise (drivers d).
Theorem checkDrivers_sound d : checkDrivers d = Ok -> ExclusiveDrivers d.
Proof.
  unfold checkDrivers, ExclusiveDrivers. induction (drivers d) as [|[k zs] tail IH];
    cbn [pairwise In]; [tauto|].
  intros [H T]%sequence_ok i j xs ys [A|A] [B|B] N.
  - congruence.
  - inversion A; subst. exact (clash_sound _ _ _ (inspect_sound _ _ H _ B)).
  - inversion B; subst. intros a b M L [E [X Y]].
    apply (clash_sound _ _ _ (inspect_sound _ _ H _ A) b a L M). unfold Overlaps. auto.
  - eauto.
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
Definition checkRaces d := let fs := combFlows d in let obs := observers d in
  inspect (fun r => let closure := propagate (List.length fs) (snd r) fs in
    inspect (fun q => if process_id_eq_dec (fst r) (fst q) then Ok else
      clash (CrossEdgeRaceError (fst r) (fst q)) closure (snd q)) obs) (blockers d).
Theorem checkRaces_sound d : checkRaces d = Ok -> NoCrossEdgeRace d.
Proof.
  intros H i j xs ys a b I J N A B. pose proof (inspect_sound _ _ H _ I) as K.
  pose proof (inspect_sound _ _ K _ J) as T. cbn [fst snd] in T.
  destruct (process_id_eq_dec i j); [contradiction|].
  eapply (clash_sound _ _ _ T a b); [|exact B]. eapply propagate_sound; eauto.
Qed.
