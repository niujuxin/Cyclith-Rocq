Require Export Cyclith.Check.Clock Cyclith.Check.Propagation.
Import ListNotations.

Definition StaticValid d := WF d /\ WFPropagation d /\ SyncBoundary d /\ SingleClock d /\
  ExclusiveDrivers d /\ NoCrossEdgeRace d /\ AcyclicCalls d.

(* Prefer a target-specific explanation only where the IR can be inspected
   reliably. In particular a missing event symbol is not a derived clock. *)
Definition knownUse d u := match u with
  | Ref _ i => resolvesb symbol_id_eq_dec (symbol_table d) i
  | Enter _ k => resolvesb scope_id_eq_dec (scope_table d) k
  | Invoke f => resolvesb function_id_eq_dec (function_table d) f end.
Definition knownReferences d :=
  forallb (fun r => let p := snd r in
    resolvesb instance_id_eq_dec (instance_table d) (process_owner p) &&
    (match process_trigger p with ExplicitEvents es => forallb (fun ev =>
        resolvesb symbol_id_eq_dec (symbol_table d) (event_symbol ev)) (items es)
    | _ => true end) && forallb (knownUse d) (stmtUses (process_scope p) (process_body p))) (process_table d) &&
  forallb (fun r => forallb (knownUse d) (functionUses (snd r))) (function_table d) &&
  forallb (fun r => checkPort d (fst r) (snd r)) (port_table d) &&
  forallb (fun r => let c := snd r in forallb (knownUse d)
    (refs None (targetView (continuous_target c)) ++ refs None (continuous_value c))) (continuousItems d) &&
  forallb (fun r => forallb (fun a => resolvesb port_id_eq_dec (port_table d) (associated_port a) &&
    match association_binding a with
    | InputValue x | InputDefault x => forallb (knownUse d) (refs None x)
    | OutputValue l _ => forallb (knownUse d) (refs None (targetView l))
    | RoutedClock x _ => resolvesb symbol_id_eq_dec (symbol_table d) x
    | _ => true end) (associations (snd r))) (instance_table d).
Definition explain d issue := match issue with
  | WFError name _ =>
    if existsb (String.eqb name) ["WFFunction"%string;"WFProcess"%string;"WFInstance"%string]
    then if knownReferences d then checkSync d ;; checkClock d ;; Err issue else Err issue
    else Err issue
  | _ => Err issue end.
Lemma explain_failed d issue : explain d issue <> Ok.
Proof.
  unfold explain. destruct issue; try discriminate.
  repeat match goal with
  | |- context [if ?b then _ else _] => destruct b; try discriminate
  | |- context [match ?v with Ok => _ | Err _ => _ end] => destruct v; try discriminate end.
Qed.
Definition checkPostCore d :=
  checkPropagation d ;;
  checkSync d ;;
  let fps := designFootprints d in
  let drvs := driversWith fps d in
  checkClockWith fps drvs d ;;
  checkDriversFrom drvs ;;
  checkRacesWith fps d ;;
  checkCalls d.

Lemma checkPostCore_sound d :
  WF d -> checkPostCore d = Ok ->
  WFPropagation d /\ SyncBoundary d /\ SingleClock d /\
  ExclusiveDrivers d /\ NoCrossEdgeRace d /\ AcyclicCalls d.
Proof.
  intros Hwf H. unfold checkPostCore in H.
  assert (U : UniqueKeys (process_table d)).
  { destruct Hwf as [Wt _]. destruct Wt as [_ [_ [_ [_ [_ [_ [_ [Up _]]]]]]]]. exact Up. }
  apply sequence_ok in H as [P [S Rest]%sequence_ok]. cbn zeta in Rest.
  apply sequence_ok in Rest as [C [D [R A]%sequence_ok]%sequence_ok].
  exact (conj (checkPropagation_sound _ P)
    (conj (checkSync_sound _ S)
    (conj (checkClockWith_sound d _ U eq_refl C)
    (conj (checkDriversWith_sound d U D)
    (conj (checkRacesWith_sound d U R)
    (checkCalls_sound _ A)))))).
Qed.

Definition checkDesign d := match checkCore d with
  | Err issue => explain d issue
  | Ok => checkPostCore d end.
Theorem checkDesign_sound d : checkDesign d = Ok -> StaticValid d.
Proof.
  unfold checkDesign, StaticValid. destruct (checkCore d) eqn:E;
    [|intro H; exfalso; exact (explain_failed _ _ H)].
  intro H. pose proof (checkCore_sound _ E) as Hwf.
  exact (conj Hwf (checkPostCore_sound d Hwf H)).
Qed.

Definition checkDesignFast d := match checkCoreFast d with
  | Err issue => explain d issue
  | Ok => checkPostCore d end.
Theorem checkDesignFast_sound d : checkDesignFast d = Ok -> StaticValid d.
Proof.
  unfold checkDesignFast, StaticValid. destruct (checkCoreFast d) eqn:E;
    [|intro H; exfalso; exact (explain_failed _ _ H)].
  intro H. pose proof (checkCoreFast_sound _ E) as Hwf.
  exact (conj Hwf (checkPostCore_sound d Hwf H)).
Qed.
