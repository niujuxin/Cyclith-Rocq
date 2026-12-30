From Stdlib Require Import FMapPositive.
From Cyclith.Check Require Export Drivers.
Import ListNotations.
Local Open Scope string_scope.

Definition edge_dec : forall a b : Edge, {a=b}+{a<>b}.
Proof. decide equality. Defined.
Definition topPins d := flat_map (fun r => let p := snd r in
  match port_direction p with
  | PortInput => if instance_id_eq_dec (port_owner p) (ne_head (design_roots d))
      then if clockPinb d (port_type p) then [port_internal p] else [] else []
  | _ => [] end) (port_table d).
Definition pinLinks d polarity := flat_map (fun r => let p := snd (fst r) in
  let link x := [(port_internal p,x)] in
  if clockPinb d (port_type p) then match port_direction p,snd r with
  | PortInput,InputValue (ERead _ x) => link x
  | PortInput,RoutedClock x e => if edge_dec e polarity then link x else []
  | _,_ => [] end else []) (connections d).
(* Every marked link, including a route with no local consumer, must agree
   with the same domain. Ordinary data connections are never clock seeds. *)
Record Demand := ClockUse { consumer : Entity; pin : SymbolId; polarity : Edge }.
Definition demands d := List.app
  (flat_map (fun r => match process_trigger (snd r) with
   | ExplicitEvents es => map (fun e => ClockUse (ProcRow (fst r)) (event_symbol e) (event_edge e)) (items es)
   | _ => [] end) (edgeRows d))
  (flat_map (fun r => match snd r with
   | RoutedClock _ e => [ClockUse (PortRow (fst (fst r))) (port_internal (snd (fst r))) e]
   | _ => [] end) (connections d)).
Definition SingleEvent p := exists ev, process_trigger p = ExplicitEvents (Build_NonEmpty _ ev []).
Definition oneEvent (r : ProcessId * Process) := match process_trigger (snd r) with
  | ExplicitEvents es => match ne_tail es with [] => Ok | _ =>
      Err (ClockError "MultipleEvents" (ProcRow (fst r)) (map event_symbol (items es))) end
  | _ => Err (ClockError "MissingEvent" (ProcRow (fst r)) []) end.
Lemma oneEvent_sound r : oneEvent r = Ok -> SingleEvent (snd r).
Proof.
  unfold oneEvent, SingleEvent. destruct (process_trigger (snd r)) as [| |[ev tail]|];
    try discriminate. destruct tail; [eauto|discriminate].
Qed.

Inductive Routed d e root (clocks : list SymbolId) : SymbolId -> Prop :=
  | ClockRoot : In root (topPins d) -> In root clocks -> Routed d e root clocks root
  | ClockStep x y : In (x,y) (pinLinks d e) -> In x clocks ->
      Routed d e root clocks y -> Routed d e root clocks x.
(* Pure routing is independent of the candidate domain. *)
Inductive PureRoute d e root : SymbolId -> Prop :=
  | PureRoot : In root (topPins d) -> PureRoute d e root root
  | PureStep x y : In (x,y) (pinLinks d e) ->
      PureRoute d e root y -> PureRoute d e root x.
Definition ForwardClosed d e clocks := forall x y,
  In (x,y) (pinLinks d e) -> In y clocks -> In x clocks.
Lemma routed_pure d e root clocks x :
  Routed d e root clocks x -> PureRoute d e root x.
Proof. induction 1; [now constructor|eapply PureStep; eauto]. Qed.
Lemma routed_root d e root clocks x :
  Routed d e root clocks x -> In root (topPins d).
Proof. induction 1; assumption. Qed.
Lemma pure_routed d e root clocks x :
  (forall y, PureRoute d e root y -> In y clocks) ->
  PureRoute d e root x -> Routed d e root clocks x.
Proof.
  intros D H. induction H; [constructor; auto; apply D; now constructor|].
  eapply ClockStep; eauto. apply D. eapply PureStep; eauto.
Qed.
Fixpoint tracePin n tops links x :=
  if memberb symbol_id_eq_dec x tops then Some (x,[x]) else match n with
  | O => None | S m => match table_lookup symbol_id_eq_dec x links with
    | Some y => option_map (fun r => (fst r,x :: snd r)) (tracePin m tops links y)
    | None => None end end.
Lemma tracePin_sound d e n x root path clocks :
  tracePin n (topPins d) (pinLinks d e) x = Some (root,path) ->
  incl path clocks -> Routed d e root clocks x.
Proof.
  revert x path. induction n as [|n IH]; intros x path; cbn [tracePin];
    destruct (memberb _ x _) eqn:M; try discriminate;
    try solve [intros H L; inversion H; subst; constructor; [now apply member_sound in M|apply L; now left]].
  destruct (table_lookup _ x _) as [y|] eqn:Y; [|discriminate].
  destruct (tracePin n _ _ y) as [[k tail]|] eqn:T; [|discriminate].
  intros H L. inversion H; subst. eapply ClockStep; [now apply lookup_in in Y; exact Y|apply L; now left|].
  eapply IH; [exact T|]. intros a A. apply L. now right.
Qed.

(* Reference roles matter: an input transfer to a routed child pin is the
   only exemption. All other expressions, including target indices, are data. *)
Definition used us := flat_map (fun u => match u with Ref _ i => [i] | _ => [] end) us.
(* Clock purity is syntactic, even when a bounded loop never enters its
   body. Keep index and control reads, but not plain assignment roots. *)
Definition clockDataReads d p := flat_map (fun site => match site with
  | Observe e => reads d e | Store _ l => indices d l end) (sites (process_body p)).
Definition dataUses d clocks := List.app
  (map (fun r => (ProcRow (fst r),map storage (clockDataReads d (snd r)))) (process_table d))
  (List.app (map (fun r => let c := snd r in (fst r,map storage
    (List.app (reads d (continuous_value c)) (indices d (continuous_target c))))) (continuousItems d))
  (List.app (map (fun r => (FnRow (fst r),used (functionUses (snd r)))) (function_table d))
  (map (fun r => let p := snd (fst r) in (PortRow (fst (fst r)),match snd r with
    | InputValue (ERead _ x) => if memberb symbol_id_eq_dec (port_internal p) clocks then [] else [x]
    | InputValue x | InputDefault x => used (refs None x)
    | OutputValue l _ => map storage (indices d l) | _ => [] end)) (connections d)))).
Definition clockWrites d := map (fun r => (fst r,map storage (snd r))) (drivers d).
Definition Absent clocks (uses : list (Entity * list SymbolId)) :=
  forall r, In r uses -> forall x, In x (snd r) -> ~ In x clocks.
Definition noUse rule clocks (uses : list (Entity * list SymbolId)) := inspect (fun r =>
  match find (fun x => memberb symbol_id_eq_dec x clocks) (snd r) with
  | Some x => Err (ClockError rule (fst r) [x]) | _ => Ok end) uses.
Lemma noUse_sound rule clocks uses : noUse rule clocks uses = Ok -> Absent clocks uses.
Proof.
  intros H r M x X C. pose proof (inspect_sound _ _ H r M) as K. cbn beta in K.
  destruct (find _ _) eqn:F; [discriminate|]. pose proof (find_none _ _ F x X) as L.
  unfold memberb in L. destruct (in_dec _ _ _); congruence.
Qed.
Definition ClockDomain d e root clocks :=
  In root (topPins d) /\
  (forall x, In x clocks <-> PureRoute d e root x) /\
  ForwardClosed d e clocks.
Definition SingleClock d := Forall (fun r => SingleEvent (snd r)) (edgeRows d) /\
  (demands d = [] \/ exists root e clocks,
    (forall u, In u (demands d) -> polarity u = e /\ Routed d e root clocks (pin u)) /\
    ClockDomain d e root clocks /\
    Absent clocks (clockWrites d) /\ Absent clocks (dataUses d clocks)).
Definition trace d e := tracePin (List.length (instance_table d)) (topPins d) (pinLinks d e).
(* A pass adds only fresh destinations. Stop at a fixed point; at most one
   fresh destination per link can ever be added. No demand is a seed. *)
Fixpoint clockPass links (clocks : list SymbolId) := match links with
  | [] => clocks
  | (x,y)::tail => clockPass tail
      (if memberb symbol_id_eq_dec y clocks then
        if memberb symbol_id_eq_dec x clocks then clocks else x::clocks
       else clocks) end.
Fixpoint clockClosure n links clocks := match n with
  | O => clocks
  | S m => let next := clockPass links clocks in
      if Nat.eqb (List.length next) (List.length clocks) then next
      else clockClosure m links next end.
Definition clockSet d e root := let links := pinLinks d e in
  clockClosure (S (List.length links)) links [root].
Definition closedb d e clocks := forallb (fun xy =>
  if memberb symbol_id_eq_dec (snd xy) clocks
  then memberb symbol_id_eq_dec (fst xy) clocks else true) (pinLinks d e).
Lemma closedb_sound d e clocks : closedb d e clocks = true -> ForwardClosed d e clocks.
Proof.
  unfold closedb, ForwardClosed. rewrite forallb_forall. intros H x y L Y.
  specialize (H (x,y) L). cbn in H. unfold memberb in H.
  destruct (in_dec _ y clocks); [|contradiction].
  destruct (in_dec _ x clocks); [assumption|discriminate].
Qed.
Lemma clockPass_domain d e root links clocks :
  incl links (pinLinks d e) ->
  (forall x, In x clocks -> PureRoute d e root x) ->
  (forall x, In x (clockPass links clocks) -> PureRoute d e root x).
Proof.
  revert clocks. induction links as [|[x y] tail IH]; intros clocks L D; cbn; [exact D|].
  apply IH; [intros a A; apply L; now right|].
  destruct (memberb _ y clocks) eqn:Y; [|exact D].
  destruct (memberb _ x clocks); [exact D|].
  intros a [<-|A]; [|now apply D]. eapply PureStep.
  - apply L. now left.
  - apply D. now apply member_sound in Y.
Qed.
Lemma clockPass_keeps links clocks : incl clocks (clockPass links clocks).
Proof.
  revert clocks. induction links as [|[x y] tail IH]; intros clocks; cbn; [intros a A; exact A|].
  intros a A. apply IH. destruct (memberb _ y clocks); [|exact A].
  destruct (memberb _ x clocks); [exact A|now right].
Qed.
Lemma clockClosure_domain d e root n clocks :
  (forall x, In x clocks -> PureRoute d e root x) ->
  forall x, In x (clockClosure n (pinLinks d e) clocks) -> PureRoute d e root x.
Proof.
  revert clocks. induction n; intros clocks D; cbn; [exact D|].
  pose proof (clockPass_domain d e root (pinLinks d e) clocks (fun _ H => H) D) as P.
  destruct (Nat.eqb _ _); [exact P|now apply IHn].
Qed.
Lemma clockClosure_keeps n links clocks : incl clocks (clockClosure n links clocks).
Proof.
  revert clocks. induction n; intros clocks; cbn; [intros a A; exact A|].
  destruct (Nat.eqb _ _); [apply clockPass_keeps|].
  intros x X. apply IHn. now apply clockPass_keeps.
Qed.
Lemma clockSet_domain d e root : In root (topPins d) ->
  closedb d e (clockSet d e root) = true ->
  (forall x, In x (clockSet d e root) <-> PureRoute d e root x).
Proof.
  intros R C x. split.
  - unfold clockSet. apply clockClosure_domain. intros y [<-|[]]. now constructor.
  - intros H. induction H.
    + unfold clockSet. apply clockClosure_keeps. now left.
    + eapply closedb_sound; eauto.
Qed.
Definition verifyPin d e root u :=
  if edge_dec (polarity u) e then match trace d e (pin u) with
  | Some (k,_) => if symbol_id_eq_dec k root then Ok else Err (ClockError "MultipleClocks" (consumer u) [root;k])
  | None => Err (ClockError "DerivedClock" (consumer u) [pin u]) end
  else Err (ClockError "MixedPolarity" (consumer u) [pin u]).
(* PositiveMap-backed clock tracing, closure, and use checking.
   Computes topPins/pinLinks once and reuses precomputed drivers writes. *)
Definition symbolSetOf (xs : list SymbolId) : PositiveMap.t unit :=
  fold_right (fun x m => PositiveMap.add (tblSymbolKey x) tt m) (PositiveMap.empty unit) xs.

Lemma inKeySet_symbolSetOf xs x :
  inKeySet tblSymbolKey (symbolSetOf xs) x = true <-> In x xs.
Proof.
  unfold inKeySet, symbolSetOf. induction xs as [|a xs IH]; simpl.
  - rewrite PositiveMap.gempty. split; [discriminate|tauto].
  - destruct (Pos.eq_dec (tblSymbolKey x) (tblSymbolKey a)) as [E|D].
    + apply tblSymbolKey_inj in E. subst a. rewrite PositiveMap.gss.
      split; [auto|reflexivity].
    + rewrite PositiveMap.gso by congruence. rewrite IH.
      split; [auto|intros [<-|M]; [congruence|exact M]].
Qed.

Definition symbolLinkMap (links : list (SymbolId * SymbolId)) : PositiveMap.t SymbolId :=
  fold_right (fun r m => PositiveMap.add (tblSymbolKey (fst r)) (snd r) m)
    (PositiveMap.empty SymbolId) links.

Lemma symbolLinkMap_find links x :
  PositiveMap.find (tblSymbolKey x) (symbolLinkMap links) =
  table_lookup symbol_id_eq_dec x links.
Proof.
  unfold symbolLinkMap. induction links as [|[a b] tail IH]; simpl.
  - apply PositiveMap.gempty.
  - destruct (symbol_id_eq_dec x a) as [->|D].
    + apply PositiveMap.gss.
    + rewrite PositiveMap.gso; [exact IH|].
      intro E. apply D. exact (tblSymbolKey_inj _ _ E).
Qed.

Fixpoint tracePinFast n (topSet : PositiveMap.t unit) (linkMap : PositiveMap.t SymbolId) x :=
  if inKeySet tblSymbolKey topSet x then Some (x, [x]) else match n with
  | O => None
  | S m => match PositiveMap.find (tblSymbolKey x) linkMap with
    | Some y => option_map (fun r => (fst r, x :: snd r)) (tracePinFast m topSet linkMap y)
    | None => None end end.

Lemma tracePinFast_sound d e n x root path clocks :
  tracePinFast n (symbolSetOf (topPins d)) (symbolLinkMap (pinLinks d e)) x = Some (root, path) ->
  incl path clocks -> Routed d e root clocks x.
Proof.
  revert x path. induction n as [|n IH]; intros x path; cbn [tracePinFast];
    destruct (inKeySet tblSymbolKey _ x) eqn:M; try discriminate;
    try solve [intros H L; inversion H; subst; constructor;
      [exact (proj1 (inKeySet_symbolSetOf _ _) M)|apply L; now left]].
  rewrite symbolLinkMap_find.
  destruct (table_lookup _ x _) as [y|] eqn:Y; [|discriminate].
  destruct (tracePinFast n _ _ y) as [[k tail]|] eqn:T; [|discriminate].
  intros H L. inversion H; subst.
  eapply ClockStep; [now apply lookup_in in Y; exact Y|apply L; now left|].
  eapply IH; [exact T|]. intros a A. apply L. now right.
Qed.

Fixpoint clockPassFast (links : list (SymbolId * SymbolId)) (clocks : PositiveMap.t unit)
    (changed : bool) : PositiveMap.t unit * bool :=
  match links with
  | [] => (clocks, changed)
  | (x, y) :: tail =>
    if inKeySet tblSymbolKey clocks y then
      if inKeySet tblSymbolKey clocks x then clockPassFast tail clocks changed
      else clockPassFast tail (PositiveMap.add (tblSymbolKey x) tt clocks) true
    else clockPassFast tail clocks changed
  end.

Fixpoint clockClosureFast n links clocks : PositiveMap.t unit :=
  match n with
  | O => clocks
  | S m =>
    let '(next, changed) := clockPassFast links clocks false in
    if changed then clockClosureFast m links next else next
  end.

Definition clockSetFast (links : list (SymbolId * SymbolId)) (root : SymbolId) : PositiveMap.t unit :=
  clockClosureFast (S (List.length links)) links (PositiveMap.add (tblSymbolKey root) tt (PositiveMap.empty unit)).

Definition closedbFast (links : list (SymbolId * SymbolId)) (clocks : PositiveMap.t unit) : bool :=
  forallb (fun xy =>
    if inKeySet tblSymbolKey clocks (snd xy)
    then inKeySet tblSymbolKey clocks (fst xy) else true) links.

Lemma closedbFast_sound d e clocks :
  closedbFast (pinLinks d e) clocks = true ->
  forall x y, In (x, y) (pinLinks d e) ->
    inKeySet tblSymbolKey clocks y = true -> inKeySet tblSymbolKey clocks x = true.
Proof.
  unfold closedbFast. rewrite forallb_forall. intros H x y L Y.
  specialize (H (x, y) L). cbn in H. rewrite Y in H. exact H.
Qed.

Lemma inKeySet_add x y m :
  inKeySet tblSymbolKey (PositiveMap.add (tblSymbolKey x) tt m) y = true ->
  y = x \/ inKeySet tblSymbolKey m y = true.
Proof.
  unfold inKeySet. destruct (Pos.eq_dec (tblSymbolKey y) (tblSymbolKey x)) as [E|D].
  - intros _. left. exact (tblSymbolKey_inj _ _ E).
  - rewrite PositiveMap.gso by congruence. intro H; right; exact H.
Qed.

Lemma clockPassFast_domain d e root links clocks ch :
  incl links (pinLinks d e) ->
  (forall x, inKeySet tblSymbolKey clocks x = true -> PureRoute d e root x) ->
  forall x, inKeySet tblSymbolKey (fst (clockPassFast links clocks ch)) x = true -> PureRoute d e root x.
Proof.
  revert clocks ch. induction links as [|[x y] tail IH]; intros clocks ch L D; cbn [clockPassFast fst]; [exact D|].
  destruct (inKeySet tblSymbolKey clocks y) eqn:Y.
  - destruct (inKeySet tblSymbolKey clocks x) eqn:X.
    + exact (IH clocks ch (fun _ H => L _ (or_intror H)) D).
    + apply (IH _ true (fun _ H => L _ (or_intror H))).
      intros z Hz. destruct (inKeySet_add x z clocks Hz) as [->|Hz0].
      * eapply PureStep; [apply L; now left|exact (D y Y)].
      * exact (D z Hz0).
  - exact (IH clocks ch (fun _ H => L _ (or_intror H)) D).
Qed.

Lemma clockPassFast_keeps links clocks ch x :
  inKeySet tblSymbolKey clocks x = true ->
  inKeySet tblSymbolKey (fst (clockPassFast links clocks ch)) x = true.
Proof.
  revert clocks ch. induction links as [|[a b] tail IH]; intros clocks ch H; cbn [clockPassFast fst]; [exact H|].
  destruct (inKeySet tblSymbolKey clocks b); [|exact (IH _ _ H)].
  destruct (inKeySet tblSymbolKey clocks a); [exact (IH _ _ H)|].
  apply IH. unfold inKeySet in H |- *.
  destruct (Pos.eq_dec (tblSymbolKey x) (tblSymbolKey a)) as [E|D].
  - rewrite E, PositiveMap.gss. reflexivity.
  - rewrite PositiveMap.gso by congruence. exact H.
Qed.

Lemma clockClosureFast_domain d e root n clocks :
  (forall x, inKeySet tblSymbolKey clocks x = true -> PureRoute d e root x) ->
  forall x, inKeySet tblSymbolKey (clockClosureFast n (pinLinks d e) clocks) x = true -> PureRoute d e root x.
Proof.
  revert clocks. induction n as [|m IH]; intros clocks D; cbn [clockClosureFast]; [exact D|].
  destruct (clockPassFast (pinLinks d e) clocks false) as [next ch] eqn:P.
  assert (Dn : forall x, inKeySet tblSymbolKey next x = true -> PureRoute d e root x).
  { intros x Hx. exact (clockPassFast_domain d e root _ clocks false (fun _ H => H) D x
      ltac:(rewrite P; exact Hx)). }
  destruct ch; [exact (IH next Dn)|exact Dn].
Qed.

Lemma clockClosureFast_keeps n links clocks x :
  inKeySet tblSymbolKey clocks x = true ->
  inKeySet tblSymbolKey (clockClosureFast n links clocks) x = true.
Proof.
  revert clocks. induction n as [|m IH]; intros clocks H; cbn [clockClosureFast]; [exact H|].
  destruct (clockPassFast links clocks false) as [next ch] eqn:P.
  assert (Kn : inKeySet tblSymbolKey next x = true).
  { pose proof (clockPassFast_keeps links clocks false x H) as K. rewrite P in K. exact K. }
  destruct ch; [exact (IH next Kn)|exact Kn].
Qed.

Lemma clockSetFast_domain d e root :
  let clockMap := clockSetFast (pinLinks d e) root in
  In root (topPins d) ->
  closedbFast (pinLinks d e) clockMap = true ->
  forall x, In x (keySetElems clockMap) <-> PureRoute d e root x.
Proof.
  intros clockMap R C x. rewrite <- inKeySet_keySetElems_iff. split.
  - apply clockClosureFast_domain. intros y Hy.
    destruct (inKeySet_add root y (PositiveMap.empty _) Hy) as [->|F].
    + now constructor.
    + unfold inKeySet in F. rewrite PositiveMap.gempty in F. discriminate.
  - intro H. induction H.
    + apply clockClosureFast_keeps. unfold inKeySet. rewrite PositiveMap.gss. reflexivity.
    + exact (closedbFast_sound d e clockMap C x y H IHPureRoute).
Qed.

Definition dataUsesFast d (clockMap : PositiveMap.t unit) := List.app
  (map (fun r => (ProcRow (fst r), map storage (clockDataReads d (snd r)))) (process_table d))
  (List.app (map (fun r => let c := snd r in (fst r, map storage
    (List.app (reads d (continuous_value c)) (indices d (continuous_target c))))) (continuousItems d))
  (List.app (map (fun r => (FnRow (fst r), used (functionUses (snd r)))) (function_table d))
  (map (fun r => let p := snd (fst r) in (PortRow (fst (fst r)), match snd r with
    | InputValue (ERead _ x) => if inKeySet tblSymbolKey clockMap (port_internal p) then [] else [x]
    | InputValue x | InputDefault x => used (refs None x)
    | OutputValue l _ => map storage (indices d l) | _ => [] end)) (connections d)))).

Lemma dataUsesFast_eq d clockMap :
  dataUsesFast d clockMap = dataUses d (keySetElems clockMap).
Proof.
  unfold dataUsesFast, dataUses. f_equal. f_equal. f_equal.
  apply map_ext. intros [[pid p] b].
  destruct b as [e| | | |]; try reflexivity. destruct e; try reflexivity.
  cbn [fst snd].
  assert (EqKM : inKeySet tblSymbolKey clockMap (port_internal p) =
    memberb symbol_id_eq_dec (port_internal p) (keySetElems clockMap)).
  { apply Bool.eq_true_iff_eq. rewrite inKeySet_keySetElems_iff.
    unfold memberb. destruct (in_dec _ _ _); split; auto; discriminate. }
  rewrite EqKM. reflexivity.
Qed.

Definition clockWritesFrom (drvs : list (Entity * list Span)) :=
  map (fun r => (fst r, map storage (snd r))) drvs.

Definition noUseFast rule (clockMap : PositiveMap.t unit) (uses : list (Entity * list SymbolId)) :=
  inspect (fun r =>
    match find (inKeySet tblSymbolKey clockMap) (snd r) with
    | Some x => Err (ClockError rule (fst r) [x]) | _ => Ok end) uses.

Lemma noUseFast_sound rule clockMap uses :
  noUseFast rule clockMap uses = Ok -> Absent (keySetElems clockMap) uses.
Proof.
  intros H r M x X C. pose proof (inspect_sound _ _ H r M) as K. cbn beta in K.
  destruct (find _ _) eqn:F; [discriminate|].
  pose proof (find_none _ _ F x X) as L.
  apply inKeySet_keySetElems_iff in C. congruence.
Qed.

Definition verifyPinFastN n topSet linkMap e root u :=
  if edge_dec (polarity u) e then match tracePinFast n topSet linkMap (pin u) with
  | Some (k, _) => if symbol_id_eq_dec k root then Ok else Err (ClockError "MultipleClocks" (consumer u) [root; k])
  | None => Err (ClockError "DerivedClock" (consumer u) [pin u]) end
  else Err (ClockError "MixedPolarity" (consumer u) [pin u]).

Definition checkClockWithDrvs (drvs : list (Entity * list Span)) d :=
  inspect oneEvent (edgeRows d) ;;
  let ds := demands d in
  match ds with
  | [] => Ok
  | first :: _ =>
    let e := polarity first in
    let n := List.length (instance_table d) in
    let topSet := symbolSetOf (topPins d) in
    let links := pinLinks d e in
    let linkMap := symbolLinkMap links in
    match tracePinFast n topSet linkMap (pin first) with
    | None => Err (ClockError "DerivedClock" (consumer first) [pin first])
    | Some (root, _) =>
      let clockMap := clockSetFast links root in
      inspect (verifyPinFastN n topSet linkMap e root) ds ;;
      (if closedbFast links clockMap then Ok else Err (ClockError "DerivedClock" (consumer first) [pin first])) ;;
      noUseFast "InternalDriver" clockMap (clockWritesFrom drvs) ;;
      noUseFast "ClockAsData" clockMap (dataUsesFast d clockMap)
    end
  end.

Lemma checkClockWithDrvs_sound drvs d :
  drvs = drivers d -> checkClockWithDrvs drvs d = Ok -> SingleClock d.
Proof.
  intros Hdrvs. subst drvs. unfold checkClockWithDrvs.
  intros [P H]%sequence_ok. split.
  - apply Forall_forall. intros r M. apply oneEvent_sound. exact (inspect_sound _ _ P r M).
  - destruct (demands d) as [|first rest] eqn:D; [now left|]. right.
    cbn zeta in H. set (e := polarity first) in *.
    set (n := List.length (instance_table d)) in *.
    set (topSet := symbolSetOf (topPins d)) in *.
    set (links := pinLinks d e) in *.
    set (linkMap := symbolLinkMap links) in *.
    destruct (tracePinFast n topSet linkMap (pin first)) as [[root path]|] eqn:T; [|discriminate].
    apply sequence_ok in H as [A [F [B C]%sequence_ok]%sequence_ok].
    set (clockMap := clockSetFast links root) in *.
    destruct (closedbFast links clockMap) eqn:F'; [|discriminate].
    assert (R : In root (topPins d)).
    { pose proof (tracePinFast_sound d e n (pin first) root path path T (fun _ H => H)) as Q.
      exact (routed_root _ _ _ _ _ Q). }
    pose proof (clockSetFast_domain d e root R F') as Domain.
    exists root, e, (keySetElems clockMap). split.
    2: { split; [split; [exact R|split; [exact Domain|]]|].
         - intros x y L Y. apply inKeySet_keySetElems_iff in Y.
           apply inKeySet_keySetElems_iff. exact (closedbFast_sound d e clockMap F' x y L Y).
         - split.
           + exact (noUseFast_sound "InternalDriver" clockMap (clockWrites d) B).
           + rewrite dataUsesFast_eq in C. exact (noUseFast_sound "ClockAsData" clockMap _ C). }
    intros u M. pose proof (inspect_sound _ _ A u M) as V. unfold verifyPinFastN in V.
    destruct (edge_dec _ _) as [E|]; [split; auto|discriminate].
    destruct (tracePinFast n topSet linkMap (pin u)) as [[k l]|] eqn:K; [|discriminate].
    destruct (symbol_id_eq_dec k root); [subst k|discriminate].
    apply pure_routed; [intros x X; now apply Domain|].
    eapply routed_pure. eapply tracePinFast_sound; [exact K|]. intros x X. exact X.
Qed.

Definition checkClockWith (fps : PositiveMap.t ProcessFootprint) (drvs : list (Entity * list Span)) d :=
  checkClockWithDrvs drvs d.

Lemma checkClockWith_sound d drvs :
  UniqueKeys (process_table d) ->
  drvs = driversWith (designFootprints d) d ->
  checkClockWith (designFootprints d) drvs d = Ok -> SingleClock d.
Proof.
  intros U Hd. subst drvs. rewrite (driversWith_eq d U).
  apply checkClockWithDrvs_sound. reflexivity.
Qed.

Definition checkClock d :=
  checkClockWithDrvs (driversWithEntries d (processFootprintEntries d)) d.

Theorem checkClock_sound d : checkClock d = Ok -> SingleClock d.
Proof.
  unfold checkClock. apply checkClockWithDrvs_sound. exact (driversWithEntries_eq d).
Qed.
