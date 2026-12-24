From Stdlib Require Import List Lia.
From Cyclith.Runtime Require Import Comb.CombTargets Trace.PlacementCover.
From Cyclith.Runtime Require Import Comb.ConcreteComb Core.State Trace.WriteCoverage
  Trace.DriverRegions Trace.TraceSites.
From Cyclith.Activation.Exec Require Import HMap Value Address Deposit Operands.
From Cyclith.Activation.Spec Require Import Storage Address Deposit.
Require Import Cyclith.Check.Check.
From Cyclith.Activation.Proofs Require Import Deposit StorageLaws Operands.
Import ListNotations.

(* Partial stores only deposit prepared pieces.  In particular this frame
   rule does not require the destination slot to be present or well typed. *)
Lemma comb_deposit_slot_off e pieces f k :
  (forall p, In p pieces -> slot (leaf (region p)) <> k) ->
  deposit e pieces = Done f -> lookup e k = lookup f k.
Proof.
  revert e. induction pieces as [|p ps IH]; intros e Off S.
  - now injection S as <-.
  - cbn [deposit] in S. apply next_done in S. destruct S as [mid [P S]].
    rewrite <- (IH mid (fun q I => Off q (or_intror I)) S).
    apply deposited in P. destruct P as [x [_ [_ [_ [_ P]]]]].
    unfold writeLeaf in P. destruct (lookup e (slot (leaf (region p)))); [|discriminate].
    destruct (replaceLeaf _ _ _); [|discriminate]. injection P as <-.
    symmetry. apply lookup_other. apply Off. now left.
Qed.

Lemma comb_partial_store_off e a v f k :
  (match a with RootAt _ _ => False | _ => True end) ->
  (forall key bit, slot key = k -> ~ WriteTarget (a,v) key bit) ->
  store e a v = Done f -> lookup e k = lookup f k.
Proof.
  destruct a as [l root|l base r|l aa]; intros Partial Off S; [contradiction| |].
  all: cbn [store] in S; apply next_done in S; destruct S as [pieces [P S]];
    eapply comb_deposit_slot_off; [|exact S]; intros p I E;
    apply (Off (leaf (region p)) (startBit (region p)) E);
    exists pieces,p; split; [exact P|]; split; [exact I|];
    split; [reflexivity|unfold bitLimit; lia].
Qed.

Lemma comb_resolved_protected_off d clocks owner h env target shape a v s :
  WF d -> WFTarget d (InstanceOwner owner) target shape ->
  resolveTarget d owner (expressionRunner d owner h) env target = Done a ->
  (forall span, In span (writes d target) -> CombWritten d (storage span)) ->
  (FlopsKey d owner s \/ InputKey d clocks owner s) ->
  forall key bit, slot key = InstanceSlot s -> ~ WriteTarget (a,v) key bit.
Proof.
  intros W T R Written Protected key bit K A.
  destruct (resolved_target_covered d W (wf_static_windows d W) owner h env
    target shape a v key bit T R A) as [Local|[span [I [Slot Rest]]]].
  - destruct Local as [i [decl [L _]]]. congruence.
  - assert (E : storage span = s) by congruence.
    destruct Protected as [F|Input].
    + apply (comb_written_not_flops d owner s); [rewrite <- E; now apply Written|exact F].
    + destruct (comb_writes_writable d _ _ _ (proj1 T) I) as [decl [D V]].
      rewrite E in D. exact (comb_writable_not_input d clocks owner s decl W D V Input).
Qed.

Theorem comb_continuous_partial_store d clocks owner h env entity c shape a v e f s :
  StaticValid d -> In (entity,c) (continuousItems d) ->
  WFTarget d (InstanceOwner owner) (continuous_target c) shape ->
  resolveTarget d owner (expressionRunner d owner h) env (continuous_target c) = Done a ->
  (match a with RootAt _ _ => False | _ => True end) ->
  EnvFits d owner e -> (FlopsKey d owner s \/ InputKey d clocks owner s) ->
  store e a v = Done f -> lookup e (InstanceSlot s) = lookup f (InstanceSlot s).
Proof.
  intros [W _] M T R Partial Fits Protected S.
  eapply comb_partial_store_off; [exact Partial| |exact S].
  eapply comb_resolved_protected_off; eauto.
  intros span I. eapply comb_continuous_written; eassumption.
Qed.

Theorem comb_output_partial_store d clocks owner h env id p target ctx shape a v e f s :
  StaticValid d -> In (id,p,OutputValue target ctx) (connections d) ->
  WFTarget d (InstanceOwner owner) target shape ->
  resolveTarget d owner (expressionRunner d owner h) env target = Done a ->
  (match a with RootAt _ _ => False | _ => True end) ->
  EnvFits d owner e -> (FlopsKey d owner s \/ InputKey d clocks owner s) ->
  store e a v = Done f -> lookup e (InstanceSlot s) = lookup f (InstanceSlot s).
Proof.
  intros [W _] M T R Partial Fits Protected S.
  eapply comb_partial_store_off; [exact Partial| |exact S].
  eapply comb_resolved_protected_off; eauto.
  intros span I. eapply comb_output_written; eassumption.
Qed.

(* Process extraction retains the storage ID even through nested unpacked
   coordinates.  It need not establish coverage of the extracted bit range. *)
Fixpoint comb_address_root a k : Prop := match a with
  | RootAt _ root => root = k
  | Within _ base _ => comb_address_root base k
  | Joined _ _ => False end.

Lemma comb_address_path_root path a l b k :
  comb_address_root a k -> addressPath a l path = Some b -> comb_address_root b k.
Proof.
  revert a l. induction path as [|j path IH]; intros a l A E.
  - destruct l; cbn [addressPath] in E; now injection E as <-.
  - destruct l; cbn [addressPath] in E; [discriminate|].
    exact (IH (Within l a (ElementAt j)) l A E).
Qed.

Lemma comb_traces_root a k : comb_address_root a k ->
  forall path lo width seg, Traces a path lo width seg -> slot (leaf seg) = k.
Proof.
  induction a as [l root|l a IH r|l aa]; cbn [comb_address_root]; intros A path lo width seg T.
  - cbn [Traces] in T. subst seg. exact A.
  - destruct r; cbn [Traces] in T; eauto.
    destruct T as [j [rest [_ [_ T]]]]. eauto.
  - contradiction.
Qed.

Lemma comb_root_target a k v key bit : comb_address_root a k ->
  WriteTarget (a,v) key bit -> slot key = k.
Proof.
  intros A. destruct a as [l root|l base r|l aa].
  - intros [E _]. cbn [comb_address_root] in A. congruence.
  - intros [pieces [p [P [I C]]]].
    eapply (prepare_cover key bit (fun _ key _ => slot key = k)); eauto.
    split; [|exact Logic.I]. intros path lo width seg T [E B] _.
    rewrite <- E. eapply comb_traces_root; eassumption.
  - contradiction.
Qed.

Lemma comb_piece_write_root path l k piece w : pieceWrite path l k piece = Done w ->
  comb_address_root (write_address w) (InstanceSlot k).
Proof.
  unfold pieceWrite. intros [a [A S]]%next_done. apply require_done in A.
  apply next_done in S. destruct S as [sub [L S]].
  destruct sub; [|discriminate]. injection S as <-. cbn [write_address scoped comb_address_root].
  exact (comb_address_path_root _ (RootAt l (InstanceSlot k)) l a
    (InstanceSlot k) eq_refl A).
Qed.

Lemma comb_collect_member {A B} (f : A -> Result B) xs ys y :
  collect f xs = Done ys -> In y ys -> exists x, In x xs /\ f x = Done y.
Proof.
  revert ys. induction xs as [|x xs IH]; intros ys S I.
  - injection S as <-. contradiction.
  - cbn [collect] in S. apply next_done in S. destruct S as [b [F S]].
    apply next_done in S. destruct S as [bs [S E]]. injection E as <-.
    destruct I as [<-|I].
    + exists x. split; [now left|exact F].
    + destruct (IH bs S I) as [z [Z G]]. exists z. split; [now right|exact G].
Qed.

Lemma comb_extract_span_root d path env span ws w :
  extractSpan d path env span = Done ws -> In w ws ->
  comb_address_root (write_address w) (InstanceSlot (storage span)).
Proof.
  unfold extractSpan. intros [decl [D S]]%next_done.
  apply next_done in S. destruct S as [l [L S]].
  destruct (lookup env (InstanceSlot (storage span))) as [v|]; [|injection S as <-; contradiction].
  destruct (_ && _)%bool.
  - injection S as <-. intros [<-|[]]. reflexivity.
  - intro I. destruct (comb_collect_member _ _ _ _ S I) as [piece [_ P]].
    eapply comb_piece_write_root; eassumption.
Qed.

Lemma comb_body_span_writable d id p span : WF d ->
  In (id,p) (process_table d) -> In span (bodyWrites d false p) ->
  exists decl, In (storage span,decl) (symbol_table d) /\ Writable (value_role decl).
Proof.
  intros W M I. unfold bodyWrites in I. apply in_flat_map in I.
  destruct I as [site [Site I]]. destruct site as [x|kind target]; [contradiction|].
  destruct (wf_store_site d (InstanceOwner (process_owner p)) (process_scope p)
    (process_body p) (wf_process_stmt d id p W M) kind target Site) as [shape T].
  destruct kind; eapply comb_writes_writable; [exact (proj1 T)|exact I|exact (proj1 T)|exact I].
Qed.

Theorem comb_process_extract_store d clocks owner id p path env span ws w e f s :
  StaticValid d -> In (id,p) (process_table d) -> combProcess p = true ->
  In span (bodyWrites d false p) -> extractSpan d path env span = Done ws -> In w ws ->
  EnvFits d owner e -> (FlopsKey d owner s \/ InputKey d clocks owner s) ->
  store e (write_address w) (write_value w) = Done f ->
  lookup e (InstanceSlot s) = lookup f (InstanceSlot s).
Proof.
  intros [W _] M C I X Member Fits Protected S.
  assert (Different : storage span <> s).
  { intro E. destruct Protected as [F|Input].
    - apply (comb_written_not_flops d owner s); [rewrite <- E; eapply comb_process_written; eassumption|exact F].
    - destruct (comb_body_span_writable d id p span W M I) as [decl [D V]].
      rewrite E in D. exact (comb_writable_not_input d clocks owner s decl W D V Input). }
  pose proof (comb_extract_span_root d path env span ws w X Member) as Root.
  destruct (write_address w) as [l k|l base r|l aa] eqn:A.
  - cbn [comb_address_root] in Root. subst k. cbn [store] in S.
    apply next_done in S. destruct S as [v [V E]]. injection E as <-.
    symmetry. exact (lookup_other e (InstanceSlot (storage span)) (InstanceSlot s) v
      ltac:(congruence)).
  - eapply (comb_partial_store_off e (Within l base r) (write_value w) f
      (InstanceSlot s)); [exact Logic.I| |exact S].
    intros key bit K T. pose proof (comb_root_target _ _ _ _ _ Root T). congruence.
  - contradiction.
Qed.
