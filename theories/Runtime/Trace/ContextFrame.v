From Stdlib Require Import List FMapPositive.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Check.Access.
From Cyclith.Activation.Exec Require Import SzBits HMap Value Operands Region Prepare Invoke.
From Cyclith.Activation.Spec Require Import Storage Operands Operators Address Deposit Control.
From Cyclith.Activation.Masked Require Import Storage StorageLaws Eval Address Assignment Control Statement.
From Cyclith.Activation.Proofs Require Import StorageLaws Operands RegionLaws.
Require Import Cyclith.Runtime.Trace.SelectorConstancy.
Import ListNotations.

(* The frame observes both namespaces and masks directly on PartialEnv.
   Expression evaluation (including an automatic function call) returns a value,
   never a replacement caller PartialEnv; consequently none of the following
   lemmas assumes purity of a body runner. *)

Fixpoint AddressAvoids i a : Prop := match a with
  | RootAt _ k => slotSymbol k <> i
  | Within _ b _ => AddressAvoids i b
  | Joined _ aa => AddressesAvoid i aa end
with AddressesAvoid i aa : Prop := match aa with
  | NoMore => True
  | More a tail => AddressAvoids i a /\ AddressesAvoid i tail end.

Lemma destination_symbol d owner i k : Destination d owner i k -> slotSymbol k = i.
Proof.
  intros [s [_ [_ [_ H]]]]. unfold slotOf in H.
  destruct (value_role s), (symbol_owner s); repeat match type of H with
    | context [if ?b then _ else _] => destruct b
    | context [match ?x with _ => _ end] => destruct x
    end; inversion H; reflexivity.
Qed.

Fixpoint resolve_partial_avoids d owner run env l {struct l} :
  forall a i, resolvePartialTarget d owner run env l = Done a ->
  ~ In i (targetSymbols l) -> AddressAvoids i a
with resolve_partial_all_avoids d owner run env ls {struct ls} :
  forall aa i, resolvePartialTargets d owner run env ls = Done aa ->
  ~ In i (targetSymbolsList ls) -> AddressesAvoid i aa.
Proof.
  - destruct l as [ann sym|ann l sel|ann l fi|ann ls];
      intros addr i R N; cbn [resolvePartialTarget] in R; cbn [targetSymbols] in N;
      apply next_done in R; destruct R as [shape [_ R]].
    + apply next_done in R. destruct R as [k [D [= <-]]].
      cbn [AddressAvoids].
      rewrite (destination_symbol _ _ _ _ (proj1 (destination_exact _ _ _ _) D)).
      intro E. apply N. now left.
    + apply next_done in R. destruct R as [b [RB R]].
      apply next_done in R. destruct R as [w [_ R]].
      apply next_done in R. destruct R as [u [_ [= <-]]].
      cbn [AddressAvoids].
      exact (resolve_partial_avoids d owner run env l b i RB N).
    + apply next_done in R. destruct R as [b [RB R]].
      apply next_done in R. destruct R as [u [_ [= <-]]].
      cbn [AddressAvoids].
      exact (resolve_partial_avoids d owner run env l b i RB N).
    + apply next_done in R. destruct R as [aa [RA [= <-]]].
      cbn [AddressAvoids].
      exact (resolve_partial_all_avoids d owner run env ls aa i RA N).
  - destruct ls as [|l tail];
      intros aa i R N; cbn [resolvePartialTargets] in R; cbn [targetSymbolsList] in N.
    + injection R as <-. exact I.
    + apply next_done in R. destruct R as [a [RA R]].
      apply next_done in R. destruct R as [rest [RR [= <-]]].
      split.
      * eapply resolve_partial_avoids; [exact RA|]. intro M. apply N, in_or_app. now left.
      * eapply resolve_partial_all_avoids; [exact RR|]. intro M. apply N, in_or_app. now right.
Qed.

Lemma traces_avoids i a : AddressAvoids i a -> forall path lo n s,
  Traces a path lo n s -> slotSymbol (slot (leaf s)) <> i.
Proof.
  induction a as [layout key|layout a IH r|layout aa];
    intros A path lo n s T; cbn [Traces] in T.
  - subst s. exact A.
  - cbn [AddressAvoids] in A. destruct r.
    + exact (IH A _ _ _ _ T).
    + exact (IH A _ _ _ _ T).
    + destruct T as [j [rest [_ [_ T]]]]. exact (IH A _ _ _ _ T).
  - contradiction.
Qed.

Fixpoint segments_avoids i a {struct a} : AddressAvoids i a -> forall ss,
  Segments a ss -> Forall (fun s => slotSymbol (slot (leaf s)) <> i) ss
with segments_all_avoids i aa {struct aa} : AddressesAvoid i aa -> forall ss,
  SegmentsAll aa ss -> Forall (fun s => slotSymbol (slot (leaf s)) <> i) ss.
Proof.
  - destruct a as [layout key|layout base r|layout aa]; intros A ss S.
    + destruct S as [p [s [_ [T ->]]]]. constructor; [eapply traces_avoids; eauto|constructor].
    + destruct S as [p [s [_ [T ->]]]]. constructor; [eapply traces_avoids; eauto|constructor].
    + exact (segments_all_avoids i aa A ss S).
  - destruct aa; intros A ss S; cbn [SegmentsAll] in S.
    + subst ss. constructor.
    + destruct A as [A B]. destruct S as [hs [H [ts [T ->]]]].
      apply Forall_app. split; [eapply segments_avoids|eapply segments_all_avoids]; eauto.
Qed.

Lemma split_avoids i x ss top ws : SplitAt x ss top ws ->
  Forall (fun s => slotSymbol (slot (leaf s)) <> i) ss ->
  Forall (fun w => slotSymbol (slot (leaf (region w))) <> i) ws.
Proof.
  revert top ws. induction ss as [|s ss IH]; intros top ws S A; cbn [SplitAt] in S.
  - destruct S as [_ ->]. constructor.
  - destruct S as [lo [y [rest [_ [_ [S ->]]]]]]. inversion A; subst.
    constructor; [assumption|eapply IH; eauto].
Qed.

Lemma placement_avoids i a v ws : AddressAvoids i a -> Placement a v ws ->
  Forall (fun w => slotSymbol (slot (leaf (region w))) <> i) ws.
Proof.
  intros A [_ [P _]]. destruct v.
  - destruct P as [ss [S P]]. eapply split_avoids; [exact P|].
    eapply segments_avoids; eauto.
  - induction P.
    + constructor.
    + constructor; [destruct H as [T _]; eapply traces_avoids; eauto|exact IHP].
Qed.

Lemma allocate_slot_frame d e k0 k after :
  allocateSlot d e k0 = Done after ->
  k0 <> k ->
  lookup (partialData after) k = lookup (partialData e) k /\
  maskAt after k = maskAt e k.
Proof.
  unfold allocateSlot. destruct (lookup (partialData e) k0).
  - intros [= <-] _. split; reflexivity.
  - intro H. apply next_done in H. destruct H as [s [_ H]].
    apply next_done in H. destruct H as [l [_ [= <-]]].
    intros NE. split.
    + rewrite bindPartial_data. now apply lookup_other.
    + now apply maskAt_bind_other.
Qed.

Lemma deposit_one_partial_frame d e w after k :
  depositOne d e w = Done after ->
  slot (leaf (region w)) <> k ->
  lookup (partialData after) k = lookup (partialData e) k /\
  maskAt after k = maskAt e k.
Proof.
  unfold depositOne. intro H.
  apply next_done in H. destruct H as [start [A H]].
  apply next_done in H. destruct H as [old [_ H]].
  apply next_done in H. destruct H as [off [_ H]].
  apply next_done in H. destruct H as [dep [_ H]].
  apply next_done in H. destruct H as [v [_ [= <-]]].
  intro NE.
  destruct (allocate_slot_frame d e _ k start A NE) as [AL AM].
  split.
  - rewrite bindPartial_data, lookup_other by exact NE. exact AL.
  - rewrite maskAt_bind_other by exact NE. exact AM.
Qed.

Lemma store_partial_frame d i e a v after k : AddressAvoids i a ->
  store d e a v = Done after -> slotSymbol k = i ->
  lookup (partialData after) k = lookup (partialData e) k /\
  maskAt after k = maskAt e k.
Proof.
  intros A S K.
  destruct a as [l key|l a r|l a]; cbn [store AddressAvoids] in *.
  - apply next_done in S. destruct S as [x [_ [= <-]]].
    assert (NE : key <> k) by congruence.
    unfold bindFull. split.
    + rewrite bindPartial_data. now apply lookup_other.
    + now apply maskAt_bind_other.
  - apply next_done in S. destruct S as [ws [P S]].
    apply placement_exact in P.
    pose proof (placement_avoids i (Within l a r) v ws A P) as W.
    clear P. revert e S.
    induction W as [|w ws W WS IH]; intros e S; cbn [deposit] in S.
    + injection S as <-. split; reflexivity.
    + apply next_done in S. destruct S as [mid [D S]].
      destruct (IH mid S) as [DL DM].
      assert (NE : slot (leaf (region w)) <> k) by congruence.
      destruct (deposit_one_partial_frame d e w mid k D NE) as [OL OM].
      split; congruence.
  - apply next_done in S. destruct S as [ws [P S]].
    apply placement_exact in P.
    pose proof (placement_avoids i (Joined l a) v ws A P) as W.
    clear P. revert e S.
    induction W as [|w ws W WS IH]; intros e S; cbn [deposit] in S.
    + injection S as <-. split; reflexivity.
    + apply next_done in S. destruct S as [mid [D S]].
      destruct (IH mid S) as [DL DM].
      assert (NE : slot (leaf (region w)) <> k) by congruence.
      destruct (deposit_one_partial_frame d e w mid k D NE) as [OL OM].
      split; congruence.
Qed.

Lemma forget_partial_frame pe i k :
  slotSymbol k <> i ->
  lookup (partialData (forgetPartial pe i)) k = lookup (partialData pe) k /\
  maskAt (forgetPartial pe i) k = maskAt pe k.
Proof.
  intro NE.
  assert (ND : k <> LocalSlot i) by (intro E; subst k; contradiction).
  split.
  - rewrite forgetPartial_data. destruct k as [s|s]; [reflexivity|].
    cbn [forgetLocal lookup locals].
    apply PositiveMap.gro. intro E. apply symbolKey_inj in E. congruence.
  - now apply maskAt_forget_other.
Qed.

Lemma declare_local_frame d owner run pe i init after k :
  declareLocal d owner run pe i init = Done after ->
  slotSymbol k <> i ->
  lookup (partialData after) k = lookup (partialData pe) k /\
  maskAt after k = maskAt pe k.
Proof.
  unfold declareLocal. intro H.
  apply next_done in H. destruct H as [s [_ H]].
  intro NE.
  destruct (symbol_lifetime s), init.
  - discriminate.
  - injection H as <-. split; reflexivity.
  - apply next_done in H. destruct H as [v [_ E]].
    assert (A : after = bindFull (forgetPartial pe i) (LocalSlot i) v) by congruence.
    rewrite A. clear A E.
    assert (ND : LocalSlot i <> k) by (intro Eq; subst k; contradiction).
    destruct (forget_partial_frame pe i k NE) as [FL FM].
    unfold bindFull; split.
    + rewrite bindPartial_data, lookup_other by exact ND. exact FL.
    + rewrite maskAt_bind_other by exact ND. exact FM.
  - injection H as <-. exact (forget_partial_frame pe i k NE).
Qed.

Definition ActionFrame i (a : Command) := forall (pe after : PartialEnv) bs ns,
  a pe = Done (PFellThrough after, (bs, ns)) -> forall k, slotSymbol k = i ->
  lookup (partialData after) k = lookup (partialData pe) k /\
  maskAt after k = maskAt pe k.

Lemma skip_frame i : ActionFrame i skip.
Proof. intros pe after bs ns E k K. injection E as <- _ _. split; reflexivity. Qed.

Lemma then_frame i a b : ActionFrame i a -> ActionFrame i b -> ActionFrame i (followedBy a b).
Proof.
  intros A B pe after bs ns H k K. unfold followedBy in H.
  apply next_done in H. destruct H as [[out [bs1 ns1]] [FA H]].
  destruct out as [v|mid]; cbn [fst snd] in H.
  - discriminate.
  - apply next_done in H. destruct H as [[out [bs2 ns2]] [FB E]].
    cbn [fst snd] in E. injection E as -> _ _.
    destruct (A pe mid bs1 ns1 FA k K) as [AL AM].
    destruct (B mid after bs2 ns2 FB k K) as [BL BM].
    split; congruence.
Qed.

Lemma iterates_frame i test body n : ActionFrame i body ->
  (forall j pe start, test j pe = Done (Some start) -> forall k, slotSymbol k = i ->
     lookup (partialData start) k = lookup (partialData pe) k /\
     maskAt start k = maskAt pe k) ->
  forall j, ActionFrame i (iterate test body n j).
Proof.
  intros B T. induction n as [|n IH]; intros j pe after bs ns H k K;
    cbn [iterate] in H;
    apply next_done in H; destruct H as [next [P R]];
    destruct next as [start|].
  - discriminate.
  - exact (skip_frame i pe after bs ns R k K).
  - destruct (T j pe start P k K) as [TL TM].
    destruct (then_frame i body (iterate test body n (N.succ j)) B (IH (N.succ j))
      start after bs ns R k K) as [RL RM].
    split; congruence.
  - exact (skip_frame i pe after bs ns R k K).
Qed.

Lemma seq_frame i step xs :
  (forall s, ~ In i (mutatedSymbols s) -> ActionFrame i (step s)) ->
  ~ In i (mutatedSeq xs) -> ActionFrame i (runSeq step xs).
Proof.
  intros H. induction xs; cbn [mutatedSeq runSeq]; intro N.
  - apply skip_frame.
  - apply then_frame; [apply H|apply IHxs]; intro M; apply N, in_or_app; auto.
Qed.

Lemma capture_partial_avoids d owner run pe s a v i :
  capturePartialWrite d owner run pe s = Done (a, v) ->
  ~ In i (match s with
          | SAssign asgn => targetSymbols (assignment_target asgn)
          | SIncDec _ target _ _ _ => targetSymbols target
          | _ => [] end) ->
  AddressAvoids i a.
Proof.
  destruct s; cbn [capturePartialWrite]; intros C N; try discriminate.
  - apply next_done in C. destruct C as [addr [R C]].
    apply next_done in C. destruct C as [u [_ [= <- _]]].
    eapply resolve_partial_avoids; eauto.
  - apply next_done in C. destruct C as [addr [R C]].
    apply next_done in C. destruct C as [u [_ [= <- _]]].
    eapply resolve_partial_avoids; eauto.
Qed.

Lemma issues_frame d owner run s kind i :
  (forall pe a v, capturePartialWrite d owner run pe s = Done (a, v) -> AddressAvoids i a) ->
  ActionFrame i (fun pe => issueWrite d owner run pe s kind).
Proof.
  intros C pe after bs ns H k K. unfold issueWrite in H.
  apply next_done in H. destruct H as [[a v] [CAP H]].
  cbn [fst snd] in H. destruct kind.
  - apply next_done in H. destruct H as [mid [S [= <- _ _]]].
    eapply store_partial_frame; [exact (C pe a v CAP)|exact S|exact K].
  - injection H as <- _ _. split; reflexivity.
Qed.

Definition ChoicesFrame i (cs : Choices) :=
  (forall t s, In (t,s) (fst cs) -> ~ In i (mutatedSymbols s)) /\
  (forall s, snd cs = Some s -> ~ In i (mutatedSymbols s)).

Lemma alternatives_frame i s : ~ In i (mutatedSymbols s) -> ChoicesFrame i (alternatives s).
Proof.
  revert s. fix IH 1. intro s.
  destruct s as [ann|ann scope name xs|ann sym init|a|ann l op form cv|
    ann q x yes no|ann mode q x arms|ann scope init stop steps loop|
    ann scope x dims loop|ann x loop|ann value]; try solve
    [intro N; split; cbn; [intros t z []|intros z E; inversion E; subst; exact N]].
  destruct q; try solve
    [intro N; split; cbn; [intros t z []|intros z E; inversion E; subst; exact N]].
  cbn [mutatedSymbols]. intro N. destruct no as [z|]; cbn [alternatives prependTest fst snd].
  - destruct (IH z) as [A B].
    + intro M. apply N, in_or_app. now right.
    + split; [intros t u [E|M]|exact B].
      * inversion E; subst. intro M. apply N, in_or_app. now left.
      * eauto.
  - split; [intros t u [E|[]]|intros u E; discriminate].
    inversion E; subst. intro M. apply N, in_or_app. now left.
Qed.

Lemma branches_frame i x yes no :
  ~ In i (mutatedSymbols yes ++ match no with Some s => mutatedSymbols s | None => [] end) ->
  ChoicesFrame i (branches x yes no).
Proof.
  intro N. unfold branches, prependTest. destruct no as [s|]; cbn [fst snd].
  - destruct (alternatives_frame i s) as [A B].
    + intro M. apply N, in_or_app. now right.
    + split; [intros t u [E|M]|exact B].
      * inversion E; subst. intro M. apply N, in_or_app. now left.
      * eauto.
  - split; [intros t u [E|[]]|intros u E; discriminate].
    inversion E; subst. intro M. apply N, in_or_app. now left.
Qed.

Lemma cases_frame i arms : ~ In i (mutatedArms arms) -> ChoicesFrame i (cases arms).
Proof.
  induction arms; cbn [mutatedArms cases prependTest fst snd]; intro N.
  - split; [intros t s []|intros s E; discriminate].
  - destruct IHarms as [A B].
    + intro M. apply N, in_or_app. now right.
    + split; [intros t s [E|M]|exact B].
      * inversion E; subst. intro M. apply N, in_or_app. now left.
      * eauto.
  - destruct IHarms as [A B].
    + intro M. apply N, in_or_app. now right.
    + split; [exact A|]. intros s E. inversion E; subst.
      intro M. apply N, in_or_app. now left.
Qed.

Lemma choose_partial_frame d owner run pe sel q xs fallback found s i :
  choosePartial d owner run pe sel q xs fallback found = Done (Some s) ->
  (forall t u, In (t,u) xs -> ~ In i (mutatedSymbols u)) ->
  (forall u, fallback = Some u -> ~ In i (mutatedSymbols u)) ->
  (forall u, found = Some u -> ~ In i (mutatedSymbols u)) ->
  ~ In i (mutatedSymbols s).
Proof.
  revert found. induction xs as [|[t u] xs IH]; intros found S A B C; cbn [choosePartial] in S.
  - destruct found, fallback; try (injection S as <-; eauto); destruct (totalChoice q); discriminate.
  - apply next_done in S. destruct S as [b [_ S]]. destruct b.
    + destruct (exclusive q).
      * destruct found; [discriminate|]. eapply IH; [exact S| |exact B|].
        -- intros; apply (A t0 u0). now right.
        -- intros z E. inversion E; subst. apply (A t z). now left.
      * injection S as <-. eapply A. now left.
    + eapply IH; [exact S| |exact B|exact C]. intros; apply (A t0 u0). now right.
Qed.

Lemma branch_frame d owner run step i sel q cs :
  (forall s, ~ In i (mutatedSymbols s) -> ActionFrame i (step s)) ->
  ChoicesFrame i cs -> ActionFrame i (branch d owner run step sel q cs).
Proof.
  intros H [A B] pe after bs ns R k K. unfold branch in R.
  apply next_done in R. destruct R as [selected [S R]]. destruct selected.
  - eapply H; [eapply choose_partial_frame; eauto; intros; discriminate|exact R|exact K].
  - exact (skip_frame i pe after bs ns R k K).
Qed.

Definition iteratorSymbols dims := flat_map (fun dim => match iterator_symbol dim with
  | Some i => [i] | None => [] end) dims.

Lemma visit_partial_frame d dims j pe start i : visitPartial d dims j pe = Some start ->
  ~ In i (iteratorSymbols dims) -> forall k, slotSymbol k = i ->
  lookup (partialData start) k = lookup (partialData pe) k /\
  maskAt start k = maskAt pe k.
Proof.
  revert j pe start. induction dims as [|dim dims IH]; intros j pe start V N k K;
    cbn [visitPartial] in V.
  - injection V as <-. split; reflexivity.
  - cbn [iteratorSymbols] in N. destruct (iterator_symbol dim) as [sym|] eqn:Dim.
    + destruct (table_lookup _ _ _) as [s|]; [|discriminate].
      destruct (packedAtb _ _) as [p|]; [|discriminate].
      destruct (IH _ _ _ V ltac:(intro M; apply N, in_or_app; now right) k K) as [DL DM].
      assert (NE : LocalSlot sym <> k).
      { intro E. apply N. unfold iteratorSymbols. apply in_flat_map.
        exists dim. split; [now left|]. rewrite Dim. cbn. left.
        change (sym = i). rewrite <- K, <- E. reflexivity. }
      unfold bindFull in DL, DM.
      rewrite bindPartial_data, lookup_other in DL by exact NE.
      rewrite maskAt_bind_other in DM by exact NE.
      split; assumption.
    + apply (IH _ _ _ V); [|exact K].
      intro M. apply N. unfold iteratorSymbols in *. cbn. rewrite Dim. exact M.
Qed.

Lemma execute_frame d owner run step i n s :
  (forall s, ~ In i (mutatedSymbols s) -> ActionFrame i (step s)) ->
  ~ In i (mutatedSymbols s) -> ActionFrame i (execute d owner run step n s).
Proof.
  intros H N. destruct s as [ann|ann scope name xs|ann sym init|a|ann l op form cv|
    ann q x yes no|ann mode q x arms|ann scope init stop steps loop|
    ann scope x dims loop|ann x loop|ann value]; cbn [execute].
  - apply skip_frame.
  - apply seq_frame; assumption.
  - intros pe after bs ns R k K.
    cbn [execute] in R. apply next_done in R. destruct R as [mid [D R]].
    destruct (skip_frame i mid after bs ns R k K) as [SL SM].
    destruct (declare_local_frame d owner run pe sym init mid k D ltac:(intro Eq; apply N; cbn; left; congruence))
      as [DL DM].
    split; congruence.
  - intros pe after bs ns R k K.
    cbn [execute] in R. destruct (rhsFormb a); [|discriminate R].
    eapply issues_frame; [|exact R|exact K].
    intros env addr v CAP. eapply capture_partial_avoids; [exact CAP|exact N].
  - apply issues_frame. intros env addr v CAP.
    eapply capture_partial_avoids; [exact CAP|exact N].
  - apply branch_frame; [exact H|apply branches_frame; exact N].
  - intros pe after bs ns R k K.
    cbn [execute] in R. apply next_done in R. destruct R as [v [_ R]].
    apply next_done in R. destruct R as [a [_ R]].
    eapply branch_frame; [exact H|apply cases_frame; exact N|exact R|exact K].
  - cbn [mutatedSymbols] in N.
    apply then_frame.
    + apply seq_frame; [exact H|]. intro M. apply N, in_or_app. now left.
    + apply iterates_frame.
      * apply then_frame.
        -- apply H. intro M. apply N, in_or_app. right. apply in_or_app. now right.
        -- apply seq_frame; [exact H|]. intro M. apply N, in_or_app. right. apply in_or_app. now left.
      * intros j pe start T k K. destruct stop; cbn [forTest] in T.
        -- apply next_done in T. destruct T as [v [_ T]].
           apply next_done in T. destruct T as [a [_ T]].
           destruct (nonzero a); inversion T; split; reflexivity.
        -- injection T as <-. split; reflexivity.
  - apply iterates_frame.
    + apply H. intro M. apply N, in_or_app. now right.
    + intros j pe start T k K. unfold eachTest in T. destruct (N.ltb _ _); [|discriminate].
      apply next_done in T. destruct T as [mid [V E]].
      apply require_done in V. injection E as <-.
      eapply visit_partial_frame; [exact V| |exact K]. intro M. apply N, in_or_app. now left.
  - intros pe after bs ns R k K.
    cbn [execute] in R. apply next_done in R. destruct R as [v [_ R]].
    apply next_done in R. destruct R as [p [_ R]].
    eapply iterates_frame; [apply (H loop); exact N| |exact R|exact K].
    intros j env start E key Key. unfold repeatTest in E.
    destruct (N.ltb _ _); inversion E; split; reflexivity.
  - intros pe after bs ns R k K. cbn [execute] in R. destruct value; [|discriminate R].
    apply next_done in R. destruct R as [v [_ R]]. discriminate R.
Qed.

Theorem run_stmt_partial_frame d owner height s (pe after : PartialEnv) bs ns i :
  runStmtPartial d owner height s pe = Done (PFellThrough after, (bs, ns)) ->
  ~ In i (mutatedSymbols s) -> forall k, slotSymbol k = i ->
  lookup (partialData after) k = lookup (partialData pe) k /\
  maskAt after k = maskAt pe k.
Proof.
  revert s pe after bs ns. induction height as [|height IH]; intros s pe after bs ns T N k K.
  - discriminate.
  - eapply execute_frame; [|exact N|exact T|exact K].
    intros stmt Not env env' bs' ns' E key Key. eapply IH; eauto.
Qed.

Lemma forget_context_symbol_lookup e i k :
  lookup (forgetContextSymbol e i) k =
  if symbol_id_eq_dec i (slotSymbol k) then None else lookup e k.
Proof.
  destruct k as [s|s]; cbn [forgetContextSymbol lookup slotSymbol own locals];
    destruct (symbol_id_eq_dec i s) as [->|N].
  all: try apply PositiveMap.grs.
  all: apply PositiveMap.gro; intro E; apply symbolKey_inj in E; congruence.
Qed.

Lemma forget_symbols_lookup e symbols k :
  lookup (forgetSymbols e symbols) k =
  if in_dec symbol_id_eq_dec (slotSymbol k) symbols then None else lookup e k.
Proof.
  unfold forgetSymbols. revert e. induction symbols as [|i symbols IH]; intro e.
  - reflexivity.
  - change (lookup (fold_left forgetContextSymbol symbols (forgetContextSymbol e i)) k =
      if in_dec symbol_id_eq_dec (slotSymbol k) (i :: symbols) then None else lookup e k).
    rewrite IH, forget_context_symbol_lookup.
    destruct (in_dec symbol_id_eq_dec (slotSymbol k) symbols),
      (symbol_id_eq_dec i (slotSymbol k)),
      (in_dec symbol_id_eq_dec (slotSymbol k) (i :: symbols));
      try reflexivity; exfalso; cbn in *; intuition congruence.
Qed.

Lemma forget_symbols_weakens e symbols : ContextExtends (forgetSymbols e symbols) e.
Proof.
  intros k v H. rewrite forget_symbols_lookup in H.
  destruct (in_dec symbol_id_eq_dec (slotSymbol k) symbols); [discriminate|exact H].
Qed.

Lemma forget_symbols_idempotent e symbols :
  EnvEquiv (forgetSymbols (forgetSymbols e symbols) symbols) (forgetSymbols e symbols).
Proof.
  intro k. rewrite !forget_symbols_lookup.
  destruct (in_dec symbol_id_eq_dec (slotSymbol k) symbols); reflexivity.
Qed.

Lemma forget_symbols_frame_partial_context context (pe after : PartialEnv) symbols :
  PartialContextExtends context pe ->
  (forall k, ~ In (slotSymbol k) symbols ->
    lookup (partialData after) k = lookup (partialData pe) k /\
    maskAt after k = maskAt pe k) ->
  PartialContextExtends (forgetSymbols context symbols) after.
Proof.
  intros Ext Frame k v H. rewrite forget_symbols_lookup in H.
  destruct (in_dec symbol_id_eq_dec (slotSymbol k) symbols) as [I|N]; [discriminate|].
  destruct (Frame k N) as [FL FM].
  rewrite FL, FM. exact (Ext k v H).
Qed.

Theorem run_stmt_partial_frame_context d owner h s context (pe after : PartialEnv) bs ns :
  PartialContextExtends context pe ->
  runStmtPartial d owner h s pe = Done (PFellThrough after, (bs, ns)) ->
  PartialContextExtends (stableContext context s) after.
Proof.
  intros Ext R. eapply forget_symbols_frame_partial_context; [exact Ext|].
  intros k N. eapply run_stmt_partial_frame; [exact R|exact N|reflexivity].
Qed.
