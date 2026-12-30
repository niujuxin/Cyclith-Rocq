From Stdlib Require Import List Lia FMapPositive.
Require Import Cyclith.Check.Access.
Require Import Cyclith.Check.Core.CoreWF.
From Cyclith.Activation.Exec Require Import HMap Value Operands Operators Region Prepare Invoke.
From Cyclith.Activation.Spec Require Import Storage Address Operands Operators Control.
From Cyclith.Activation.Masked Require Import Storage StorageLaws Eval Address Assignment Control Statement HeightLaws.
From Cyclith.Activation.Proofs Require Import Operands RegionLaws.
Require Import Cyclith.Runtime.Trace.SelectorConstancy.
Require Import Cyclith.Runtime.Trace.FootprintRoot.
Import ListNotations.

(* Header roots do not depend on the environment. Old values in compound
   assignments and increments do, and must be transported just like RHSs. *)
Scheme header_address_ind := Induction for Address Sort Prop
with header_addresses_ind := Induction for Addresses Sort Prop.

Lemma header_read_address_partial context actual addr :
  PartialContextExtends context actual ->
  forall pv, readAddressPartial (fullEnv context) addr = Done pv ->
  exists pv', readAddressPartial actual addr = Done pv' /\
    partialPayload pv' = partialPayload pv /\
    MaskIncluded (knownMask pv) (knownMask pv').
Proof.
  intro E. induction addr using header_address_ind with
    (P0 := fun aa => Completes (readAddressesPartial (fullEnv context) aa)
      (readAddressesPartial actual aa));
    cbn [readAddressPartial readAddressesPartial];
    fold (readAddressPartial (fullEnv context)) (readAddressPartial actual)
         (readAddressesPartial (fullEnv context)) (readAddressesPartial actual).
  - intros pv H. apply next_done in H. destruct H as [rp [RP H]].
    unfold fetch in RP.
    destruct (partialLookup (fullEnv context) s) as [fp|] eqn:PL; [|discriminate].
    injection RP as <-.
    destruct (partial_context_lookup context actual s fp E PL) as [ap [PL' [Pay Inc]]].
    rewrite PL'. cbn [fetch next addressLayout].
    apply next_done in H. destruct H as [cx [CX [= <-]]].
    cbn [addressLayout] in CX. rewrite Pay, CX. eexists; split; [reflexivity|split; [reflexivity|exact Inc]].
  - intros pv H. apply next_done in H. destruct H as [p [P H]].
    apply next_done in P. destruct P as [base [B P]].
    destruct (IHaddr _ B) as [base' [B' [PayB IncB]]].
    rewrite B'. cbn [next].
    destruct (mask_included_project _ _ _ _ PayB IncB P) as [p' [P' [PayP IncP]]].
    rewrite P'. cbn [next addressLayout].
    apply next_done in H. destruct H as [cx [CX [= <-]]].
    cbn [addressLayout] in CX. rewrite PayP, CX. eexists; split; [reflexivity|split; [reflexivity|exact IncP]].
  - intros pv H. apply next_done in H. destruct H as [p [P H]].
    apply next_done in P. destruct P as [vs [VS P]].
    rewrite (IHaddr _ VS). cbn [next]. rewrite P.
    eexists; split; [exact H|split; [reflexivity|apply mask_included_refl]].
  - apply completes_refl.
  - intros vs H. apply next_done in H. destruct H as [p [P H]].
    apply next_done in H. destruct H as [v [D H]].
    destruct (IHaddr _ P) as [p' [P' [Pay Inc]]].
    rewrite P'. cbn [next]. rewrite (mask_included_demand _ _ _ Pay Inc D).
    cbn [next]. exact (completes_next _ _ _ _ IHaddr0 (fun _ => completes_refl _) _ H).
Qed.

Lemma header_read_address context actual addr :
  PartialContextExtends context actual ->
  Completes (readAddress (fullEnv context) addr) (readAddress actual addr).
Proof.
  intros E v H. unfold readAddress in H |- *.
  apply next_done in H. destruct H as [pv [R D]].
  destruct (header_read_address_partial context actual addr E pv R) as [pv' [R' [Pay Inc]]].
  rewrite R'. cbn [next]. eapply mask_included_demand; eassumption.
Qed.

Lemma header_root_store d context actual l k v mid after :
  PartialContextExtends context actual ->
  store d (fullEnv context) (RootAt l k) v = Done mid ->
  store d actual (RootAt l k) v = Done after ->
  PartialContextExtends (partialData mid) after.
Proof.
  intros E P R. cbn [store] in P, R.
  apply next_done in P. destruct P as [x [C [= <-]]].
  rewrite C in R. injection R as <-.
  unfold bindFull. rewrite bindPartial_data.
  now apply partial_context_extends_bindFull.
Qed.

Lemma header_captured d old new ctx : Completes old new ->
  Completes (runCaptured d old ctx) (runCaptured d new ctx).
Proof.
  intro E. induction ctx; cbn [runCaptured]; unfold castResult, atType;
    repeat first [assumption | apply completes_refl | apply completes_next; [|intro]].
Qed.

Lemma header_compound d owner run context actual old new ctx :
  PartialContextExtends context actual -> Completes old new ->
  Completes (runCompound d owner run (fullEnv context) old ctx)
    (runCompound d owner run actual new ctx).
Proof.
  intros E O. induction ctx; cbn [runCompound]; unfold castResult, atType;
    repeat first [assumption | apply completes_refl |
      apply header_captured; exact O | apply partial_context_demand; exact E |
      apply completes_next; [|intro]].
Qed.

Lemma header_capture d owner run context actual s :
  PartialContextExtends context actual ->
  (exists i, contextHeaderSymbol s = Some i) ->
  Completes (capturePartialWrite d owner run (fullEnv context) s)
    (capturePartialWrite d owner run actual s).
Proof.
  intros E [i H]. destruct s; cbn [contextHeaderSymbol] in H;
    try discriminate; cbn [capturePartialWrite]; try apply completes_refl.
  - destruct (assignment_kind assignment); [|discriminate].
    destruct (assignment_target assignment); try discriminate.
    cbn [resolvePartialTarget]. repeat (apply completes_next; [apply completes_refl|intro]).
    unfold runRhs. destruct (assignment_rhs assignment).
    + apply completes_next; [apply partial_context_demand; exact E|intro; apply completes_refl].
    + apply completes_next; [|intro; apply completes_refl].
      apply header_compound; [exact E|now apply header_read_address].
  - destruct target; try discriminate.
    cbn [resolvePartialTarget]. repeat (apply completes_next; [apply completes_refl|intro]).
    unfold runUpdate. apply completes_next; [|intro; apply completes_refl].
    apply completes_next; [now apply header_read_address|intro; apply completes_refl].
Qed.

Lemma header_capture_height d owner n m env s : (n <= m)%nat ->
  Refines (capturePartialWrite d owner (statementBody (runStmtPartial d owner n)) env s)
    (capturePartialWrite d owner (statementBody (runStmtPartial d owner m)) env s).
Proof.
  intro L. apply flatHeight_capture. now apply flatHeight_runner.
Qed.

Lemma header_expr_agreement d owner n h context actual x v w :
  PartialContextExtends context actual ->
  evalDemand d owner (statementBody (runStmtPartial d owner n)) (fullEnv context) x = Done v ->
  evalDemand d owner (statementBody (runStmtPartial d owner h)) actual x = Done w -> v = w.
Proof.
  intros E A B.
  assert (A' : evalDemand d owner (statementBody (runStmtPartial d owner (n+h)%nat)) (fullEnv context) x = Done v).
  { rewrite <- (flatHeight_demand d owner _ _ (flatHeight_runner d owner n (n+h)%nat ltac:(lia)) (fullEnv context) x) by congruence. exact A. }
  assert (B' : evalDemand d owner (statementBody (runStmtPartial d owner (n+h)%nat)) actual x = Done w).
  { rewrite <- (flatHeight_demand d owner _ _ (flatHeight_runner d owner h (n+h)%nat ltac:(lia)) actual x) by congruence. exact B. }
  pose proof (partial_context_demand d owner (statementBody (runStmtPartial d owner (n+h)%nat)) context actual x E v A'). congruence.
Qed.

Lemma header_capture_agreement d owner n h context actual s a b :
  PartialContextExtends context actual -> (exists i, contextHeaderSymbol s = Some i) ->
  capturePartialWrite d owner (statementBody (runStmtPartial d owner n)) (fullEnv context) s = Done a ->
  capturePartialWrite d owner (statementBody (runStmtPartial d owner h)) actual s = Done b -> a = b.
Proof.
  intros E H A B.
  assert (A' : capturePartialWrite d owner (statementBody (runStmtPartial d owner (n+h)%nat)) (fullEnv context) s = Done a).
  { rewrite <- (header_capture_height d owner n (n+h)%nat (fullEnv context) s ltac:(lia)) by congruence. exact A. }
  assert (B' : capturePartialWrite d owner (statementBody (runStmtPartial d owner (n+h)%nat)) actual s = Done b).
  { rewrite <- (header_capture_height d owner h (n+h)%nat actual s ltac:(lia)) by congruence. exact B. }
  pose proof (header_capture d owner (statementBody (runStmtPartial d owner (n+h)%nat)) context actual s E H a A'). congruence.
Qed.

Lemma header_capture_root d owner run env s addr v :
  (exists i, contextHeaderSymbol s = Some i) ->
  capturePartialWrite d owner run env s = Done (addr, v) -> exists l k, addr = RootAt l k.
Proof.
  intros [i H] C. destruct s; cbn [contextHeaderSymbol] in H; try discriminate.
  - destruct (assignment_kind assignment); [|discriminate].
    destruct (assignment_target assignment) eqn:Target; try discriminate.
    cbn [capturePartialWrite] in C. rewrite Target in C. cbn [resolvePartialTarget] in C.
    repeat (apply next_done in C; destruct C as [? [? C]]).
    injection C as <- _. apply next_done in H0. destruct H0 as [l [_ H0]].
    apply next_done in H0. destruct H0 as [k [_ [= <-]]]. eauto.
  - destruct target; try discriminate. cbn [capturePartialWrite resolvePartialTarget] in C.
    repeat (apply next_done in C; destruct C as [? [? C]]).
    injection C as <- _. apply next_done in H0. destruct H0 as [l [_ H0]].
    apply next_done in H0. destruct H0 as [k [_ [= <-]]]. eauto.
Qed.

Theorem header_transfer d owner scope s context (env : PartialEnv) planned h after bs ns :
  WF d -> WFStmt d (InstanceOwner owner) scope s ->
  PartialContextExtends context env ->
  contextHeader (footprintDesign d owner) context s = Some planned ->
  runStmtPartial d owner h s env = Done (PFellThrough after, (bs, ns)) ->
  PartialContextExtends planned after.
Proof.
  intros W F Ext P R.
  destruct h as [|h]; [discriminate|].
  assert (H : exists i, contextHeaderSymbol s = Some i).
  { unfold contextHeader in P. destruct (contextHeaderSymbol s) as [i|] eqn:H;
      [eauto|discriminate]. }
  destruct s; cbn [contextHeaderSymbol] in H;
    try (destruct H as [i H]; discriminate).
  - unfold contextHeader in P. cbn [contextHeaderSymbol] in P.
    match type of P with context [if ?b then _ else _] => destruct b eqn:CL end; [|discriminate].
    destruct initializer as [x|]; [|discriminate].
    change (symbol_table (footprintDesign d owner)) with (symbol_table d) in P.
    destruct (table_lookup symbol_id_eq_dec symbol (symbol_table d)) as [decl|] eqn:D; [|discriminate].
    destruct (symbol_lifetime decl) eqn:Life; [discriminate|].
    unfold contextExpr, footprintRunner in P. rewrite fp_exprAt in P. cbn in P.
    destruct (evalDemand d owner
      (statementBody (runStmtPartial d owner (length (function_table d)+32)%nat))
      (fullEnv (forgetLocal context symbol)) x) as [v| | | |] eqn:V; try discriminate.
    injection P as <-.
    cbn [runStmtPartial execute] in R. unfold declareLocal in R. rewrite D in R.
    cbn [require next] in R. rewrite Life in R.
    apply next_done in R. destruct R as [mid [Q R]].
    apply next_done in Q. destruct Q as [u [U [= <-]]].
    cbn [skip] in R. injection R as <- _ _.
    pose proof (header_expr_agreement d owner _ h _ _ x v u
      (partial_context_extends_forgetLocal _ _ symbol Ext) V U) as ->.
    now apply partial_context_extends_bindFull_forget.
  - destruct H as [i H]. destruct (assignment_kind assignment) eqn:Kind; [|discriminate].
    destruct (assignment_target assignment) eqn:Target; try discriminate.
    assert (HS : exists i, contextHeaderSymbol (SAssign assignment) = Some i).
    { cbn [contextHeaderSymbol]. rewrite Kind, Target. eauto. }
    unfold contextHeader in P. cbn [contextHeaderSymbol] in P. rewrite Kind, Target in P.
    destruct (contextLocal _ _); [|discriminate].
    unfold footprintRunner in P. rewrite fp_captureAt in P.
    change (match capturePartialWrite d owner
      (statementBody (runStmtPartial d owner (length (function_table d)+32)%nat))
      (fullEnv context) (SAssign assignment) with
      | Done (a, v) => match store (footprintDesign d owner) (fullEnv context) a v with
          | Done mid => Some (partialData mid) | _ => None end
      | _ => None end = Some planned) in P.
    destruct (capturePartialWrite d owner (statementBody (runStmtPartial d owner (length (function_table d)+32)%nat))
      (fullEnv context) (SAssign assignment)) as [[a v]| | | |] eqn:C; try discriminate.
    rewrite fp_store in P.
    destruct (store d (fullEnv context) a v) as [mid| | | |] eqn:S; try discriminate. injection P as <-.
    cbn [runStmtPartial execute] in R. destruct (rhsFormb assignment); [|discriminate].
    unfold issueWrite in R. rewrite Kind in R.
    apply next_done in R. destruct R as [[b u] [B R]]. cbn [fst snd] in R.
    pose proof (header_capture_agreement d owner _ h context env (SAssign assignment) _ _ Ext HS C B) as Eq.
    injection Eq as <- <-.
    apply next_done in R. destruct R as [out [O [= <- _ _]]].
    destruct (header_capture_root _ _ _ _ _ _ _ HS C) as [l [k ->]].
    eapply header_root_store; eassumption.
  - destruct H as [i H]. destruct target eqn:Target; try discriminate.
    assert (HS : exists i, contextHeaderSymbol (SIncDec ann (LSymbol ann0 symbol) op form conversion) = Some i) by eauto.
    unfold contextHeader in P. cbn [contextHeaderSymbol] in P.
    destruct (contextLocal _ _); [|discriminate].
    unfold footprintRunner in P. rewrite fp_captureAt in P.
    change (match capturePartialWrite d owner
      (statementBody (runStmtPartial d owner (length (function_table d)+32)%nat))
      (fullEnv context) (SIncDec ann (LSymbol ann0 symbol) op form conversion) with
      | Done (a, v) => match store (footprintDesign d owner) (fullEnv context) a v with
          | Done mid => Some (partialData mid) | _ => None end
      | _ => None end = Some planned) in P.
    destruct (capturePartialWrite d owner (statementBody (runStmtPartial d owner (length (function_table d)+32)%nat))
      (fullEnv context) (SIncDec ann (LSymbol ann0 symbol) op form conversion)) as [[a v]| | | |] eqn:C; try discriminate.
    rewrite fp_store in P.
    destruct (store d (fullEnv context) a v) as [mid| | | |] eqn:S; try discriminate. injection P as <-.
    cbn [runStmtPartial execute] in R. unfold issueWrite in R.
    apply next_done in R. destruct R as [[b u] [B R]]. cbn [fst snd] in R.
    pose proof (header_capture_agreement d owner _ h context env _ _ _ Ext HS C B) as Eq.
    injection Eq as <- <-.
    apply next_done in R. destruct R as [out [O [= <- _ _]]].
    destruct (header_capture_root _ _ _ _ _ _ _ HS C) as [l [k ->]].
    eapply header_root_store; eassumption.
Qed.

Lemma progressing_headers_context_headers d xs context planned :
  progressingHeaders d context xs = Some planned -> contextHeaders d context xs = Some planned.
Proof.
  revert context. induction xs; intros context P; cbn in P |- *; [exact P|].
  destruct (contextHeader d context head) as [mid|]; [|discriminate].
  destruct (progressingStep d context mid head); [now apply IHxs|discriminate].
Qed.

Theorem headers_transfer d owner scope mode xs context (env : PartialEnv) planned h after bs ns :
  WF d -> WFSeq d (InstanceOwner owner) scope mode xs ->
  PartialContextExtends context env ->
  contextHeaders (footprintDesign d owner) context xs = Some planned ->
  runSeq (runStmtPartial d owner h) xs env = Done (PFellThrough after, (bs, ns)) ->
  PartialContextExtends planned after.
Proof.
  intros W. revert context env planned after bs ns.
  induction xs; intros context env planned after bs ns F Ext P R.
  - cbn in P. injection P as <-. cbn [runSeq skip] in R. injection R as <- _ _. exact Ext.
  - cbn [WFSeq] in F. destruct F as [_ [F Fs]].
    cbn [contextHeaders] in P. destruct (contextHeader _ context head) as [mid|] eqn:H; [|discriminate].
    cbn [runSeq] in R. unfold followedBy in R.
    apply next_done in R. destruct R as [[out [bs1 ns1]] [A R]].
    destruct out as [v|envMid]; cbn [fst snd] in R; [discriminate|].
    apply next_done in R. destruct R as [[out [bs2 ns2]] [B E]].
    cbn [fst snd] in E. injection E as -> _ _.
    eapply IHxs; [exact Fs| |exact P|exact B].
    eapply header_transfer; eassumption.
Qed.
