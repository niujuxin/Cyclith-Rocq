From Stdlib Require Import List Lia Bool.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Check.Access.
From Cyclith.Activation.Exec Require Import HMap Value Operands Region Prepare Invoke.
From Cyclith.Activation.Spec Require Import Operands Storage Address Operators Control.
From Cyclith.Activation.Masked Require Import Storage StorageLaws Eval Address Assignment Control Statement.
From Cyclith.Activation.Proofs Require Import StorageLaws Operands RegionLaws.
Require Import Cyclith.Runtime.Trace.SelectorConstancy.
Require Import Cyclith.Runtime.Trace.FootprintRoot.
Require Import Cyclith.Runtime.Trace.ContextFrame.
Require Import Cyclith.Runtime.Trace.ContextHeader.
Import ListNotations.

(* Local masked prefixes avoid a dependency on the public coverage layer. *)
Inductive ForIterationPrefix (test : Probe) (body : Command) :
    nat -> N -> PartialEnv -> N -> PartialEnv -> Prop :=
| for_prefix_here n j env start : test j env = Done (Some start) ->
    ForIterationPrefix test body (S n) j env j start
| for_prefix_later n j env start mid bs ns k target :
    test j env = Done (Some start) ->
    body start = Done (PFellThrough mid, (bs, ns)) ->
    ForIterationPrefix test body n (N.succ j) mid k target ->
    ForIterationPrefix test body (S n) j env k target.

(* Test entry includes the terminal false test, and even a failing test. *)
Inductive ForTestPrefix (test : Probe) (body : Command) :
    nat -> N -> PartialEnv -> N -> PartialEnv -> Prop :=
| for_test_here n j env : ForTestPrefix test body n j env j env
| for_test_later n j env start mid bs ns k target :
    test j env = Done (Some start) ->
    body start = Done (PFellThrough mid, (bs, ns)) ->
    ForTestPrefix test body n (N.succ j) mid k target ->
    ForTestPrefix test body (S n) j env k target.

Lemma alignment_iteration_test test body n j env k actual :
  ForIterationPrefix test body n j env k actual ->
  exists entry, ForTestPrefix test body n j env k entry /\
    test k entry = Done (Some actual).
Proof.
  intro P. induction P.
  - exists env. split; [constructor|assumption].
  - destruct IHP as [entry [Prefix Test]]. exists entry.
    split; [eapply for_test_later; eauto|exact Test].
Qed.

Lemma alignment_followed_fallthrough (a b : Command) env after bs ns :
  followedBy a b env = Done (PFellThrough after, (bs, ns)) ->
  exists mid bs1 ns1 bs2 ns2,
    a env = Done (PFellThrough mid, (bs1, ns1)) /\
    b mid = Done (PFellThrough after, (bs2, ns2)).
Proof.
  unfold followedBy. intro R. apply next_done in R.
  destruct R as [[out [bs1 ns1]] [A R]]. destruct out as [v|mid]; cbn [fst snd] in R.
  - discriminate.
  - apply next_done in R. destruct R as [[out [bs2 ns2]] [B R]].
    cbn [fst snd] in R. injection R as -> _ _. exists mid, bs1, ns1, bs2, ns2. auto.
Qed.

Lemma alignment_for_contexts_head d fuel stop steps start tests :
  forContexts d fuel stop steps start = Some tests ->
  exists tail, tests = start :: tail.
Proof.
  destruct fuel; cbn [forContexts];
    destruct (contextStop d start stop) as [[|]|]; try discriminate.
  - intros [= <-]. eauto.
  - destruct (progressingHeaders d start steps); [|discriminate].
    destruct (forContexts d fuel stop steps e); [|discriminate].
    intros [= <-]. eauto.
  - intros [= <-]. eauto.
Qed.

Definition ContextAvoids (symbols : list SymbolId) (context : Env) :=
  forall k v, lookup context k = Some v -> ~ In (slotSymbol k) symbols.

Lemma alignment_stable_avoids context loop :
  ContextAvoids (mutatedSymbols loop) (stableContext context loop).
Proof.
  intros k v H. unfold stableContext in H. rewrite forget_symbols_lookup in H.
  destruct (in_dec symbol_id_eq_dec (slotSymbol k) (mutatedSymbols loop));
    [discriminate|assumption].
Qed.

Lemma alignment_bind_avoids symbols context k v :
  ContextAvoids symbols context -> ~ In (slotSymbol k) symbols ->
  ContextAvoids symbols (bind context k v).
Proof.
  intros A N key value H.
  assert (D : {k=key}+{k<>key}) by (decide equality; apply symbol_id_eq_dec).
  destruct D as [->|D].
  - exact N.
  - rewrite lookup_other in H by exact D. eapply A; exact H.
Qed.

Lemma alignment_capture_symbol d owner run env s i a v :
  contextHeaderSymbol s = Some i ->
  capturePartialWrite d owner run env s = Done (a, v) ->
  exists l k, a = RootAt l k /\ slotSymbol k = i.
Proof.
  intros H C. destruct s; cbn [contextHeaderSymbol] in H; try discriminate.
  - destruct (assignment_kind assignment); [|discriminate].
    destruct (assignment_target assignment) eqn:L; try discriminate.
    injection H as <-. cbn [capturePartialWrite] in C. rewrite L in C.
    apply next_done in C. destruct C as [addr [A C]].
    cbn [resolvePartialTarget] in A. apply next_done in A.
    destruct A as [l [_ A]]. apply next_done in A.
    destruct A as [k [D [= <-]]].
    apply next_done in C. destruct C as [u [_ [= <- _]]].
    exists l, k. split; [reflexivity|]. eapply destination_symbol; apply destination_exact; exact D.
  - destruct target; try discriminate. injection H as <-.
    cbn [capturePartialWrite] in C. apply next_done in C. destruct C as [addr [A C]].
    cbn [resolvePartialTarget] in A. apply next_done in A.
    destruct A as [l [_ A]]. apply next_done in A.
    destruct A as [k [D [= <-]]].
    apply next_done in C. destruct C as [u [_ [= <- _]]].
    exists l, k. split; [reflexivity|]. eapply destination_symbol; apply destination_exact; exact D.
Qed.

Lemma alignment_header_avoids d s context planned symbols :
  ContextAvoids symbols context ->
  (forall i, contextHeaderSymbol s = Some i -> ~ In i symbols) ->
  contextHeader d context s = Some planned -> ContextAvoids symbols planned.
Proof.
  intros A N P. unfold contextHeader in P.
  destruct (contextHeaderSymbol s) as [i|] eqn:H; [|discriminate].
  specialize (N i eq_refl).
  destruct (contextLocal d i); [|discriminate].
  destruct s; try discriminate.
  - cbn [contextHeaderSymbol] in H. injection H as <-.
    destruct initializer as [x|]; [|discriminate].
    destruct (table_lookup symbol_id_eq_dec symbol (symbol_table d)) as [decl|]; [|discriminate].
    destruct (symbol_lifetime decl); [discriminate|].
    destruct (contextExpr d (forgetLocal context symbol) x); try discriminate.
    injection P as <-.
    exact (alignment_bind_avoids symbols context (LocalSlot symbol) v A N).
  - destruct (capturePartialWrite d (ne_head (design_roots d)) (footprintRunner d)
      (fullEnv context) (SAssign assignment)) as [[a v]| | | |] eqn:C; try discriminate.
    destruct (alignment_capture_symbol _ _ _ _ _ _ _ _ H C) as [l [k [-> K]]].
    cbn [store] in P. destruct (checked l v); try discriminate. injection P as <-.
    unfold bindFull. rewrite bindPartial_data.
    apply alignment_bind_avoids; [exact A|now rewrite K].
  - destruct (capturePartialWrite d (ne_head (design_roots d)) (footprintRunner d)
      (fullEnv context) (SIncDec ann target op form conversion)) as [[a v]| | | |] eqn:C; try discriminate.
    destruct (alignment_capture_symbol _ _ _ _ _ _ _ _ H C) as [l [k [-> K]]].
    cbn [store] in P. destruct (checked l v); try discriminate. injection P as <-.
    unfold bindFull. rewrite bindPartial_data.
    apply alignment_bind_avoids; [exact A|now rewrite K].
Qed.

Lemma alignment_stop_true d owner h stop context (actual : PartialEnv) start j b :
  PartialContextExtends context actual ->
  contextStop (footprintDesign d owner) context stop = Some b ->
  forTest d owner (statementBody (runStmtPartial d owner h)) stop j actual = Done (Some start) ->
  b = true /\ start = actual.
Proof.
  intros E P T. destruct stop as [x|]; [|discriminate].
  unfold contextStop, contextExpr, footprintRunner in P.
  rewrite fp_exprAt in P. cbn in P.
  destruct (evalDemand d owner (statementBody (runStmtPartial d owner (length (function_table d)+32)%nat))
    (fullEnv context) x) as [v| | | |] eqn:V; try discriminate.
  destruct v as [bits|]; [|discriminate]. injection P as <-.
  unfold forTest in T. apply next_done in T. destruct T as [w [R T]].
  pose proof (header_expr_agreement _ _ _ _ _ _ _ _ _ E V R) as <-.
  cbn [packedValue next] in T. destruct (nonzero bits); inversion T; auto.
Qed.

Lemma alignment_headers_avoids d xs context planned symbols :
  ContextAvoids symbols context ->
  (forall i, In i (headerSymbols xs) -> ~ In i symbols) ->
  contextHeaders d context xs = Some planned -> ContextAvoids symbols planned.
Proof.
  revert context. induction xs; intros context A N P; cbn in P.
  - injection P as <-. exact A.
  - destruct (contextHeader d context head) as [mid|] eqn:H; [|discriminate].
    eapply IHxs; [| |exact P].
    + eapply alignment_header_avoids; [exact A| |exact H].
      intros i I. apply N. cbn. rewrite I. now left.
    + intros i I. apply N. cbn. destruct (contextHeaderSymbol head); [now right|exact I].
Qed.

Lemma alignment_avoids_member xs ys : avoids xs ys = true ->
  forall i, In i xs -> ~ In i ys.
Proof.
  unfold avoids. rewrite negb_true_iff. intros A i I J.
  assert (E : existsb (fun i => existsb (sameSymbol i) ys) xs = true).
  { apply existsb_exists. exists i. split; [exact I|].
    apply existsb_exists. exists i. split; [exact J|].
    unfold sameSymbol. destruct (symbol_id_eq_dec i i); congruence. }
  congruence.
Qed.

Lemma alignment_body_frame d owner h loop context (env after : PartialEnv) bs ns :
  ContextAvoids (mutatedSymbols loop) context -> PartialContextExtends context env ->
  runStmtPartial d owner h loop env = Done (PFellThrough after, (bs, ns)) ->
  PartialContextExtends context after.
Proof.
  intros A E R k v H.
  destruct (run_stmt_partial_frame d owner h loop env after bs ns
    (slotSymbol k) R (A k v H) k eq_refl) as [FL FM].
  rewrite FL, FM. apply E, H.
Qed.

Lemma alignment_masked_tests d owner scope height stop steps loop fuel tests planned :
  WF d -> WFSeq d (InstanceOwner owner) scope (Some false) steps ->
  (forall i, In i (headerSymbols steps) -> ~ In i (mutatedSymbols loop)) ->
  ContextAvoids (mutatedSymbols loop) planned ->
  forContexts (footprintDesign d owner) fuel stop steps planned = Some tests ->
  forall n j (env : PartialEnv) k actual,
  PartialContextExtends planned env ->
  ForTestPrefix (forTest d owner (statementBody (runStmtPartial d owner height)) stop)
    (followedBy (runStmtPartial d owner height loop) (runSeq (runStmtPartial d owner height) steps))
    n j env k actual ->
  exists target, nth_error tests (N.to_nat (k-j)) = Some target /\
    PartialContextExtends target actual.
Proof.
  intros W F Disjoint. revert tests planned.
  induction fuel as [|fuel IH]; intros tests planned Avoid Plan n j env k actual Ext Prefix.
  all: destruct Prefix as [n j env|n j env start mid bs ns k target Test Body Prefix].
  - destruct (alignment_for_contexts_head _ _ _ _ _ _ Plan) as [tail ->].
    rewrite N.sub_diag. exists planned. auto.
  - cbn [forContexts] in Plan.
    destruct (contextStop _ planned stop) as [[|]|] eqn:Stop; try discriminate.
    destruct (alignment_stop_true _ _ _ _ _ _ _ _ _ Ext Stop Test) as [False _].
    discriminate.
  - destruct (alignment_for_contexts_head _ _ _ _ _ _ Plan) as [tail ->].
    rewrite N.sub_diag. exists planned. auto.
  - cbn [forContexts] in Plan.
    destruct (contextStop _ planned stop) as [[|]|] eqn:Stop; try discriminate.
    + destruct (progressingHeaders _ planned steps) as [next|] eqn:Step; [|discriminate].
      destruct (forContexts _ fuel stop steps next) as [tail|] eqn:Tail; [|discriminate].
      injection Plan as <-.
      destruct (alignment_stop_true _ _ _ _ _ _ _ _ _ Ext Stop Test) as [_ ->].
      destruct (alignment_followed_fallthrough _ _ _ _ _ _ Body)
        as [bodyEnd [bs1 [ns1 [bs2 [ns2 [Loop Steps]]]]]].
      assert (NextExt : PartialContextExtends next mid).
      { eapply headers_transfer; [exact W|exact F| | |exact Steps].
        - eapply alignment_body_frame; eauto.
        - now apply progressing_headers_context_headers. }
      assert (NextAvoid : ContextAvoids (mutatedSymbols loop) next).
      { eapply (alignment_headers_avoids (footprintDesign d owner) steps planned next); [exact Avoid|exact Disjoint|].
        now apply progressing_headers_context_headers. }
      destruct (IH tail next NextAvoid Tail _ _ _ _ _ NextExt Prefix)
        as [found [At ExtFound]].
      assert (Lower : (N.succ j <= k)%N).
      { clear -Prefix. induction Prefix; lia. }
      replace (N.to_nat (k-j)) with (S (N.to_nat (k-N.succ j))) by
        (rewrite <- N2Nat.inj_succ; f_equal; lia).
      exists found. exact (conj At ExtFound).
    + destruct (alignment_stop_true _ _ _ _ _ _ _ _ _ Ext Stop Test) as [False _].
      discriminate.
Qed.

Lemma alignment_contexts_active d fuel stop steps start tests index planned :
  forContexts d fuel stop steps start = Some tests ->
  nth_error tests index = Some planned ->
  contextStop d planned stop = Some true ->
  nth_error (firstn (Nat.pred (length tests)) tests) index = Some planned.
Proof.
  revert start tests index planned. induction fuel as [|fuel IH];
    intros start tests index planned P At Active;
    cbn [forContexts] in P;
    destruct (contextStop d start stop) as [[|]|] eqn:T; try discriminate.
  - injection P as <-. destruct index; cbn in At; [injection At as <-; congruence|destruct index; discriminate].
  - destruct (progressingHeaders d start steps) as [mid|] eqn:S; [|discriminate].
    destruct (forContexts d fuel stop steps mid) as [tail|] eqn:R; [|discriminate].
    injection P as <-. destruct (alignment_for_contexts_head _ _ _ _ _ _ R) as [rest ->].
    destruct index; cbn in At |- *; [exact At|].
    exact (IH mid (mid :: rest) index planned R At Active).
  - injection P as <-. destruct index; cbn in At; [injection At as <-; congruence|destruct index; discriminate].
Qed.

Theorem masked_for_test_alignment d owner scope ann loopScope init stop steps loop
    context (env : PartialEnv) start tests fuel height initial initBs initNs n k actual :
  WF d -> WFStmt d (InstanceOwner owner) scope (SFor ann loopScope init stop steps loop) ->
  PartialContextExtends context env ->
  avoids (headerSymbols init ++ headerSymbols steps) (mutatedSymbols loop) = true ->
  noEarlyReturn loop = true ->
  contextHeaders (footprintDesign d owner) (stableContext context loop) init = Some start ->
  forContexts (footprintDesign d owner) fuel stop steps start = Some tests ->
  runSeq (runStmtPartial d owner height) init env = Done (PFellThrough initial, (initBs, initNs)) ->
  ForTestPrefix (forTest d owner (statementBody (runStmtPartial d owner height)) stop)
    (followedBy (runStmtPartial d owner height loop) (runSeq (runStmtPartial d owner height) steps))
    n 0%N initial k actual ->
  exists planned, nth_error tests (N.to_nat k) = Some planned /\ PartialContextExtends planned actual.
Proof.
  intros W F E Avoid Return Init Plan Run Prefix.
  cbn [WFStmt] in F. destruct F as [_ [FI [_ [FS FL]]]].
  assert (Disjoint : forall i, In i (headerSymbols init ++ headerSymbols steps) ->
    ~ In i (mutatedSymbols loop)) by (apply alignment_avoids_member; exact Avoid).
  assert (StartAvoid : ContextAvoids (mutatedSymbols loop) start).
  { eapply alignment_headers_avoids; [apply alignment_stable_avoids| |exact Init].
    intros i I. apply Disjoint, in_or_app. now left. }
  assert (StartExt : PartialContextExtends start initial).
  { eapply headers_transfer; [exact W|exact FI| |exact Init|exact Run].
    eapply partial_context_extends_trans_env; [apply forget_symbols_weakens|exact E]. }
  destruct (alignment_masked_tests d owner loopScope height stop steps loop fuel tests start
    W FS ltac:(intros i I; apply Disjoint, in_or_app; now right)
    StartAvoid Plan n 0%N initial k actual StartExt Prefix) as [planned [At Ext]].
  rewrite N.sub_0_r in At. eauto.
Qed.

Lemma alignment_contexts_stop d fuel stop steps start tests :
  forContexts d fuel stop steps start = Some tests ->
  forall planned, In planned tests -> exists b, contextStop d planned stop = Some b.
Proof.
  revert start tests. induction fuel as [|fuel IH]; intros start tests P planned Member;
    cbn [forContexts] in P;
    destruct (contextStop d start stop) as [[|]|] eqn:T; try discriminate.
  - injection P as <-. destruct Member as [<-|[]]. eauto.
  - destruct (progressingHeaders d start steps) as [mid|]; [|discriminate].
    destruct (forContexts d fuel stop steps mid) as [tail|] eqn:R; [|discriminate].
    injection P as <-. destruct Member as [<-|Member]; [eauto|eapply IH; eauto].
  - injection P as <-. destruct Member as [<-|[]]. eauto.
Qed.

Theorem masked_for_iteration_alignment d owner scope ann loopScope init stop steps loop
    context (env : PartialEnv) start tests fuel height initial initBs initNs n k actual :
  WF d -> WFStmt d (InstanceOwner owner) scope (SFor ann loopScope init stop steps loop) ->
  PartialContextExtends context env ->
  avoids (headerSymbols init ++ headerSymbols steps) (mutatedSymbols loop) = true ->
  noEarlyReturn loop = true ->
  contextHeaders (footprintDesign d owner) (stableContext context loop) init = Some start ->
  forContexts (footprintDesign d owner) fuel stop steps start = Some tests ->
  runSeq (runStmtPartial d owner height) init env = Done (PFellThrough initial, (initBs, initNs)) ->
  ForIterationPrefix (forTest d owner (statementBody (runStmtPartial d owner height)) stop)
    (followedBy (runStmtPartial d owner height loop) (runSeq (runStmtPartial d owner height) steps))
    n 0%N initial k actual ->
  exists planned, nth_error (firstn (Nat.pred (length tests)) tests) (N.to_nat k) = Some planned /\
    PartialContextExtends planned actual.
Proof.
  intros W F E Avoid Return Init Plan Run Prefix.
  destruct (alignment_iteration_test _ _ _ _ _ _ _ Prefix) as [entry [Reached Test]].
  destruct (masked_for_test_alignment _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    W F E Avoid Return Init Plan Run Reached) as [planned [At Ext]].
  assert (Stop : exists b, contextStop (footprintDesign d owner) planned stop = Some b).
  { eapply alignment_contexts_stop; [exact Plan|]. eapply nth_error_In; exact At. }
  destruct Stop as [b Stop].
  destruct (alignment_stop_true _ _ _ _ _ _ _ _ _ Ext Stop Test) as [-> ->].
  exists planned. split; [eapply alignment_contexts_active; eauto|exact Ext].
Qed.
