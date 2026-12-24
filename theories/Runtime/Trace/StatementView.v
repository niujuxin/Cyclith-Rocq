Require Import Cyclith.Check.Access.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap Cyclith.Activation.Exec.Operands Cyclith.Activation.Exec.Operators Cyclith.Activation.Exec.Eval Cyclith.Activation.Exec.Address Cyclith.Activation.Exec.Deposit Cyclith.Activation.Exec.Assignment Cyclith.Activation.Exec.Control Cyclith.Activation.Exec.Statement.
Require Import Cyclith.Activation.Spec.Control.
Require Import Cyclith.Activation.Spec.Eval Cyclith.Activation.Spec.Statement.
Require Import Cyclith.Activation.Spec.Operands.
Require Import Cyclith.Activation.Spec.Operators.
Require Import Cyclith.Activation.Proofs.Address Cyclith.Activation.Proofs.Assignment.
Require Import Cyclith.Activation.Proofs.Statement.
Import ListNotations.

(* Errors are related only to the very same error constructor. *)
Definition ViewResult {A B} (P : A -> B -> Prop) (x : Result A) (y : Result B) : Prop :=
  match x,y with
  | Done a,Done b => P a b
  | Missing,Missing | Exhausted,Exhausted | Unsafe,Unsafe | Invalid,Invalid => True
  | _,_ => False end.
Definition ViewExit (R : Env -> Env -> Prop) (x y : Exit) : Prop :=
  match x,y with
  | Returned a,Returned b => a = b
  | FellThrough e,FellThrough f => R e f
  | _,_ => False end.
Definition ViewOutput R (x y : Exit * Writes) :=
  ViewExit R (fst x) (fst y) /\ snd x = snd y.
Definition ViewCommand R (a b : Command) := forall e f, R e f ->
  ViewResult (ViewOutput R) (a e) (b f).

Lemma view_next {A B C D} (P : A -> B -> Prop) (Q : C -> D -> Prop)
  x y (a : A -> Result C) (b : B -> Result D) :
  ViewResult P x y -> (forall u v, P u v -> ViewResult Q (a u) (b v)) ->
  ViewResult Q (next x a) (next y b).
Proof. destruct x,y; cbn [ViewResult next]; intuition. Qed.
Lemma view_same {A} (x : Result A) : ViewResult eq x x.
Proof. destruct x; cbn [ViewResult]; auto. Qed.
Lemma view_skip R : ViewCommand R skip skip.
Proof. intros e f E. exact (conj E eq_refl). Qed.
Lemma view_then R a b c g : ViewCommand R a c -> ViewCommand R b g ->
  ViewCommand R (followedBy a b) (followedBy c g).
Proof.
  intros A B e f E. unfold followedBy. eapply view_next; [apply A; exact E|].
  intros [[v|mid] ws] [[u|other] rest] [F W]; cbn [fst snd ViewExit] in *;
    try contradiction; subst rest.
  - subst u. split; reflexivity.
  - eapply view_next; [apply B; exact F|].
    intros [x xs] [y ys] [X Y]. cbn [fst snd] in *. subst ys. split; auto.
Qed.
Definition ViewProbe R (a b : Probe) := forall j e f, R e f ->
  ViewResult (fun x y => match x,y with
    | None,None => True | Some u,Some v => R u v | _,_ => False end) (a j e) (b j f).
Lemma view_loop R a b test other n j : ViewProbe R test other -> ViewCommand R a b ->
  ViewCommand R (iterate test a n j) (iterate other b n j).
Proof.
  intros T A. revert j. induction n as [|n IH]; intros j e f E; cbn [iterate];
    eapply view_next; try (apply T; exact E).
  all: intros [u|] [v|] F; try contradiction.
  - exact I.
  - apply view_skip; exact E.
  - apply view_then; auto.
  - apply view_skip; exact E.
Qed.

Section StatementView.
Context (d : TypedDesign) (owner : InstanceId) (allowed : list Site)
  (R : Env -> Env -> Prop).
Context (observe_view : forall x, In (Observe x) allowed -> forall h e f, R e f ->
  runExpr d owner (statementBody (runStmt d owner h)) e x =
  runExpr d owner (statementBody (runStmt d owner h)) f x).
Context (target_view : forall kind l, In (Store kind l) allowed -> forall layout,
  WFTarget d (InstanceOwner owner) l layout -> forall h e f, R e f ->
  resolveTarget d owner (statementBody (runStmt d owner h)) e l =
  resolveTarget d owner (statementBody (runStmt d owner h)) f l).
Context (bind_view : forall e f i v, R e f -> R (bind e (LocalSlot i) v) (bind f (LocalSlot i) v)).
Context (forget_view : forall e f i, R e f -> R (forgetLocal e i) (forgetLocal f i)).
Context (store_view : forall l layout, In (Store Blocking l) allowed -> WFTarget d (InstanceOwner owner) l layout ->
  forall h e f addr v, R e f ->
  resolveTarget d owner (statementBody (runStmt d owner h)) e l = Done addr ->
  ViewResult R (store e addr v) (store f addr v)).

Definition StatementSites s := incl (sites s) allowed.
Definition StatementReady s := (exists k, WFStmt d (InstanceOwner owner) k s) /\ StatementSites s.

Lemma view_visit dims j e f : R e f ->
  match visit d dims j e,visit d dims j f with
  | Some u,Some v => R u v | None,None => True | _,_ => False end.
Proof.
  revert j e f. induction dims as [|dim tail IH]; intros j e f E; cbn [visit]; auto.
  destruct (iterator_symbol dim) as [i|]; [|apply IH; exact E].
  destruct (table_lookup _ _ _) as [s|]; [|exact I].
  destruct (packedAtb _ _) as [p|]; [|exact I]. apply IH,bind_view,E.
Qed.

Section Height.
Context (h : nat).
Local Abbreviation run := (statementBody (runStmt d owner h)).
Lemma view_each dims : ViewProbe R (eachTest d dims) (eachTest d dims).
Proof.
  intros j e f E. unfold eachTest. destruct (N.ltb _ _); [|exact I].
  pose proof (view_visit dims j e f E) as V.
  destruct (visit d dims j e), (visit d dims j f); cbn [require next ViewResult] in *; auto.
Qed.
Lemma view_for stop : incl (optSite stop) allowed ->
  ViewProbe R (forTest d owner run stop) (forTest d owner run stop).
Proof.
  intros S j e f E. destruct stop as [x|]; cbn [forTest]; [|exact E].
  rewrite (observe_view x (S _ (or_introl eq_refl)) h e f E).
  destruct (runExpr _ _ _ f x) as [v| | | |]; cbn [next ViewResult]; auto.
  destruct (packedValue v) as [a| | | |]; cbn [next ViewResult]; auto.
  destruct (nonzero a); cbn [ViewResult]; auto.
Qed.
Lemma view_repeat count : ViewProbe R (repeatTest count) (repeatTest count).
Proof. intros j e f E. unfold repeatTest. destruct (N.ltb _ _); cbn [ViewResult]; auto. Qed.

Definition TestSites t := match t with
  | Guard x => [Observe x]
  | Labels ls => flat_map (fun l => match l with ValueLabel x => [Observe x] | _ => [] end) (items ls) end.
Definition ChoiceReady (cs : Choices) :=
  Forall (fun ts => incl (TestSites (fst ts)) allowed /\ StatementReady (snd ts)) (fst cs) /\
  match snd cs with None => True | Some s => StatementReady s end.

Lemma view_test e f sel t : R e f -> incl (TestSites t) allowed ->
  runTest d owner run e sel t = runTest d owner run f sel t.
Proof.
  intros E S. destruct t as [x|ls], sel as [[mode a]|]; cbn [runTest]; try reflexivity.
  - rewrite (observe_view x (S _ (or_introl eq_refl)) h e f E). reflexivity.
  - cbn [TestSites] in S. revert S. generalize (items ls). intros labels S.
    induction labels as [|l tail IH]; cbn [runItem]; [reflexivity|].
    assert (L : runLabel d owner run e mode a l = runLabel d owner run f mode a l).
    { destruct l as [x|mask],mode; cbn [runLabel]; try reflexivity.
      rewrite (observe_view x (S _ (or_introl eq_refl)) h e f E).
      reflexivity. }
    rewrite L,IH; [reflexivity|]. intros x X. apply S. apply in_or_app. now right.
Qed.

Lemma view_choose e f sel q xs fallback found : R e f ->
  Forall (fun ts => incl (TestSites (fst ts)) allowed /\ StatementReady (snd ts)) xs ->
  choose d owner run e sel q xs fallback found = choose d owner run f sel q xs fallback found.
Proof.
  intros E W. revert found. induction W as [|[t s] tail [T S] W IH]; intro found; cbn [choose]; [reflexivity|].
  rewrite (view_test e f sel t E T). now rewrite !IH.
Qed.
Lemma choose_ready e sel q xs fallback found s :
  Forall (fun ts => incl (TestSites (fst ts)) allowed /\ StatementReady (snd ts)) xs ->
  (match fallback with None => True | Some t => StatementReady t end) ->
  (match found with None => True | Some t => StatementReady t end) ->
  choose d owner run e sel q xs fallback found = Done (Some s) -> StatementReady s.
Proof.
  intro W. revert found. induction W as [|[t body] tail [T S] W IH]; intros found F G;
    cbn [choose].
  - destruct found,fallback; try (intros [= <-]; assumption).
    destruct (totalChoice q); discriminate.
  - destruct (runTest _ _ _ _ _ _) as [hit| | | |]; cbn [next]; try discriminate.
    destruct hit; [destruct (exclusive q); [destruct found; [discriminate|apply IH; auto]|intros [= <-]; exact S]|].
    apply IH; auto.
Qed.

Context (step : Executor) (step_view : forall s, StatementReady s -> ViewCommand R (step s) (step s)).
Lemma view_seq xs k header : WFSeq d (InstanceOwner owner) k header xs -> incl (seqSites xs) allowed ->
  ViewCommand R (runSeq step xs) (runSeq step xs).
Proof.
  induction xs as [|s tail IH]; cbn [WFSeq seqSites runSeq]; intros W S; [apply view_skip|].
  destruct W as [_ [W T]]. apply view_then.
  - apply step_view. split; [now exists k|]. intros x X. apply S,in_or_app. now left.
  - apply IH; auto. intros x X. apply S,in_or_app. now right.
Qed.
Lemma view_branch sel q cs : ChoiceReady cs ->
  ViewCommand R (branch d owner run step sel q cs) (branch d owner run step sel q cs).
Proof.
  intros [W F] e f E. unfold branch. rewrite (view_choose e f sel q _ _ _ E W).
  destruct (choose d owner run f sel q (fst cs) (snd cs) None) as [[s|]| | | |] eqn:C;
    cbn [next ViewResult]; try exact I.
  - apply step_view; [|exact E]. exact (choose_ready f sel q (fst cs) (snd cs) None s W F I C).
  - apply view_skip,E.
Qed.

Lemma ready_alternatives s : StatementReady s -> ChoiceReady (alternatives s).
Proof.
  revert s. fix IH 1. intros s Ready.
  destruct s as [a|a j name xs|a i init|a|a l op form cv|a q x yes no|
    a mode q x arms|a j init stop steps body|a j x dims body|a x body|a x];
    try solve [split; [constructor|exact Ready]].
  destruct q; try solve [split; [constructor|exact Ready]].
  destruct Ready as [[k [X [Y N]]] S].
  assert (YS : StatementReady yes).
  { split; [now exists k|]. intros t T. apply S. cbn [sites]. right. apply in_or_app. now left. }
  assert (XS : incl [Observe x] allowed).
  { intros t [<-|[]]. apply S. now left. }
  destruct no as [z|].
  - assert (ZS : StatementReady z).
    { split; [now exists k|]. intros t T. apply S. right. apply in_or_app. now right. }
    destruct (IH z ZS) as [A B]. split; [constructor; [split; assumption|exact A]|exact B].
  - split; [constructor; [split; assumption|constructor]|exact I].
Qed.
Lemma ready_branches k x yes no : WFStmt d (InstanceOwner owner) k yes ->
  (match no with None => True | Some z => WFStmt d (InstanceOwner owner) k z end) ->
  incl (Observe x :: (sites yes ++ match no with None => [] | Some z => sites z end)) allowed ->
  ChoiceReady (branches x yes no).
Proof.
  intros Y N S. assert (YS : StatementReady yes).
  { split; [now exists k|]. intros t T. apply S. right. apply in_or_app. now left. }
  assert (XS : incl [Observe x] allowed) by (intros t [<-|[]]; apply S; now left).
  destruct no as [z|]; [|split; [constructor; [split; assumption|constructor]|exact I]].
  assert (ZS : StatementReady z).
  { split; [now exists k|]. intros t T. apply S. right. apply in_or_app. now right. }
  destruct (ready_alternatives z ZS) as [A B]. split; [constructor; [split; assumption|exact A]|exact B].
Qed.
Lemma ready_cases k arms : WFArms d (InstanceOwner owner) k arms -> incl (armSites arms) allowed ->
  ChoiceReady (cases arms).
Proof.
  induction arms as [|a ls s tail IH|a s tail IH]; cbn [WFArms armSites cases]; intros W S.
  - split; [constructor|exact I].
  - destruct W as [W T].
    assert (SS : StatementReady s).
    { split; [now exists k|]. intros t U. apply S,in_or_app. right. apply in_or_app. now left. }
    destruct (IH T ltac:(intros t U; apply S,in_or_app; right; apply in_or_app; now right)) as [A B].
    split; [constructor; [split; [|exact SS]|exact A]|exact B].
    intros t U. apply S,in_or_app. now left.
  - destruct W as [W T].
    destruct (IH T ltac:(intros t U; apply S,in_or_app; now right)) as [A B].
    split; [exact A|]. split; [now exists k|]. intros t U. apply S,in_or_app. now left.
Qed.

Lemma view_issue s kind l layout :
  (match s with
   | SAssign a => kind = assignment_kind a /\ l = assignment_target a /\ RhsForm a
   | SIncDec _ target _ _ _ => kind = Blocking /\ l = target
   | _ => False end) ->
  WFTarget d (InstanceOwner owner) l layout -> StatementSites s ->
  ViewCommand R (fun e => issueWrite d owner run e s kind) (fun e => issueWrite d owner run e s kind).
Proof.
  intros Form W S e f E.
  assert (Site : In (Store kind l) allowed).
  { apply S. destruct s; try contradiction; cbn [sites].
    - destruct Form as [-> [-> _]]. now left.
    - destruct Form as [-> ->]. now left. }
  pose proof (target_view kind l Site layout W h e f E) as T.
  assert (C : captureWrite d owner run e s = captureWrite d owner run f s).
  { destruct s as [a|a j name xs|a i init|a|a target op form cv|a q x yes no|
      a mode q x arms|a j init stop steps body|a j x dims body|a x body|a x];
      try contradiction; cbn [captureWrite].
    - destruct Form as [-> [-> Form]]. rewrite <- T.
      destruct (resolveTarget d owner run e (assignment_target a)) as [addr| | | |] eqn:A;
        cbn [next]; try reflexivity.
      rewrite (rhs_observation d owner run e a addr Form A).
      rewrite (rhs_observation d owner run f a addr Form ltac:(symmetry; exact T)).
      rewrite (observe_view (rhsView a) (S _ (or_intror (or_introl eq_refl))) h e f E). reflexivity.
    - destruct Form as [-> ->]. rewrite <- T.
      destruct (resolveTarget d owner run e target) as [addr| | | |] eqn:A;
        cbn [next]; try reflexivity.
      unfold runUpdate. rewrite (target_observation d owner run e target addr A).
      rewrite (target_observation d owner run f target addr ltac:(symmetry; exact T)).
      rewrite (observe_view (targetView target) (S _ (or_intror (or_introl eq_refl))) h e f E). reflexivity. }
  unfold issueWrite. rewrite <- C.
  destruct (captureWrite d owner run e s) as [[addr v]| | | |] eqn:A;
    cbn [next ViewResult fst snd]; try exact I.
  destruct kind; [|split; auto].
  assert (Resolved : resolveTarget d owner run e l = Done addr).
  { destruct s; try contradiction; cbn [captureWrite] in A.
    - destruct Form as [_ [-> _]]. destruct (resolveTarget _ _ _ _ _) eqn:B; try discriminate.
      cbn [next] in A. destruct (runRhs d owner run e a (assignment_rhs assignment)); inversion A; subst; reflexivity.
    - destruct Form as [_ ->]. destruct (resolveTarget _ _ _ _ _) eqn:B; try discriminate.
      cbn [next] in A. match type of A with context [runUpdate e a ?op] => destruct (runUpdate e a op) end;
        inversion A; subst; reflexivity. }
  eapply view_next; [exact (store_view l layout Site W h e f addr v E Resolved)|].
  intros u v' F. split; auto.
Qed.

Lemma view_execute n s : StatementReady s ->
  ViewCommand R (execute d owner run step n s) (execute d owner run step n s).
Proof.
  intros [[k W] S].
  destruct s as [a|a j name xs|a i init|a|a l op form cv|a q x yes no|
    a mode q x arms|a j init stop steps body|a j x dims body|a x body|a value];
    cbn [WFStmt] in W; unfold execute.
  - apply view_skip.
  - apply (view_seq xs j None); [exact (proj2 W)|exact S].
  - intros e f E. unfold declareLocal.
    destruct (table_lookup symbol_id_eq_dec i (symbol_table d)) as [decl|]; cbn [require next ViewResult]; try exact I.
    pose proof (forget_view e f i E) as F.
    destruct (symbol_lifetime decl),init as [x|]; cbn [next ViewResult]; try exact I.
    + apply view_skip,E.
    + rewrite (observe_view x (S _ (or_introl eq_refl)) h _ _ F).
      destruct (runExpr d owner run (forgetLocal f i) x); cbn [next ViewResult]; try exact I.
      apply view_skip,bind_view,F.
    + apply view_skip,F.
  - destruct W as [Form [_ [layout [Target Expr]]]].
    destruct (rhsFormb a); [|intros e f E; exact I].
    eapply view_issue; [repeat split; try reflexivity; exact Form|exact Target|exact S].
  - destruct W as [_ [_ [_ [_ [Form [_ [layout [Target Expr]]]]]]]].
    eapply view_issue; [split; reflexivity|exact Target|exact S].
  - destruct W as [X [Y N]]. apply view_branch. eapply ready_branches; eauto.
  - intros e f E. rewrite (observe_view x (S _ (or_introl eq_refl)) h e f E).
    destruct (runExpr d owner run f x) as [v| | | |]; cbn [next ViewResult]; try exact I.
    destruct (packedValue v); cbn [next ViewResult]; try exact I.
    apply view_branch; [|exact E]. eapply ready_cases; [exact (proj2 W)|].
    intros t T. apply S. now right.
  - destruct W as [J [Init [Stop [Steps Body]]]].
    assert (SI : incl (seqSites init) allowed).
    { intros t T. apply S,in_or_app. now left. }
    assert (SO : incl (optSite stop) allowed).
    { intros t T. apply S,in_or_app. right. apply in_or_app. now left. }
    assert (ST : incl (seqSites steps) allowed).
    { intros t T. apply S,in_or_app. right. apply in_or_app. right. apply in_or_app. now left. }
    assert (SB : StatementReady body).
    { split; [now exists j|]. intros t T. apply S,in_or_app. right. apply in_or_app. right. apply in_or_app. now right. }
    apply view_then; [eapply view_seq; eauto|]. apply view_loop; [apply view_for,SO|].
    apply view_then; [apply step_view,SB|eapply view_seq; eauto].
  - apply view_loop; [apply view_each|]. apply step_view. split.
    + exists j. tauto.
    + intros t T. apply S. now right.
  - intros e f E. rewrite (observe_view x (S _ (or_introl eq_refl)) h e f E).
    destruct (runExpr d owner run f x) as [v| | | |]; cbn [next ViewResult]; try exact I.
    destruct (asIndex d (exprType x) v); cbn [next ViewResult]; try exact I.
    apply view_loop; [apply view_repeat| |exact E]. apply step_view. split.
    + exists k. exact (proj2 W).
    + intros t T. apply S. now right.
  - intros e f E. destruct value as [x|]; [|exact I].
    rewrite (observe_view x (S _ (or_introl eq_refl)) h e f E).
    destruct (runExpr d owner run f x); cbn [next ViewResult]; try exact I.
    split; reflexivity.
Qed.
End Height.

Theorem statement_view h s k e f : WFStmt d (InstanceOwner owner) k s ->
  incl (sites s) allowed -> R e f ->
  ViewResult (ViewOutput R) (runStmt d owner h s e) (runStmt d owner h s f).
Proof.
  revert s k e f. induction h as [|h IH]; intros s k e f W S E; [exact I|].
  cbn [runStmt]. apply view_execute; [|split; [now exists k|exact S]|exact E].
  intros t [[j T] A] u v F. exact (IH t j u v T A F).
Qed.
End StatementView.
