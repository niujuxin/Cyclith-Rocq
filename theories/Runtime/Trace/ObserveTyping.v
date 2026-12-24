Require Import Cyclith.Check.Access.
Require Import Cyclith.Check.Core.Stmt.
Import ListNotations.

(* Arm bodies are checked by WFArms, but their observed value labels are
   checked separately by WFCaseHead. Keep both premises during recursion. *)
Lemma wf_value_label_observe d mode p ls x :
  Forall (WFLabel d mode p) ls ->
  In (Observe x) (flat_map (fun l => match l with
    | ValueLabel e => [Observe e] | _ => [] end) ls) ->
  exists l, WFExpr d x l.
Proof.
  intros H M. apply in_flat_map in M. destruct M as [label [M E]].
  rewrite Forall_forall in H. specialize (H label M).
  destruct label as [e|mask]; cbn in E; [|contradiction].
  destruct E as [E|E]; [inversion E; subst e|contradiction].
  destruct mode; cbn [WFLabel] in H; [|contradiction].
  destruct H as [q [H _]]. exists (Packed q). exact H.
Qed.

Section ObserveTyping.
Context (d : TypedDesign) (owner : InstanceId).

Fixpoint wf_observe_site k s x {struct s} :
  WFStmt d (InstanceOwner owner) k s ->
  In (Observe x) (sites s) -> exists l, WFExpr d x l
with wf_observe_seq k h ss x {struct ss} :
  WFSeq d (InstanceOwner owner) k h ss ->
  In (Observe x) (seqSites ss) -> exists l, WFExpr d x l
with wf_observe_arms k arms mode p x {struct arms} :
  WFArms d (InstanceOwner owner) k arms ->
  WFLabels d mode p arms ->
  In (Observe x) (armSites arms) -> exists l, WFExpr d x l.
Proof.
  - destruct s as [a|a j name ss|a i init|a|a l op form cv|
      a q e yes no|a mode q e arms|a j init stop steps body|
      a j e dims body|a e body|a value]; cbn [WFStmt sites].
    + intros _ M. contradiction.
    + intros [_ W] M. eapply wf_observe_seq; eassumption.
    + unfold LocalDecl, HasRow. destruct init as [e|];
        cbn [optSite]; intros W M; [|contradiction].
      destruct M as [M|M]; [inversion M; subst e|contradiction].
      destruct W as [sym [_ [_ [_ [_ [_ [_ [_ T]]]]]]]]. exact T.
    + intros [_ [_ [l [_ W]]]] M.
      destruct M as [M|[M|M]]; try discriminate; try contradiction.
      inversion M; subst. now exists l.
    + intros [_ [_ [_ [[p W] _]]]] M.
      destruct M as [M|[M|M]]; try discriminate; try contradiction.
      inversion M; subst. now exists (Packed p).
    + intros [[p W] [Y N]] [M|M].
      * inversion M; subst. now exists (Packed p).
      * apply in_app_iff in M. destruct M as [M|M].
        -- eapply wf_observe_site; eassumption.
        -- destruct no as [z|]; [eapply wf_observe_site; eassumption|contradiction].
    + intros [[_ [_ [p [W L]]]] A] [M|M].
      * inversion M; subst. now exists (Packed p).
      * eapply wf_observe_arms; eassumption.
    + intros [_ [I [C [S B]]]] M.
      change (In (Observe x) (seqSites init ++ (optSite stop ++ (seqSites steps ++ sites body)))) in M.
      apply in_app_iff in M. destruct M as [M|M].
      * exact (wf_observe_seq j (Some true) init x I M).
      * apply in_app_iff in M. destruct M as [M|M].
        -- destruct stop as [e|]; cbn [optSite] in M; [|contradiction].
           destruct M as [M|M]; [inversion M; subst e|contradiction].
           destruct C as [p W]. now exists (Packed p).
        -- apply in_app_iff in M. destruct M as [M|M].
           ++ eapply wf_observe_seq; eassumption.
           ++ eapply wf_observe_site; eassumption.
    + intros [_ [W [_ [_ B]]]] [M|M].
      * inversion M; subst. exact W.
      * eapply wf_observe_site; eassumption.
    + intros [[p W] B] [M|M].
      * inversion M; subst. now exists (Packed p).
      * eapply wf_observe_site; eassumption.
    + cbn [ReturnOK]. contradiction.
  - destruct ss as [|s rest]; cbn [WFSeq seqSites].
    + intros _ M. contradiction.
    + intros [_ [S R]] M. apply in_app_iff in M. destruct M as [M|M].
      * eapply wf_observe_site; eassumption.
      * eapply wf_observe_seq; eassumption.
  - destruct arms as [|a ls s rest|a s rest]; cbn [WFArms WFLabels armSites].
    + intros _ _ M. contradiction.
    + intros [S R] [L T] M. apply in_app_iff in M. destruct M as [M|M].
      * eapply wf_value_label_observe; eassumption.
      * apply in_app_iff in M. destruct M as [M|M].
        -- eapply wf_observe_site; eassumption.
        -- eapply wf_observe_arms; eassumption.
    + intros [S R] T M. apply in_app_iff in M. destruct M as [M|M].
      * eapply wf_observe_site; eassumption.
      * eapply wf_observe_arms; eassumption.
Qed.
End ObserveTyping.
