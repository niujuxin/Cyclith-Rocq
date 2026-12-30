From Stdlib Require Import List.
Require Import Cyclith.Activation.Exec.Operands.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Check.Access.
Import ListNotations.

Fixpoint wf_store_site d o scope s {struct s} :
  WFStmt d o scope s -> forall k l, In (Store k l) (sites s) ->
  exists shape, WFTarget d o l shape
with wf_seq_store_site d o scope header xs {struct xs} :
  WFSeq d o scope header xs -> forall k l, In (Store k l) (seqSites xs) ->
  exists shape, WFTarget d o l shape
with wf_arm_store_site d o scope arms {struct arms} :
  WFArms d o scope arms -> forall k l, In (Store k l) (armSites arms) ->
  exists shape, WFTarget d o l shape.
Proof.
  - destruct s as [a|a j name xs|a i init|a|a l op form cv|a q x yes no|
      a mode q x arms|a j init stop steps loop|a j x dims loop|a x loop|a x];
      cbn [WFStmt sites]; intros W k target I.
    + contradiction.
    + destruct W as [_ W]. exact (wf_seq_store_site d o j None xs W k target I).
    + destruct init; cbn [optSite] in I; [destruct I as [E|[]]; discriminate|contradiction].
    + destruct I as [E|[E|[]]]; [inversion E; subst|discriminate].
      destruct W as [_ [_ [shape [T _]]]]. eauto.
    + destruct I as [E|[E|[]]]; [inversion E; subst|discriminate].
      destruct W as [_ [_ [_ [_ A]]]].
      destruct A as [_ [_ [shape [T _]]]]. eauto.
    + destruct W as [_ [Y N]]. destruct I as [E|I]; [discriminate|].
      apply in_app_or in I. destruct I as [I|I].
      * eapply wf_store_site; eauto.
      * destruct no; [eapply wf_store_site; eauto|contradiction].
    + destruct I as [E|I]; [discriminate|]. destruct W as [_ W].
      exact (wf_arm_store_site d o scope arms W k target I).
    + destruct W as [_ [A [_ [B C]]]].
      apply in_app_or in I. destruct I as [I|I].
      * exact (wf_seq_store_site d o j (Some true) init A k target I).
      * apply in_app_or in I. destruct I as [I|I].
        -- destruct stop; cbn [optSite] in I; [destruct I as [E|[]]; discriminate|contradiction].
        -- apply in_app_or in I. destruct I as [I|I].
           ++ exact (wf_seq_store_site d o j (Some false) steps B k target I).
           ++ exact (wf_store_site d o j loop C k target I).
    + destruct I as [E|I]; [discriminate|]. destruct W as [_ [_ [_ [_ W]]]].
      exact (wf_store_site d o j loop W k target I).
    + destruct I as [E|I]; [discriminate|]. destruct W as [_ W].
      exact (wf_store_site d o scope loop W k target I).
    + destruct x; cbn [optSite] in I; [destruct I as [E|[]]; discriminate|contradiction].
  - destruct xs; cbn [WFSeq seqSites]; intros W k l I; [contradiction|].
    destruct W as [_ [A B]]. apply in_app_or in I.
    destruct I; [eapply wf_store_site|eapply wf_seq_store_site]; eauto.
  - destruct arms as [|a labels s rest|a s rest]; cbn [WFArms armSites];
      intros W k l I; [contradiction| |].
    + apply in_app_or in I. destruct I as [I|I].
      * apply in_flat_map in I. destruct I as [label [_ I]]. destruct label; cbn in I;
          [destruct I as [E|[]]; discriminate|contradiction].
      * apply in_app_or in I. destruct W as [A B].
        destruct I; [eapply wf_store_site|eapply wf_arm_store_site]; eauto.
    + apply in_app_or in I. destruct W as [A B].
      destruct I; [eapply wf_store_site|eapply wf_arm_store_site]; eauto.
Qed.

Fixpoint wf_procedural_site d o scope s {struct s} :
  WFStmt d o scope s -> forall k l, In (Store k l) (sites s) ->
  Forall (fun i => HasRow (symbol_table d) i (Procedural k)) (destinations l)
with wf_seq_procedural_site d o scope header xs {struct xs} :
  WFSeq d o scope header xs -> forall k l, In (Store k l) (seqSites xs) ->
  Forall (fun i => HasRow (symbol_table d) i (Procedural k)) (destinations l)
with wf_arm_procedural_site d o scope arms {struct arms} :
  WFArms d o scope arms -> forall k l, In (Store k l) (armSites arms) ->
  Forall (fun i => HasRow (symbol_table d) i (Procedural k)) (destinations l).
Proof.
  - destruct s as [a|a j name xs|a i init|a|a l op form cv|a q x yes no|
      a mode q x arms|a j init stop steps loop|a j x dims loop|a x loop|a x];
      cbn [WFStmt sites]; intros W k target I.
    + contradiction.
    + destruct W as [_ W]. exact (wf_seq_procedural_site d o j None xs W k target I).
    + destruct init; cbn [optSite] in I; [destruct I as [E|[]]; discriminate|contradiction].
    + destruct I as [E|[E|[]]]; [inversion E; subst|discriminate].
      exact (proj1 (proj2 W)).
    + destruct I as [E|[E|[]]]; [inversion E; subst|discriminate].
      destruct W as [_ [_ [_ [_ A]]]]. exact (proj1 (proj2 A)).
    + destruct W as [_ [Y N]]. destruct I as [E|I]; [discriminate|].
      apply in_app_or in I. destruct I as [I|I].
      * eapply wf_procedural_site; eauto.
      * destruct no; [eapply wf_procedural_site; eauto|contradiction].
    + destruct I as [E|I]; [discriminate|]. destruct W as [_ W].
      exact (wf_arm_procedural_site d o scope arms W k target I).
    + destruct W as [_ [A [_ [B C]]]].
      apply in_app_or in I. destruct I as [I|I].
      * exact (wf_seq_procedural_site d o j (Some true) init A k target I).
      * apply in_app_or in I. destruct I as [I|I].
        -- destruct stop; cbn [optSite] in I; [destruct I as [E|[]]; discriminate|contradiction].
        -- apply in_app_or in I. destruct I as [I|I].
           ++ exact (wf_seq_procedural_site d o j (Some false) steps B k target I).
           ++ exact (wf_procedural_site d o j loop C k target I).
    + destruct I as [E|I]; [discriminate|]. destruct W as [_ [_ [_ [_ W]]]].
      exact (wf_procedural_site d o j loop W k target I).
    + destruct I as [E|I]; [discriminate|]. destruct W as [_ W].
      exact (wf_procedural_site d o scope loop W k target I).
    + destruct x; cbn [optSite] in I; [destruct I as [E|[]]; discriminate|contradiction].
  - destruct xs; cbn [WFSeq seqSites]; intros W k l I; [contradiction|].
    destruct W as [_ [A B]]. apply in_app_or in I.
    destruct I; [eapply wf_procedural_site|eapply wf_seq_procedural_site]; eauto.
  - destruct arms as [|a labels s rest|a s rest]; cbn [WFArms armSites];
      intros W k l I; [contradiction| |].
    + apply in_app_or in I. destruct I as [I|I].
      * apply in_flat_map in I. destruct I as [label [_ I]]. destruct label; cbn in I;
          [destruct I as [E|[]]; discriminate|contradiction].
      * apply in_app_or in I. destruct W as [A B].
        destruct I; [eapply wf_procedural_site|eapply wf_arm_procedural_site]; eauto.
    + apply in_app_or in I. destruct W as [A B].
      destruct I; [eapply wf_procedural_site|eapply wf_arm_procedural_site]; eauto.
Qed.

(* Membership in a contextual footprint needs a context witness. Syntactic
   membership alone is insufficient: a zero-trip loop retains its sites but
   contributes no contexts for its body. *)
Lemma trace_context_site_origin d p site contexts :
  In (site, contexts) (processContextSites d p) ->
  In site (sites (process_body p)).
Proof.
  intro I. rewrite <- (processContextSites_syntax d p).
  unfold forgetContexts. apply in_map_iff.
  exists (site, contexts). split; [reflexivity|exact I].
Qed.

Lemma body_writes_context_site d p blockingOnly k l contexts ctx span :
  In (Store k l, contexts) (processContextSites d p) ->
  In ctx contexts ->
  (blockingOnly = true -> k = Blocking) ->
  In span (writesIn (footprintDesign d (process_owner p)) ctx l) ->
  In span (bodyWrites d blockingOnly p).
Proof.
  intros S C K I. unfold bodyWrites. apply in_flat_map.
  exists (Store k l, contexts). split; [exact S|].
  apply in_flat_map. exists ctx. split; [exact C|].
  destruct k; cbn [fst contextSiteWrites]; [exact I|].
  destruct blockingOnly; [specialize (K eq_refl); discriminate|exact I].
Qed.

Lemma body_reads_context_site d p site contexts ctx span :
  In (site, contexts) (processContextSites d p) ->
  In ctx contexts ->
  In span (contextSiteReads (footprintDesign d (process_owner p)) site ctx) ->
  In span (bodyReads d p).
Proof.
  intros S C I. unfold bodyReads. apply in_flat_map.
  exists (site, contexts). split; [exact S|].
  apply in_flat_map. exists ctx. split; assumption.
Qed.

Lemma body_reads_context_observe d p x contexts ctx span :
  In (Observe x, contexts) (processContextSites d p) ->
  In ctx contexts ->
  In span (readsIn (footprintDesign d (process_owner p)) ctx x) ->
  In span (bodyReads d p).
Proof.
  intros S C I. eapply body_reads_context_site; [exact S|exact C|exact I].
Qed.

Lemma body_reads_context_indices d p k l contexts ctx span :
  In (Store k l, contexts) (processContextSites d p) ->
  In ctx contexts ->
  In span (indicesIn (footprintDesign d (process_owner p)) ctx l) ->
  In span (bodyReads d p).
Proof.
  intros S C I. eapply body_reads_context_site; [exact S|exact C|exact I].
Qed.
