From Stdlib Require Import List.
From Cyclith.Runtime.Core Require Export DesignIndex.
From Cyclith.Runtime.Cycle Require Export IndexedCycle.
From Cyclith.Runtime.Native Require Export NativeMTrs IndexedState.
Import ListNotations.

Definition checkedIndexedMTrs (I F : Type) `{StructuredState I} `{StructuredState F}
    (ix : DesignIndex) (rt : ConcreteCycleRuntime) (n h : nat)
    (inputs : succeeded (concreteInputs rt) = true)
    (outputs : succeeded (concreteOutputs rt) = true) : MTrs.
Proof.
  refine (checkedValue (@indexedMTrs_rep_n I F _ _ ix rt n h) _).
  unfold indexedMTrs_rep_n. rewrite (checkedValue_spec _ inputs), (checkedValue_spec _ outputs).
  reflexivity.
Defined.

Lemma checkedIndexedMTrs_eq (I F : Type) `{SI : StructuredState I} `{SF : StructuredState F}
    rt n h inputs outputs :
  SameMTrs (checkedIndexedMTrs I F (indexDesign (concrete_design rt)) rt n h inputs outputs)
           (checkedMTrs I F rt n h inputs outputs).
Proof.
  pose proof (@indexedMTrs_rep_n_eq I F SI SF rt n h) as E. cbv zeta in E.
  unfold checkedIndexedMTrs, checkedMTrs.
  match goal with |- SameMTrs (checkedValue ?a ?p) (checkedValue ?b ?q) =>
    rewrite (checkedValue_spec a p), (checkedValue_spec b q) in E end.
  exact E.
Qed.

Lemma sameMTrs_step a b : SameMTrs a b -> forall i s, mtrsStep a i s = mtrsStep b i s.
Proof. intros [_ [_ Fun]] i s. unfold mtrsStep. now rewrite Fun. Qed.

Lemma sameMTrs_run a b : SameMTrs a b -> forall xs s, mtrsRun a xs s = mtrsRun b xs s.
Proof.
  intro E. induction xs as [|i xs IH]; intro s; [reflexivity|].
  rewrite !mtrsRun_cons, (sameMTrs_step a b E). destruct (mtrsStep b i s).
  now rewrite IH.
Qed.
