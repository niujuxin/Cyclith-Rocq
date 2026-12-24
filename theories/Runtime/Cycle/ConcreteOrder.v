From Stdlib Require Import List.
From Cyclith Require Import IR.IR Check.Check.
From Cyclith.Runtime Require Import Comb.CombSettling Comb.ConcreteComb Comb.ExternalComb
  Comb.FlatOrder Comb.Publication Comb.RoundFrame Comb.StablePublication Comb.OutputPublication
  Cycle.DesignCertificate.

Section TypedIteration.
Context (d : TypedDesign) (valid : StaticValid d) (clocks : list SymbolId)
  (boxes : CombExternals) (etrs : EtrsState) (cut : CutMatches boxes etrs)
  (root : etrs (rootInstance d) = None) (init : Result HMap) (inputs initial : HMap)
  (cycle : CycleStateFit d clocks etrs inputs initial)
  (fit : TreeFitsEtrs d etrs (rootInstance d) initial).
Let rt := typedDesignRuntime d clocks boxes init.
Let fits := TreeFitsEtrs d etrs (rootInstance d).
Let emits := Emits d clocks boxes.
Let frame := fun a b => typed_round_frame d valid clocks boxes etrs cut root
  init inputs initial a b cycle.
Let born := fun a b p s v (_ : fits a) => barrier_born d clocks boxes init a b p s v.
Let publish := barrier_publishes d clocks boxes init (driver_root_publication_transport d clocks boxes).

Theorem typed_chain_increasing a r : chain rt initial a -> RoundStep rt a r ->
  Extends boxes a (round_state r).
Proof. exact (chain_increasing rt boxes initial fits emits fit frame born publish a r). Qed.

Theorem typed_chain_extends a : chain rt initial a -> Extends boxes initial a.
Proof.
  intro C. exact (proj1 (proj2 (chain_growing rt boxes initial fits emits fit
    frame born publish a C))).
Qed.

(* The comparison point need not be reachable or produced by any budget. *)
Theorem typed_chain_least a fixed : chain rt initial a -> Extends boxes initial fixed ->
  CompleteFixedPoint rt fixed -> Extends boxes a fixed.
Proof. exact (chain_least rt boxes initial fits emits fit frame born publish a fixed). Qed.

Theorem typed_round_monotone a b r t : chain rt initial a -> chain rt initial b ->
  Extends boxes a b -> RoundStep rt a r -> RoundStep rt b t ->
  Extends boxes (round_state r) (round_state t).
Proof.
  intros C D L R T.
  pose proof (typed_chain_increasing _ _ C R) as [A [S O]].
  pose proof (extends_trans _ _ _ _ L (typed_chain_increasing _ _ D T)) as [B [U P]].
  split.
  - intros path k v V. destruct (bindingAt a path k) as [u|] eqn:E.
    + specialize (A _ _ _ E). assert (u=v) by congruence. subst u. exact (B _ _ _ E).
    + eapply (publish a b _ path k v L).
      * exact (barrier_born d clocks boxes init a (round_state r) path k v
          (ex_intro _ r (conj R eq_refl)) E V).
      * now exists t.
  - split; [intro p; specialize (S p); specialize (U p); tauto|].
    intros p j x y Open J X Y. destruct (descend p a) as [z|] eqn:Z.
    + rewrite <- (O p j z x Open J Z X). exact (P p j z y Open J Z Y).
    + apply (proj1 (S p)) in Z. congruence.
Qed.
End TypedIteration.

Section Concrete.
Context (rt : ConcreteCycleRuntime) (i s : HMap).
Let d := concrete_design rt.
Let boxes := importedComb (concrete_imports rt).
Let comb := cycleComb rt i s.

Theorem concreteSettled_least t : CombSettled comb t ->
  exists a, concreteInitial rt i s = Done a /\ TreeFitsEtrs d (rtStates rt) (rootInstance d) t /\
    Extends boxes a t /\ CompleteFixedPoint comb t /\
    forall fixed, Extends boxes a fixed -> CompleteFixedPoint comb fixed -> Extends boxes t fixed.
Proof.
  intro C. pose proof (concreteSettled_fits _ _ _ _ C) as F.
  destruct C as [a [Start [[Chain FP] _]]].
  destruct (cycle_initial_frame rt i s a Start) as [Init [Root [Cycle Fit]]].
  exists a. split; [exact Init|]. split; [exact F|]. split.
  - exact (typed_chain_extends d (concrete_static_valid rt) _ boxes _
      (concrete_cut rt) Root _ _ _ Cycle Fit _ Chain).
  - split; [exact FP|]. intro fixed.
    exact (typed_chain_least d (concrete_static_valid rt) _ boxes _
      (concrete_cut rt) Root _ _ _ Cycle Fit _ fixed Chain).
Qed.
End Concrete.
