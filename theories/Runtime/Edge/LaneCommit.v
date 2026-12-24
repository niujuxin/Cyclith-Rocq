From Stdlib Require Import List Lia Bool RelationClasses.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap Cyclith.Activation.Exec.Operands Cyclith.Activation.Exec.Address Cyclith.Activation.Exec.Deposit Cyclith.Activation.Exec.Statement.
Require Import Cyclith.Activation.Spec.Storage Cyclith.Activation.Spec.Address Cyclith.Activation.Spec.Deposit Cyclith.Activation.Spec.Statement.
Require Import Cyclith.Activation.Proofs.StorageLaws Cyclith.Activation.Proofs.Operands.
Require Import Cyclith.Activation.Proofs.Address.
Require Import Cyclith.Activation.Proofs.Eval.
Require Import Cyclith.Runtime.Trace.DriverRegions.
Require Import Cyclith.Activation.Proofs.Statement.
Require Import Cyclith.Activation.Proofs.Deposit.
Require Import Cyclith.Activation.Spec.Claims.
Import ListNotations.
Local Open Scope Z_scope.

(* A log is typed at its roots and every physical target has a design lane.
   This does not require different slots, nor successful preparation. *)
Definition LogWellTyped d owner (ws : Writes) :=
  Forall (WritableLayout d owner) ws /\
  forall w a i, In w ws -> WriteTarget w a i ->
    exists n, laneCoordinate d a i = Some n.

Definition leafShape e a := option_map szWidth (readLeaf e a).
Definition Partial a := match a with RootAt _ _ => False | _ => True end.
Definition ShapeOn (ws : Writes) e f :=
  forall a v pieces p, Partial a -> In (a,v) ws -> prepare a v = Done pieces ->
    In p pieces -> leafShape e (leaf (region p)) = leafShape f (leaf (region p)).

Definition commitLabel (r : Result Env) : Result unit :=
  take ignored <- r; Done tt.
Definition rollbackCommit e ws : Env * Result unit :=
  let r := commitWrites e ws in
  (match r with Done after => after | _ => e end, commitLabel r).
Definition commitPair e xs ys : Env * (Result unit * Result unit) :=
  let '(f,x) := rollbackCommit e xs in
  let '(g,y) := rollbackCommit f ys in (g,(x,y)).

Lemma same_slot k j : sameSlot k j = true <-> k = j.
Proof.
  destruct k,j; cbn [sameSlot]; try (split; congruence);
    destruct (symbol_id_eq_dec _ _); split; congruence.
Qed.

Lemma commit_lane_congruent ws e f e' f' a i :
  commitWrites e ws = Done e' -> commitWrites f ws = Done f' ->
  readLane e a i = readLane f a i -> readLane e' a i = readLane f' a i.
Proof.
  revert e f. induction ws as [|[b v] rest IH]; intros e f E F R.
  - injection E as <-. injection F as <-. exact R.
  - cbn [commitWrites] in E,F. apply next_done in E. apply next_done in F.
    destruct E as [mid [S T]], F as [other [U V]].
    apply (IH mid other T V).
    apply (proj1 (lane_update_exact f b v other a i U _)). rewrite <- R.
    apply (proj2 (lane_update_exact e b v mid a i S _)). reflexivity.
Qed.



Lemma writeLeaf_shape e a y f : writeLeaf e a y = Some f ->
  (forall x, readLeaf e a = Some x -> szWidth y = szWidth x) ->
  forall b, leafShape e b = leafShape f b.
Proof.
  intros W H b. destruct (sameLeaf a b) eqn:B.
  - apply same_leaf in B. subst b.
    destruct (proj1 (writeLeaf_domain e a y) (ex_intro _ f W)) as [x [X Y]].
    unfold leafShape. rewrite X, (writeLeaf_same _ _ _ _ W). exact (f_equal (@Some positive) Y).
  - unfold leafShape. rewrite (writeLeaf_other _ _ _ _ _ W); [reflexivity|].
    intro E. apply (proj2 (same_leaf _ _)) in E. congruence.
Qed.

Lemma deposit_shape e pieces f : deposit e pieces = Done f ->
  forall a, leafShape e a = leafShape f a.
Proof.
  revert e. induction pieces as [|p rest IH]; intros e D a.
  - injection D as <-. reflexivity.
  - cbn [deposit] in D. apply next_done in D. destruct D as [mid [P R]].
    apply deposited in P. destruct P as [x [X [_ [_ [_ W]]]]].
    transitivity (leafShape mid a); [|now apply IH].
    eapply writeLeaf_shape; [exact W|]. intros z Z. rewrite X in Z. injection Z as <-. reflexivity.
Qed.

Lemma depositOne_shape_label e f p :
  leafShape e (leaf (region p)) = leafShape f (leaf (region p)) ->
  commitLabel (depositOne e p) = commitLabel (depositOne f p).
Proof.
  intro S. unfold leafShape in S. unfold depositOne.
  destruct (readLeaf e (leaf (region p))) as [x|] eqn:X;
    destruct (readLeaf f (leaf (region p))) as [y|] eqn:Y;
    cbn [option_map] in S; try discriminate; [|reflexivity].
  injection S as S.
  unfold commitLabel. cbn [fetch next].
  replace (Z.pos (szWidth y)) with (Z.pos (szWidth x)) by congruence.
  destruct (_ && _) eqn:G; [|reflexivity].
  destruct (proj2 (writeLeaf_domain e (leaf (region p))
    (insertBits x (startBit (region p)) (payload p))))
    as [e' E]; [exists x; auto|].
  destruct (proj2 (writeLeaf_domain f (leaf (region p))
    (insertBits y (startBit (region p)) (payload p))))
    as [f' F]; [exists y; auto|].
  now rewrite E,F.
Qed.

Lemma deposit_shape_label e f pieces :
  (forall p, In p pieces -> leafShape e (leaf (region p)) = leafShape f (leaf (region p))) ->
  commitLabel (deposit e pieces) = commitLabel (deposit f pieces).
Proof.
  revert e f. induction pieces as [|p rest IH]; intros e f S; [reflexivity|].
  pose proof (depositOne_shape_label e f p (S p (or_introl eq_refl))) as L.
  cbn [deposit].
  destruct (depositOne e p) as [e'| | | |] eqn:E;
    destruct (depositOne f p) as [f'| | | |] eqn:F;
    cbn [commitLabel next] in L |- *; try discriminate; try reflexivity.
  apply IH. intros q Q.
  assert (A : forall a, leafShape e a = leafShape e' a).
  { apply deposit_shape with [p]. cbn [deposit]. now rewrite E. }
  assert (B : forall a, leafShape f a = leafShape f' a).
  { apply deposit_shape with [p]. cbn [deposit]. now rewrite F. }
  rewrite <- A, <- B. apply S. now right.
Qed.

Lemma store_shape_on ws e f a v e' f' :
  ShapeOn ws e f -> store e a v = Done e' -> store f a v = Done f' ->
  ShapeOn ws e' f'.
Proof.
  intros S E F b x pieces p B I P Q. destruct a as [l k|l base r|l aa].
  - cbn [store] in E,F. destruct (checked l v); cbn [next] in E,F; try discriminate.
    injection E as <-. injection F as <-. unfold leafShape, readLeaf.
    destruct (sameSlot k (slot (leaf (region p)))) eqn:K.
    + apply same_slot in K. rewrite K, !lookup_bind. reflexivity.
    + rewrite !lookup_other; [exact (S b x pieces p B I P Q)| |];
        intro H; apply (proj2 (same_slot _ _)) in H; congruence.
  - cbn [store] in E,F. destruct (prepare (Within l base r) v); cbn [next] in E,F; try discriminate.
    rewrite <- (deposit_shape _ _ _ E), <- (deposit_shape _ _ _ F). exact (S b x pieces p B I P Q).
  - cbn [store] in E,F. destruct (prepare (Joined l aa) v); cbn [next] in E,F; try discriminate.
    rewrite <- (deposit_shape _ _ _ E), <- (deposit_shape _ _ _ F). exact (S b x pieces p B I P Q).
Qed.

Lemma commit_shape_label ws e f : ShapeOn ws e f ->
  commitLabel (commitWrites e ws) = commitLabel (commitWrites f ws).
Proof.
  revert e f. induction ws as [|[a v] rest IH]; intros e f S; [reflexivity|].
  assert (L : commitLabel (store e a v) = commitLabel (store f a v)).
  { destruct a as [l k|l base r|l aa]; cbn [store];
      [destruct (checked l v); reflexivity| |];
      destruct (prepare _ v) as [pieces| | | |] eqn:P; cbn [next]; try reflexivity;
      apply deposit_shape_label; intros p Q; eapply S; eauto; try exact I; now left. }
  cbn [commitWrites].
  destruct (store e a v) as [e'| | | |] eqn:E;
    destruct (store f a v) as [f'| | | |] eqn:F;
    cbn [commitLabel next] in L |- *; try discriminate; try reflexivity.
  apply IH. intros b x pieces p B I P Q.
  eapply (store_shape_on ((a,v)::rest) e f a v e' f'); eauto. now right.
Qed.

Section Lanes.
Context (d : TypedDesign) (owner : InstanceId).
Context (valid_lane : forall k l a i n, SlotLayout d owner k l -> slot a = k ->
  laneCoordinate d a i = Some n -> laneOffset l (positions a) i = Some n).

Lemma disjoint_root_piece l k v b x pieces p :
  SlotLayout d owner k l -> Partial b -> prepare b x = Done pieces -> In p pieces ->
  (forall a i, WriteTarget (b,x) a i -> exists n, laneCoordinate d a i = Some n) ->
  (forall a i, WriteTarget (RootAt l k,v) a i -> ~ WriteTarget (b,x) a i) ->
  slot (leaf (region p)) <> k.
Proof.
  intros L B P I T D K.
  assert (C : Covers (region p) (leaf (region p)) (startBit (region p))).
  { split; [reflexivity|]. unfold bitLimit. pose proof (Pos2Z.is_pos (spanWidth (region p))). lia. }
  assert (W : WriteTarget (b,x) (leaf (region p)) (startBit (region p))).
  { destruct b; cbn [Partial] in B; try contradiction; exists pieces,p; auto. }
  destruct (T _ _ W) as [n N]. apply (D (leaf (region p)) (startBit (region p))); [|exact W].
  split; [exact K|]. exists n. eapply valid_lane; eauto.
Qed.

Lemma store_disjoint_shape xs ys e a v f :
  In (a,v) xs -> LogWellTyped d owner xs -> LogWellTyped d owner ys ->
  LogRegionsDisjoint xs ys -> store e a v = Done f -> ShapeOn ys e f.
Proof.
  intros A [X XT] [Y YT] D S b x pieces p B I P Q.
  destruct a as [l k|l base r|l aa].
  - assert (L : SlotLayout d owner k l).
    { rewrite Forall_forall in X. exact (X _ A). }
    assert (K : slot (leaf (region p)) <> k).
    { eapply (disjoint_root_piece l k v b x pieces p); eauto.
      intros z i W U. eapply D; [exists (RootAt l k,v)|exists (b,x)]; eauto. }
    cbn [store] in S. destruct (checked l v); cbn [next] in S; try discriminate.
    injection S as <-. unfold leafShape,readLeaf. rewrite lookup_other by congruence. reflexivity.
  - cbn [store] in S. destruct (prepare (Within l base r) v); cbn [next] in S; try discriminate.
    exact (deposit_shape _ _ _ S _).
  - cbn [store] in S. destruct (prepare (Joined l aa) v); cbn [next] in S; try discriminate.
    exact (deposit_shape _ _ _ S _).
Qed.

Lemma log_typed_tail w ws : LogWellTyped d owner (w::ws) -> LogWellTyped d owner ws.
Proof.
  intros [F T]. split; [now inversion F|]. intros x a i I. apply T. now right.
Qed.

Lemma commit_disjoint_shape xs ys e f :
  LogWellTyped d owner xs -> LogWellTyped d owner ys -> LogRegionsDisjoint xs ys ->
  commitWrites e xs = Done f -> ShapeOn ys e f.
Proof.
  revert e. induction xs as [|[a v] rest IH]; intros e X Y D C.
  - injection C as <-. unfold ShapeOn. intros; reflexivity.
  - cbn [commitWrites] in C. apply next_done in C. destruct C as [mid [S R]].
    pose proof (store_disjoint_shape ((a,v)::rest) ys e a v mid
      (or_introl eq_refl) X Y D S) as F.
    assert (G : ShapeOn ys mid f).
    { apply (IH mid (log_typed_tail (a,v) rest X) Y); [|exact R].
      intros z i [w [I W]] T. apply (D z i); [exists w; split; [now right|exact W]|exact T]. }
    intros b x pieces p B I P Q. transitivity (leafShape mid (leaf (region p)));
      [exact (F b x pieces p B I P Q)|exact (G b x pieces p B I P Q)].
Qed.

Theorem commit_disjoint_label xs ys e f :
  LogWellTyped d owner xs -> LogWellTyped d owner ys -> LogRegionsDisjoint xs ys ->
  commitWrites e xs = Done f ->
  commitLabel (commitWrites e ys) = commitLabel (commitWrites f ys).
Proof. intros X Y D C. apply commit_shape_label. exact (commit_disjoint_shape xs ys e f X Y D C). Qed.
End Lanes.

Lemma slotOf_symbol owner s decl k : slotOf owner s decl = Some k ->
  k = InstanceSlot s \/ k = LocalSlot s.
Proof.
  unfold slotOf. destruct (value_role decl), (symbol_owner decl); try discriminate;
    try (destruct (instance_id_eq_dec _ _)); intros H; inversion H; auto.
Qed.

Lemma slot_layout_unique d owner k l m : WF d ->
  SlotLayout d owner k l -> SlotLayout d owner k m -> l = m.
Proof.
  intros W [s [decl [S [K [h H]]]]] [t [other [T [J [j L]]]]].
  apply slotOf_symbol in K. apply slotOf_symbol in J.
  assert (s = t) by (destruct K,J; congruence). subst t.
  assert (decl = other) by congruence. subst other.
  eapply unique_layout; eauto. exact (proj1 (proj1 W)).
Qed.

Lemma fitted_lane_offset l v path i b : ValueFits l v ->
  (match leafAt path v with Some x =>
     if (0 <=? i) && (i <? Z.pos (szWidth x)) then Some (lane (szValue x) i) else None
   | None => None end) = Some b -> exists n, laneOffset l path i = Some n.
Proof.
  revert l v. induction path as [|j rest IH]; intros [p|r el] [x|vs] F;
    cbn [ValueFits] in F; try contradiction; cbn [leafAt valueAt laneOffset]; try discriminate.
  - replace (Z.pos (packed_width p)) with (Z.pos (szWidth x)) by congruence.
    destruct (_ && _) eqn:B; [eauto|discriminate].
  - destruct F as [Len All]. unfold leafAt. cbn [valueAt].
    destruct (nth_error vs j) as [v|] eqn:V; [|discriminate].
    assert (B : (N.of_nat j <? extent r)%N = true).
    { apply N.ltb_lt. assert (j < List.length vs)%nat by (apply nth_error_Some; congruence). lia. }
    rewrite B. intro H. destruct (IH el v) as [n N].
    + rewrite Forall_forall in All. apply All. now apply nth_error_In in V.
    + exact H.
    + rewrite N. eexists. reflexivity.
Qed.

Lemma root_lane_frame d owner e l k v a i : WF d -> EnvFits d owner e ->
  SlotLayout d owner k l -> ValueFits l v ->
  ~ WriteTarget (RootAt l k,v) a i -> readLane (bind e k v) a i = readLane e a i.
Proof.
  intros W F L V N. unfold readLane,readLeaf.
  destruct (sameSlot k (slot a)) eqn:K.
  - apply same_slot in K. rewrite <- K,lookup_bind.
    assert (A : forall u, ValueFits l u ->
      (match leafAt (positions a) u with Some x =>
        if (0 <=? i) && (i <? Z.pos (szWidth x)) then Some (lane (szValue x) i) else None
       | None => None end) = None).
    { intros u U. destruct (match leafAt (positions a) u with Some x =>
        if (0 <=? i) && (i <? Z.pos (szWidth x)) then Some (lane (szValue x) i) else None
       | None => None end) as [b|] eqn:E; [|reflexivity].
      exfalso. apply N. split; [congruence|]. eapply fitted_lane_offset; eauto. }
    rewrite (A v V). destruct (lookup e k) as [u|] eqn:U; [|reflexivity].
    destruct (F _ _ U) as [m [M Fits]].
    rewrite <- (slot_layout_unique _ _ _ _ _ W L M) in Fits. symmetry. now apply A.
  - rewrite lookup_other; [reflexivity|]. intro E. apply (proj2 (same_slot _ _)) in E. congruence.
Qed.

(* Lane updates are deterministic functions, independent of the environment.
   Off-target reads, including invalid paths, are genuinely unchanged. *)
Lemma lane_update_off d owner e a v f key i : WF d -> EnvFits d owner e ->
  WritableLayout d owner (a,v) -> store e a v = Done f ->
  ~ WriteTarget (a,v) key i -> readLane f key i = readLane e key i.
Proof.
  intros W F L S N. destruct a as [l k|l base r|l aa].
  - cbn [store] in S. apply next_done in S. destruct S as [x [C E]].
    apply checked_done in C. destruct C as [-> V]. injection E as <-.
    exact (root_lane_frame d owner e l k x key i W F L V N).
  - cbn [store] in S. apply next_done in S. destruct S as [pieces [P D]].
    pose proof (proj1 (placement_exact _ _ _) P) as [_ [_ Sep]].
    apply (proj2 (deposit_effect _ _ _ Sep D)). intros p I C. apply N. exists pieces,p. auto.
  - cbn [store] in S. apply next_done in S. destruct S as [pieces [P D]].
    pose proof (proj1 (placement_exact _ _ _) P) as [_ [_ Sep]].
    apply (proj2 (deposit_effect _ _ _ Sep D)). intros p I C. apply N. exists pieces,p. auto.
Qed.

Lemma log_lane_frame d owner ws e f : WF d -> EnvFits d owner e ->
  Forall (WritableLayout d owner) ws -> commitWrites e ws = Done f ->
  forall a i, ~ LogTarget ws a i -> readLane f a i = readLane e a i.
Proof.
  intros W F T. revert e F. induction T as [|[b v] rest L T IH]; intros e F C a i N.
  - injection C as <-. reflexivity.
  - cbn [commitWrites] in C. apply next_done in C. destruct C as [mid [S R]].
    rewrite (IH mid); [| |exact R|].
    + apply (lane_update_off d owner e b v mid a i W F L S).
      intro H. apply N. exists (b,v). split; [now left|exact H].
    + apply (commit_fits d owner e [(b,v)] mid F).
      * constructor; [exact L|constructor].
      * cbn [commitWrites]. now rewrite S.
    + intros [w [I H]]. apply N. exists w. split; [now right|exact H].
Qed.

Lemma log_regions_symmetric xs ys : LogRegionsDisjoint xs ys -> LogRegionsDisjoint ys xs.
Proof. intros D a i Y X. exact (D a i X Y). Qed.

Lemma target_decision ws a i : LogTarget ws a i \/ ~ LogTarget ws a i.
Proof.
  induction ws as [|[b v] rest IH].
  - right. intros [w [[] _]].
  - assert (D : WriteTarget (b,v) a i \/ ~ WriteTarget (b,v) a i).
    { destruct b as [l k|l base r|l aa].
      - cbn [WriteTarget fst]. destruct (sameSlot (slot a) k) eqn:K.
        + apply same_slot in K. destruct (laneOffset l (positions a) i) as [n|] eqn:N.
          * left. split; eauto.
          * right. intros [_ [n E]]. congruence.
        + right. intros [E _]. apply (proj2 (same_slot _ _)) in E. congruence.
      - cbn [WriteTarget fst snd]. destruct (prepare (Within l base r) v) as [pieces| | | |] eqn:P.
        + destruct (coverage_dec pieces a i) as [[p [I C]]|N].
          * left. exists pieces,p. auto.
          * right. intros [other [p [[= <-] [I C]]]]. exact (N p I C).
        + right. intros [? [? [E _]]]. discriminate.
        + right. intros [? [? [E _]]]. discriminate.
        + right. intros [? [? [E _]]]. discriminate.
        + right. intros [? [? [E _]]]. discriminate.
      - cbn [WriteTarget fst snd]. destruct (prepare (Joined l aa) v) as [pieces| | | |] eqn:P.
        + destruct (coverage_dec pieces a i) as [[p [I C]]|N].
          * left. exists pieces,p. auto.
          * right. intros [other [p [[= <-] [I C]]]]. exact (N p I C).
        + right. intros [? [? [E _]]]. discriminate.
        + right. intros [? [? [E _]]]. discriminate.
        + right. intros [? [? [E _]]]. discriminate.
        + right. intros [? [? [E _]]]. discriminate. }
    destruct D as [D|D].
    + left. exists (b,v). split; [now left|exact D].
    + destruct IH as [H|H].
      * left. destruct H as [w [I W]]. exists w. split; [now right|exact W].
      * right. intros [w [[<-|I] W]]; [exact (D W)|apply H; exists w; auto].
Qed.

Theorem commit_success_lanes d owner xs ys e ex ey exy eyx :
  WF d -> EnvFits d owner e -> Forall (WritableLayout d owner) xs ->
  Forall (WritableLayout d owner) ys -> LogRegionsDisjoint xs ys ->
  commitWrites e xs = Done ex -> commitWrites e ys = Done ey ->
  commitWrites ex ys = Done exy -> commitWrites ey xs = Done eyx ->
  forall a i, readLane exy a i = readLane eyx a i.
Proof.
  intros W F X Y D A B AB BA a i.
  destruct (target_decision xs a i) as [T|N].
  - assert (N : ~ LogTarget ys a i) by exact (D a i T).
    rewrite (log_lane_frame d owner ys ex exy W
      (commit_fits d owner e xs ex F X A) Y AB a i N).
    symmetry. apply (commit_lane_congruent xs ey e eyx ex a i BA A).
    exact (log_lane_frame d owner ys e ey W F Y B a i N).
  - rewrite (log_lane_frame d owner xs ey eyx W
      (commit_fits d owner e ys ey F Y B) X BA a i N).
    apply (commit_lane_congruent ys ex e exy ey a i AB B).
    exact (log_lane_frame d owner xs e ex W F X A a i N).
Qed.

Lemma rollbackCommit_failed e ws :
  (forall f, commitWrites e ws <> Done f) -> fst (rollbackCommit e ws) = e.
Proof. intro H. unfold rollbackCommit. destruct (commitWrites e ws) eqn:E;
  try reflexivity. exfalso. exact (H e0 eq_refl). Qed.

Lemma rollbackCommit_fits d owner e ws : EnvFits d owner e ->
  Forall (WritableLayout d owner) ws -> EnvFits d owner (fst (rollbackCommit e ws)).
Proof.
  intros F T. unfold rollbackCommit. destruct (commitWrites e ws) eqn:C;
    cbn [fst]; try exact F. exact (commit_fits d owner e ws e0 F T C).
Qed.

Lemma commitPair_fits d owner e xs ys : EnvFits d owner e ->
  LogWellTyped d owner xs -> LogWellTyped d owner ys ->
  EnvFits d owner (fst (commitPair e xs ys)).
Proof.
  intros F X Y. unfold commitPair.
  pose proof (rollbackCommit_fits d owner e xs F (proj1 X)) as G.
  destruct (rollbackCommit e xs) as [mid label] eqn:C. cbn [fst] in G.
  exact (rollbackCommit_fits d owner mid ys G (proj1 Y)).
Qed.

Lemma rollbackCommit_last e ws a i :
  (exists f, commitWrites e ws = Done f) ->
  LastLane ws a i (readLane e a i) (readLane (fst (rollbackCommit e ws)) a i).
Proof.
  intros [f C]. unfold rollbackCommit. rewrite C. cbn [fst].
  apply (proj2 (commit_last e ws f a i C _)). reflexivity.
Qed.

(* Labels are compared by log identity, not merely as an aggregate error.
   The right-hand pair is deliberately reversed. *)
Theorem commitPair_swap d owner
  (extensionality : forall e f, EnvFits d owner e -> EnvFits d owner f ->
    (forall a i, readLane e a i = readLane f a i) -> EnvEquiv e f)
  (valid_lane : forall k l a i n, SlotLayout d owner k l -> slot a = k ->
    laneCoordinate d a i = Some n -> laneOffset l (positions a) i = Some n)
  e xs ys : WF d -> EnvFits d owner e ->
  LogWellTyped d owner xs -> LogWellTyped d owner ys -> LogRegionsDisjoint xs ys ->
  EnvEquiv (fst (commitPair e xs ys)) (fst (commitPair e ys xs)) /\
  fst (snd (commitPair e xs ys)) = snd (snd (commitPair e ys xs)) /\
  snd (snd (commitPair e xs ys)) = fst (snd (commitPair e ys xs)).
Proof.
  intros W F X Y D.
  pose proof (log_regions_symmetric xs ys D) as Ds.
  unfold commitPair, rollbackCommit.
  destruct (commitWrites e xs) as [ex| | | |] eqn:A;
    destruct (commitWrites e ys) as [ey| | | |] eqn:B.
  all: try (pose proof (commit_disjoint_label d owner valid_lane xs ys e ex X Y D A) as L;
    rewrite B in L).
  all: try (pose proof (commit_disjoint_label d owner valid_lane ys xs e ey Y X Ds B) as M;
    rewrite A in M).
  all: try (destruct (commitWrites ex ys) as [exy| | | |] eqn:AB;
    cbn [commitLabel next] in L |- *; try discriminate).
  all: try (destruct (commitWrites ey xs) as [eyx| | | |] eqn:BA;
    cbn [commitLabel next] in M |- *; try discriminate).
  all: rewrite ?A, ?B; cbn [commitLabel next fst snd].
  1: { split; [|auto]. apply extensionality.
       - exact (commit_fits d owner ex ys exy (commit_fits d owner e xs ex F (proj1 X) A) (proj1 Y) AB).
       - exact (commit_fits d owner ey xs eyx (commit_fits d owner e ys ey F (proj1 Y) B) (proj1 X) BA).
       - exact (commit_success_lanes d owner xs ys e ex ey exy eyx W F (proj1 X) (proj1 Y) D A B AB BA). }
  all: split; [intro k; reflexivity|auto].
Qed.
