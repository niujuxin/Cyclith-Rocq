From Stdlib Require Import List Bool Lia.
Require Import Cyclith.Activation.Spec.Rules.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap Cyclith.Activation.Exec.Operands Cyclith.Activation.Exec.Deposit Cyclith.Activation.Exec.Statement.
Require Import Cyclith.Activation.Spec.Address Cyclith.Activation.Spec.Deposit Cyclith.Activation.Spec.Statement Cyclith.Activation.Spec.Trace.
Require Import Cyclith.Activation.Proofs.Deposit Cyclith.Activation.Proofs.Statement.
Require Import Cyclith.Activation.Proofs.Operands.
Require Import Cyclith.Runtime.Trace.DriverRegions Cyclith.Runtime.Trace.TraceReplay.
Require Import Cyclith.Activation.Exec.Address.
Import ListNotations.
Local Open Scope Z_scope.

(* Synthetic addresses only carry coordinates: their intermediate layouts
   are not consulted by traceSegment. Whole roots retain their real layout. *)
Definition pieceLayout n := Packed (Build_PackedInfo n Unsigned DeclaredFourState).
Fixpoint leafAddressFrom l a path :=
  match path with
  | [] => a
  | j :: rest => leafAddressFrom l (Within l a (ElementAt j)) rest
  end.

Definition pieceWrite w : Address * Value :=
  let s := region w in
  let l := pieceLayout (spanWidth s) in
  (Within l (leafAddressFrom l (RootAt l (slot (leaf s))) (positions (leaf s)))
     (Lanes (startBit s) (spanWidth s)), VBits (payload w)).

Definition effectWrites effect : Writes :=
  match effect with
  | StaticRoot l i v => [(RootAt l (InstanceSlot i),v)]
  | StaticPieces pieces => map pieceWrite pieces
  end.

Fixpoint blockingWrites (events : Trace) : Writes :=
  match events with
  | [] => []
  | (EventBlocking,a,v)::tail =>
      match projectBlocking a v with
      | Done effect => effectWrites effect ++ blockingWrites tail
      | _ => blockingWrites tail
      end
  | (EventNonblocking,_,_)::tail => blockingWrites tail
  end.

Lemma trace_leafAddressFrom l path a suffix lo n :
  traceSegment (leafAddressFrom l a path) suffix lo n =
  traceSegment a (path ++ suffix) lo n.
Proof.
  revert a suffix. induction path as [|j rest IH]; intros; cbn; [reflexivity|].
  rewrite IH. reflexivity.
Qed.

Lemma sliceBits_zero n (x : bits (Z.pos n)) : sliceBits 0 n x = Some x.
Proof.
  unfold sliceBits. rewrite Z.add_0_l, Z.leb_refl. cbn.
  rewrite Z.leb_refl. f_equal. apply Zmod.to_Z_inj.
  change (Zmod.unsigned (bits.of_Z (Z.pos n) (Zmod.unsigned x)) = Zmod.unsigned x).
  rewrite bits.unsigned_of_Z_small; [reflexivity|apply bits.unsigned_range; lia].
Qed.

Lemma prepare_pieceWrite w :
  szWidth (payload w) = spanWidth (region w) ->
  prepare (fst (pieceWrite w)) (snd (pieceWrite w)) = Done [w].
Proof.
  destruct w as [[ [k path] lo n] [m x]]; cbn; intro W; subst m.
  unfold pieceWrite, pieceLayout, prepare; cbn [fst snd addressLayout conforms].
  rewrite Pos.eqb_refl. cbn [segments singleSegment addressLayout].
  cbn [traceSegment]. rewrite trace_leafAddressFrom, app_nil_r, Z.add_0_r.
  cbn [traceSegment require next splitPacked spanWidth szWidth szValue].
  rewrite Z.sub_diag, sliceBits_zero. reflexivity.
Qed.

Lemma traceSegment_width a : forall path lo n s,
  traceSegment a path lo n = Some s -> spanWidth s = n.
Proof.
  induction a as [l k|l a IH u|l aa]; intros path lo n s T; cbn [traceSegment] in T.
  - now injection T as <-.
  - destruct u; try (eapply IH; exact T).
    destruct path; [discriminate|]. destruct (Nat.ltb _ _) in T; [eapply IH; exact T|discriminate].
  - discriminate.
Qed.

Lemma splitPacked_width x ss : forall top ws,
  splitPacked x ss top = Done ws ->
  Forall (fun w => szWidth (payload w) = spanWidth (region w)) ws.
Proof.
  induction ss as [|s rest IH]; intros top ws P; cbn [splitPacked] in P.
  - destruct (Z.eqb _ _) in P; [injection P as <-; constructor|discriminate].
  - apply next_done in P. destruct P as [y [_ P]].
    apply next_done in P. destruct P as [tail [P [= <-]]].
    constructor; [reflexivity|eapply IH; exact P].
Qed.

Lemma prepare_width a v ws : prepare a v = Done ws ->
  Forall (fun w => szWidth (payload w) = spanWidth (region w)) ws.
Proof.
  unfold prepare. destruct (conforms _ _); [|discriminate].
  intro P. apply next_done in P. destruct P as [pieces [P S]].
  destruct (separateb _) in S; [injection S as <-|discriminate].
  destruct v as [x|xs].
  - apply next_done in P. destruct P as [ss [_ P]]. eapply splitPacked_width; exact P.
  - apply collect_exact in P. induction P; constructor; [|assumption].
    unfold arrayPiece in H. apply next_done in H. destruct H as [s [T [= <-]]].
    apply require_done in T. symmetry. eapply traceSegment_width; exact T.
Qed.

Lemma pieceWrite_target w key bit :
  szWidth (payload w) = spanWidth (region w) ->
  WriteTarget (pieceWrite w) key bit <-> Covers (region w) key bit.
Proof.
  intro W. change ((exists pieces p,
    prepare (fst (pieceWrite w)) (snd (pieceWrite w)) = Done pieces /\
    In p pieces /\ Covers (region p) key bit) <-> Covers (region w) key bit).
  rewrite (prepare_pieceWrite w W). split.
  - intros [pieces [p [[= <-] [[<-|[]] C]]]]. exact C.
  - intro C. exists [w], w. split; [reflexivity|]. split; [now left|exact C].
Qed.

Lemma commit_pieceWrites e pieces :
  Forall (fun w => szWidth (payload w) = spanWidth (region w)) pieces ->
  commitWrites e (map pieceWrite pieces) = deposit e pieces.
Proof.
  revert e. induction pieces as [|w tail IH]; intros e W; [reflexivity|].
  inversion W; subst. cbn [map commitWrites].
  change (next (next (prepare (fst (pieceWrite w)) (snd (pieceWrite w)))
    (fun ws => deposit e ws)) (fun mid => commitWrites mid (map pieceWrite tail)) = deposit e (w::tail)).
  rewrite prepare_pieceWrite by assumption. cbn [next deposit].
  destruct (depositOne e w); cbn [next]; try reflexivity. apply IH; assumption.
Qed.

Lemma projected_pieces_width a v pieces :
  projectBlocking a v = Done (StaticPieces pieces) ->
  Forall (fun w => szWidth (payload w) = spanWidth (region w)) pieces.
Proof.
  destruct a as [l [i|i]|l base u|l aa]; cbn [projectBlocking].
  - discriminate.
  - intros [= <-]. constructor.
  - intro P. apply next_done in P. destruct P as [ws [P [= <-]]].
    apply Forall_forall. intros w M. apply filter_In in M.
    exact (proj1 (Forall_forall _ _) (prepare_width _ _ _ P) w (proj1 M)).
  - intro P. apply next_done in P. destruct P as [ws [P [= <-]]].
    apply Forall_forall. intros w M. apply filter_In in M.
    exact (proj1 (Forall_forall _ _) (prepare_width _ _ _ P) w (proj1 M)).
Qed.

Lemma commit_effectWrites e a v effect :
  projectBlocking a v = Done effect ->
  commitWrites e (effectWrites effect) = replayEffect e effect.
Proof.
  intro P. destruct effect as [l i x|pieces].
  - cbn [effectWrites commitWrites replayEffect].
    destruct (store e (RootAt l (InstanceSlot i)) x); reflexivity.
  - cbn [effectWrites replayEffect]. apply commit_pieceWrites.
    eapply projected_pieces_width; exact P.
Qed.

Theorem blockingWrites_replay e events after : StaticReplay e events after ->
  commitWrites e (blockingWrites events) = Done after.
Proof.
  intro R. induction R; cbn [blockingWrites]; try reflexivity; try assumption.
  rewrite H, commit_append, (commit_effectWrites e a v effect H), H0.
  exact IHR.
Qed.

(* Success of projection is essential: blockingWrites deliberately drops
   malformed events, rather than inventing a write for a projection error. *)
Corollary blockingWrites_replay_exact e events after :
  StaticReplay e events after ->
  commitWrites e (blockingWrites events) = replayStaticTrace e events.
Proof.
  intro R. rewrite (blockingWrites_replay _ _ _ R).
  symmetry. now apply staticReplay_exact.
Qed.

Lemma filtered_piece_target a v ws key bit :
  prepare a v = Done ws ->
  LogTarget (map pieceWrite (filter staticPiece ws)) key bit ->
  (exists i, slot key = InstanceSlot i) /\
  exists p, In p ws /\ Covers (region p) key bit.
Proof.
  intros P [w [M T]]. apply in_map_iff in M.
  destruct M as [p [<- M]]. apply filter_In in M. destruct M as [M S].
  assert (W : szWidth (payload p) = spanWidth (region p)).
  { pose proof (prepare_width _ _ _ P) as W. now rewrite Forall_forall in W; apply W. }
  apply (proj1 (pieceWrite_target p key bit W)) in T.
  split; [|exists p; auto].
  destruct T as [<- B]. unfold staticPiece in S.
  destruct (slot (leaf (region p))) eqn:K; [eauto|discriminate].
Qed.

Lemma projectBlocking_targets a v effect key bit :
  projectBlocking a v = Done effect ->
  LogTarget (effectWrites effect) key bit ->
  WriteTarget (a,v) key bit /\ exists i, slot key = InstanceSlot i.
Proof.
  destruct a as [l [i|i]|l base u|l aa]; cbn [projectBlocking].
  - intros [= <-] [w [[<-|[]] T]]. split; [exact T|].
    exists i. exact (proj1 T).
  - intros [= <-] [w [[] T]].
  - intro P. apply next_done in P. destruct P as [ws [P [= <-]]].
    intro T. destruct (filtered_piece_target _ _ _ _ _ P T) as [I [p [M C]]].
    split; [exists ws, p; auto|exact I].
  - intro P. apply next_done in P. destruct P as [ws [P [= <-]]].
    intro T. destruct (filtered_piece_target _ _ _ _ _ P T) as [I [p [M C]]].
    split; [exists ws, p; auto|exact I].
Qed.

Definition BlockingEventCovered d X (events : Trace) :=
  forall a v, In (EventBlocking,a,v) events -> forall key bit,
    WriteTarget (a,v) key bit ->
    (exists s, slot key = LocalSlot s) \/
    (exists x, In x X /\ SpanLane d x key bit).

Theorem blockingWrites_covered d X events :
  BlockingEventCovered d X events -> LogCovered d X (blockingWrites events).
Proof.
  induction events as [|[[kind a] v] tail IH]; intros C key bit [w [M T]];
    cbn [blockingWrites] in M; [contradiction|].
  assert (CT : BlockingEventCovered d X tail).
  { intros b x H. apply C. now right. }
  destruct kind.
  - destruct (projectBlocking a v) as [effect| | | |] eqn:P;
      try solve [exact (IH CT key bit (ex_intro _ w (conj M T)))].
    apply in_app_iff in M. destruct M as [M|M].
    + destruct (projectBlocking_targets _ _ _ _ _ P (ex_intro _ w (conj M T))) as [A [i I]].
      destruct (C a v (or_introl eq_refl) key bit A) as [[s S]|H];
        [congruence|exact H].
    + eapply IH; [exact CT|exists w; auto].
  - eapply IH; [exact CT|exists w; auto].
Qed.

Lemma effectWrites_root_origin a v effect l k x :
  projectBlocking a v = Done effect ->
  In (RootAt l k,x) (effectWrites effect) ->
  a = RootAt l k /\ v = x /\ exists i, k = InstanceSlot i.
Proof.
  destruct a as [m [i|i]|m base u|m aa]; cbn [projectBlocking].
  - intros [= <-] [[= <- <- <-]|[]]. split; [reflexivity|].
    split; [reflexivity|eauto].
  - intros [= <-] [].
  - intro P. apply next_done in P. destruct P as [ws [_ [= <-]]].
    intro M. apply in_map_iff in M. destruct M as [w [E _]]. discriminate E.
  - intro P. apply next_done in P. destruct P as [ws [_ [= <-]]].
    intro M. apply in_map_iff in M. destruct M as [w [E _]]. discriminate E.
Qed.

Theorem blockingWrites_root_origin events l k v :
  In (RootAt l k,v) (blockingWrites events) ->
  In (EventBlocking,RootAt l k,v) events /\ exists i, k = InstanceSlot i.
Proof.
  induction events as [|[[kind a] x] tail IH]; cbn [blockingWrites]; [contradiction|].
  destruct kind.
  - destruct (projectBlocking a x) as [effect| | | |] eqn:P;
      try solve [intro M; destruct (IH M) as [E I]; split; [now right|exact I]].
    rewrite in_app_iff. intros [M|M].
    + destruct (effectWrites_root_origin _ _ _ _ _ _ P M) as [-> [-> I]].
      split; [now left|exact I].
    + destruct (IH M) as [E I]. split; [now right|exact I].
  - intro M. destruct (IH M) as [E I]. split; [now right|exact I].
Qed.

(* Any original whole-root layout/value obligation survives unchanged;
   synthetic partial writes introduce no new whole-root obligations. *)
Corollary blockingWrites_root_obligations events (Good : Layout -> Slot -> Value -> Prop) :
  (forall l k v, In (EventBlocking,RootAt l k,v) events -> Good l k v) ->
  forall l k v, In (RootAt l k,v) (blockingWrites events) -> Good l k v.
Proof.
  intros G l k v M. apply G. exact (proj1 (blockingWrites_root_origin _ _ _ _ M)).
Qed.
