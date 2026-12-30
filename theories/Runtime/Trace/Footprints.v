From Stdlib Require Import List Bool Lia.
Require Import Cyclith.Check.Check.
Require Import Cyclith.Activation.Masked.Activation.
Require Import Cyclith.Runtime.Trace.DriverRegions.
Require Import Cyclith.Activation.Proofs.Operands.
Import ListNotations.

(* A finite, conservative checker for ACTUAL captured logs. It does not
   rerun selectors, RHSs, branches, loops or function calls. In particular,
   it must not be confused with an unconditional soundness theorem for the
   unchecked masked executor. The masked combinational and edge schedulers validate before publication. *)
Definition intervalBits (start length : Z) : list Z :=
  map (fun n => (start + Z.of_nat n)%Z) (seq 0 (Z.to_nat length)).

Lemma intervalBits_complete start length bit :
  (start <= bit < start + length)%Z -> In bit (intervalBits start length).
Proof.
  intros Bounds. unfold intervalBits. apply in_map_iff.
  exists (Z.to_nat (bit-start)). split; [lia|].
  apply in_seq. split; [lia|]. apply Z2Nat.inj_lt; lia.
Qed.

Lemma logCovered_excludes_local d spans ws : LogCovered d spans ws ->
  forall key bit i, slot key = LocalSlot i -> ~ LogTarget ws key bit.
Proof.
  intros Covered key bit i Local Target.
  destruct (Covered key bit Target) as [s [_ [Shared _]]]. congruence.
Qed.

Lemma logCovered_append d xs ys bs ns :
  LogCovered d xs bs -> LogCovered d ys ns ->
  LogCovered d (xs ++ ys) (bs ++ ns).
Proof.
  intros B N key bit [w [Member Target]].
  apply in_app_or in Member. destruct Member as [Member|Member].
  - destruct (B key bit (ex_intro _ w (conj Member Target))) as [s [I Lane]].
    exists s. split; [apply in_or_app; now left|exact Lane].
  - destruct (N key bit (ex_intro _ w (conj Member Target))) as [s [I Lane]].
    exists s. split; [apply in_or_app; now right|exact Lane].
Qed.

Fixpoint layoutLanes (l : Layout) : list (list nat * Z) :=
  match l with
  | Packed p => map (fun bit => ([],bit)) (intervalBits 0 (Z.pos (packed_width p)))
  | Unpacked r el => flat_map (fun j =>
      map (fun lane => (j :: fst lane,snd lane)) (layoutLanes el))
      (seq 0 (N.to_nat (extent r)))
  end.

Lemma layoutLanes_complete l : forall path bit n,
  laneOffset l path bit = Some n -> In (path,bit) (layoutLanes l).
Proof.
  induction l as [p|r el IH]; intros path bit n H; destruct path as [|j rest];
    cbn [laneOffset] in H; try discriminate.
  - destruct (_ && _)%bool eqn:B; [|discriminate].
    apply andb_true_iff in B as [Lo Hi]. apply Z.leb_le in Lo. apply Z.ltb_lt in Hi.
    cbn [layoutLanes]. apply in_map_iff. exists bit. split; [reflexivity|].
    apply intervalBits_complete. lia.
  - destruct (N.of_nat j <? extent r)%N eqn:B; [|discriminate].
    destruct (laneOffset el rest bit) as [off|] eqn:E; [|discriminate].
    cbn [layoutLanes]. apply in_flat_map. exists j. split.
    + apply in_seq. apply N.ltb_lt in B. split; [lia|]. lia.
    + apply in_map_iff. exists (rest,bit). split; [reflexivity|]. eapply IH; exact E.
Qed.

Definition spanLaneCheck d (s : Span) key bit : bool :=
  match slot key with
  | LocalSlot _ => false
  | InstanceSlot i => if symbol_id_eq_dec i (storage s) then
      match laneCoordinate d key bit with
      | None => false
      | Some n => (Z.of_N (low s) <=? n)%Z && (n <? Z.of_N (high s))%Z
      end else false
  end.
Definition coveredLaneCheck d spans key bit :=
  existsb (fun s => spanLaneCheck d s key bit) spans.

Lemma spanLaneCheck_sound d s key bit :
  spanLaneCheck d s key bit = true -> SpanLane d s key bit.
Proof.
  unfold spanLaneCheck. destruct (slot key) as [i|i] eqn:S; [|discriminate].
  destruct (symbol_id_eq_dec i (storage s)) as [->|D]; [|discriminate].
  destruct (laneCoordinate d key bit) as [n|] eqn:N; [|discriminate].
  rewrite andb_true_iff. intros [Lo Hi]. apply Z.leb_le in Lo. apply Z.ltb_lt in Hi.
  split; [exact S|]. exists n. auto.
Qed.

Lemma coveredLaneCheck_sound d spans key bit :
  coveredLaneCheck d spans key bit = true ->
  exists s, In s spans /\ SpanLane d s key bit.
Proof.
  unfold coveredLaneCheck. rewrite existsb_exists. intros [s [I C]].
  exists s. split; [exact I|now apply spanLaneCheck_sound].
Qed.

Definition segmentCoveredCheck d spans (s : Segment) :=
  forallb (coveredLaneCheck d spans (leaf s))
    (intervalBits (startBit s) (Z.pos (spanWidth s))).

Lemma segmentCoveredCheck_sound d spans s :
  segmentCoveredCheck d spans s = true -> forall key bit,
  Covers s key bit -> exists t, In t spans /\ SpanLane d t key bit.
Proof.
  unfold segmentCoveredCheck. rewrite forallb_forall. intros H key bit [<- B].
  apply coveredLaneCheck_sound, H, intervalBits_complete. exact B.
Qed.

Definition writeCoveredCheck d spans (w : Address * Value) :=
  match fst w with
  | RootAt l k => forallb (fun lane => coveredLaneCheck d spans
      (Build_LeafAddr k (fst lane)) (snd lane)) (layoutLanes l)
  | _ => match prepare (fst w) (snd w) with
    | Done pieces => forallb (fun p => segmentCoveredCheck d spans (region p)) pieces
    | _ => false end
  end.
Definition logCoveredCheck d spans ws := forallb (writeCoveredCheck d spans) ws.

Theorem writeCoveredCheck_sound d spans w :
  writeCoveredCheck d spans w = true -> forall key bit,
  WriteTarget w key bit -> exists s, In s spans /\ SpanLane d s key bit.
Proof.
  destruct w as [a v]. destruct a as [l k|l base u|l aa];
    cbn [writeCoveredCheck WriteTarget fst snd].
  - rewrite forallb_forall. intros Check key bit [S [n Lane]].
    specialize (Check (positions key,bit) (layoutLanes_complete _ _ _ _ Lane)).
    apply coveredLaneCheck_sound. destruct key as [slot path]. cbn in S. subst slot.
    exact Check.
  - destruct (prepare (Within l base u) v) as [pieces| | | |] eqn:P; try discriminate.
    rewrite forallb_forall. intros Check key bit [other [p [E [I C]]]].
    injection E as <-.
    eapply segmentCoveredCheck_sound; [apply Check; exact I|exact C].
  - destruct (prepare (Joined l aa) v) as [pieces| | | |] eqn:P; try discriminate.
    rewrite forallb_forall. intros Check key bit [other [p [E [I C]]]].
    injection E as <-.
    eapply segmentCoveredCheck_sound; [apply Check; exact I|exact C].
Qed.

Theorem logCoveredCheck_sound d spans ws :
  logCoveredCheck d spans ws = true -> LogCovered d spans ws.
Proof.
  unfold logCoveredCheck. rewrite forallb_forall.
  intros Check key bit [w [I T]]. eapply writeCoveredCheck_sound; [apply Check; exact I|exact T].
Qed.

Definition activationLogsCheck d p bs ns :=
  logCoveredCheck d (bodyWrites d true p) bs &&
  logCoveredCheck d (bodyWrites d false p) ns.

(* Retains the exact output of the real executor, including its mask state.
   Errors propagate unchanged. A failed footprint validation is Invalid. *)
Definition activateFootprintChecked d height p e :=
  take result <- activate d height p e;
  if activationLogsCheck d p (snd (fst result)) (snd result)
  then Done result else Invalid.

Theorem activateFootprintChecked_exact d height p e after bs ns :
  activateFootprintChecked d height p e = Done ((after,bs),ns) <->
  activate d height p e = Done ((after,bs),ns) /\
  activationLogsCheck d p bs ns = true.
Proof.
  unfold activateFootprintChecked. split.
  - intros R. apply next_done in R as [[[out xs] ys] [A R]].
    cbn [fst snd] in R.
    destruct (activationLogsCheck d p xs ys) eqn:C; [|discriminate].
    injection R as <- <- <-. auto.
  - intros [A C]. rewrite A. cbn [next fst snd]. now rewrite C.
Qed.

Theorem activation_checked_log_footprints d height p e after bs ns :
  activateFootprintChecked d height p e = Done ((after,bs),ns) ->
  activate d height p e = Done ((after,bs),ns) /\
  LogCovered d (bodyWrites d true p) bs /\
  LogCovered d (bodyWrites d false p) ns.
Proof.
  rewrite activateFootprintChecked_exact. intros [A C].
  unfold activationLogsCheck in C. apply andb_true_iff in C as [B N].
  split; [exact A|]. split; now apply logCoveredCheck_sound.
Qed.

(* StaticValid is the static footprint-plan certificate, not an activation equivalence
   assumption. This interface supplies exactly the dynamic LogCovered facts
   required by disjoint_spans_log_regions and its scheduler consumers. *)
Theorem activation_static_valid_checked_footprints d id height p e after bs ns :
  StaticValid d -> In (id,p) (process_table d) ->
  activateFootprintChecked d height p e = Done ((after,bs),ns) ->
  LogCovered d (bodyWrites d true p) bs /\
  LogCovered d (bodyWrites d false p) ns.
Proof.
  intros Valid Member Run.
  exact (proj2 (activation_checked_log_footprints d height p e after bs ns Run)).
Qed.

(* Combine both phases for cross-process checks. Source-order overwrites in
   either phase remain legal: only different process logs are compared. *)
Theorem checked_activation_effect_covered d height p e after bs ns :
  activateFootprintChecked d height p e = Done ((after,bs),ns) ->
  LogCovered d (bodyWrites d true p ++ bodyWrites d false p) (bs ++ ns).
Proof.
  intro Run. destruct (activation_checked_log_footprints _ _ _ _ _ _ _ Run)
    as [_ [B N]]. now apply logCovered_append.
Qed.

Theorem checked_activation_effects_disjoint d h p q e f pa qa bs ns cs ms :
  Disjoint (bodyWrites d true p ++ bodyWrites d false p)
    (bodyWrites d true q ++ bodyWrites d false q) ->
  activateFootprintChecked d h p e = Done ((pa,bs),ns) ->
  activateFootprintChecked d h q f = Done ((qa,cs),ms) ->
  LogRegionsDisjoint (bs ++ ns) (cs ++ ms).
Proof.
  intros Apart P Q. eapply disjoint_spans_log_regions; [exact Apart| |].
  - eapply checked_activation_effect_covered; exact P.
  - eapply checked_activation_effect_covered; exact Q.
Qed.

Corollary checked_activation_function_locals_excluded d h p e after bs ns :
  activateFootprintChecked d h p e = Done ((after,bs),ns) ->
  forall key bit i, slot key = LocalSlot i -> ~ LogTarget (bs ++ ns) key bit.
Proof.
  intro Run. apply (logCovered_excludes_local d
    (bodyWrites d true p ++ bodyWrites d false p) (bs ++ ns)).
  eapply checked_activation_effect_covered; exact Run.
Qed.
