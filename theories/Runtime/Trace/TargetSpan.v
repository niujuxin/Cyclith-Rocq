From Stdlib Require Import List Lia.
Require Import Cyclith.Check.Drivers.
From Cyclith.Activation.Exec Require Import HMap Value Operands Region Prepare Invoke.
From Cyclith.Activation.Spec Require Import Storage Operators Address.
From Cyclith.Activation.Masked Require Import Storage Eval Address Statement.
From Cyclith.Activation.Proofs Require Import Operands RegionLaws.
Require Import Cyclith.Runtime.Trace.DriverRegions.
Require Import Cyclith.Runtime.Trace.SelectorConstancy.
Import ListNotations.
Local Open Scope Z_scope.

(* Direct masked target-shape lemmas (replaces legacy Proofs.Assignment.target_shape). *)
Lemma resolved_partial_shape d owner run env x a :
  resolvePartialTarget d owner run env x = Done a ->
  shapeOf d (targetType x) = Some (addressLayout a).
Proof.
  destruct x; cbn [resolvePartialTarget]; intro E;
    apply next_done in E; destruct E as [l [L E]];
    apply require_done in L;
    repeat (apply next_done in E; destruct E as [? [_ E]]);
    injection E as <-; exact L.
Qed.

Lemma target_shape d owner run env o target l addr :
  UniqueKeys (type_table d) -> WFTarget d o target l ->
  resolvePartialTarget d owner run env target = Done addr -> addressLayout addr = l.
Proof.
  intros U [_ W] E. apply resolved_partial_shape in E. unfold targetType,shapeOf in E.
  apply layoutOf_sound in E. assert (T : AtLayout d (exprType (targetView target)) l) by
    (destruct (targetView target); exact (proj1 W)).
  destruct T as [h L]. now rewrite (unique_layout _ _ _ _ _ _ U L E).
Qed.

(* A static prefix gives an exact offset until a selector widens it. After
   widening, the containing interval, rather than an offset, is invariant. *)
Definition FocusHit d (a : Access) key bit rel := exists s n,
  baseSpan a = Some s /\ shared d (storage s) = true /\
  slot key = InstanceSlot (storage s) /\ laneCoordinate d key bit = Some n /\
  Z.of_N (low s) <= n < Z.of_N (high s) /\
  (frozen a = false -> n = Z.of_N (low s) + rel).

Definition SegmentOffset (l : option Layout) (u : Region) :=
  match u,l with
  | Lanes i n,_ => Some (Z.to_N i,N.pos n)
  | ElementAt j,Some (Unpacked _ el) => Some ((N.of_nat j * sizeOf el)%N,sizeOf el)
  | ArrayPart j n,Some (Unpacked _ el) =>
      Some ((N.of_nat j * sizeOf el)%N,(N.of_nat n * sizeOf el)%N)
  | _,_ => None end.

Lemma narrow_hit d a l more probe key bit off len rel :
  FocusHit d a key bit (Z.of_N off + rel) -> 0 <= rel < Z.of_N len ->
  (forall u, probe tt = Done u -> SegmentOffset l u = Some (off,len)) ->
  FocusHit d (narrow a l more probe) key bit rel.
Proof.
  destruct a as [[s|] f args]; intros [t [n [E [S [K [C [B F]]]]]]] R P;
    cbn [baseSpan frozen] in *; try discriminate. injection E as <-.
  destruct f; cbn [narrow baseSpan frozen].
  - exists s,n. cbn [baseSpan frozen]. intuition congruence.
  - specialize (F eq_refl). destruct (probe tt) as [u| | | |] eqn:U;
      try solve [exists s,n; cbn; intuition congruence].
    specialize (P u eq_refl). destruct u, l as [[pi|r el]|]; cbn [SegmentOffset] in P;
      try discriminate; injection P as <- <-;
      eexists _,n; (split; [reflexivity|]); cbn [storage low high frozen];
      rewrite !N2Z.inj_add; intuition lia.
Qed.

Definition FitsRegion base out u := match u,base,out with
  | Lanes i n,Packed q,Packed p => 0 <= i /\ i + Z.pos n <= Z.pos (packed_width q) /\
      Z.pos (packed_width p) <= Z.pos n
  | ElementAt j,Unpacked r el,_ => (N.of_nat j < extent r)%N /\ out = el
  | ArrayPart j n,Unpacked r el,Unpacked r' el' =>
      (N.of_nat j + N.of_nat n <= extent r)%N /\ extent r' = N.of_nat n /\ el' = el
  | _,_,_ => False end.

Lemma trace_rebase base out u path lo w seg key bit rel :
  FitsRegion (addressLayout base) out u ->
  Traces (Within out base u) path lo w seg -> Covers seg key bit ->
  laneOffset out path (bit - startBit seg + lo) = Some rel ->
  exists path' lo' off len,
    SegmentOffset (Some (addressLayout base)) u = Some (off,len) /\
    Traces base path' lo' w seg /\ 0 <= rel < Z.of_N len /\
    laneOffset (addressLayout base) path' (bit - startBit seg + lo') =
      Some (Z.of_N off + rel).
Proof.
  intros F T _ L. pose proof (laneOffset_bounds _ _ _ _ L) as B.
  destruct (addressLayout base) as [q|r el],u as [i n|j|j n];
    cbn [FitsRegion Traces SegmentOffset] in *; try contradiction.
  - destruct out as [p|]; [|contradiction]. destruct F as [I [N M]].
    destruct path; cbn [laneOffset] in L; [|discriminate].
    destruct (_ && _)%bool eqn:H; [|discriminate]. injection L as <-.
    exists [],(i+lo), (Z.to_N i), (N.pos n). cbn [laneOffset sizeOf width] in *.
    rewrite Z2N.id by lia. clear H. unfold width in B. destruct (_ && _)%bool eqn:D.
    + split; [reflexivity|]. split; [assumption|]. split; [lia|f_equal; lia].
    + rewrite andb_false_iff, Z.leb_gt, Z.ltb_ge in D. lia.
  - destruct F as [J ->]. eexists (j::path),lo,_,_. split; [reflexivity|].
    cbn [laneOffset]. apply N.ltb_lt in J. rewrite J,L,N2Z.inj_mul. cbn.
    split; [assumption|]. split; [assumption|]. f_equal. f_equal. f_equal. lia.
  - destruct out as [|r' el']; [contradiction|]. destruct F as [J [N ->]].
    destruct T as [k [tail [-> [K T]]]].
    eexists ((j+k)%nat::tail),lo,_,_. split; [reflexivity|]. split; [exact T|].
    split; [cbn [sizeOf] in B; now rewrite N in B|].
    cbn [laneOffset] in L |- *. destruct (N.ltb_spec (N.of_nat k) (extent r')); [|discriminate].
    destruct (N.ltb_spec (N.of_nat (j+k)) (extent r)); [|lia].
    destruct (laneOffset el tail _) as [m|]; [|discriminate]. injection L as <-.
    cbn. rewrite N2Z.inj_mul, Nat2Z.inj_add. f_equal.
    replace (Z.of_N (N.of_nat j)) with (Z.of_nat j) by lia. ring.
Qed.

Definition LocalDestination d ids k := exists i decl,
  k = LocalSlot i /\ In i ids /\
  table_lookup symbol_id_eq_dec i (symbol_table d) = Some decl /\
  symbol_lifetime decl = AutomaticLifetime.

Definition TargetHit d ids focuses key bit rel :=
  LocalDestination d ids (slot key) \/
  exists a, In a focuses /\ FocusHit d a key bit rel.

Definition TraceBound d ids focuses addr := forall path lo w seg key bit rel,
  Traces addr path lo w seg -> Covers seg key bit ->
  laneOffset (addressLayout addr) path (bit - startBit seg + lo) = Some rel ->
  TargetHit d ids focuses key bit rel.

(* The target traversal does not prescribe an evaluator, owner, environment,
   or analysis budget. Only successful probes may narrow a prefix. Failed
   probes retain narrow's existing conservative, frozen-prefix behavior.
   Selector operands are supplied independently, for read/write parity. *)
Fixpoint probedTargets d (probe : TypeId -> Selection -> Result Region)
    (extra : Selection -> list Span) (x : LValue) : list Access :=
  match x with
  | LSymbol a i => [Focus (Some (whole d i (result_type a))) false []]
  | LSelect _ y s => map (fun a =>
      narrow a (shapeOf d (targetType y)) (extra s)
        (fun _ => probe (targetType y) s)) (probedTargets d probe extra y)
  | LMember _ y fi => map (fun a => narrow a None [] (fun _ => locateField d fi))
      (probedTargets d probe extra y)
  | LConcat _ ys => probedTargetList d probe extra ys
  end
with probedTargetList d (probe : TypeId -> Selection -> Result Region)
    (extra : Selection -> list Span) (xs : LValueSeq) : list Access :=
  match xs with
  | LNil => []
  | LCons x rest => probedTargets d probe extra x ++ probedTargetList d probe extra rest
  end.

Definition contextualTargets d owner height context extra :=
  probedTargets d (contextualSegment d owner height context) extra.

Lemma trace_below d ids focuses base out u l args probe :
  TraceBound d ids focuses base -> FitsRegion (addressLayout base) out u ->
  (forall v, probe tt = Done v -> SegmentOffset l v = SegmentOffset (Some (addressLayout base)) u) ->
  TraceBound d ids (map (fun a => narrow a l args probe) focuses) (Within out base u).
Proof.
  intros IH U P path lo w seg key bit rel T C L.
  destruct (trace_rebase _ _ _ _ _ _ _ _ _ _ U T C L)
    as [path' [lo' [off [len [O [D [B N]]]]]]].
  destruct (IH _ _ _ _ _ _ _ D C N) as [A|[a [I A]]]; [now left|].
  right. exists (narrow a l args probe). split; [apply in_map_iff; now exists a|].
  eapply narrow_hit; [exact A|exact B|]. intros v V. now rewrite (P v V).
Qed.

Lemma storage_destination d owner i k : WF d -> Destination d owner i k ->
  LocalDestination d [i] k \/ (k = InstanceSlot i /\ shared d i = true).
Proof.
  intros [_ [_ [_ [_ [_ [_ [Ds _]]]]]]] [s [D [_ [_ K]]]].
  rewrite Forall_forall in Ds. specialize (Ds (i,s) (lookup_in _ _ _ _ D)).
  destruct Ds as [_ [S _]]. cbn [snd] in S. unfold shared,rowb. rewrite D.
  unfold Storage in S. unfold slotOf in K.
  destruct (value_role s), (symbol_owner s); try discriminate;
    try match type of K with context [instance_id_eq_dec ?x ?y] =>
      destruct (instance_id_eq_dec x y); [|discriminate] end;
    injection K as <-; cbn; repeat match type of S with _ /\ _ => destruct S as [_ S] end;
    try solve [right; now rewrite S]; left; exists i,s; cbn; auto.
Qed.

Section Bounds.
Context (d : TypedDesign) (W : WF d).
Context (shape_exact : forall t l, AtLayout d t l -> shapeOf d t = Some l).
Context (window_unique : forall owner h (env : PartialEnv) s w w',
  runWindow d (ne_head (design_roots d))
    (statementBody (runStmtPartial d (ne_head (design_roots d))
      (List.length (function_table d) + 32)%nat)) (fullEnv emptyEnv) s = Done w ->
  runWindow d owner (statementBody (runStmtPartial d owner h)) env s = Done w' -> w=w').
Context (selection_bounds : forall t base s out owner run (env : PartialEnv) w u,
  AtLayout d t base ->
  (match base,out with Unpacked _ el,_ => ArrayResult el s out
   | Packed q,Packed p => SelectionOK d t q s p | _,_ => False end) ->
  runWindow d owner run env s = Done w -> locate d t base w = Done u ->
  FitsRegion base out u).
Context (field_bounds : forall t q fi p off n,
  AtLayout d t (Packed q) -> MemberOK d t fi p ->
  locateField d fi = Done (Lanes off n) ->
  n = packed_width p /\ 0 <= off /\ off + Z.pos n <= Z.pos (packed_width q)).

Lemma target_root_info owner a i l k o : WFTarget d o (LSymbol a i) l ->
  Destination d owner i k -> SlotLayout d owner k l /\
  (forall path bit n, laneOffset l path bit = Some n ->
    TargetHit d [i] [Focus (Some (whole d i (result_type a))) false []]
      (Build_LeafAddr k path) bit n).
Proof.
  intros [_ [A [s [D T]]]] Dest. pose proof Dest as [decl [E [_ [_ K]]]].
  apply (lookup_spec symbol_id_eq_dec _ _ _ (proj1 (proj2 (proj2 (proj1 W))))) in D.
  assert (decl=s) by congruence. subst decl.
  split; [exists i,s; auto|]. intros path bit n B.
  destruct (storage_destination _ _ _ _ W Dest) as [Loc|[-> Sh]]; [now left|].
  right. eexists. split; [now left|]. exists (whole d i (result_type a)),n.
  cbn [baseSpan frozen slot]. unfold laneCoordinate,whole,bitsIn. cbn [storage slot low high positions].
  change (AtLayout d (result_type a) l) in A.
  rewrite D,(shape_exact _ _ T),(shape_exact _ _ A). pose proof (laneOffset_bounds _ _ _ _ B).
  intuition lia.
Qed.

Lemma target_type_layout o x l : WFTarget d o x l -> AtLayout d (targetType x) l.
Proof. intros [_ F]. unfold targetType. destruct (targetView x); exact (proj1 F). Qed.

Context (owner : InstanceId) (h : nat) (env : PartialEnv) (o : Owner).
Let run := statementBody (runStmtPartial d owner h).

(* Successful analysis probes agree with this resolution. This is the only
   semantic requirement on a probe; neither failure nor analysis fuel needs
   a special case in the coverage proof. *)
Lemma probed_target_trace_bound
    (probe : TypeId -> Selection -> Result Region)
    (extra : Selection -> list Span)
    (agreement : forall t s w u v,
      runWindow d owner run env s = Done w ->
      (take layout <- require (shapeOf d t); locate d t layout w) = Done u ->
      probe t s = Done v -> v = u) x l addr :
  WFTarget d o x l -> resolvePartialTarget d owner run env x = Done addr ->
  TraceBound d (destinations x) (probedTargets d probe extra x) addr.
Proof.
  revert l addr. induction x as [a i|a y IH s|a y IH fi|a ys IH| |y IH ys T]
    using LValue_mut with (P0 := fun _ => True); try exact I.
  all: intros l addr F E; pose proof (target_shape d owner run env o _ l addr (proj1 (proj1 W)) F E) as L;
    cbn [resolvePartialTarget] in E; apply next_done in E; destruct E as [out [_ E]];
    apply next_done in E; destruct E as [b [R E]]; cbn [destinations probedTargets].
  - injection E as <-. cbn [addressLayout] in L. subst out.
    apply destination_exact in R. intros path lo w seg key bit rel D [C _] B.
    cbn [Traces] in D. subst seg. cbn [leaf] in C. subst key. cbn [startBit addressLayout] in B.
    replace (bit-lo+lo) with bit in B by lia.
    exact (proj2 (target_root_info owner a i l b o F R) _ _ _ B).
  - apply next_done in E. destruct E as [w [U E]]. apply next_done in E.
    destruct E as [u [G [= <-]]]. cbn [addressLayout] in L. subst out.
    destruct F as [Y [_ [_ [base [B J]]]]].
    assert (TY : WFTarget d o y base) by (split; [exact (writeAtom_writePath _ _ _ Y)|exact B]).
    pose proof (target_type_layout _ _ _ TY) as A.
    pose proof (target_shape d owner run env o y base b (proj1 (proj1 W)) TY R) as V. subst base.
    eapply trace_below; [exact (IH _ b TY R)| |].
    + exact (selection_bounds _ _ s _ _ _ _ _ _ A J U G).
    + intros v Q.
      assert (D : (take layout <- require (shapeOf d (targetType y));
        locate d (targetType y) layout w) = Done u).
      { rewrite (shape_exact _ _ A). exact G. }
      pose proof (agreement _ _ _ _ _ U D Q) as ->.
      now rewrite (shape_exact _ _ A).
  - apply next_done in E. destruct E as [u [G [= <-]]]. cbn [addressLayout] in L. subst out.
    destruct l as [p|]; [|now destruct F as [_ [_ []]]].
    destruct F as [Y [_ [[q B] M]]].
    assert (TY : WFTarget d o y (Packed q)) by (split; [exact (writeAtom_writePath _ _ _ Y)|exact B]).
    pose proof (target_shape d owner run env o y (Packed q) b (proj1 (proj1 W)) TY R) as V.
    pose proof (proj1 (field_exact _ _ _) G) as [f [r [_ [_ ->]]]].
    destruct (field_bounds _ _ _ _ _ _ (target_type_layout _ _ _ TY) M G) as [N [O P]].
    eapply trace_below; [exact (IH _ b TY R)|rewrite V; cbn [FitsRegion]; lia|].
    intros v Q. rewrite G in Q. now injection Q as <-.
  - injection E as <-. intros path lo w seg key bit rel D. contradiction.
Qed.

Lemma contextual_target_trace_bound n context extra x l addr :
  PartialContextExtends context env ->
  WFTarget d o x l -> resolvePartialTarget d owner run env x = Done addr ->
  TraceBound d (destinations x) (contextualTargets d owner n context extra x) addr.
Proof.
  intros Ext F R. unfold contextualTargets.
  eapply probed_target_trace_bound; [|exact F|exact R].
  intros t s w u v U D Q.
  pose proof (contextual_segment_agreement d owner n h context env t s w v Ext U Q) as V.
  congruence.
Qed.

Lemma target_trace_bound x l addr : WFTarget d o x l ->
  resolvePartialTarget d owner run env x = Done addr ->
  TraceBound d (destinations x) (targets d x) addr.
Proof.
  revert l addr. induction x as [a i|a y IH s|a y IH fi|a ys IH| |y IH ys T]
    using LValue_mut with (P0 := fun _ => True); try exact I.
  all: intros l addr F E; pose proof (target_shape d owner run env o _ l addr (proj1 (proj1 W)) F E) as L;
    cbn [resolvePartialTarget] in E; apply next_done in E; destruct E as [out [_ E]];
    apply next_done in E; destruct E as [b [R E]]; cbn [destinations targets].
  - injection E as <-. cbn [addressLayout] in L. subst out.
    apply destination_exact in R. intros path lo w seg key bit rel D [C _] B.
    cbn [Traces] in D. subst seg. cbn [leaf] in C. subst key. cbn [startBit addressLayout] in B.
    replace (bit-lo+lo) with bit in B by lia.
    exact (proj2 (target_root_info owner a i l b o F R) _ _ _ B).
  - apply next_done in E. destruct E as [w [U E]]. apply next_done in E.
    destruct E as [u [G [= <-]]]. cbn [addressLayout] in L. subst out.
    destruct F as [Y [_ [_ [base [B J]]]]].
    assert (TY : WFTarget d o y base) by (split; [exact (writeAtom_writePath _ _ _ Y)|exact B]).
    pose proof (target_type_layout _ _ _ TY) as A.
    pose proof (target_shape d owner run env o y base b (proj1 (proj1 W)) TY R) as V. subst base.
    unfold selectAccess. eapply trace_below; [exact (IH _ b TY R)| |].
    + exact (selection_bounds _ _ s _ _ _ _ _ _ A J U G).
    + intros v. unfold targetType in *. rewrite (shape_exact _ _ A). cbn [next require].
      intros Q. apply next_done in Q. destruct Q as [w' [U' G']].
      pose proof (window_unique owner h env s w' w U' U). subst w'.
      assert (v=u) by congruence. now subst v.
  - apply next_done in E. destruct E as [u [G [= <-]]]. cbn [addressLayout] in L. subst out.
    destruct l as [p|]; [|now destruct F as [_ [_ []]]].
    destruct F as [Y [_ [[q B] M]]].
    assert (TY : WFTarget d o y (Packed q)) by (split; [exact (writeAtom_writePath _ _ _ Y)|exact B]).
    pose proof (target_shape d owner run env o y (Packed q) b (proj1 (proj1 W)) TY R) as V.
    pose proof (proj1 (field_exact _ _ _) G) as [f [r [_ [_ ->]]]].
    destruct (field_bounds _ _ _ _ _ _ (target_type_layout _ _ _ TY) M G) as [N [O P]].
    eapply trace_below; [exact (IH _ b TY R)|rewrite V; cbn [FitsRegion]; lia|].
    intros v Q. rewrite G in Q. now injection Q as <-.
  - injection E as <-. intros path lo w seg key bit rel D. contradiction.
Qed.
End Bounds.
