From Stdlib Require Import List Bool FMapPositive NArith ZArith Lia.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Drivers Cyclith.Check.Access.
Require Import Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.SzBits.
Require Export Cyclith.Runtime.Core.InitialBase.
Require Import Cyclith.Runtime.Core.DesignIndex.
Require Import Cyclith.Activation.Proofs.StorageLaws.
Require Import Cyclith.Check.Core.Aggregate.
Import ListNotations.
Local Open Scope N_scope.

(* Half-open static intervals. Array element zero is the first declared
   element, and occupies the low interval, exactly as Access.sizeOf. *)
Definition lowOnes (n : N) := N.ones n.
Definition spanMask (s : SymbolId) (p : Span) : N :=
  if sameSymbol (storage p) s then
    N.shiftl (lowOnes (high p - low p)) (low p) else 0.
Definition spansMask s ps :=
  fold_right (fun p m => N.lor (spanMask s p) m) 0 ps.
Definition edgeMask d i s := spansMask s
  (flat_map (fun row => if sameInstance (process_owner (snd row)) i
    then bodyWrites d false (snd row) else []) (edgeRows d)).
Definition combMask d s := spansMask s (flat_map sinks (combFlows d)).
Definition symbolFullMask d s :=
  match table_lookup symbol_id_eq_dec s (symbol_table d) with
  | Some decl => lowOnes (bitsIn d (symbol_type decl))
  | None => 0 end.

(* The empty-comb indexed predicate admits mixed keys without changing the
   static lifetime, role, owner, or actual edge-ownership requirements. *)
Definition maskedFlopsKeyb (d : TypedDesign) (i : InstanceId) (s : SymbolId) : bool :=
  flopsKeybIndexed (symbolMap (symbol_table d))
    (PositiveMap.empty unit) (edgeWrittenMap d i) i s.

Definition persistentMask (d : TypedDesign) (i : InstanceId) (s : SymbolId) : N :=
  if maskedFlopsKeyb d i s then
    if writtenb (combWrittenMap d) s then
      N.land (edgeMask d i s) (symbolFullMask d s)
    else symbolFullMask d s
  else 0.

Lemma maskedFlopsKeyb_indexed d i s : maskedFlopsKeyb d i s =
  flopsKeybIndexed (symbolMap (symbol_table d))
    (PositiveMap.empty unit) (edgeWrittenMap d i) i s.
Proof. reflexivity. Qed.

Lemma legacy_maskedFlopsKeyb d i s : flopsKeyb d i s = true ->
  maskedFlopsKeyb d i s = true /\ writtenb (combWrittenMap d) s = false.
Proof.
  unfold flopsKeyb, flopsKeybWith, maskedFlopsKeyb, flopsKeybIndexed.
  assert (E : writtenb (PositiveMap.empty unit) s = false) by (unfold writtenb; rewrite PositiveMap.gempty; reflexivity). rewrite E. cbn.
  destruct (writtenb (edgeWrittenMap d i) s),
    (writtenb (combWrittenMap d) s); cbn; try discriminate; auto.
Qed.

Lemma persistentMask_pure d i s : flopsKeyb d i s = true ->
  persistentMask d i s = symbolFullMask d s.
Proof.
  intro H. destruct (legacy_maskedFlopsKeyb d i s H) as [E C].
  unfold persistentMask. now rewrite E, C.
Qed.
Lemma persistentMask_ineligible d i s : maskedFlopsKeyb d i s = false ->
  persistentMask d i s = 0.
Proof. intro H. unfold persistentMask. now rewrite H. Qed.
Lemma persistentMask_mixed d i s : maskedFlopsKeyb d i s = true ->
  writtenb (combWrittenMap d) s = true ->
  persistentMask d i s = N.land (edgeMask d i s) (symbolFullMask d s).
Proof. intros H C. unfold persistentMask. now rewrite H, C. Qed.

Fixpoint valueBits (v : Value) : N :=
  match v with
  | VBits b => N.pos (szWidth b)
  | VArray xs => fold_right (fun x n => valueBits x + n) 0 xs
  end.

(* Shift the linear mask as declaration-order array elements are traversed.
   Using the actual leaf width preserves even malformed values' shapes;
   layout validation remains the separate existing conforms obligation. *)
Fixpoint maskValue (m : N) (v : Value) : Value :=
  match v with
  | VBits b => VBits {| szWidth := szWidth b;
      szValue := Zmod.and (szValue b)
        (bits.of_Z (Z.pos (szWidth b)) (Z.of_N m)) |}
  | VArray xs => VArray
      ((fix go (ys : list Value) (k : N) : list Value :=
        match ys with
        | [] => []
        | x :: tail => maskValue k x :: go tail (N.shiftr k (valueBits x))
        end) xs m)
  end.

Fixpoint canonicalValueb (m : N) (v : Value) : bool :=
  match v with
  | VBits b => Z.eqb (Zmod.unsigned (szValue b))
      (Zmod.unsigned (Zmod.and (szValue b)
        (bits.of_Z (Z.pos (szWidth b)) (Z.of_N m))))
  | VArray xs =>
      (fix go (ys : list Value) (k : N) : bool :=
        match ys with
        | [] => true
        | x :: tail => canonicalValueb k x && go tail (N.shiftr k (valueBits x))
        end) xs m
  end.

Lemma maskValue_size m v : valueBits (maskValue m v) = valueBits v.
Proof.
  revert m v. fix IH 2. intros m [b|xs]; cbn; [reflexivity|].
  revert m. induction xs as [|x xs T]; intro m; cbn; [reflexivity|].
  now rewrite IH, T.
Qed.

Lemma canonicalValueb_mask m v : canonicalValueb m (maskValue m v) = true.
Proof.
  revert m v. fix IH 2. intros m [b|xs]; cbn.
  - apply Z.eqb_eq. change (Zmod.unsigned (Zmod.and (szValue b) (bits.of_Z (Z.pos (szWidth b)) (Z.of_N m))) = Zmod.unsigned (Zmod.and (Zmod.and (szValue b) (bits.of_Z (Z.pos (szWidth b)) (Z.of_N m))) (bits.of_Z (Z.pos (szWidth b)) (Z.of_N m)))). rewrite !bits.unsigned_and.
    rewrite <- Z.land_assoc, Z.land_diag. reflexivity.
  - revert m. induction xs as [|x xs T]; intro m; cbn; [reflexivity|].
    rewrite IH, maskValue_size. cbn. apply T.
Qed.

Lemma canonicalValueb_identity m v : canonicalValueb m v = true ->
  maskValue m v = v.
Proof.
  revert m v. fix IH 2. intros m [b|xs]; cbn.
  - intro H. apply Z.eqb_eq in H.
    assert (E : Zmod.and (szValue b)
      (bits.of_Z (Z.pos (szWidth b)) (Z.of_N m)) = szValue b).
    { apply Zmod.unsigned_inj. symmetry. exact H. }
    change (VBits (Build_SzBits (szWidth b)
      (Zmod.and (szValue b) (bits.of_Z (Z.pos (szWidth b)) (Z.of_N m)))) = VBits b).
    rewrite E. now destruct b.
  - revert m. induction xs as [|x xs T]; intros m H; cbn in *; [reflexivity|].
    apply andb_true_iff in H as [X Xs]. rewrite (IH _ _ X).
    pose proof (T _ Xs) as E. injection E as E. now rewrite E.
Qed.

Definition canonicalize (d : TypedDesign) (i : InstanceId) (s : SymbolId)
    (v : Value) : Value :=
  if flopsKeyb d i s then v else maskValue (persistentMask d i s) v.
Definition canonicalMaskb (d : TypedDesign) (i : InstanceId) (s : SymbolId)
    (v : Value) : bool :=
  if flopsKeyb d i s then true else canonicalValueb (persistentMask d i s) v.

Theorem canonicalize_sound d i s v :
  canonicalMaskb d i s (canonicalize d i s v) = true.
Proof.
  unfold canonicalMaskb, canonicalize. destruct (flopsKeyb d i s);
    [reflexivity|apply canonicalValueb_mask].
Qed.
Theorem canonicalize_pure d i s v : flopsKeyb d i s = true ->
  canonicalize d i s v = v.
Proof. intro H. unfold canonicalize. now rewrite H. Qed.

Theorem canonicalize_identity d i s v : canonicalMaskb d i s v = true ->
  canonicalize d i s v = v.
Proof.
  unfold canonicalMaskb, canonicalize. destruct (flopsKeyb d i s);
    [reflexivity|apply canonicalValueb_identity].
Qed.
Theorem canonicalize_idempotent d i s v :
  canonicalize d i s (canonicalize d i s v) = canonicalize d i s v.
Proof. apply canonicalize_identity, canonicalize_sound. Qed.

(* ---- Indexed persistence helpers reusing DesignIndex caches ---- *)

Definition addSpanMask (m : PositiveMap.t N) (p : Span) : PositiveMap.t N :=
  let k := symbolKey (storage p) in
  let prev := match PositiveMap.find k m with Some x => x | None => 0 end in
  let sp := N.shiftl (lowOnes (high p - low p)) (low p) in
  PositiveMap.add k (N.lor sp prev) m.

Definition spansMaskMap (ps : list Span) : PositiveMap.t N :=
  fold_right (fun p m => addSpanMask m p) (PositiveMap.empty N) ps.

Definition edgeMaskMapLookup (m : PositiveMap.t N) (s : SymbolId) : N :=
  match PositiveMap.find (symbolKey s) m with Some x => x | None => 0 end.

Definition edgeMaskMapIndexed (ix : DesignIndex) (i : InstanceId) : PositiveMap.t N :=
  spansMaskMap (flat_map (bodyWrites (idx_source ix) false) (idx_edge_rows ix i)).

Definition edgeMaskIndexed (ix : DesignIndex) (i : InstanceId) (s : SymbolId) : N :=
  edgeMaskMapLookup (edgeMaskMapIndexed ix i) s.

Definition bitsInIndexed (ix : DesignIndex) (t : TypeId) : N :=
  match ixShape ix t with Some l => sizeOf l | None => 0 end.

Definition symbolFullMaskIndexed (ix : DesignIndex) (s : SymbolId) : N :=
  match ixSymbol ix s with
  | Some decl => lowOnes (bitsInIndexed ix (symbol_type decl))
  | None => 0 end.

Definition flopsKeybPureIndexed (ix : DesignIndex) (i : InstanceId) (s : SymbolId) : bool :=
  flopsKeybIndexed (idx_symbols ix) (idx_comb ix) (idx_edge ix i) i s.

Definition maskedFlopsKeybIndexed (ix : DesignIndex) (i : InstanceId) (s : SymbolId) : bool :=
  flopsKeybIndexed (idx_symbols ix) (PositiveMap.empty unit) (idx_edge ix i) i s.

Definition persistentMaskIndexed (ix : DesignIndex) (i : InstanceId) (s : SymbolId) : N :=
  if maskedFlopsKeybIndexed ix i s then
    if writtenb (idx_comb ix) s then
      N.land (edgeMaskIndexed ix i s) (symbolFullMaskIndexed ix s)
    else symbolFullMaskIndexed ix s
  else 0.

Definition canonicalMaskbIndexed (ix : DesignIndex) (i : InstanceId) (s : SymbolId)
    (v : Value) : bool :=
  if flopsKeybPureIndexed ix i s then true
  else canonicalValueb (persistentMaskIndexed ix i s) v.

Definition canonicalMaskbWithEdgeMap (ix : DesignIndex) (em : PositiveMap.t N)
    (i : InstanceId) (s : SymbolId) (v : Value) : bool :=
  if flopsKeybPureIndexed ix i s then true
  else if maskedFlopsKeybIndexed ix i s then
    if writtenb (idx_comb ix) s then
      canonicalValueb (N.land (edgeMaskMapLookup em s) (symbolFullMaskIndexed ix s)) v
    else canonicalValueb (symbolFullMaskIndexed ix s) v
  else canonicalValueb 0 v.

Definition IndexAgrees (d : TypedDesign) (ix : DesignIndex) : Prop :=
  idx_source ix = d /\
  (forall s, ixSymbol ix s = table_lookup symbol_id_eq_dec s (symbol_table d)) /\
  (forall t, ixShape ix t = shapeOf d t) /\
  (forall s, writtenb (idx_comb ix) s = writtenb (combWrittenMap d) s) /\
  (forall i s, writtenb (idx_edge ix i) s = writtenb (edgeWrittenMap d i) s) /\
  (forall i, idx_edge_rows ix i =
    map snd (filter (fun row => sameInstance i (process_owner (snd row))) (edgeRows d))).

Lemma indexDesign_agrees d : IndexAgrees d (indexDesign d).
Proof.
  unfold IndexAgrees. repeat apply conj.
  - reflexivity.
  - intro s. apply ixSymbol_eq.
  - intro t. apply ixShape_eq.
  - intro s. reflexivity.
  - intros i s. now rewrite idx_edge_eq.
  - intro i. apply idx_edge_rows_eq.
Qed.

Lemma edgeMaskMapLookup_add p m s :
  edgeMaskMapLookup (addSpanMask m p) s =
  N.lor (spanMask s p) (edgeMaskMapLookup m s).
Proof.
  unfold edgeMaskMapLookup, addSpanMask, spanMask, sameSymbol.
  destruct (symbol_id_eq_dec (storage p) s) as [E|D].
  - subst s. rewrite PositiveMap.gss. reflexivity.
  - rewrite PositiveMap.gso by (intro H; apply D; now apply symbolKey_inj).
    now rewrite N.lor_0_l.
Qed.

Lemma spansMaskMap_exact ps s :
  edgeMaskMapLookup (spansMaskMap ps) s = spansMask s ps.
Proof.
  induction ps as [|p ps IH].
  - unfold edgeMaskMapLookup, spansMaskMap, spansMask; cbn [fold_right].
    now rewrite PositiveMap.gempty.
  - change (edgeMaskMapLookup (addSpanMask (spansMaskMap ps) p) s =
      N.lor (spanMask s p) (spansMask s ps)).
    now rewrite edgeMaskMapLookup_add, IH.
Qed.

Lemma sameInstance_sym i j : sameInstance i j = sameInstance j i.
Proof.
  unfold sameInstance.
  destruct (instance_id_eq_dec i j); destruct (instance_id_eq_dec j i); congruence.
Qed.

Lemma flat_map_filter_same d i (rows : list (ProcessId * Process)) :
  flat_map (bodyWrites d false)
    (map snd (filter (fun row => sameInstance i (process_owner (snd row))) rows)) =
  flat_map (fun row => if sameInstance (process_owner (snd row)) i
    then bodyWrites d false (snd row) else []) rows.
Proof.
  induction rows as [|row rows IH]; cbn [filter map flat_map]; [reflexivity|].
  rewrite sameInstance_sym.
  destruct (sameInstance (process_owner (snd row)) i); cbn [map flat_map];
    [now rewrite IH|exact IH].
Qed.

Lemma edgeMaskIndexed_agrees d ix i s :
  IndexAgrees d ix -> edgeMaskIndexed ix i s = edgeMask d i s.
Proof.
  intros [Src [_ [_ [_ [_ Rows]]]]].
  unfold edgeMaskIndexed, edgeMaskMapIndexed, edgeMask.
  rewrite spansMaskMap_exact, Src, Rows, flat_map_filter_same. reflexivity.
Qed.

Lemma edgeMaskIndexed_eq d i s :
  edgeMaskIndexed (indexDesign d) i s = edgeMask d i s.
Proof. apply edgeMaskIndexed_agrees, indexDesign_agrees. Qed.

Lemma symbolFullMaskIndexed_agrees d ix s :
  IndexAgrees d ix -> symbolFullMaskIndexed ix s = symbolFullMask d s.
Proof.
  intros [_ [Sym [Sh _]]].
  unfold symbolFullMaskIndexed, symbolFullMask, bitsInIndexed, bitsIn.
  rewrite Sym. destruct (table_lookup symbol_id_eq_dec s (symbol_table d));
    [now rewrite Sh|reflexivity].
Qed.

Lemma symbolFullMaskIndexed_eq d s :
  symbolFullMaskIndexed (indexDesign d) s = symbolFullMask d s.
Proof. apply symbolFullMaskIndexed_agrees, indexDesign_agrees. Qed.

Lemma flopsKeybPureIndexed_agrees d ix i s :
  IndexAgrees d ix -> flopsKeybPureIndexed ix i s = flopsKeyb d i s.
Proof.
  intros [_ [Sym [_ [Comb [Edge _]]]]].
  unfold flopsKeybPureIndexed, flopsKeyb, flopsKeybWith, flopsKeybIndexed.
  change (PositiveMap.find (symbolKey s) (idx_symbols ix)) with (ixSymbol ix s).
  rewrite Sym, Comb, Edge, symbolMap_lookup. reflexivity.
Qed.

Lemma flopsKeybPureIndexed_eq d i s :
  flopsKeybPureIndexed (indexDesign d) i s = flopsKeyb d i s.
Proof. apply flopsKeybPureIndexed_agrees, indexDesign_agrees. Qed.

Lemma maskedFlopsKeybIndexed_agrees d ix i s :
  IndexAgrees d ix -> maskedFlopsKeybIndexed ix i s = maskedFlopsKeyb d i s.
Proof.
  intros [_ [Sym [_ [_ [Edge _]]]]].
  unfold maskedFlopsKeybIndexed, maskedFlopsKeyb, flopsKeybIndexed.
  change (PositiveMap.find (symbolKey s) (idx_symbols ix)) with (ixSymbol ix s).
  rewrite Sym, Edge, symbolMap_lookup. reflexivity.
Qed.

Lemma maskedFlopsKeybIndexed_eq d i s :
  maskedFlopsKeybIndexed (indexDesign d) i s = maskedFlopsKeyb d i s.
Proof. apply maskedFlopsKeybIndexed_agrees, indexDesign_agrees. Qed.

Lemma persistentMaskIndexed_agrees d ix i s :
  IndexAgrees d ix -> persistentMaskIndexed ix i s = persistentMask d i s.
Proof.
  intro Ag. pose proof Ag as [_ [_ [_ [Comb _]]]].
  unfold persistentMaskIndexed, persistentMask.
  rewrite (maskedFlopsKeybIndexed_agrees d ix i s Ag).
  destruct (maskedFlopsKeyb d i s); [|reflexivity].
  rewrite Comb. destruct (writtenb (combWrittenMap d) s);
    [now rewrite (edgeMaskIndexed_agrees d ix i s Ag), (symbolFullMaskIndexed_agrees d ix s Ag)
    |now rewrite (symbolFullMaskIndexed_agrees d ix s Ag)].
Qed.

Lemma persistentMaskIndexed_eq d i s :
  persistentMaskIndexed (indexDesign d) i s = persistentMask d i s.
Proof. apply persistentMaskIndexed_agrees, indexDesign_agrees. Qed.

Lemma canonicalMaskbIndexed_agrees d ix i s v :
  IndexAgrees d ix -> canonicalMaskbIndexed ix i s v = canonicalMaskb d i s v.
Proof.
  intro Ag. unfold canonicalMaskbIndexed, canonicalMaskb.
  rewrite (flopsKeybPureIndexed_agrees d ix i s Ag).
  destruct (flopsKeyb d i s); [reflexivity|].
  now rewrite (persistentMaskIndexed_agrees d ix i s Ag).
Qed.

Lemma canonicalMaskbIndexed_eq d i s v :
  canonicalMaskbIndexed (indexDesign d) i s v = canonicalMaskb d i s v.
Proof. apply canonicalMaskbIndexed_agrees, indexDesign_agrees. Qed.

Lemma canonicalMaskbWithEdgeMap_eq ix i s v :
  canonicalMaskbWithEdgeMap ix (edgeMaskMapIndexed ix i) i s v =
  canonicalMaskbIndexed ix i s v.
Proof.
  unfold canonicalMaskbWithEdgeMap, canonicalMaskbIndexed, persistentMaskIndexed, edgeMaskIndexed.
  destruct (flopsKeybPureIndexed ix i s); [reflexivity|].
  destruct (maskedFlopsKeybIndexed ix i s); [|reflexivity].
  destruct (writtenb (idx_comb ix) s); reflexivity.
Qed.

Lemma canonicalMaskbIndexed_pure ix i s v :
  flopsKeybPureIndexed ix i s = true ->
  canonicalMaskbIndexed ix i s v = true.
Proof. intro H. unfold canonicalMaskbIndexed. now rewrite H. Qed.

Lemma canonicalMaskbWithEdgeMap_pure ix em i s v :
  flopsKeybPureIndexed ix i s = true ->
  canonicalMaskbWithEdgeMap ix em i s v = true.
Proof. intro H. unfold canonicalMaskbWithEdgeMap. now rewrite H. Qed.
