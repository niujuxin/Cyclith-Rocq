From Stdlib Require Import List Bool NArith ZArith FMapPositive Sorting.Permutation Lia.
Require Export Cyclith.Runtime.Core.Initial.
Require Export Cyclith.Activation.Masked.Storage.
Require Export Cyclith.Runtime.Comb.ConcreteCombBase.
Require Import Cyclith.Runtime.Comb.CombCanonical.
Require Export Cyclith.Runtime.Comb.CombSettling.
Import ListNotations.

Definition partialNode path snap : Result PartialEnv :=
  take node <- require (descend path (treeData snap));
  let masks := match descend path (treeMasks snap) with
    | Some node => variables node | None => PositiveMap.empty Value end in
  Done (mkPartialEnv (enter node) (PositiveMap.map linearValue masks)
    (PositiveMap.empty N)).

Definition savePartialNode path snap e :=
  take data <- updateAt path (fun n => Done (save n (partialData e))) (treeData snap);
  (* Materialize a mask node with the same hierarchy as data. Unlike data,
     missing mask subtrees mean full, and therefore may be allocated here. *)
  let fix saveMasks path data masks :=
    match path with
    | [] => Node (PositiveMap.fold (fun k v acc =>
          let m := match PositiveMap.find k (partialMasks e) with
            | Some m => m | None => N.ones (linearWidth v) end in
          PositiveMap.add k (buildMaskValue v m) acc)
        (own (partialData e)) (PositiveMap.empty Value))
        (let 'Node _ cs := masks in cs)
    | i::rest => match HMap.child data i with
      | None => masks
      | Some sub => let old := match HMap.child masks i with
          | Some t => t | None => emptyTree end in
        install masks i (saveMasks rest sub old) end
    end in
  Done (mkPartialHMap data (saveMasks path data (treeMasks snap))).

(* Fast path-batched savePartialNode: avoids calling buildMaskValue/bits.of_Z on
   untouched keys whose existing mask entry already matches the value shape. *)
Fixpoint sameMaskShape (v mv : Value) : bool :=
  match v, mv with
  | VBits b, VBits mb => Pos.eqb (szWidth b) (szWidth mb)
  | VArray xs, VArray ms =>
      (fix go xs ms :=
        match xs, ms with
        | [], [] => true
        | x :: xr, m :: mr => sameMaskShape x m && go xr mr
        | _, _ => false
        end) xs ms
  | _, _ => false
  end.

Lemma linearWidth_sameMaskShape v mv :
  sameMaskShape v mv = true -> linearWidth v = linearWidth mv.
Proof.
  revert v mv. fix IH 1. intros [b|xs] [mb|ms];
    cbn [sameMaskShape linearWidth]; try discriminate.
  - intro E. apply Pos.eqb_eq in E. now f_equal.
  - revert ms. induction xs as [|x xr IHL]; intros [|m mr]; cbn;
      try discriminate; [reflexivity|].
    rewrite andb_true_iff. intros [H1 H2].
    rewrite (IH x m H1). f_equal. exact (IHL mr H2).
Qed.

Lemma linearValue_high_zero v i :
  (linearWidth v <= i)%N -> N.testbit (linearValue v) i = false.
Proof.
  revert v i. fix IH 1. intros [b|xs] i Hi;
    cbn [linearWidth linearValue] in *.
  - pose proof (bits.unsigned_range (szValue b) ltac:(lia)) as [Lo Up].
    replace (N.testbit (Z.to_N (Zmod.unsigned (szValue b))) i)
      with (Z.testbit (Zmod.unsigned (szValue b)) (Z.of_N i))
      by (rewrite <- Z.testbit_of_N, Z2N.id by exact Lo; reflexivity).
    destruct (Z.eq_dec (Zmod.unsigned (szValue b)) 0) as [Z0|NZ].
    + rewrite Z0. apply Z.bits_0.
    + apply Z.bits_above_log2; [lia|].
      assert (L : (Z.log2 (Zmod.unsigned (szValue b)) < Z.pos (szWidth b))%Z)
        by (apply Z.log2_lt_pow2; lia).
      lia.
  - revert i Hi. induction xs as [|x xr IHL]; intros i Hi; cbn in *.
    + reflexivity.
    + rewrite N.lor_spec.
      assert (L : N.testbit (linearValue x) i = false) by (apply IH; lia).
      rewrite L, Bool.orb_false_l.
      destruct (N.lt_ge_cases i (linearWidth x)) as [Lt|Ge].
      * lia.
      * rewrite N.shiftl_spec_high' by exact Ge.
        apply IHL; lia.
Qed.

Lemma buildMaskValue_low v m1 m2 :
  (forall i, (i < linearWidth v)%N -> N.testbit m1 i = N.testbit m2 i) ->
  buildMaskValue v m1 = buildMaskValue v m2.
Proof.
  revert v m1 m2. fix IH 1. intros [b|xs] m1 m2 H;
    cbn [buildMaskValue linearWidth] in *.
  - do 2 f_equal. apply Zmod.unsigned_inj.
    rewrite !bits.unsigned_of_Z.
    apply Z.bits_inj. intro j.
    destruct (Z_lt_ge_dec j 0) as [Neg|Nonneg].
    + rewrite !Z.testbit_neg_r by exact Neg. reflexivity.
    + destruct (Z_lt_ge_dec j (Z.pos (szWidth b))) as [Lt|Ge].
      * rewrite !Z.mod_pow2_bits_low by exact Lt.
        rewrite <- (Z2N.id j ltac:(lia)), !Z.testbit_of_N. apply H. lia.
      * rewrite !Z.mod_pow2_bits_high by lia. reflexivity.
  - f_equal. revert m1 m2 H. induction xs as [|x xr IHL]; intros m1 m2 H; cbn in *;
      [reflexivity|].
    f_equal.
    + apply IH. intros i Hi. apply H. lia.
    + apply IHL. intros i Hi.
      rewrite !N.shiftr_spec by apply N.le_0_l. apply H. lia.
Qed.

Lemma sameMaskShape_buildMaskValue v mv :
  sameMaskShape v mv = true ->
  buildMaskValue v (linearValue mv) = mv.
Proof.
  revert v mv. fix IH 1. intros [b|xs] [mb|ms];
    cbn [sameMaskShape buildMaskValue linearValue]; try discriminate.
  - intro E. apply Pos.eqb_eq in E. destruct b as [wb vb], mb as [wmb vmb]; cbn in E.
    subst wmb. do 2 f_equal. apply Zmod.unsigned_inj.
    pose proof (bits.unsigned_range vmb ltac:(lia)) as R.
    rewrite Z2N.id by (exact (proj1 R)).
    apply bits.unsigned_of_Z_small; exact R.
  - revert ms. induction xs as [|x xr IHL]; intros [|m mr]; cbn;
      try discriminate; [reflexivity|].
    rewrite andb_true_iff. intros [H1 H2].
    pose proof (linearWidth_sameMaskShape x m H1) as W.
    f_equal. f_equal.
    + transitivity (buildMaskValue x (linearValue m)).
      * apply buildMaskValue_low. intros i Hi.
        rewrite N.lor_spec, N.shiftl_spec_low by (rewrite <- W; exact Hi).
        apply Bool.orb_false_r.
      * exact (IH x m H1).
    + assert (Sh : N.shiftr (N.lor (linearValue m)
        (N.shiftl (fold_right (fun x0 n => N.lor (linearValue x0) (N.shiftl n (linearWidth x0))) 0%N mr)
                  (linearWidth m))) (linearWidth x) =
        fold_right (fun x0 n => N.lor (linearValue x0) (N.shiftl n (linearWidth x0))) 0%N mr).
      { apply N.bits_inj. intro i.
        rewrite N.shiftr_spec, N.lor_spec, W by apply N.le_0_l.
        rewrite linearValue_high_zero by lia.
        rewrite Bool.orb_false_l.
        rewrite N.shiftl_spec_high' by lia.
        f_equal. lia. }
      rewrite Sh.
      specialize (IHL mr H2). injection IHL as IHL. exact IHL.
Qed.

Definition saveMasksNodeFast (baseMvs : ValueMap) (dirty : PositiveMap.t unit)
    (e : PartialEnv) : ValueMap :=
  PositiveMap.fold (fun k v acc =>
    let mv_opt :=
      match PositiveMap.find k dirty with
      | Some _ => None
      | None => PositiveMap.find k baseMvs
      end in
    let val :=
      match mv_opt with
      | Some mv =>
          if sameMaskShape v mv then mv
          else
            let m := match PositiveMap.find k (partialMasks e) with
              | Some m => m | None => N.ones (linearWidth v) end in
            buildMaskValue v m
      | None =>
          let m := match PositiveMap.find k (partialMasks e) with
            | Some m => m | None => N.ones (linearWidth v) end in
          buildMaskValue v m
      end in
    PositiveMap.add k val acc) (own (partialData e)) (PositiveMap.empty Value).

Definition EnvMatchesMasks (baseMvs : ValueMap) (dirty : PositiveMap.t unit)
    (e : PartialEnv) : Prop :=
  forall k mv,
    PositiveMap.find k dirty = None ->
    PositiveMap.find k baseMvs = Some mv ->
    PositiveMap.find k (partialMasks e) = Some (linearValue mv).

Lemma saveMasksNodeFast_eq baseMvs dirty e :
  EnvMatchesMasks baseMvs dirty e ->
  saveMasksNodeFast baseMvs dirty e =
  PositiveMap.fold (fun k v acc =>
    let m := match PositiveMap.find k (partialMasks e) with
      | Some m => m | None => N.ones (linearWidth v) end in
    PositiveMap.add k (buildMaskValue v m) acc)
    (own (partialData e)) (PositiveMap.empty Value).
Proof.
  intro Hmatch. unfold saveMasksNodeFast. rewrite !PositiveMap.fold_1.
  generalize (PositiveMap.empty Value).
  induction (PositiveMap.elements (own (partialData e))) as [|[k v] rest IH];
    intro acc; cbn [fold_left]; [reflexivity|].
  cbn [fst snd].
  replace (match match PositiveMap.find k dirty with
      | Some _ => None | None => PositiveMap.find k baseMvs end with
    | Some mv => if sameMaskShape v mv then mv
        else buildMaskValue v match PositiveMap.find k (partialMasks e) with
          | Some m => m | None => N.ones (linearWidth v) end
    | None => buildMaskValue v match PositiveMap.find k (partialMasks e) with
        | Some m => m | None => N.ones (linearWidth v) end end)
    with (buildMaskValue v match PositiveMap.find k (partialMasks e) with
      | Some m => m | None => N.ones (linearWidth v) end).
  - apply IH.
  - destruct (PositiveMap.find k dirty) eqn:HD; [reflexivity|].
    destruct (PositiveMap.find k baseMvs) as [mv|] eqn:HM; [|reflexivity].
    destruct (sameMaskShape v mv) eqn:HS; [|reflexivity].
    rewrite (Hmatch k mv HD HM). apply sameMaskShape_buildMaskValue. exact HS.
Qed.

Definition savePartialNodeFast path snap (dirty : PositiveMap.t unit) e :=
  take data <- updateAt path (fun n => Done (save n (partialData e))) (treeData snap);
  let fix saveMasks path data masks :=
    match path with
    | [] =>
        let baseMvs := variables masks in
        Node (saveMasksNodeFast baseMvs dirty e)
          (let 'Node _ cs := masks in cs)
    | i :: rest => match HMap.child data i with
      | None => masks
      | Some sub => let old := match HMap.child masks i with
          | Some t => t | None => emptyTree end in
        install masks i (saveMasks rest sub old) end
    end in
  Done (mkPartialHMap data (saveMasks path data (treeMasks snap))).

Lemma savePartialNodeFast_eq path snap dirty e :
  (match descend path (treeMasks snap) with
   | None => True
   | Some node => EnvMatchesMasks (variables node) dirty e
   end) ->
  savePartialNodeFast path snap dirty e = savePartialNode path snap e.
Proof.
  intro Hmatch. unfold savePartialNodeFast, savePartialNode.
  destruct (updateAt path _ (treeData snap)) as [data| | | |]; cbn [next]; try reflexivity.
  assert (Hsave : forall p d m,
    (match descend p m with
     | None => True
     | Some node => EnvMatchesMasks (variables node) dirty e
     end) ->
    (fix saveMasks p0 d0 m0 :=
      match p0 with
      | [] =>
          let baseMvs := variables m0 in
          Node (saveMasksNodeFast baseMvs dirty e) (let 'Node _ cs := m0 in cs)
      | i :: rest => match HMap.child d0 i with
        | None => m0
        | Some sub => let old := match HMap.child m0 i with
            | Some t => t | None => emptyTree end in
          install m0 i (saveMasks rest sub old) end
      end) p d m =
    (fix saveMasks p0 d0 m0 :=
      match p0 with
      | [] => Node (PositiveMap.fold (fun k v acc =>
            let mk := match PositiveMap.find k (partialMasks e) with
              | Some mk => mk | None => N.ones (linearWidth v) end in
            PositiveMap.add k (buildMaskValue v mk) acc)
          (own (partialData e)) (PositiveMap.empty Value))
          (let 'Node _ cs := m0 in cs)
      | i :: rest => match HMap.child d0 i with
        | None => m0
        | Some sub => let old := match HMap.child m0 i with
            | Some t => t | None => emptyTree end in
          install m0 i (saveMasks rest sub old) end
      end) p d m).
  { intro p. induction p as [|i rest IH]; intros d m Hm; cbn [descend] in Hm |- *.
    - destruct m as [mv mc]; cbn [variables] in Hm |- *.
      f_equal. exact (saveMasksNodeFast_eq mv dirty e Hm).
    - destruct (HMap.child d i) as [sub|]; [|reflexivity].
      destruct (HMap.child m i) as [t|] eqn:Ht; f_equal; apply IH.
      + exact Hm.
      + clear -Ht. induction rest; cbn [descend]; [|unfold HMap.child, emptyTree; rewrite PositiveMap.gempty; exact I].
        intros k mv _ F. rewrite PositiveMap.gempty in F. discriminate. }
  f_equal. f_equal. exact (Hsave path data (treeMasks snap) Hmatch).
Qed.

Definition applyWrite d snap w :=
  take e <- partialNode (write_path w) snap;
  take after <- store d e (write_address w) (write_value w);
  savePartialNode (write_path w) snap after.
Fixpoint applyEffect d snap (ws : CombEffect) := match ws with
  | [] => Done snap
  | w::rest => take mid <- applyWrite d snap w; applyEffect d mid rest end.

(** Publication preserves the source order of a single driver's log. Only
    the outer list is canonicalized. Thus intra-process overwrites remain
    legal; even equal-valued cross-driver overlaps are rejected. *)
Lemma applyEffect_nil d s : applyEffect d s [] = Done s.
Proof. reflexivity. Qed.

(** Information refinement is expressed through lane observations, rather
    than representation equality of the underlying finite maps. *)
Definition laneObservation snap path key bit : option bool :=
  match descend path (treeData snap) with
  | None => None
  | Some node => match PositiveMap.find key (variables node) with
    | None => None
    | Some v =>
      let mask := match descend path (treeMasks snap) with
        | None => N.ones (linearWidth v)
        | Some ms => match PositiveMap.find key (variables ms) with
          | None => N.ones (linearWidth v) | Some m => linearValue m end end in
      if N.ltb bit (linearWidth v) && N.testbit mask bit
      then Some (N.testbit (linearValue v) bit) else None end end.
Definition SnapshotRefines a b := forall path key bit value,
  laneObservation a path key bit = Some value ->
  laneObservation b path key bit = Some value.
Lemma snapshotRefines_refl a : SnapshotRefines a a.
Proof. firstorder. Qed.
Lemma snapshotRefines_trans a b c :
  SnapshotRefines a b -> SnapshotRefines b c -> SnapshotRefines a c.
Proof. unfold SnapshotRefines; eauto. Qed.
Definition laneAgrees before after path key bit :=
  match laneObservation before path key bit with
  | None => true
  | Some b => match laneObservation after path key bit with
    | None => false | Some c => Bool.eqb b c end end.
Fixpoint treeDepth (tree : HMap) : nat :=
  let 'Node _ cs := tree in
  S ((fix depth (t : PositiveMap.tree HMap) : nat :=
    match t with
    | PositiveMap.Leaf _ => 0
    | PositiveMap.Node l v r => Nat.max (depth l)
        (Nat.max (match v with Some sub => treeDepth sub | None => 0 end) (depth r))
    end) cs).
Definition partialSame a b :=
  snapshotIdentical (treeData a) (treeData b) &&
  snapshotIdentical (treeMasks a) (treeMasks b).
Lemma partialSame_spec a b : partialSame a b = true <-> a = b.
Proof.
  unfold partialSame. rewrite andb_true_iff, !snapshotIdentical_spec.
  destruct a,b; cbn; split; [intros [-> ->]; reflexivity|intro H; inversion H; auto].
Qed.
Definition optionalTreeSame a b := match a,b with
  | None,None => true
  | Some x,Some y => snapshotIdentical x y
  | _,_ => false end.
Lemma optionalTreeSame_spec a b : optionalTreeSame a b = true -> a = b.
Proof.
  destruct a,b; cbn; try discriminate; auto.
  rewrite snapshotIdentical_spec. congruence.
Qed.
Definition subtreeSame before after path :=
  optionalTreeSame (descend path (treeData before)) (descend path (treeData after)) &&
  optionalTreeSame (descend path (treeMasks before)) (descend path (treeMasks after)).
Lemma descend_append prefix suffix tree :
  descend (prefix++suffix) tree =
    match descend prefix tree with Some node => descend suffix node | None => None end.
Proof. revert tree. induction prefix; intros tree; cbn; auto.
  destruct (HMap.child tree a); auto. Qed.
Lemma subtreeSame_observations a b prefix : subtreeSame a b prefix = true ->
  forall suffix key bit,
  laneObservation a (prefix++suffix) key bit =
  laneObservation b (prefix++suffix) key bit.
Proof.
  unfold subtreeSame. rewrite andb_true_iff.
  intros [D M]. apply optionalTreeSame_spec in D.
  apply optionalTreeSame_spec in M. intros suffix key bit.
  unfold laneObservation. rewrite !descend_append, D,M. reflexivity.
Qed.
Fixpoint informationCheckAt fuel path before after :=
  if subtreeSame before after path then true else
  match fuel with
  | 0 => false
  | S rest => match descend path (treeData before) with
    | None => true
    | Some (Node vs cs) =>
      forallb (fun kv => forallb (fun bit =>
        laneAgrees before after path (fst kv) (N.of_nat bit))
        (seq 0 (N.to_nat (linearWidth (snd kv))))) (PositiveMap.elements vs) &&
      forallb (fun kv => informationCheckAt rest
        (path ++ [instanceOfKey (fst kv)]) before after) (PositiveMap.elements cs)
    end end.
Lemma instanceKey_inverse k : instanceKey (instanceOfKey k) = k.
Proof. unfold instanceOfKey. cbn [instanceKey]. assert (E : N.pos (N.succ_pos (Pos.pred_N k)) = N.pos k). { rewrite N.succ_pos_spec, N.succ_pos_pred. reflexivity. } change (N.succ_pos (Pos.pred_N k) = k). congruence. Qed.
Lemma laneAgrees_sound a b path key bit value :
  laneAgrees a b path key bit = true ->
  laneObservation a path key bit = Some value ->
  laneObservation b path key bit = Some value.
Proof.
  unfold laneAgrees. destruct (laneObservation a path key bit);
    try discriminate.
  destruct (laneObservation b path key bit); try discriminate.
  intros E H. destruct b0,b1; cbn in E; try discriminate; congruence.
Qed.
Lemma laneObservation_present s path key bit value :
  laneObservation s path key bit = Some value ->
  exists node v, descend path (treeData s) = Some node /\
    PositiveMap.find key (variables node) = Some v /\
    (bit < linearWidth v)%N.
Proof.
  unfold laneObservation. destruct (descend path (treeData s)) as [node|];
    try discriminate.
  destruct (PositiveMap.find key (variables node)) as [v|] eqn:V; try discriminate.
  destruct (_ && _) eqn:E; try discriminate.
  intro H. apply andb_true_iff in E as [E _]. apply N.ltb_lt in E.
  exists node,v; auto.
Qed.
Lemma informationCheckAt_sound fuel prefix a b :
  informationCheckAt fuel prefix a b = true ->
  forall suffix key bit value,
    laneObservation a (prefix++suffix) key bit = Some value ->
    laneObservation b (prefix++suffix) key bit = Some value.
Proof.
  revert prefix. induction fuel as [|fuel IH]; intros prefix C suffix key bit value O;
    cbn [informationCheckAt] in C.
  - destruct (subtreeSame a b prefix) eqn:S; [|discriminate].
    rewrite <- (subtreeSame_observations _ _ _ S). exact O.
  - destruct (subtreeSame a b prefix) eqn:S.
    { rewrite <- (subtreeSame_observations _ _ _ S). exact O. }
  destruct (descend prefix (treeData a)) as [[vs cs]|] eqn:D.
  2: { apply laneObservation_present in O as [node [v [O _]]].
       rewrite descend_append, D in O. discriminate. }
  apply andb_true_iff in C as [L R].
  destruct suffix as [|child suffix].
  + rewrite app_nil_r in *. apply laneObservation_present in O as P.
    destruct P as [node [v [P [V B]]]]. rewrite D in P. inversion P; subst node.
    apply forallb_forall with (x:=(key,v)) in L.
    2: { apply PositiveMap.elements_correct. exact V. }
    apply forallb_forall with (x:=N.to_nat bit) in L.
    2: { apply in_seq. split; [lia|]. cbn.
         apply (proj1 (Nat.compare_lt_iff _ _)).
         rewrite <- N2Nat.inj_compare. now apply N.compare_lt_iff. }
    rewrite N2Nat.id in L. eapply laneAgrees_sound; eauto.
  + apply laneObservation_present in O as P.
    destruct P as [node [v [P _]]]. rewrite descend_append,D in P.
    cbn [descend] in P. unfold HMap.child in P; cbn in P.
    destruct (PositiveMap.find (instanceKey child) cs) as [sub|] eqn:F;
      [|discriminate].
    apply forallb_forall with (x:=(instanceKey child,sub)) in R.
    2: { now apply PositiveMap.elements_correct. }
    cbn in R. assert (K : instanceOfKey (instanceKey child) = child).
    { destruct child as [n]. unfold instanceOfKey,instanceKey.
      now rewrite N.pos_pred_succ. }
    rewrite K in R. specialize (IH _ R suffix key bit value).
    rewrite <- app_assoc in IH. cbn in IH. now apply IH.
Qed.
Corollary informationCheck_sound a b :
  informationCheckAt (treeDepth (treeData a)) [] a b = true ->
  SnapshotRefines a b.
Proof. intro C. unfold SnapshotRefines.
  exact (informationCheckAt_sound _ [] _ _ C). Qed.

Fixpoint knownCountAt fuel path snap : nat :=
  match fuel with
  | 0 => 0
  | S rest => match descend path (treeData snap) with
    | None => 0
    | Some (Node vs cs) =>
      fold_right Nat.add 0
        (map (fun kv => length (filter (fun bit =>
          match laneObservation snap path (fst kv) (N.of_nat bit) with
          | Some _ => true | None => false end)
          (seq 0 (N.to_nat (linearWidth (snd kv)))))) (PositiveMap.elements vs)) +
      fold_right Nat.add 0 (map (fun kv => knownCountAt rest
        (path++[instanceOfKey (fst kv)]) snap) (PositiveMap.elements cs))
    end end.
Definition knownCount snap := knownCountAt (treeDepth (treeData snap)) [] snap.
Definition mergeEffectsUnchecked d snapshot es :=
  let es := canonicalEffects es in
  if disjointEffects es then
    match hardErrors (map (applyWrite d snapshot) (concat es)) with
    | 0 => applyEffect d snapshot (concat es)
    | rank => raiseHard rank end
  else Invalid.

(** Repeated identical publication is accepted; changing an already known
    lane fails closed. Check after complete logs, not intermediate writes. *)
Definition mergeEffects d snapshot es :=
  take after <- mergeEffectsUnchecked d snapshot es;
  if informationCheckAt (treeDepth (treeData snapshot)) [] snapshot after then
    if Nat.ltb (knownCount snapshot) (knownCount after) then Done after
    else if informationCheckAt (treeDepth (treeData after)) [] after snapshot
         then Done snapshot else Invalid
  else Invalid.
Theorem mergeEffects_permutation d snap xs ys : Permutation xs ys ->
  mergeEffects d snap xs = mergeEffects d snap ys.
Proof.
  intro P. unfold mergeEffects, mergeEffectsUnchecked.
  now rewrite (canonicalEffects_perm _ _ P).
Qed.
Lemma mergeEffects_overlap d snap es : disjointEffects es = false ->
  mergeEffects d snap es = Invalid.
Proof.
  intro D. unfold mergeEffects, mergeEffectsUnchecked.
  rewrite <- (disjointEffects_permutation _ _ (canonicalEffects_permutation es)), D.
  reflexivity.
Qed.
Theorem mergeEffects_inflationary d snap es after :
  mergeEffects d snap es = Done after -> SnapshotRefines snap after.
Proof.
  unfold mergeEffects. destruct (mergeEffectsUnchecked d snap es) as [mid| | | |];
    cbn [next]; try discriminate.
  destruct (informationCheckAt (treeDepth (treeData snap)) [] snap mid) eqn:C;
    [|discriminate].
  destruct (Nat.ltb (knownCount snap) (knownCount mid)).
  - intro E; inversion E; subst. now apply informationCheck_sound.
  - destruct (informationCheckAt (treeDepth (treeData mid)) [] mid snap);
      [|discriminate]. intro E; inversion E; subst. apply snapshotRefines_refl.
Qed.
Theorem mergeEffects_strict_growth d snap es after :
  mergeEffects d snap es = Done after -> after <> snap ->
  knownCount snap < knownCount after.
Proof.
  unfold mergeEffects. destruct (mergeEffectsUnchecked d snap es) as [mid| | | |];
    cbn [next]; try discriminate.
  destruct (informationCheckAt (treeDepth (treeData snap)) [] snap mid);
    [|discriminate].
  destruct (Nat.ltb (knownCount snap) (knownCount mid)) eqn:G.
  - intros E N. inversion E; subst. now apply Nat.ltb_lt.
  - destruct (informationCheckAt (treeDepth (treeData mid)) [] mid snap);
      [|discriminate]. intros E N. inversion E; subst. contradiction.
Qed.
Lemma mergeEffects_no_growth_identical d snap es after :
  mergeEffects d snap es = Done after ->
  knownCount after <= knownCount snap -> after = snap.
Proof.
  intros M B. destruct (partialSame after snap) eqn:E.
  - now apply partialSame_spec.
  - assert (after <> snap) by (intro H; subst;
      assert (partialSame snap snap = true) by (apply partialSame_spec; reflexivity);
      congruence).
    pose proof (mergeEffects_strict_growth _ _ _ _ M H). lia.
Qed.

Fixpoint laneCapacityAt fuel path snap : nat :=
  match fuel with
  | 0 => 0
  | S rest => match descend path (treeData snap) with
    | None => 0
    | Some (Node vs cs) =>
      fold_right Nat.add 0
        (map (fun kv => N.to_nat (linearWidth (snd kv))) (PositiveMap.elements vs)) +
      fold_right Nat.add 0 (map (fun kv => laneCapacityAt rest
        (path++[instanceOfKey (fst kv)]) snap) (PositiveMap.elements cs))
    end end.
Definition laneCapacity snap := laneCapacityAt (treeDepth (treeData snap)) [] snap.
Lemma sum_map_bound {A} (f g : A -> nat) xs :
  (forall x, In x xs -> f x <= g x) ->
  fold_right Nat.add 0 (map f xs) <= fold_right Nat.add 0 (map g xs).
Proof.
  intro H. induction xs; cbn; [lia|].
  assert (f a <= g a) by (apply H; now left).
  assert (fold_right Nat.add 0 (map f xs) <= fold_right Nat.add 0 (map g xs)).
  { apply IHxs. intros; apply H; now right. } lia.
Qed.
Lemma knownCountAt_bounded fuel path snap :
  knownCountAt fuel path snap <= laneCapacityAt fuel path snap.
Proof.
  revert path. induction fuel; intro path; cbn [knownCountAt laneCapacityAt]; [lia|].
  destruct (descend path (treeData snap)) as [[vs cs]|]; [|lia].
  apply Nat.add_le_mono.
  - apply sum_map_bound. intros [k v] I. cbn.
    pose proof (filter_length (fun bit => match laneObservation snap path k (N.of_nat bit) with Some _ => true | None => false end) (seq 0 (N.to_nat (linearWidth v)))) as F. rewrite length_seq in F. lia.
  - apply sum_map_bound. intros [k t] I. apply IHfuel.
Qed.
Theorem knownCount_bounded snap : knownCount snap <= laneCapacity snap.
Proof. apply knownCountAt_bounded. Qed.
Lemma subtreeSame_refl snap path : subtreeSame snap snap path = true.
Proof.
  unfold subtreeSame. apply andb_true_iff; split;
    destruct (descend path _) as [node|]; cbn; auto;
    apply snapshotIdentical_spec; reflexivity.
Qed.
Lemma informationCheckAt_refl fuel path snap :
  informationCheckAt fuel path snap snap = true.
Proof. destruct fuel; cbn [informationCheckAt]; now rewrite subtreeSame_refl. Qed.
