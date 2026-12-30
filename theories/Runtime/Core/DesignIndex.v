From Stdlib Require Import List FMapPositive.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Proofs.StorageLaws.
Require Import Cyclith.Check.Clock.
Require Import Cyclith.Check.Core.Layout.
Require Import Cyclith.Check.Core.Packed.
Require Export Cyclith.Runtime.Core.InitialBase.
Require Import Cyclith.Runtime.Core.StripOrigin.
Require Import Cyclith.Check.Core.Aggregate.
Require Import Cyclith.Activation.Spec.Operators.
Import ListNotations.

(* Index construction keeps the original rows, including provenance.  In
   particular its correctness does not depend on uniqueness or well-formedness. *)
Definition typeKey t := let 'TyId n := t in N.succ_pos n.
Definition fieldKey t := let 'FldId n := t in N.succ_pos n.
Definition functionKey t := let 'FnId n := t in N.succ_pos n.
Definition processKey t := let 'ProcId n := t in N.succ_pos n.
Definition portKey t := let 'PtId n := t in N.succ_pos n.

Definition indexRows {I A} (key : I -> positive) (xs : list (I * A)) :=
  fold_right (fun row m => PositiveMap.add (key (fst row)) (snd row) m)
    (PositiveMap.empty A) xs.

Lemma indexRows_lookup {I A} (key : I -> positive)
    (inj : forall i j, key i = key j -> i = j)
    (dec : forall i j : I, {i = j} + {i <> j}) (xs : list (I * A)) i :
  PositiveMap.find (key i) (indexRows key xs) = table_lookup dec i xs.
Proof.
  induction xs as [|[j v] xs IH]; cbn [indexRows fold_right fst snd table_lookup].
  - apply PositiveMap.gempty.
  - destruct (dec i j) as [->|D].
    + apply PositiveMap.gss.
    + rewrite PositiveMap.gso; [exact IH|]. intro E. apply D. symmetry. now apply inj.
Qed.

Definition cacheValues {I A} (key : I -> positive) (xs : list I) (f : I -> A) :=
  indexRows key (map (fun i => (i, f i)) xs).

(* Store successful results only; an absent key is already the exact None
   result, so runtime lookups need neither the source design nor a fallback. *)
Definition cacheOptions {I A} (key : I -> positive) (xs : list I)
    (f : I -> option A) :=
  fold_right (fun i m => match f i with
    | Some v => PositiveMap.add (key i) v m | None => m end)
    (PositiveMap.empty A) xs.

Lemma cacheOptions_find {I A} (key : I -> positive)
    (inj : forall i j, key i = key j -> i = j)
    (dec : forall i j : I, {i = j} + {i <> j}) xs (f : I -> option A) i :
  PositiveMap.find (key i) (cacheOptions key xs f) =
  if in_dec dec i xs then f i else None.
Proof.
  induction xs as [|j xs IH].
  - apply PositiveMap.gempty.
  - change (PositiveMap.find (key i)
      (match f j with Some v => PositiveMap.add (key j) v (cacheOptions key xs f)
       | None => cacheOptions key xs f end) =
      if in_dec dec i (j :: xs) then f i else None).
    destruct (dec i j) as [E|D].
    + subst j. destruct (f i) eqn:F.
      * rewrite PositiveMap.gss. destruct (in_dec dec i (i :: xs)); [reflexivity|].
        exfalso. apply n. now left.
      * rewrite IH. destruct (in_dec dec i xs), (in_dec dec i (i :: xs)); congruence.
    + destruct (f j); [rewrite PositiveMap.gso by (intro E; apply D; symmetry; now apply inj)|];
        rewrite IH; destruct (in_dec dec i xs), (in_dec dec i (j :: xs));
        try reflexivity; exfalso; simpl in *; intuition congruence.
Qed.

Lemma cacheOptions_lookup {I A} (key : I -> positive)
    (inj : forall i j, key i = key j -> i = j)
    (dec : forall i j : I, {i = j} + {i <> j}) xs (f : I -> option A)
    (outside : forall i, ~ In i xs -> f i = None) i :
  PositiveMap.find (key i) (cacheOptions key xs f) = f i.
Proof.
  rewrite (cacheOptions_find key inj dec).
  destruct (in_dec dec i xs); [reflexivity|symmetry; now apply outside].
Qed.

Definition cached {I A} (key : I -> positive) (m : PositiveMap.t A)
    (fallback : I -> A) i :=
  match PositiveMap.find (key i) m with Some v => v | None => fallback i end.

Lemma cached_values {I A} (key : I -> positive)
    (inj : forall i j, key i = key j -> i = j) xs (f : I -> A) i :
  cached key (cacheValues key xs f) f i = f i.
Proof.
  induction xs as [|j xs IH]; unfold cached, cacheValues, indexRows in *;
    cbn [map fold_right fst snd] in *.
  - now rewrite PositiveMap.gempty.
  - destruct (Pos.eq_dec (key i) (key j)) as [E|D].
    + apply inj in E. subst j. now rewrite PositiveMap.gss.
    + rewrite PositiveMap.gso by congruence. exact IH.
Qed.

(* This is deliberately the RHS of EdgePhase.localEdges, without an Edge
   import: owner comparison direction and row/filter order are preserved. *)
Definition indexedLocalEdges d owner := map snd (filter
  (fun row => sameInstance owner (process_owner (snd row))) (edgeRows d)).

(* Keep exact source lookups for clients. Hot activation lookups only need
   these projections; erase spelling and source ranges before entering Exec. *)
Definition stripSymbol s := Build_Symbol EmptyString (symbol_type s) (symbol_scope s)
  (symbol_owner s) (symbol_definition s) (value_role s) (net_kind s)
  (symbol_lifetime s) (static_value s) stripOrigin.
Definition stripField f := Build_FieldDecl (field_owner f) EmptyString (field_type f)
  (declaration_index f) (packed_lsb_offset f) stripOrigin.
Definition stripPort p := Build_PortDecl (port_owner p) (port_name p) (port_type p)
  (port_direction p) (port_internal p) stripOrigin.

Record DesignIndex := {
  idx_storage : PositiveMap.t Symbol;
  idx_members : PositiveMap.t FieldDecl;
  idx_pins : PositiveMap.t PortDecl;
  idx_types : PositiveMap.t TypeEntry;
  idx_fields : PositiveMap.t FieldDecl;
  idx_symbols : PositiveMap.t Symbol;
  idx_functions : PositiveMap.t Function;
  idx_processes : PositiveMap.t Process;
  idx_ports : PositiveMap.t PortDecl;
  idx_instances : PositiveMap.t InstanceEntry;
  idx_layouts : PositiveMap.t Layout;
  idx_packed : PositiveMap.t PackedInfo;
  idx_dims : PositiveMap.t (DeclRange * positive);
  idx_comb : PositiveMap.t unit;
  idx_edge : InstanceId -> PositiveMap.t unit;
  idx_edge_rows : InstanceId -> list Process;
  idx_source : TypedDesign
}.

Definition edgeOwners d := map (fun row => process_owner (snd row)) (edgeRows d).

Definition indexDesign (d : TypedDesign) : DesignIndex :=
  let ts := map fst (type_table d) in
  let owners := nodup instance_id_eq_dec (edgeOwners d) in
  let edges := cacheValues instanceKey owners (edgeWrittenMap d) in
  let rows := cacheValues instanceKey owners (indexedLocalEdges d) in
  let symbols := symbolMap (symbol_table d) in
  let fields := indexRows fieldKey (field_table d) in
  let ports := indexRows portKey (port_table d) in
  {| idx_storage := PositiveMap.map stripSymbol symbols;
     idx_members := PositiveMap.map stripField fields;
     idx_pins := PositiveMap.map stripPort ports;
     idx_types := indexRows typeKey (type_table d);
     idx_fields := fields;
     idx_symbols := symbols;
     idx_functions := indexRows functionKey (function_table d);
     idx_processes := indexRows processKey (process_table d);
     idx_ports := ports;
     idx_instances := indexRows instanceKey (instance_table d);
     idx_layouts := cacheOptions typeKey ts (shapeOf d);
     idx_packed := cacheOptions typeKey ts (packedAtb d);
     idx_dims := cacheOptions typeKey ts (dimension d (List.length (type_table d)));
     idx_comb := combWrittenMap d;
     idx_edge := cached instanceKey edges (fun _ => PositiveMap.empty unit);
     idx_edge_rows := cached instanceKey rows (fun _ => []);
     idx_source := d |}.

Definition ixShape ix t := PositiveMap.find (typeKey t) (idx_layouts ix).
Definition ixPacked ix t := PositiveMap.find (typeKey t) (idx_packed ix).
Definition ixDim ix t := PositiveMap.find (typeKey t) (idx_dims ix).
Definition ixType ix t := PositiveMap.find (typeKey t) (idx_types ix).
Definition ixSymbol ix i := PositiveMap.find (symbolKey i) (idx_symbols ix).
Definition ixFunction ix i := PositiveMap.find (functionKey i) (idx_functions ix).
Definition ixField ix i := PositiveMap.find (fieldKey i) (idx_fields ix).
Definition ixProcess ix i := PositiveMap.find (processKey i) (idx_processes ix).
Definition ixPort ix i := PositiveMap.find (portKey i) (idx_ports ix).
Definition ixInstance ix i := PositiveMap.find (instanceKey i) (idx_instances ix).

Lemma typeKey_inj i j : typeKey i = typeKey j -> i = j.
Proof.
  destruct i, j. intro H. apply (f_equal Pos.pred_N) in H.
  cbn [typeKey] in H. now rewrite !N.pos_pred_succ in H; subst.
Qed.
Lemma fieldKey_inj i j : fieldKey i = fieldKey j -> i = j.
Proof.
  destruct i, j. intro H. apply (f_equal Pos.pred_N) in H.
  cbn [fieldKey] in H. now rewrite !N.pos_pred_succ in H; subst.
Qed.
Lemma functionKey_inj i j : functionKey i = functionKey j -> i = j.
Proof.
  destruct i, j. intro H. apply (f_equal Pos.pred_N) in H.
  cbn [functionKey] in H. now rewrite !N.pos_pred_succ in H; subst.
Qed.
Lemma processKey_inj i j : processKey i = processKey j -> i = j.
Proof.
  destruct i, j. intro H. apply (f_equal Pos.pred_N) in H.
  cbn [processKey] in H. now rewrite !N.pos_pred_succ in H; subst.
Qed.
Lemma portKey_inj i j : portKey i = portKey j -> i = j.
Proof.
  destruct i, j. intro H. apply (f_equal Pos.pred_N) in H.
  cbn [portKey] in H. now rewrite !N.pos_pred_succ in H; subst.
Qed.

Lemma type_lookup_outside d t : ~ In t (map fst (type_table d)) ->
  table_lookup type_id_eq_dec t (type_table d) = None.
Proof.
  intro H. destruct (table_lookup type_id_eq_dec t (type_table d)) eqn:E; [|reflexivity].
  exfalso. apply H. apply lookup_in in E. now apply (in_map fst) in E.
Qed.

Lemma shapeOf_outside d t : ~ In t (map fst (type_table d)) -> shapeOf d t = None.
Proof.
  intro H. unfold shapeOf. destruct (List.length (type_table d)); [reflexivity|].
  cbn [layoutOf]. now rewrite (type_lookup_outside d t H).
Qed.

Lemma packedAtb_outside d t : ~ In t (map fst (type_table d)) -> packedAtb d t = None.
Proof.
  intro H. unfold packedAtb. change (match shapeOf d t with
    | Some (Packed p) => Some p | _ => None end = None).
  now rewrite (shapeOf_outside d t H).
Qed.

Lemma dimension_outside d fuel t : ~ In t (map fst (type_table d)) ->
  dimension d fuel t = None.
Proof.
  intro H. destruct fuel; [reflexivity|]. cbn [dimension].
  unfold resolve. destruct (List.length (type_table d)); [reflexivity|].
  cbn [underlying]. now rewrite (type_lookup_outside d t H).
Qed.

Lemma ixShape_eq d t : ixShape (indexDesign d) t = shapeOf d t.
Proof.
  apply (cacheOptions_lookup typeKey typeKey_inj type_id_eq_dec).
  intros i H. now apply shapeOf_outside.
Qed.
Lemma ixPacked_eq d t : ixPacked (indexDesign d) t = packedAtb d t.
Proof.
  apply (cacheOptions_lookup typeKey typeKey_inj type_id_eq_dec).
  intros i H. now apply packedAtb_outside.
Qed.
Lemma ixDim_eq d t : ixDim (indexDesign d) t = dimension d (List.length (type_table d)) t.
Proof.
  apply (cacheOptions_lookup typeKey typeKey_inj type_id_eq_dec).
  intros i H. now apply dimension_outside.
Qed.
Lemma ixType_eq d t : ixType (indexDesign d) t = table_lookup type_id_eq_dec t (type_table d).
Proof. apply indexRows_lookup, typeKey_inj. Qed.
Lemma ixSymbol_eq d i : ixSymbol (indexDesign d) i = table_lookup symbol_id_eq_dec i (symbol_table d).
Proof. apply symbolMap_lookup. Qed.
Lemma ixFunction_eq d i : ixFunction (indexDesign d) i = table_lookup function_id_eq_dec i (function_table d).
Proof. apply indexRows_lookup, functionKey_inj. Qed.
Lemma ixField_eq d i : ixField (indexDesign d) i = table_lookup field_id_eq_dec i (field_table d).
Proof. apply indexRows_lookup, fieldKey_inj. Qed.
Lemma ixProcess_eq d i : ixProcess (indexDesign d) i = table_lookup process_id_eq_dec i (process_table d).
Proof. apply indexRows_lookup, processKey_inj. Qed.
Lemma ixPort_eq d i : ixPort (indexDesign d) i = table_lookup port_id_eq_dec i (port_table d).
Proof. apply indexRows_lookup, portKey_inj. Qed.
Lemma ixInstance_eq d i : ixInstance (indexDesign d) i = table_lookup instance_id_eq_dec i (instance_table d).
Proof. apply indexRows_lookup, instanceKey_inj. Qed.
Lemma idx_comb_eq d : idx_comb (indexDesign d) = combWrittenMap d.
Proof. reflexivity. Qed.

Lemma cacheValues_missing {I A} (key : I -> positive) xs (f : I -> A) i :
  PositiveMap.find (key i) (cacheValues key xs f) = None -> ~ In i xs.
Proof.
  induction xs as [|j xs IH]; [cbn; tauto|].
  cbn [cacheValues indexRows map fold_right fst snd].
  destruct (Pos.eq_dec (key i) (key j)) as [E|D].
  - rewrite <- E, PositiveMap.gss. discriminate.
  - rewrite PositiveMap.gso by congruence.
    intros H [J|J]; [subst j; contradiction|now apply (IH H)].
Qed.

Lemma cached_values_default {I A} (key : I -> positive)
    (inj : forall i j, key i = key j -> i = j) xs (f fallback : I -> A)
    (outside : forall i, ~ In i xs -> f i = fallback i) i :
  cached key (cacheValues key xs f) fallback i = f i.
Proof.
  pose proof (cached_values key inj xs f i) as H.
  unfold cached in *. destruct (PositiveMap.find (key i) (cacheValues key xs f)) eqn:E.
  - exact H.
  - symmetry. apply outside. now apply (cacheValues_missing key xs f i).
Qed.

Lemma edgeWrittenMap_outside d i : ~ In i (edgeOwners d) ->
  edgeWrittenMap d i = PositiveMap.empty unit.
Proof.
  unfold edgeWrittenMap, edgeOwners.
  induction (edgeRows d) as [|[k p] rows IH]; cbn [map flat_map fst snd].
  - reflexivity.
  - intros H. destruct (instance_id_eq_dec (process_owner p) i) as [E|D].
    + exfalso. apply H. now left.
    + apply IH. intro M. apply H. now right.
Qed.

Lemma indexedLocalEdges_outside d i : ~ In i (edgeOwners d) ->
  indexedLocalEdges d i = [].
Proof.
  unfold indexedLocalEdges, edgeOwners.
  induction (edgeRows d) as [|[k p] rows IH]; cbn [map filter snd].
  - reflexivity.
  - intros H. unfold sameInstance at 1.
    destruct (instance_id_eq_dec i (process_owner p)) as [E|D].
    + exfalso. apply H. now left.
    + cbn. apply IH. intro M. apply H. now right.
Qed.

Lemma idx_edge_eq d i : idx_edge (indexDesign d) i = edgeWrittenMap d i.
Proof.
  apply cached_values_default; [apply instanceKey_inj|].
  intros j H. apply edgeWrittenMap_outside. intro M. apply H. now apply nodup_In.
Qed.

Lemma idx_edge_rows_eq d i : idx_edge_rows (indexDesign d) i =
  map snd (filter (fun row => sameInstance i (process_owner (snd row))) (edgeRows d)).
Proof.
  change (cached instanceKey
    (cacheValues instanceKey (nodup instance_id_eq_dec (edgeOwners d)) (indexedLocalEdges d))
    (fun _ => []) i = indexedLocalEdges d i).
  apply cached_values_default; [apply instanceKey_inj|].
  intros j H. apply indexedLocalEdges_outside. intro M. apply H. now apply nodup_In.
Qed.

Lemma idx_source_eq d : idx_source (indexDesign d) = d.
Proof. reflexivity. Qed.

Definition ixStorage ix i := PositiveMap.find (symbolKey i) (idx_storage ix).
Definition ixMember ix i := PositiveMap.find (fieldKey i) (idx_members ix).
Definition ixPin ix i := PositiveMap.find (portKey i) (idx_pins ix).

Lemma ixStorage_eq d i : ixStorage (indexDesign d) i =
  option_map stripSymbol (table_lookup symbol_id_eq_dec i (symbol_table d)).
Proof. rewrite <- ixSymbol_eq. apply PositiveMap.gmapi. Qed.
Lemma ixMember_eq d i : ixMember (indexDesign d) i =
  option_map stripField (table_lookup field_id_eq_dec i (field_table d)).
Proof. rewrite <- ixField_eq. apply PositiveMap.gmapi. Qed.
Lemma ixPin_eq d i : ixPin (indexDesign d) i =
  option_map stripPort (table_lookup port_id_eq_dec i (port_table d)).
Proof. rewrite <- ixPort_eq. apply PositiveMap.gmapi. Qed.
