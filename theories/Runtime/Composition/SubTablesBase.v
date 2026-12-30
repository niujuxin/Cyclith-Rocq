From Stdlib Require Import List Bool FMapPositive.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Runtime.Core.InitialBase Cyclith.Runtime.Cycle.MTrsBase.
Require Import Cyclith.Runtime.Comb.ExternalComb.
Require Import Cyclith.Check.Core.Aggregate.
Require Import Cyclith.Check.Core.Tables.
Require Import Cyclith.Check.Core.Layout.
Require Import Cyclith.Check.Core.Expr.
Import ListNotations.

Definition containsInstanceb (xs : list InstanceId) (j : InstanceId) : bool :=
  if in_dec instance_id_eq_dec j xs then true else false.

Definition layoutSameTypes (ds dp : TypedDesign) (a b : TypeId) : bool :=
  match Aggregate.shapeOf ds a, Aggregate.shapeOf dp b with
  | Some x, Some y => ExternalComb.layoutSame x y
  | _, _ => false
  end.

Definition mappedPersistentb (ds dp : TypedDesign) (r : StateRenaming)
    (i : InstanceId) (s : SymbolId) : bool :=
  match table_lookup symbol_id_eq_dec s (symbol_table ds),
        table_lookup symbol_id_eq_dec (rename_symbol r s) (symbol_table dp) with
  | Some a, Some b =>
      flopsKeyb ds i s && flopsKeyb dp (rename_instance r i) (rename_symbol r s) &&
      layoutSameTypes ds dp (symbol_type a) (symbol_type b)
  | _, _ => false
  end.

Definition mappedPersistentBackb (ds dp : TypedDesign) (r : StateRenaming)
    (i : InstanceId) (s : SymbolId) : bool :=
  match table_lookup symbol_id_eq_dec s (symbol_table dp),
        table_lookup symbol_id_eq_dec (unrename_symbol r s) (symbol_table ds) with
  | Some a, Some b =>
      flopsKeyb dp (rename_instance r i) s && flopsKeyb ds i (unrename_symbol r s) &&
      layoutSameTypes ds dp (symbol_type b) (symbol_type a)
  | _, _ => false
  end.

Definition persistentRowb (ds dp : TypedDesign) (r : StateRenaming)
    (i : InstanceId) (s : SymbolId) : bool :=
  if flopsKeyb ds i s then mappedPersistentb ds dp r i s else true.

Definition persistentBackRowb (ds dp : TypedDesign) (r : StateRenaming)
    (i : InstanceId) (s : SymbolId) : bool :=
  if flopsKeyb dp (rename_instance r i) s then
    mappedPersistentBackb ds dp r i s else true.

Fixpoint checkTableIso (ds dp : TypedDesign) (r : StateRenaming)
    (fuel : nat) (i : InstanceId) : bool :=
  match fuel with
  | O => false
  | S n =>
    match entry ds i, entry dp (rename_instance r i) with
    | Some es, Some ep =>
      forallb (fun j =>
        containsInstanceb (selected_children ep) (rename_instance r j) &&
        checkTableIso ds dp r n j) (selected_children es) &&
      forallb (containsInstanceb (map (rename_instance r) (selected_children es)))
        (selected_children ep) &&
      forallb (fun row => persistentRowb ds dp r i (fst row)) (symbol_table ds) &&
      forallb (fun row => persistentBackRowb ds dp r i (fst row)) (symbol_table dp)
    | _, _ => false
    end
  end.

Inductive TableIso (ds dp : TypedDesign) (r : StateRenaming) : InstanceId -> Prop :=
| TableIsoNode : forall i es ep,
    entry ds i = Some es -> entry dp (rename_instance r i) = Some ep ->
    (forall j, In j (selected_children es) <->
      In (rename_instance r j) (selected_children ep)) ->
    (forall j, In j (selected_children es) -> TableIso ds dp r j) ->
    (forall s, FlopsKey ds i s <-> FlopsKey dp (rename_instance r i) (rename_symbol r s)) ->
    (forall s, FlopsKey ds i s ->
      exists a b l, table_lookup symbol_id_eq_dec s (symbol_table ds) = Some a /\
        table_lookup symbol_id_eq_dec (rename_symbol r s) (symbol_table dp) = Some b /\
        AtLayout ds (symbol_type a) l /\ AtLayout dp (symbol_type b) l) ->
    TableIso ds dp r i.

Lemma flopsKeyb_complete d i s : FlopsKey d i s -> flopsKeyb d i s = true.
Proof.
  intro H. destruct H as [edge [noComb [decl [look [owner [life role]]]]]].
  rewrite flopsKeyb_scan_eq. unfold flopsKeyb_scan. apply andb_true_iff. split.
  - apply andb_true_iff. split.
    + apply existsb_exists. destruct edge as [row [span [rowIn [own spanIn]]]].
      exists row. split; [exact rowIn|]. cbn.
      apply andb_true_iff. split.
      * apply sameInstance_exact. exact own.
       * apply existsb_exists. exists span. split; [exact (proj1 spanIn)|].
         apply sameSymbol_exact. exact (proj2 spanIn).
    + apply negb_true_iff. apply not_true_iff_false. intro bad.
      apply existsb_exists in bad as [f [fin bad]].
      apply existsb_exists in bad as [span [sin same]].
      apply sameSymbol_exact in same. apply noComb.
      exists f, span. repeat split; auto.
  - rewrite look. cbn. rewrite owner, life.
    destruct role as [role|role]; rewrite role; apply sameInstance_exact; reflexivity.
Qed.

Lemma layoutSame_sound ds dp a b : layoutSameTypes ds dp a b = true ->
  exists l, AtLayout ds a l /\ AtLayout dp b l.
Proof.
  unfold layoutSameTypes. destruct (Aggregate.shapeOf ds a)
    as [la|] eqn:DA; try discriminate.
  destruct (Aggregate.shapeOf dp b) as [lb|] eqn:DB; try discriminate.
  intro H. apply ExternalComb.layoutSame_spec in H. subst lb.
  exists la. split.
  - exists (length (type_table ds)). now apply layoutOf_sound.
  - exists (length (type_table dp)). now apply layoutOf_sound.
Qed.

Lemma forallb_row {A} (f : A -> bool) xs x :
  forallb f xs = true -> In x xs -> f x = true.
Proof. intros H I. apply forallb_forall with (x := x) in H; assumption. Qed.


Lemma persistentRowb_sound ds dp r i s :
  persistentRowb ds dp r i s = true -> FlopsKey ds i s ->
  FlopsKey dp (rename_instance r i) (rename_symbol r s) /\
  exists a b l, table_lookup symbol_id_eq_dec s (symbol_table ds) = Some a /\
    table_lookup symbol_id_eq_dec (rename_symbol r s) (symbol_table dp) = Some b /\
    AtLayout ds (symbol_type a) l /\ AtLayout dp (symbol_type b) l.
Proof.
  intros B F. unfold persistentRowb in B. rewrite (flopsKeyb_complete ds i s F) in B.
  unfold mappedPersistentb in B.
  destruct (table_lookup symbol_id_eq_dec s (symbol_table ds)) as [a|] eqn:A;
    [|discriminate].
  destruct (table_lookup symbol_id_eq_dec (rename_symbol r s) (symbol_table dp)) as [b|]
    eqn:D; [|discriminate].
  apply andb_true_iff in B as [K L]. apply andb_true_iff in K as [K Dflop].
  split; [now apply flopsKeyb_sound|].
  destruct (layoutSame_sound ds dp (symbol_type a) (symbol_type b) L)
    as [l [LA LB]].
  exists a,b,l. auto.
Qed.

Lemma persistentBackRowb_sound ds dp r i s :
  persistentBackRowb ds dp r i s = true ->
  FlopsKey dp (rename_instance r i) s ->
  FlopsKey ds i (unrename_symbol r s) /\
  exists a b l, table_lookup symbol_id_eq_dec (unrename_symbol r s) (symbol_table ds) = Some a /\
    table_lookup symbol_id_eq_dec s (symbol_table dp) = Some b /\
    AtLayout ds (symbol_type a) l /\ AtLayout dp (symbol_type b) l.
Proof.
  intros B F. unfold persistentBackRowb in B.
  rewrite (flopsKeyb_complete dp (rename_instance r i) s F) in B.
  unfold mappedPersistentBackb in B.
  destruct (table_lookup symbol_id_eq_dec s (symbol_table dp)) as [b|] eqn:D;
    [|discriminate].
  destruct (table_lookup symbol_id_eq_dec (unrename_symbol r s) (symbol_table ds)) as [a|]
    eqn:A; [|discriminate].
  apply andb_true_iff in B as [K L]. apply andb_true_iff in K as [K Dflop].
  split; [now apply flopsKeyb_sound|].
  destruct (layoutSame_sound ds dp (symbol_type a) (symbol_type b) L)
    as [l [LA LB]].
  exists a,b,l. auto.
Qed.

Lemma containsInstanceb_sound xs j : containsInstanceb xs j = true -> In j xs.
Proof. unfold containsInstanceb. destruct (in_dec _ _ _); congruence. Qed.

Lemma checkTableIso_sound ds dp r fuel i :
  checkTableIso ds dp r fuel i = true -> TableIso ds dp r i.
Proof.
  revert i. induction fuel as [|fuel IH]; intros i H; [discriminate|].
  cbn [checkTableIso] in H.
  destruct (entry ds i) as [es|] eqn:ES; [|discriminate].
  destruct (entry dp (rename_instance r i)) as [ep|] eqn:EP; [|discriminate].
  repeat rewrite andb_true_iff in H.
  destruct H as [[[Hchildren Hback] Hforward] Hbackward].
  assert (Children : forall j, In j (selected_children es) <->
      In (rename_instance r j) (selected_children ep)).
  { intro j. split.
    - intro J.
      pose proof (forallb_row _ _ j Hchildren J) as C.
      apply andb_true_iff in C as [C _].
      now apply containsInstanceb_sound.
    - intro J.
      pose proof (forallb_row _ _ (rename_instance r j) Hback J) as B.
      apply containsInstanceb_sound in B.
      apply in_map_iff in B as [k [E K]].
      assert (k = j).
      { pose proof (f_equal (unrename_instance r) E) as U.
        rewrite !instance_roundtrip in U. exact U. }
      subst k. exact K. }
  assert (Persist : forall s, FlopsKey ds i s <->
      FlopsKey dp (rename_instance r i) (rename_symbol r s)).
  { intro s. split; intro F.
    - assert (Row : exists a, table_lookup symbol_id_eq_dec s (symbol_table ds) = Some a /\
        In (s,a) (symbol_table ds)).
      { destruct F as [ew [nc [a [lk _]]]]. exists a. split; [exact lk|now apply lookup_in in lk]. }
      destruct Row as [a [lk Row]].
      pose proof (forallb_row _ _ (s,a) Hforward Row) as B.
      destruct (persistentRowb_sound ds dp r i s B F) as [G _]. exact G.
    - pose proof F as F0. destruct F as [ew [nc [a [lk [own [life role]]]]]].
      pose proof (lookup_in _ _ _ _ lk) as Row.
      pose proof (forallb_row _ _ (rename_symbol r s, a) Hbackward Row) as B.
      simpl in B.
      destruct (persistentBackRowb_sound ds dp r i (rename_symbol r s) B F0)
        as [G _].
      rewrite (symbol_roundtrip r) in G. exact G. }
  eapply TableIsoNode with (es := es) (ep := ep).
  - exact ES.
  - exact EP.
  - exact Children.
  - intros k K. specialize (forallb_row _ _ k Hchildren K) as C.
    apply andb_true_iff in C as [_ R]. apply IH. exact R.
  - exact Persist.
  - intros s F. pose proof F as F0. destruct F as [ew [nc [a [lk _]]]].
    assert (Row : In (s,a) (symbol_table ds)) by now apply lookup_in in lk.
    pose proof (forallb_row _ _ (s,a) Hforward Row) as B.
    destruct (persistentRowb_sound ds dp r i s B F0) as [_ Layouts]. exact Layouts.
Qed.

Definition swapInstance (i j k : InstanceId) : InstanceId :=
  if instance_id_eq_dec k i then j else if instance_id_eq_dec k j then i else k.

Definition swapSymbol (x y s : SymbolId) : SymbolId :=
  if symbol_id_eq_dec s x then y else if symbol_id_eq_dec s y then x else s.

Lemma swapInstance_involutive i j k : swapInstance i j (swapInstance i j k) = k.
Proof.
  unfold swapInstance.
  destruct (instance_id_eq_dec k i) as [->|Ki].
  - destruct (instance_id_eq_dec j i) as [->|Ji].
    + destruct (instance_id_eq_dec i i); congruence.
    + destruct (instance_id_eq_dec j j); congruence.
  - destruct (instance_id_eq_dec k j) as [->|Kj].
    + destruct (instance_id_eq_dec i i); congruence.
    + destruct (instance_id_eq_dec k i); [congruence|].
      destruct (instance_id_eq_dec k j); [congruence|reflexivity].
Qed.

Lemma swapSymbol_involutive x y s : swapSymbol x y (swapSymbol x y s) = s.
Proof.
  unfold swapSymbol.
  destruct (symbol_id_eq_dec s x) as [->|Sx].
  - destruct (symbol_id_eq_dec y x) as [->|Yx].
    + destruct (symbol_id_eq_dec x x); congruence.
    + destruct (symbol_id_eq_dec y y); congruence.
  - destruct (symbol_id_eq_dec s y) as [->|Sy].
    + destruct (symbol_id_eq_dec x x); congruence.
    + destruct (symbol_id_eq_dec s x); [congruence|].
      destruct (symbol_id_eq_dec s y); [congruence|reflexivity].
Qed.

Definition swapRenaming (i j : InstanceId) (x y : SymbolId) : StateRenaming :=
  {| rename_instance := swapInstance i j;
     unrename_instance := swapInstance i j;
     instance_roundtrip := swapInstance_involutive i j;
     instance_surjective := swapInstance_involutive i j;
     rename_symbol := swapSymbol x y;
     unrename_symbol := swapSymbol x y;
     symbol_roundtrip := swapSymbol_involutive x y;
      symbol_surjective := swapSymbol_involutive x y |}.
