From Stdlib Require Import List Bool NArith ZArith String FMapPositive Lia Sorting.Permutation.
Require Import Cyclith.Runtime.Event.Equivalence.
Require Import Cyclith.Check.Check.
Require Import Cyclith.Check.Clock.
Require Import Cyclith.Activation.Exec.SzBits.
Require Import Cyclith.Activation.Exec.Value.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Proofs.Operands.
Require Import Cyclith.Runtime.Comb.ConcreteComb.
Require Import Cyclith.Runtime.Core.PatchFits.
Require Import Cyclith.Runtime.Edge.EdgePhase.
Require Import Cyclith.Runtime.Edge.Canonical.
Require Import Cyclith.Runtime.Cycle.MaskedMTrs.
Require Import Cyclith.Runtime.Composition.SubTablesBase.
Require Import Cyclith.Runtime.Composition.FlatHeight.
Require Import Cyclith.Runtime.Composition.FlatObsEquiv.
Require Import Cyclith.Runtime.Comb.SettlingBridge.
Require Import Cyclith.Runtime.Comb.DriverResult.
Import ListNotations.
Local Open Scope string_scope.
Local Open Scope N_scope.

(* ========================================================================= *)
(* Shared Tiny IR and Value Builders (1-bit and 2-bit two-state logic)       *)
(* ========================================================================= *)

Module EvHelpers.

Definition src0 : SourceAnchor :=
  {| source_occurrence := SrcOccId 0;
     anchor_span := {| source_file := FlId 0; begin_byte := 0%N; end_byte := 4%N |} |}.

Definition mkOrigin : Origin := WrittenOrigin src0 (Some (InstId 0)).
Definition mkAnn (n : N) : NodeAnn := {| occurrence := OccId n; node_origin := mkOrigin |}.
Definition mkEa (n : N) (t : TypeId) : ExprAnn := {| node_ann := mkAnn n; result_type := t |}.

Definition pinfo (w : positive) : PackedInfo :=
  {| packed_width := w; packed_sign := Unsigned; declared_state := DeclaredTwoState |}.

Definition bitT : TypeId := TyId 0.
Definition vec2T : TypeId := TyId 1.
Definition bitLayout : Layout := Packed (pinfo 1).
Definition vec2Layout : Layout := Packed (pinfo 2).

Definition baseTypes : FiniteTable TypeId TypeEntry :=
  [(bitT, Build_TypeEntry (TyIntegral (Build_AtomicIntegralInfo AtomBit (pinfo 1))) mkOrigin);
   (vec2T, Build_TypeEntry (TyPackedArray (Build_DeclRange 1%Z 0%Z) bitT (pinfo 2)) mkOrigin)].

Definition mkDef (n : N) (nm : string) (k : DefinitionKind) : DefinitionId * DefinitionEntry :=
  (DefId n, Build_DefinitionEntry k nm None mkOrigin).

Definition baseDefs : FiniteTable DefinitionId DefinitionEntry :=
  [mkDef 0 "top" ModuleDefinition; mkDef 1 "var" ValueDeclarationDefinition].

Definition mkSym (instIdx symIdx : N) (nm : string) (ty : TypeId) (role : ValueRole)
    : SymbolId * Symbol :=
  (SymId symIdx,
   Build_Symbol nm ty (ScId instIdx) (InstanceOwner (InstId instIdx)) (DefId 1)
     role NoNet StaticLifetime None mkOrigin).

Definition mkPort (instIdx portIdx : N) (nm : string) (ty : TypeId) (dir : PortDirection)
    : PortId * PortDecl :=
  (PtId portIdx, Build_PortDecl (InstId instIdx) nm ty dir (SymId portIdx) mkOrigin).

Definition mkScope (instIdx : N) (syms : FiniteTable SymbolId Symbol) : ScopeId * Scope :=
  (ScId instIdx,
   Build_Scope ModuleScope (InstanceOwner (InstId instIdx)) None None
     (map fst syms) None mkOrigin).

Definition mkInst (instIdx : N) (parent : option InstanceId) (nm : string)
    (syms : FiniteTable SymbolId Symbol) (ps : FiniteTable PortId PortDecl)
    (links : list PortAssociation) (its : list Item) (children : list InstanceId)
    : InstanceId * InstanceEntry :=
  (InstId instIdx,
   Build_InstanceEntry (DefId 0) parent (ScId instIdx) mkOrigin nm []
     (map fst ps) links (map fst syms) its children []).

Definition itemsOf (ps : FiniteTable ProcessId Process) : list Item :=
  map (fun r => ProcessItem (fst r)) ps.

Definition singleDesign (syms : FiniteTable SymbolId Symbol) (ps : FiniteTable PortId PortDecl)
    (procs : FiniteTable ProcessId Process) (conts : list Item) : TypedDesign :=
  Build_TypedDesign baseTypes [] syms [mkScope 0 syms] baseDefs [] [] procs ps
    [mkInst 0 None "top" syms ps [] (itemsOf procs ++ conts) []]
    (Build_NonEmpty _ (InstId 0) []).

Definition mkEvent (x : N) (e : Edge) : EdgeEvent := Build_EdgeEvent (SymId x) e mkOrigin.
Definition trigRise (x : N) : Trigger :=
  ExplicitEvents (Build_NonEmpty _ (mkEvent x Rising) []).

Definition mkProc (instIdx procIdx : N) (k : ProcessKeyword) (tr : Trigger) (body : Stmt)
    : ProcessId * Process :=
  (ProcId procIdx, Build_Process (InstId instIdx) (ScId instIdx) k tr body (mkAnn procIdx)).

Definition mkEdge (procIdx clkIdx : N) (body : Stmt) : ProcessId * Process :=
  mkProc 0 procIdx AlwaysFF (trigRise clkIdx) body.

Definition mkComb (procIdx : N) (body : Stmt) : ProcessId * Process :=
  mkProc 0 procIdx AlwaysComb CombinationalTrigger body.

Definition rd (ty : TypeId) (s : N) : Expr := ERead (mkEa 0 ty) (SymId s).
Definition rd1 (s : N) : Expr := rd bitT s.
Definition rd2 (s : N) : Expr := rd vec2T s.
Definition dst (ty : TypeId) (s : N) : LValue := LSymbol (mkEa 0 ty) (SymId s).
Definition dst1 (s : N) : LValue := dst bitT s.
Definition dst2 (s : N) : LValue := dst vec2T s.

Definition slice1 (vecSym : N) (idx : Z) : LValue :=
  LSelect (mkEa 0 bitT) (LSymbol (mkEa 0 vec2T) (SymId vecSym))
    (FixedPart (Build_DeclRange idx idx)).

Definition lit1 (b : StaticBit) : Expr :=
  EConstant (mkEa 0 bitT) (Build_TypedConstant bitT (StaticBits [b])).
Definition lit2 (b1 b0 : StaticBit) : Expr :=
  EConstant (mkEa 0 vec2T) (Build_TypedConstant vec2T (StaticBits [b1; b0])).

Definition un1 (op : UnaryOp) (x : Expr) : Expr := EUnary (mkEa 0 bitT) op x.
Definition un2 (op : UnaryOp) (x : Expr) : Expr := EUnary (mkEa 0 vec2T) op x.
Definition bin1 (op : BinaryOp) (x y : Expr) : Expr := EBinary (mkEa 0 bitT) op x y.
Definition bin2 (op : BinaryOp) (x y : Expr) : Expr := EBinary (mkEa 0 vec2T) op x y.

Definition asgn (k : AssignKind) (l : LValue) (r : Expr) : Stmt :=
  SAssign (Build_Assignment (mkAnn 0) k l (DirectRhs r)).
Definition blk (l : LValue) (r : Expr) : Stmt := asgn Blocking l r.
Definition nba (l : LValue) (r : Expr) : Stmt := asgn Nonblocking l r.
Definition seq2 (a b : Stmt) : Stmt := SBlock (mkAnn 0) (ScId 0) UnnamedBlock (SCons a (SCons b SNil)).
Definition cont (l : LValue) (r : Expr) : Item :=
  ContinuousItem (Build_Continuous l r (mkAnn 0)).
Definition mkContDriver (owner : InstanceId) (l : LValue) (r : Expr) : LocatedDriver :=
  Build_LocatedDriver [] (ContinuousDriver owner (Build_Continuous l r (mkAnn 0))).
Definition mkCombProcDriver (pid : ProcessId) : LocatedDriver :=
  Build_LocatedDriver [] (ProcessDriver pid).

Definition v1 (z : Z) : Value := VBits (Build_SzBits 1 (bits.of_Z 1 z)).
Definition v2 (z : Z) : Value := VBits (Build_SzBits 2 (bits.of_Z 2 z)).

Definition envOf (kvs : list (N * Value)) : Env :=
  fold_right (fun kv acc => bind acc (InstanceSlot (SymId (fst kv))) (snd kv)) emptyEnv kvs.

Definition children (m : HMap) : PositiveMap.t HMap :=
  match m with Node _ cs => cs end.

Definition rootMap (kvs : list (N * Value)) : HMap := save emptyTree (envOf kvs).

Definition boolBitMap (sym : N) (b : bool) : HMap :=
  rootMap [(sym, v1 (if b then 1%Z else 0%Z))].

Definition szBits_eqb (a b : SzBits) : bool := szEqb a b.

Lemma szBits_eqb_eq a b : szBits_eqb a b = true <-> a = b.
Proof.
  destruct a as [wa va], b as [wb vb]. unfold szBits_eqb, szEqb. cbn [szWidth szValue].
  rewrite andb_true_iff, Pos.eqb_eq, Z.eqb_eq. split.
  - intros [-> Hv]. f_equal. apply Zmod.to_Z_inj. exact Hv.
  - intro H. injection H as -> Hv. split; [reflexivity|].
    apply (Eqdep_dec.inj_pair2_eq_dec positive Pos.eq_dec) in Hv.
    rewrite Hv. reflexivity.
Qed.

Lemma szBits_eqb_refl a : szBits_eqb a a = true.
Proof. apply szBits_eqb_eq. reflexivity. Qed.

Definition value_eqb (a b : Value) : bool :=
  match a, b with
  | VBits x, VBits y => szBits_eqb x y
  | VArray xs, VArray ys =>
      (fix list_eqb l1 l2 :=
         match l1, l2 with
         | [], [] => true
         | x :: r1, y :: r2 =>
             (fix val_eqb u v :=
                match u, v with
                | VBits p, VBits q => szBits_eqb p q
                | _, _ => false
                end) x y && list_eqb r1 r2
         | _, _ => false
         end) xs ys
  | _, _ => false
  end.

Definition hmap_opt_eqb {A} (eqA : A -> A -> bool) (a b : option A) : bool :=
  match a, b with
  | None, None => true
  | Some x, Some y => eqA x y
  | _, _ => false
  end.

Fixpoint tree_eqb {A} (eqA : A -> A -> bool) (t1 t2 : PositiveMap.tree A) : bool :=
  match t1, t2 with
  | PositiveMap.Leaf _, PositiveMap.Leaf _ => true
  | PositiveMap.Node l1 o1 r1, PositiveMap.Node l2 o2 r2 =>
      tree_eqb eqA l1 l2 && hmap_opt_eqb eqA o1 o2 && tree_eqb eqA r1 r2
  | _, _ => false
  end.

Lemma tree_eqb_eq {A} (eqA : A -> A -> bool)
    (Heq : forall x y, eqA x y = true -> x = y) :
  forall t1 t2, tree_eqb eqA t1 t2 = true -> t1 = t2.
Proof.
  induction t1 as [|l1 IHl o1 r1 IHr]; intros [|l2 o2 r2]; cbn [tree_eqb]; try discriminate.
  - intros _. reflexivity.
  - rewrite !andb_true_iff. intros [[Hl Ho] Hr].
    f_equal; [exact (IHl l2 Hl) | | exact (IHr r2 Hr)].
    destruct o1, o2; cbn [hmap_opt_eqb] in Ho; try discriminate; [f_equal; exact (Heq _ _ Ho) | reflexivity].
Qed.

Definition vbits_eqb (a b : Value) : bool :=
  match a, b with
  | VBits x, VBits y => szBits_eqb x y
  | _, _ => false
  end.

Lemma vbits_eqb_eq a b : vbits_eqb a b = true -> a = b.
Proof.
  destruct a, b; cbn [vbits_eqb]; try discriminate.
  intro H. f_equal. exact (proj1 (szBits_eqb_eq _ _) H).
Qed.

Definition flat_hmap_eqb (a b : HMap) : bool :=
  match a, b with
  | Node va ca, Node vb cb =>
      tree_eqb vbits_eqb va vb && tree_eqb (fun _ _ => false) ca cb
  end.

Lemma flat_hmap_eqb_eq a b : flat_hmap_eqb a b = true -> a = b.
Proof.
  destruct a as [va ca], b as [vb cb]. cbn [flat_hmap_eqb].
  rewrite andb_true_iff. intros [Hv Hc]. f_equal.
  - exact (tree_eqb_eq vbits_eqb vbits_eqb_eq va vb Hv).
  - exact (tree_eqb_eq (fun _ _ => false) (fun _ _ H => ltac:(discriminate)) ca cb Hc).
Qed.

Lemma tree_eqb_add_single_refl {A} (eqA : A -> A -> bool) (k : positive) (x : A) :
  eqA x x = true ->
  tree_eqb eqA (PositiveMap.add k x (PositiveMap.empty A))
               (PositiveMap.add k x (PositiveMap.empty A)) = true.
Proof.
  intro Hx. induction k as [k IH | k IH |]; cbn [PositiveMap.add PositiveMap.empty tree_eqb hmap_opt_eqb];
    try (change (PositiveMap.Leaf A) with (PositiveMap.empty A); rewrite IH; reflexivity);
    rewrite Hx; reflexivity.
Qed.

Lemma tree_eqb_add_single_diff {A} (eqA : A -> A -> bool) (k : positive) (x y : A) :
  eqA x y = false ->
  tree_eqb eqA (PositiveMap.add k x (PositiveMap.empty A))
               (PositiveMap.add k y (PositiveMap.empty A)) = false.
Proof.
  intro Hxy. induction k as [k IH | k IH |]; cbn [PositiveMap.add PositiveMap.empty tree_eqb hmap_opt_eqb];
    try (change (PositiveMap.Leaf A) with (PositiveMap.empty A); rewrite IH; now rewrite ?andb_false_r);
    rewrite Hxy; reflexivity.
Qed.

Lemma flat_hmap_eqb_root_single_refl k sz :
  flat_hmap_eqb (rootMap [(k, VBits sz)]) (rootMap [(k, VBits sz)]) = true.
Proof.
  unfold rootMap, save, envOf, bind, emptyEnv, emptyTree, flat_hmap_eqb.
  cbn [fold_right fst snd own].
  change (tree_eqb vbits_eqb
    (PositiveMap.add (symbolKey (SymId k)) (VBits sz) (PositiveMap.empty Value))
    (PositiveMap.add (symbolKey (SymId k)) (VBits sz) (PositiveMap.empty Value)) &&
    tree_eqb (fun _ _ => false) (PositiveMap.empty HMap) (PositiveMap.empty HMap) = true).
  rewrite (tree_eqb_add_single_refl vbits_eqb (symbolKey (SymId k)) (VBits sz) (szBits_eqb_refl sz)).
  reflexivity.
Qed.

Lemma flat_hmap_eqb_root_single_diff k sz1 sz2 :
  szBits_eqb sz1 sz2 = false ->
  flat_hmap_eqb (rootMap [(k, VBits sz1)]) (rootMap [(k, VBits sz2)]) = false.
Proof.
  intro H. unfold rootMap, save, envOf, bind, emptyEnv, emptyTree, flat_hmap_eqb.
  cbn [fold_right fst snd own].
  change (tree_eqb vbits_eqb
    (PositiveMap.add (symbolKey (SymId k)) (VBits sz1) (PositiveMap.empty Value))
    (PositiveMap.add (symbolKey (SymId k)) (VBits sz2) (PositiveMap.empty Value)) &&
    tree_eqb (fun _ _ => false) (PositiveMap.empty HMap) (PositiveMap.empty HMap) = false).
  rewrite (tree_eqb_add_single_diff vbits_eqb (symbolKey (SymId k)) (VBits sz1) (VBits sz2) H).
  reflexivity.
Qed.

Definition decodeBoolBit (sym : N) (m : HMap) : option bool :=
  if flat_hmap_eqb m (boolBitMap sym false) then Some false
  else if flat_hmap_eqb m (boolBitMap sym true) then Some true
  else None.

Lemma decode_encode_boolBit sym b :
  decodeBoolBit sym (boolBitMap sym b) = Some b.
Proof.
  unfold decodeBoolBit, boolBitMap, v1.
  destruct b;
    repeat (rewrite flat_hmap_eqb_root_single_refl ||
            rewrite flat_hmap_eqb_root_single_diff by (vm_compute; reflexivity));
    reflexivity.
Qed.

Lemma decodeBoolBit_eq sym m b :
  decodeBoolBit sym m = Some b -> m = boolBitMap sym b.
Proof.
  unfold decodeBoolBit.
  destruct (flat_hmap_eqb m (boolBitMap sym false)) eqn:E0;
    [intro H; injection H as <-; exact (flat_hmap_eqb_eq _ _ E0)|].
  destruct (flat_hmap_eqb m (boolBitMap sym true)) eqn:E1;
    [intro H; injection H as <-; exact (flat_hmap_eqb_eq _ _ E1) | discriminate].
Qed.

Inductive Fin4 := Q0 | Q1 | Q2 | Q3.
Definition fin4ToZ (q : Fin4) : Z :=
  match q with Q0 => 0%Z | Q1 => 1%Z | Q2 => 2%Z | Q3 => 3%Z end.
Definition fin4Map (sym : N) (q : Fin4) : HMap := rootMap [(sym, v2 (fin4ToZ q))].

Lemma vec2_cases (d : bits 2%Z) :
  d = bits.of_Z 2 0%Z \/ d = bits.of_Z 2 1%Z \/ d = bits.of_Z 2 2%Z \/ d = bits.of_Z 2 3%Z.
Proof.
  pose proof (Zmod.to_Z_range d); cbn in *.
  assert (Zmod.unsigned d = 0%Z \/ Zmod.unsigned d = 1%Z \/ Zmod.unsigned d = 2%Z \/ Zmod.unsigned d = 3%Z)
    as [Hz | [Hz | [Hz | Hz]]] by lia;
    [left | right; left | right; right; left | right; right; right];
    apply Zmod.to_Z_inj; rewrite Hz; reflexivity.
Qed.

Lemma elements_nil_find_none {A : Type} (t : PositiveMap.tree A) :
  PositiveMap.elements t = [] -> forall k, PositiveMap.find k t = None.
Proof.
  intros Hel k. destruct (PositiveMap.find k t) as [v|] eqn:Fk; [|reflexivity].
  apply PositiveMap.elements_1 in Fk. rewrite Hel in Fk. inversion Fk.
Qed.

Lemma elements_of_find_singleton {A : Type} (t : PositiveMap.tree A) k v :
  PositiveMap.find k t = Some v ->
  (forall j u, PositiveMap.find j t = Some u -> j = k) ->
  PositiveMap.elements t = [(k, v)].
Proof.
  intros Hk Honly.
  assert (Hin : SetoidList.InA (PositiveMap.eq_key_elt (A:=A)) (k, v) (PositiveMap.elements t))
    by exact (PositiveMap.elements_1 Hk).
  assert (Hnd : SetoidList.NoDupA (PositiveMap.eq_key (A:=A)) (PositiveMap.elements t))
    by exact (PositiveMap.elements_3w t).
  assert (Hall : forall p, In p (PositiveMap.elements t) -> p = (k, v)).
  { intros [j u] Hju.
    assert (Fj : PositiveMap.find j t = Some u).
    { apply PositiveMap.elements_2. apply SetoidList.InA_alt. exists (j, u). split; [split; reflexivity | exact Hju]. }
    pose proof (Honly j u Fj) as ->. rewrite Hk in Fj. congruence. }
  apply SetoidList.InA_alt in Hin as [[k' v'] [[Ek Ev] Hin]]. cbn in Ek, Ev. rewrite <- Ek, <- Ev in Hin.
  destruct (PositiveMap.elements t) as [|p rest] eqn:E; [contradiction|].
  assert (Hp : p = (k, v)) by exact (Hall p (or_introl eq_refl)). subst p.
  destruct rest as [|q rest']; [reflexivity|].
  exfalso. assert (Hq : q = (k, v)) by exact (Hall q (or_intror (or_introl eq_refl))). subst q.
  inversion Hnd as [|? ? Hni _]; subst.
  apply Hni. apply SetoidList.InA_alt. eexists. split; [reflexivity | now left].
Qed.

Lemma elements_fin4Map sym q :
  PositiveMap.elements (variables (fin4Map sym q)) = [(symbolKey (SymId sym), v2 (fin4ToZ q))] /\
  PositiveMap.elements (children (fin4Map sym q)) = [].
Proof.
  split; [|reflexivity].
  apply elements_of_find_singleton.
  - unfold fin4Map, rootMap, save, envOf, bind, emptyEnv, emptyTree.
    cbn [fold_right fst snd own variables]. apply PositiveMap.gss.
  - intros j u Fj. unfold fin4Map, rootMap, save, envOf, bind, emptyEnv, emptyTree in Fj.
    cbn [fold_right fst snd own variables] in Fj.
    destruct (Pos.eq_dec j (symbolKey (SymId sym))) as [->|N]; [reflexivity|].
    rewrite PositiveMap.gso in Fj by congruence. rewrite PositiveMap.gempty in Fj. discriminate.
Qed.

Definition decodeFin4 (sym : N) (m : HMap) : option Fin4 :=
  match PositiveMap.elements (variables m), PositiveMap.elements (children m) with
  | [(k, VBits sz)], [] =>
      if Pos.eqb k (symbolKey (SymId sym)) then
        if szBits_eqb sz (Build_SzBits 2 (bits.of_Z 2 0)) then Some Q0
        else if szBits_eqb sz (Build_SzBits 2 (bits.of_Z 2 1)) then Some Q1
        else if szBits_eqb sz (Build_SzBits 2 (bits.of_Z 2 2)) then Some Q2
        else if szBits_eqb sz (Build_SzBits 2 (bits.of_Z 2 3)) then Some Q3
        else None
      else None
  | _, _ => None
  end.

Lemma decode_encode_fin4 sym q :
  decodeFin4 sym (fin4Map sym q) = Some q.
Proof.
  unfold decodeFin4.
  destruct (elements_fin4Map sym q) as [Hv Hc]. rewrite Hv, Hc.
  rewrite Pos.eqb_refl.
  destruct q; vm_compute; reflexivity.
Qed.

Lemma decodeFin4_elements sym m q :
  decodeFin4 sym m = Some q ->
  PositiveMap.elements (variables m) = PositiveMap.elements (variables (fin4Map sym q)) /\
  PositiveMap.elements (children m) = [].
Proof.
  unfold decodeFin4. intro H.
  destruct (PositiveMap.elements (variables m)) as [|[k [sz|]] [|? ?]] eqn:Hv;
  destruct (PositiveMap.elements (children m)) as [|? ?] eqn:Hc; try discriminate.
  destruct (Pos.eqb k (symbolKey (SymId sym))) eqn:Ek; [|discriminate].
  apply Pos.eqb_eq in Ek. subst k.
  destruct (szBits_eqb sz (Build_SzBits 2 (bits.of_Z 2 0))) eqn:E0;
    [injection H as <-; apply szBits_eqb_eq in E0; subst sz;
     split; [rewrite (proj1 (elements_fin4Map sym Q0)); reflexivity | reflexivity]|].
  destruct (szBits_eqb sz (Build_SzBits 2 (bits.of_Z 2 1))) eqn:E1;
    [injection H as <-; apply szBits_eqb_eq in E1; subst sz;
     split; [rewrite (proj1 (elements_fin4Map sym Q1)); reflexivity | reflexivity]|].
  destruct (szBits_eqb sz (Build_SzBits 2 (bits.of_Z 2 2))) eqn:E2;
    [injection H as <-; apply szBits_eqb_eq in E2; subst sz;
     split; [rewrite (proj1 (elements_fin4Map sym Q2)); reflexivity | reflexivity]|].
  destruct (szBits_eqb sz (Build_SzBits 2 (bits.of_Z 2 3))) eqn:E3; [|discriminate].
  injection H as <-. apply szBits_eqb_eq in E3. subst sz.
  split; [rewrite (proj1 (elements_fin4Map sym Q3)); reflexivity | reflexivity].
Qed.

End EvHelpers.

(* ========================================================================= *)
(* Scenario 1: Pure-NBA Counter + Multi-Stage Comb Chain                     *)
(* (Revamping Fig. 1 pattern: en, clk -> q <= en ? q + 1 : q;                *)
(*  mid = q ^ 2'd1; y = ~mid)                                                *)
(* Plus clockless companion for cycle_event_equivalence_latch_free.          *)
(* ========================================================================= *)

Module S1_CounterChain.
Import EvHelpers.

Definition syms : FiniteTable SymbolId Symbol :=
  [mkSym 0 0 "clk" bitT InputStorage;
   mkSym 0 1 "en" bitT InputStorage;
   mkSym 0 2 "q" vec2T MutableVariable;
   mkSym 0 3 "mid" vec2T MutableVariable;
   mkSym 0 4 "y" vec2T OutputStorage].

Definition ps : FiniteTable PortId PortDecl :=
  [mkPort 0 0 "clk" bitT PortInput;
   mkPort 0 1 "en" bitT PortInput;
   mkPort 0 4 "y" vec2T PortOutput].

Definition proc_ff : ProcessId * Process :=
  mkEdge 0 0 (SIf (mkAnn 0) NoQualifier (rd1 1)
    (nba (dst2 2) (bin2 BAdd (rd2 2) (lit2 Bit1 Bit0))) None).

Definition c_mid : Item := cont (dst2 3) (bin2 BXor (rd2 2) (lit2 Bit1 Bit0)).
Definition c_y : Item := cont (dst2 4) (un2 UBitNot (rd2 3)).

Definition d : TypedDesign := singleDesign syms ps [proc_ff] [c_mid; c_y].
Definition clocks : list SymbolId := [SymId 0].
Definition h : nat := 2.
Definition n_rounds : nat := 5.

Example s1_check_ok : checkDesign d = Ok.
Proof. vm_compute. reflexivity. Qed.

Lemma s1_valid : StaticValid d.
Proof. apply checkDesign_sound. exact s1_check_ok. Qed.

Lemma s1_clocks : CycleClocks d clocks.
Proof.
  right. exists (SymId 0), Rising.
  assert (Htop : In (SymId 0) (topPins d)) by (vm_compute; auto).
  assert (Hcl : closedb d Rising [SymId 0] = true) by (vm_compute; reflexivity).
  assert (Hset : clockSet d Rising (SymId 0) = [SymId 0]) by (vm_compute; reflexivity).
  assert (Hdom : ClockDomain d Rising (SymId 0) [SymId 0]).
  { refine (conj Htop (conj _ (closedb_sound d Rising [SymId 0] Hcl))).
    intro x. rewrite <- Hset. exact (clockSet_domain d Rising (SymId 0) Htop Hcl x). }
  refine (conj Hdom (conj _ (conj _ _))).
  - intros u Hu. cbn [demands] in Hu.
    destruct Hu as [<-|[]]. split; [reflexivity|].
    apply ClockRoot; [exact Htop | now left].
  - apply (noUse_sound "ClockWrite"). vm_compute. reflexivity.
  - apply (noUse_sound "ClockData"). vm_compute. reflexivity.
Qed.

Definition rt : ConcreteCycleRuntime := {|
  concrete_design := d;
  concrete_static_valid := s1_valid;
  concrete_clocks := clocks;
  concrete_clock_domain := s1_clocks;
  concrete_imports := emptyImports
|}.

Definition ports_out : list PortDescriptor :=
  [Build_PortDescriptor "y" vec2Layout (SymId 4)].

Example s1_outputs_eq : concreteOutputs rt = Done ports_out.
Proof. vm_compute. reflexivity. Qed.

Lemma s1_no_blockers : all_blockers d = [].
Proof.
  apply all_blockers_nil_of_edgeRows. intros id p Hin.
  cbn [edgeRows d singleDesign filter process_table edgeProcess snd] in Hin.
  destruct Hin as [Heq|[]]. injection Heq as <- <-. vm_compute. reflexivity.
Qed.

Lemma s1_active_drains : ActiveDrainsAfterBlockers d clocks h.
Proof. exact (activeDrains_of_no_blocking_writes d clocks h s1_no_blockers). Qed.

Lemma s1_masks :
  persistentMask d (InstId 0) (SymId 2) = 3%N /\
  persistentMask d (InstId 0) (SymId 3) = 0%N /\
  persistentMask d (InstId 0) (SymId 4) = 0%N.
Proof. repeat split; vm_compute; reflexivity. Qed.

Definition in0 : InputsState := rootMap [(1, v1 0)].
Definition in1 : InputsState := rootMap [(1, v1 1)].
Definition q0 : FlopsState := rootMap [(2, v2 0)].
Definition u1 : FlopsUpdate := rootMap [(2, v2 1)].
Definition o2 : OutputsState := rootMap [(4, v2 2)].

Lemma s1_q0_fit : PatchFits.FlopsFit d emptyEtrs (rootInstance d) q0.
Proof. apply checkMaskedNativeState_sound. vm_compute. reflexivity. Qed.

Example s1_cycle_run_0_to_1 :
  concreteMaskedCycleRun rt n_rounds h in1 q0 = Done (u1, o2).
Proof. vm_compute. reflexivity. Qed.

Lemma s1_post_nba_q1 : PostNbaSettled d clocks h in1 (trsT q0 u1).
Proof.
  assert (Hms : exists settled1,
    maskedSettle d clocks emptyImports n_rounds h in1 (trsT q0 u1) = Done settled1)
    by (eexists; vm_compute; reflexivity).
  destruct Hms as [st Hst]. exists n_rounds, st. exact Hst.
Qed.

Lemma s1_init_settled :
  exists settled0,
    maskedSettle d clocks emptyImports n_rounds h (zeroInputs d clocks) q0 = Done settled0.
Proof. eexists. vm_compute. reflexivity. Qed.

Theorem s1_trsInit_exists :
  exists s_init,
    TrsInit d clocks h q0 s_init /\
    EventStateFit d s_init /\
    AllDeclaredPresent d s_init /\
    AllCombConsistent d clocks h s_init /\
    FlopsMatch d s_init q0 /\
    InputsMatch d clocks s_init (zeroInputs d clocks).
Proof.
  destruct s1_init_settled as [settled0 Hms0].
  destruct (maskedSettle_unique_flags d clocks emptyImports n_rounds h (zeroInputs d clocks) q0 settled0 Hms0)
    as [Huniq _].
  destruct (trsInit_exists d clocks h n_rounds q0 settled0 s1_valid Huniq s1_q0_fit Hms0)
    as [s_init (Hi & Fit & Decl & _ & Cons & Fm & Im)].
  exists s_init. exact (conj Hi (conj Fit (conj Decl (conj Cons (conj Fm Im))))).
Qed.

Theorem s1_cycle_equiv_witness :
  exists s_init s_mid s_next,
    TrsInit d clocks h q0 s_init /\
    TrsI d clocks h in1 s_init s_mid /\
    extractOutputs ports_out s_mid = Done o2 /\
    TrsC d clocks h s_mid s_next /\
    EventStateFit d s_next /\
    AllDeclaredPresent d s_next /\
    AllCombConsistent d clocks h s_next /\
    FlopsMatch d s_next (trsT q0 u1) /\
    InputsMatch d clocks s_next in1.
Proof.
  destruct s1_trsInit_exists as [s_init (Hinit & Fit0 & Decl0 & Cons0 & Fm0 & _)].
  destruct (cycle_event_equivalence rt n_rounds h in1 q0 u1 o2 ports_out s_init
    eq_refl s1_outputs_eq s1_cycle_run_0_to_1 s1_q0_fit Fit0 Decl0 Fm0 Cons0)
    as [settled [_ [_ [_ [_ Hex]]]]].
  destruct (Hex s1_active_drains s1_post_nba_q1)
    as [s_mid [s_next (Hi & Hout & Hc & FitN & DeclN & ConsN & FmN & ImN & _)]].
  exists s_init, s_mid, s_next.
  exact (conj Hinit (conj Hi (conj Hout (conj Hc (conj FitN (conj DeclN (conj ConsN (conj FmN ImN)))))))).
Qed.

(* Clocked latch-free strict confluence witness on S1_CounterChain.rt:
   clk (SymId 0) is not a DrivenLane, while en/q/mid/y are known in settled,
   and enumerateEdges d is non-empty with real TrsC edge transitions. *)
Example s1_enum_edges :
  enumerateEdges d = [mkLocatedEdge [] (ProcId 0) (snd proc_ff)].
Proof. vm_compute. reflexivity. Qed.

Example s1_edges_nonempty : enumerateEdges d <> [].
Proof. rewrite s1_enum_edges. discriminate. Qed.

Lemma s1_clk_not_driven b : ~ DrivenLane d clocks [] (SymId 0) b.
Proof.
  intros [[_ Hinp] | [[drv [Hdrv [sp [Hsp [Hsym _]]]]] | [e [He [[_ [sp [Hsp _]]] | [_ [sp [Hsp [Hsym _]]]]]]]]].
  - vm_compute in Hinp. discriminate.
  - assert (He : enumerateDrivers d clocks (fun _ => false) =
      [mkContDriver (InstId 0) (dst2 3) (bin2 BXor (rd2 2) (lit2 Bit1 Bit0));
       mkContDriver (InstId 0) (dst2 4) (un2 UBitNot (rd2 3))]) by (vm_compute; reflexivity).
    rewrite He in Hdrv. destruct Hdrv as [<- | [<- | []]];
      vm_compute in Hsp; destruct Hsp as [Hsp | []]; injection Hsp as <-; discriminate.
  - rewrite s1_enum_edges in He. destruct He as [<- | []].
    vm_compute in Hsp. contradiction.
  - rewrite s1_enum_edges in He. destruct He as [<- | []].
    vm_compute in Hsp. destruct Hsp as [<- | []]. discriminate.
Qed.

Lemma s1_all_driven_known settled s :
  EventStateFit d s ->
  (forall k b,
     ((k = SymId 1 /\ (b < 1)%N) \/
      (In k [SymId 2; SymId 3; SymId 4] /\ (b < 2)%N)) ->
     exists bv, laneObservation settled [] (symbolKey k) b = Some bv) ->
  AllDrivenKnown d clocks settled s.
Proof.
  intros FitS Hobs path node k v Hd Fk b Hb Hdrv.
  destruct (eventStateFit_descend_owner d s path node FitS Hd) as [owner [Po Envs]].
  assert (Hp : path = []).
  { inversion Po as [|? occ j rest ? Ei Hj]; subst; [reflexivity|].
    cbn [entry table_lookup d singleDesign mkInst selected_children] in Ei.
    injection Ei as <-. cbn [selected_children] in Hj. contradiction. }
  subst path.
  assert (Ho : owner = InstId 0) by (inversion Po; subst; reflexivity). subst owner.
  pose proof (Envs (InstanceSlot (symbolOfKey k)) v
    ltac:(cbn [lookup enter own]; now rewrite symbolOfKey_inverse, Fk)) as [l [SL _]].
  destruct SL as [sym0 [decl [Td [So _]]]].
  pose proof (slotOf_slotSymbol (InstId 0) sym0 decl (InstanceSlot (symbolOfKey k)) So) as Hsym_eq.
  cbn [slotSymbol] in Hsym_eq. subst sym0.
  assert (Hbit1 : shapeOf d (symbol_type decl) = Some bitLayout -> valueWidth v = 1%N).
  { intro Hsh.
    assert (Hcf : conforms bitLayout v = true).
    { eapply envFits_lookup_layout; [exact (proj1 s1_valid) | exact Envs | | exact Td | exact Hsh].
      cbn [lookup enter own]. now rewrite symbolOfKey_inverse, Fk. }
    destruct v as [sz|]; [|discriminate].
    cbn [conforms bitLayout packed_width pinfo] in Hcf. apply Pos.eqb_eq in Hcf.
    cbn [valueWidth]. rewrite Hcf. reflexivity. }
  assert (Hvec2 : shapeOf d (symbol_type decl) = Some vec2Layout -> valueWidth v = 2%N).
  { intro Hsh.
    assert (Hcf : conforms vec2Layout v = true).
    { eapply envFits_lookup_layout; [exact (proj1 s1_valid) | exact Envs | | exact Td | exact Hsh].
      cbn [lookup enter own]. now rewrite symbolOfKey_inverse, Fk. }
    destruct v as [sz|]; [|discriminate].
    cbn [conforms vec2Layout packed_width pinfo] in Hcf. apply Pos.eqb_eq in Hcf.
    cbn [valueWidth]. rewrite Hcf. reflexivity. }
  pose proof (lookup_in _ _ _ _ Td) as Hin.
  cbn [symbol_table d singleDesign syms mkSym In] in Hin.
  destruct Hin as [Heq | [Heq | [Heq | [Heq | [Heq | []]]]]];
    injection Heq as Hs Hd'; subst decl.
  - exfalso. assert (Hk : symbolOfKey k = SymId 0) by (unfold symbolOfKey; f_equal; congruence).
    rewrite Hk in Hdrv. exact (s1_clk_not_driven b Hdrv).
  - assert (Hk : symbolOfKey k = SymId 1) by (unfold symbolOfKey; f_equal; congruence).
    rewrite (Hbit1 ltac:(vm_compute; reflexivity)) in Hb.
    rewrite <- (symbolOfKey_inverse k), Hk.
    exact (Hobs (SymId 1) b (or_introl (conj eq_refl Hb))).
  - assert (Hk : symbolOfKey k = SymId 2) by (unfold symbolOfKey; f_equal; congruence).
    rewrite (Hvec2 ltac:(vm_compute; reflexivity)) in Hb.
    rewrite <- (symbolOfKey_inverse k), Hk.
    exact (Hobs (SymId 2) b (or_intror (conj (or_introl eq_refl) Hb))).
  - assert (Hk : symbolOfKey k = SymId 3) by (unfold symbolOfKey; f_equal; congruence).
    rewrite (Hvec2 ltac:(vm_compute; reflexivity)) in Hb.
    rewrite <- (symbolOfKey_inverse k), Hk.
    exact (Hobs (SymId 3) b (or_intror (conj (or_intror (or_introl eq_refl)) Hb))).
  - assert (Hk : symbolOfKey k = SymId 4) by (unfold symbolOfKey; f_equal; congruence).
    rewrite (Hvec2 ltac:(vm_compute; reflexivity)) in Hb.
    rewrite <- (symbolOfKey_inverse k), Hk.
    exact (Hobs (SymId 4) b (or_intror (conj (or_intror (or_intror (or_introl eq_refl))) Hb))).
Qed.

Theorem s1_clocked_strict_confluence :
  enumerateEdges d <> [] /\
  exists s_init s_mid1 s_next1,
    TrsInit d clocks h q0 s_init /\
    TrsI d clocks h in1 s_init s_mid1 /\
    TrsC d clocks h s_mid1 s_next1 /\
    FlopsMatch d s_next1 (trsT q0 u1) /\
    forall s_mid2 s_next2,
      TrsI d clocks h in1 s_init s_mid2 ->
      TrsC d clocks h s_mid2 s_next2 ->
      EventStateEq s_mid1 s_mid2 /\ EventStateEq s_next1 s_next2.
Proof.
  split; [exact s1_edges_nonempty|].
  destruct s1_trsInit_exists as [s_init (Hinit & Fit0 & Decl0 & Cons0 & Fm0 & _)].
  destruct (cycle_event_equivalence rt n_rounds h in1 q0 u1 o2 ports_out s_init
    eq_refl s1_outputs_eq s1_cycle_run_0_to_1 s1_q0_fit Fit0 Decl0 Fm0 Cons0)
    as [settled [Hms [_ [HconfI [_ Hex]]]]].
  destruct (Hex s1_active_drains s1_post_nba_q1)
    as [s_mid1 [s_next1 (Hi1 & _ & Hc1 & FitN1 & _ & _ & FmN1 & _)]].
  assert (Hms1 : exists st1, maskedSettle d clocks emptyImports n_rounds h in1 (trsT q0 u1) = Done st1)
    by (eexists; vm_compute; reflexivity).
  destruct Hms1 as [st1 Hst1].
  assert (Hobs_settled : forall k b,
    ((k = SymId 1 /\ (b < 1)%N) \/ (In k [SymId 2; SymId 3; SymId 4] /\ (b < 2)%N)) ->
    exists bv, laneObservation settled [] (symbolKey k) b = Some bv).
  { assert (Hdef : exists x, maskedSettle d clocks emptyImports n_rounds h in1 q0 = Done x /\
      forall k b,
        ((k = SymId 1 /\ (b < 1)%N) \/ (In k [SymId 2; SymId 3; SymId 4] /\ (b < 2)%N)) ->
        exists bv, laneObservation x [] (symbolKey k) b = Some bv).
    { eexists. split; [vm_compute; reflexivity|].
      intros k b [[-> Hb] | [Hk Hb]].
      - assert (b = 0%N) as -> by lia. eexists. vm_compute. reflexivity.
      - assert (b = 0%N \/ b = 1%N) as [-> | ->] by lia;
          destruct Hk as [<- | [<- | [<- | []]]]; eexists; vm_compute; reflexivity. }
    destruct Hdef as [x [Hx Hxo]].
    change (maskedSettle d clocks emptyImports n_rounds h in1 q0 = Done settled) in Hms.
    rewrite Hx in Hms. injection Hms as <-. exact Hxo. }
  assert (Hobs_st1 : forall k b,
    ((k = SymId 1 /\ (b < 1)%N) \/ (In k [SymId 2; SymId 3; SymId 4] /\ (b < 2)%N)) ->
    exists bv, laneObservation st1 [] (symbolKey k) b = Some bv).
  { assert (Hdef : exists x, maskedSettle d clocks emptyImports n_rounds h in1 (trsT q0 u1) = Done x /\
      forall k b,
        ((k = SymId 1 /\ (b < 1)%N) \/ (In k [SymId 2; SymId 3; SymId 4] /\ (b < 2)%N)) ->
        exists bv, laneObservation x [] (symbolKey k) b = Some bv).
    { eexists. split; [vm_compute; reflexivity|].
      intros k b [[-> Hb] | [Hk Hb]].
      - assert (b = 0%N) as -> by lia. eexists. vm_compute. reflexivity.
      - assert (b = 0%N \/ b = 1%N) as [-> | ->] by lia;
          destruct Hk as [<- | [<- | [<- | []]]]; eexists; vm_compute; reflexivity. }
    destruct Hdef as [x [Hx Hxo]].
    change (maskedSettle d clocks emptyImports n_rounds h in1 (trsT q0 u1) = Done st1) in Hst1.
    rewrite Hx in Hst1. injection Hst1 as <-. exact Hxo. }
  exists s_init, s_mid1, s_next1.
  refine (conj Hinit (conj Hi1 (conj Hc1 (conj FmN1 _)))).
  intros s_mid2 s_next2 Hi2 Hc2.
  destruct (HconfI s_mid1 Hi1) as (FitM1 & _).
  destruct (cycle_event_equivalence_latch_free rt n_rounds h in1 q0 u1 o2 ports_out
    s_init s_mid1 s_mid2 s_next1 s_next2
    eq_refl s1_outputs_eq s1_cycle_run_0_to_1 s1_q0_fit Fit0 Decl0 Fm0 Cons0
    Hi1 Hi2 Hc1 Hc2
    (fun s0 H0 =>
       let Heq : s0 = settled := ltac:(rewrite Hms in H0; now injection H0 as <-) in
       eq_rect_r (fun p => AllDrivenKnown d clocks p s_mid1)
         (s1_all_driven_known settled s_mid1 FitM1 Hobs_settled) Heq))
    as [HeqM HeqN].
  split; [exact HeqM|].
  exact (HeqN n_rounds st1 Hst1 (s1_all_driven_known st1 s_next1 FitN1 Hobs_st1)).
Qed.

(* Clockless multi-stage comb chain companion: every declared symbol is known
   in settled, directly instantiating cycle_event_equivalence_latch_free. *)
Definition lf_syms : FiniteTable SymbolId Symbol :=
  [mkSym 0 0 "a" vec2T InputStorage;
   mkSym 0 1 "mid" vec2T MutableVariable;
   mkSym 0 2 "y" vec2T OutputStorage].
Definition lf_ps : FiniteTable PortId PortDecl :=
  [mkPort 0 0 "a" vec2T PortInput;
   mkPort 0 2 "y" vec2T PortOutput].
Definition lf_d : TypedDesign :=
  singleDesign lf_syms lf_ps []
    [cont (dst2 1) (bin2 BXor (rd2 0) (lit2 Bit1 Bit0));
     cont (dst2 2) (un2 UBitNot (rd2 1))].

Example s1_lf_check_ok : checkDesign lf_d = Ok.
Proof. vm_compute. reflexivity. Qed.

Lemma s1_lf_valid : StaticValid lf_d.
Proof. apply checkDesign_sound. exact s1_lf_check_ok. Qed.

Lemma s1_lf_clocks : CycleClocks lf_d [].
Proof. left. split; reflexivity. Qed.

Definition lf_rt : ConcreteCycleRuntime := {|
  concrete_design := lf_d;
  concrete_static_valid := s1_lf_valid;
  concrete_clocks := [];
  concrete_clock_domain := s1_lf_clocks;
  concrete_imports := emptyImports
|}.

Definition lf_ports : list PortDescriptor :=
  [Build_PortDescriptor "y" vec2Layout (SymId 2)].
Definition lf_in : InputsState := rootMap [(0, v2 1)].
Definition lf_out : OutputsState := rootMap [(2, v2 3)].

Example s1_lf_outputs_eq : concreteOutputs lf_rt = Done lf_ports.
Proof. vm_compute. reflexivity. Qed.

Example s1_lf_cycle_run :
  concreteMaskedCycleRun lf_rt 4 2 lf_in emptyTree = Done (emptyTree, lf_out).
Proof. vm_compute. reflexivity. Qed.

Lemma s1_lf_empty_fit : PatchFits.FlopsFit lf_d emptyEtrs (rootInstance lf_d) emptyTree.
Proof. apply checkMaskedNativeState_sound. vm_compute. reflexivity. Qed.

Lemma s1_lf_all_known settled s :
  EventStateFit lf_d s ->
  (forall k, In k [SymId 0; SymId 1; SymId 2] ->
     forall b, (b < 2)%N -> exists bv, laneObservation settled [] (symbolKey k) b = Some bv) ->
  AllDrivenKnown lf_d [] settled s.
Proof.
  intros FitS Hobs path node k v Hd Fk b Hb _.
  destruct (eventStateFit_descend_owner lf_d s path node FitS Hd) as [owner [Po Envs]].
  assert (Hp : path = []).
  { inversion Po as [|? occ j rest ? Ei Hj]; subst; [reflexivity|].
    cbn [entry table_lookup lf_d singleDesign mkInst selected_children] in Ei.
    injection Ei as <-. cbn [selected_children] in Hj. contradiction. }
  subst path.
  assert (Ho : owner = InstId 0) by (inversion Po; subst; reflexivity). subst owner.
  pose proof (Envs (InstanceSlot (symbolOfKey k)) v
    ltac:(cbn [lookup enter own]; now rewrite symbolOfKey_inverse, Fk)) as [l [SL _]].
  destruct SL as [sym0 [decl [Td [So _]]]].
  pose proof (slotOf_slotSymbol (InstId 0) sym0 decl (InstanceSlot (symbolOfKey k)) So) as Hsym_eq.
  cbn [slotSymbol] in Hsym_eq. subst sym0.
  assert (Hkey : (symbolOfKey k = SymId 0 \/ symbolOfKey k = SymId 1 \/ symbolOfKey k = SymId 2) /\
                 valueWidth v = 2%N).
  { assert (Hfin : shapeOf lf_d (symbol_type decl) = Some vec2Layout -> valueWidth v = 2%N).
    { intro Hsh.
      assert (Hcf : conforms vec2Layout v = true).
      { eapply envFits_lookup_layout; [exact (proj1 s1_lf_valid) | exact Envs | | exact Td | exact Hsh].
        cbn [lookup enter own]. now rewrite symbolOfKey_inverse, Fk. }
      destruct v as [sz|]; [|discriminate].
      cbn [conforms vec2Layout packed_width pinfo] in Hcf. apply Pos.eqb_eq in Hcf.
      cbn [valueWidth]. rewrite Hcf. reflexivity. }
    pose proof (lookup_in _ _ _ _ Td) as Hin.
    cbn [symbol_table lf_d singleDesign lf_syms mkSym In] in Hin.
    destruct Hin as [Heq | [Heq | [Heq | []]]]; injection Heq as Hs Hd'; subst decl;
      [split; [left; unfold symbolOfKey; f_equal; congruence | exact (Hfin ltac:(vm_compute; reflexivity))]
      |split; [right; left; unfold symbolOfKey; f_equal; congruence | exact (Hfin ltac:(vm_compute; reflexivity))]
      |split; [right; right; unfold symbolOfKey; f_equal; congruence | exact (Hfin ltac:(vm_compute; reflexivity))]]. }
  destruct Hkey as [Hk Hw]. rewrite Hw in Hb.
  destruct Hk as [Hk | [Hk | Hk]]; rewrite <- (symbolOfKey_inverse k), Hk.
  - exact (Hobs (SymId 0) ltac:(cbn; auto) b Hb).
  - exact (Hobs (SymId 1) ltac:(cbn; auto) b Hb).
  - exact (Hobs (SymId 2) ltac:(cbn; auto) b Hb).
Qed.

Theorem s1_lf_strict_confluence :
  exists s_init s_mid1 s_next1,
    TrsInit lf_d [] 2 emptyTree s_init /\
    TrsI lf_d [] 2 lf_in s_init s_mid1 /\
    TrsC lf_d [] 2 s_mid1 s_next1 /\
    forall s_mid2 s_next2,
      TrsI lf_d [] 2 lf_in s_init s_mid2 ->
      TrsC lf_d [] 2 s_mid2 s_next2 ->
      EventStateEq s_mid1 s_mid2 /\ EventStateEq s_next1 s_next2.
Proof.
  assert (Hms0 : exists st, maskedSettle lf_d [] emptyImports 4 2 (zeroInputs lf_d []) emptyTree = Done st)
    by (eexists; vm_compute; reflexivity).
  destruct Hms0 as [st0 Hst0].
  destruct (maskedSettle_unique_flags lf_d [] emptyImports 4 2 (zeroInputs lf_d []) emptyTree st0 Hst0)
    as [Huniq _].
  destruct (trsInit_exists lf_d [] 2 4 emptyTree st0 s1_lf_valid Huniq s1_lf_empty_fit Hst0)
    as [s_init (Hinit & Fit0 & Decl0 & _ & Cons0 & Fm0 & _)].
  assert (HnoBlk : all_blockers lf_d = []).
  { apply all_blockers_nil_of_edgeRows. intros id p Hin. inversion Hin. }
  assert (Hdrain : ActiveDrainsAfterBlockers lf_d [] 2)
    by exact (activeDrains_of_no_blocking_writes lf_d [] 2 HnoBlk).
  assert (Hms1 : exists st1, maskedSettle lf_d [] emptyImports 4 2 lf_in (trsT emptyTree emptyTree) = Done st1)
    by (eexists; vm_compute; reflexivity).
  destruct Hms1 as [st1 Hst1].
  assert (Hpost : PostNbaSettled lf_d [] 2 lf_in (trsT emptyTree emptyTree))
    by (exists 4%nat, st1; exact Hst1).
  destruct (cycle_event_equivalence lf_rt 4 2 lf_in emptyTree emptyTree lf_out lf_ports s_init
    eq_refl s1_lf_outputs_eq s1_lf_cycle_run s1_lf_empty_fit Fit0 Decl0 Fm0 Cons0)
    as [settled [Hms [_ [HconfI [HconfC Hex]]]]].
  destruct (Hex Hdrain Hpost) as [s_mid1 [s_next1 (Hi1 & _ & Hc1 & FitN1 & DeclN1 & _)]].
  assert (Hobs_settled : forall k, In k [SymId 0; SymId 1; SymId 2] ->
    forall b, (b < 2)%N -> exists bv, laneObservation settled [] (symbolKey k) b = Some bv).
  { assert (Hdef : exists x, maskedSettle lf_d [] emptyImports 4 2 lf_in emptyTree = Done x /\
      forall k, In k [SymId 0; SymId 1; SymId 2] ->
        forall b, (b < 2)%N -> exists bv, laneObservation x [] (symbolKey k) b = Some bv).
    { eexists. split; [vm_compute; reflexivity|].
      intros k Hk b Hb.
      assert (b = 0%N \/ b = 1%N) as [-> | ->] by lia;
        destruct Hk as [<- | [<- | [<- | []]]]; eexists; vm_compute; reflexivity. }
    destruct Hdef as [x [Hx Hxo]].
    change (maskedSettle lf_d [] emptyImports 4 2 lf_in emptyTree = Done settled) in Hms.
    rewrite Hx in Hms. injection Hms as <-. exact Hxo. }
  assert (Hobs_st1 : forall k, In k [SymId 0; SymId 1; SymId 2] ->
    forall b, (b < 2)%N -> exists bv, laneObservation st1 [] (symbolKey k) b = Some bv).
  { assert (Hdef : exists x, maskedSettle lf_d [] emptyImports 4 2 lf_in (trsT emptyTree emptyTree) = Done x /\
      forall k, In k [SymId 0; SymId 1; SymId 2] ->
        forall b, (b < 2)%N -> exists bv, laneObservation x [] (symbolKey k) b = Some bv).
    { eexists. split; [vm_compute; reflexivity|].
      intros k Hk b Hb.
      assert (b = 0%N \/ b = 1%N) as [-> | ->] by lia;
        destruct Hk as [<- | [<- | [<- | []]]]; eexists; vm_compute; reflexivity. }
    destruct Hdef as [x [Hx Hxo]].
    change (maskedSettle lf_d [] emptyImports 4 2 lf_in (trsT emptyTree emptyTree) = Done st1) in Hst1.
    rewrite Hx in Hst1. injection Hst1 as <-. exact Hxo. }
  exists s_init, s_mid1, s_next1.
  refine (conj Hinit (conj Hi1 (conj Hc1 _))).
  intros s_mid2 s_next2 Hi2 Hc2.
  destruct (HconfI s_mid1 Hi1) as (FitM1 & _).
  destruct (cycle_event_equivalence_latch_free lf_rt 4 2 lf_in emptyTree emptyTree lf_out lf_ports
    s_init s_mid1 s_mid2 s_next1 s_next2
    eq_refl s1_lf_outputs_eq s1_lf_cycle_run s1_lf_empty_fit Fit0 Decl0 Fm0 Cons0
    Hi1 Hi2 Hc1 Hc2
    (fun s0 H0 =>
       let Heq : s0 = settled := ltac:(rewrite Hms in H0; now injection H0 as <-) in
       eq_rect_r (fun p => AllDrivenKnown lf_d [] p s_mid1)
         (s1_lf_all_known settled s_mid1 FitM1 Hobs_settled) Heq))
    as [HeqM HeqN].
  split; [exact HeqM|].
  exact (HeqN 4%nat st1 Hst1 (s1_lf_all_known st1 s_next1 FitN1 Hobs_st1)).
Qed.

End S1_CounterChain.

(* ========================================================================= *)
(* Scenario 2: Option 2A Glitch-Tolerant Deferred Fault                      *)
(* (b = ~a; y = a / (a ^ b): spurious evaluation before b updates hits       *)
(*  StepCombUnsafe, recording drv_u in cfg_faults; drv_b re-triggers drv_u;  *)
(*  clean StepCombDone flushes cfg_faults back to [])                        *)
(* ========================================================================= *)

Module S2_GlitchFault.
Import EvHelpers.

Definition syms : FiniteTable SymbolId Symbol :=
  [mkSym 0 0 "a" bitT InputStorage;
   mkSym 0 1 "b" bitT MutableVariable;
   mkSym 0 2 "y" bitT OutputStorage].

Definition ps : FiniteTable PortId PortDecl :=
  [mkPort 0 0 "a" bitT PortInput;
   mkPort 0 2 "y" bitT PortOutput].

Definition expr_b : Expr := un1 UBitNot (rd1 0).
Definition expr_y : Expr := bin1 BDiv (rd1 0) (bin1 BXor (rd1 0) (rd1 1)).

Definition d : TypedDesign :=
  singleDesign syms ps [] [cont (dst1 1) expr_b; cont (dst1 2) expr_y].
Definition h : nat := 2.

Example s2_check_ok : checkDesign d = Ok.
Proof. vm_compute. reflexivity. Qed.

Lemma s2_valid : StaticValid d.
Proof. apply checkDesign_sound. exact s2_check_ok. Qed.

Lemma s2_clocks : CycleClocks d [].
Proof. left. split; reflexivity. Qed.

Definition rt : ConcreteCycleRuntime := {|
  concrete_design := d;
  concrete_static_valid := s2_valid;
  concrete_clocks := [];
  concrete_clock_domain := s2_clocks;
  concrete_imports := emptyImports
|}.

Definition ports_out : list PortDescriptor :=
  [Build_PortDescriptor "y" bitLayout (SymId 2)].

Definition drv_b : LocatedDriver := mkContDriver (InstId 0) (dst1 1) expr_b.
Definition drv_u : LocatedDriver := mkContDriver (InstId 0) (dst1 2) expr_y.

Definition s_prev : EventState := rootMap [(0, v1 0); (1, v1 1); (2, v1 0)].
Definition i1 : InputsState := rootMap [(0, v1 1)].
Definition s0 : EventState := rootMap [(0, v1 1); (1, v1 1); (2, v1 0)].
Definition s1 : EventState := rootMap [(0, v1 1); (1, v1 0); (2, v1 0)].
Definition s2 : EventState := rootMap [(0, v1 1); (1, v1 0); (2, v1 1)].
Definition eff_b : CombEffect := [scoped [] (RootAt bitLayout (InstanceSlot (SymId 1))) (v1 0)].
Definition eff_y : CombEffect := [scoped [] (RootAt bitLayout (InstanceSlot (SymId 2))) (v1 1)].
Definition out1 : OutputsState := rootMap [(2, v1 1)].

Example s2_write_inputs : writeRootInputs d [] s_prev i1 = Done s0.
Proof. vm_compute. reflexivity. Qed.

Example s2_enum_drivers : enumerateDrivers d [] (fun _ => false) = [drv_b; drv_u].
Proof. vm_compute. reflexivity. Qed.

Example s2_initial_trigger : triggeredComb d [] s_prev s0 = [drv_b; drv_u].
Proof. vm_compute. reflexivity. Qed.

Example s2_spurious_unsafe : runDriver d [] emptyComb h drv_u (fullOf s0) = Unsafe.
Proof. vm_compute. reflexivity. Qed.

Example s2_b_step_done :
  runDriver d [] emptyComb h drv_b (fullOf s0) = Done eff_b /\
  applyEffectEvent d s0 eff_b = Done s1 /\
  triggeredComb d [] s0 s1 = [drv_u].
Proof. repeat split; vm_compute; reflexivity. Qed.

Example s2_u_retry_done :
  runDriver d [] emptyComb h drv_u (fullOf s1) = Done eff_y /\
  applyEffectEvent d s1 eff_y = Done s2 /\
  triggeredComb d [] s1 s2 = [] /\
  removeDriver drv_u [drv_u] = [].
Proof. repeat split; vm_compute; reflexivity. Qed.

(* Explicit 3-step ExecSteps derivation demonstrating StepCombUnsafe ->
   re-trigger via triggeredComb -> StepCombDone flushing cfg_faults to []. *)
Theorem s2_glitch_fault_and_recovery :
  ExecTimeSlot d [] h
    (mkEventConfig s0 [EvComb drv_u; EvComb drv_b] [] [])
    (mkEventConfig s2 [] [] []) /\
  extractOutputs ports_out s2 = Done out1.
Proof.
  split; [|vm_compute; reflexivity].
  split; [|repeat split; reflexivity].
  eapply execSteps_trans.
  - apply execSteps_step.
    exact (StepCombUnsafe d [] h s0 [] [EvComb drv_b] drv_u [] [] s2_spurious_unsafe).
  - cbn [app addDriver].
    replace (addDriver drv_u []) with [drv_u] by (vm_compute; reflexivity).
    eapply execSteps_trans.
    + apply execSteps_step.
      destruct s2_b_step_done as [Hb [Hab _]].
      exact (StepCombDone d [] h s0 [] [] drv_b [] [drv_u] eff_b s1 Hb Hab).
    + rewrite (proj2 (proj2 s2_b_step_done)). cbn [app map].
      replace (removeDriver drv_b [drv_u]) with [drv_u] by (vm_compute; reflexivity).
      apply execSteps_step.
      destruct s2_u_retry_done as [Hu [Hau [Htr Hrm]]].
      pose proof (StepCombDone d [] h s1 [] [] drv_u [] [drv_u] eff_y s2 Hu Hau) as Hstep.
      rewrite Htr, Hrm in Hstep. exact Hstep.
Qed.

(* Wrap the glitchy StepCombUnsafe -> re-trigger -> StepCombDone schedule
   directly into TrsI (selecting drv_u ahead of drv_b from the initial
   triggeredComb queue [drv_b; drv_u]). *)
Theorem s2_glitch_schedule_trsI :
  TrsI d [] h i1 s_prev s2.
Proof.
  exists s0, (mkEventConfig s2 [] [] []).
  split; [exact s2_write_inputs|].
  split; [|reflexivity].
  rewrite s2_initial_trigger. cbn [map].
  split; [|repeat split; reflexivity].
  eapply execSteps_trans.
  - apply execSteps_step.
    exact (StepCombUnsafe d [] h s0 [EvComb drv_b] [] drv_u [] [] s2_spurious_unsafe).
  - cbn [app addDriver].
    replace (addDriver drv_u []) with [drv_u] by (vm_compute; reflexivity).
    eapply execSteps_trans.
    + apply execSteps_step.
      destruct s2_b_step_done as [Hb [Hab _]].
      exact (StepCombDone d [] h s0 [] [] drv_b [] [drv_u] eff_b s1 Hb Hab).
    + rewrite (proj2 (proj2 s2_b_step_done)). cbn [app map].
      replace (removeDriver drv_b [drv_u]) with [drv_u] by (vm_compute; reflexivity).
      apply execSteps_step.
      destruct s2_u_retry_done as [Hu [Hau [Htr Hrm]]].
      pose proof (StepCombDone d [] h s1 [] [] drv_u [] [drv_u] eff_y s2 Hu Hau) as Hstep.
      rewrite Htr, Hrm in Hstep. exact Hstep.
Qed.

(* Second glitch-free schedule (drv_b before drv_u) reaches the exact same s2. *)
Theorem s2_clean_schedule_trsI :
  TrsI d [] h i1 s_prev s2.
Proof.
  exists s0, (mkEventConfig s2 [] [] []).
  split; [exact s2_write_inputs|].
  split; [|reflexivity].
  rewrite s2_initial_trigger.
  split; [|repeat split; reflexivity].
  eapply execSteps_trans.
  - apply execSteps_step.
    destruct s2_b_step_done as [Hb [Hab _]].
    exact (StepCombDone d [] h s0 [] [EvComb drv_u] drv_b [] [] eff_b s1 Hb Hab).
  - rewrite (proj2 (proj2 s2_b_step_done)). cbn [app map removeDriver].
    eapply execSteps_trans.
    + apply execSteps_step.
      destruct s2_u_retry_done as [Hu [Hau [Htr _]]].
      pose proof (StepCombDone d [] h s1 [] [EvComb drv_u] drv_u [] [] eff_y s2 Hu Hau) as Hstep.
      rewrite Htr in Hstep. cbn [app map removeDriver] in Hstep. exact Hstep.
    + apply execSteps_step.
      assert (Hu2 : runDriver d [] emptyComb h drv_u (fullOf s2) = Done eff_y)
        by (vm_compute; reflexivity).
      assert (Hau2 : applyEffectEvent d s2 eff_y = Done s2)
        by (vm_compute; reflexivity).
      pose proof (StepCombDone d [] h s2 [] [] drv_u [] [] eff_y s2 Hu2 Hau2) as Hstep.
      rewrite (triggeredComb_nil_of_no_change d [] s2 s2 (fun p sym b => ChangedLane_irrefl s2 p sym b)) in Hstep.
      cbn [app map removeDriver] in Hstep. exact Hstep.
Qed.

Theorem s2_confluence_to_settled :
  exists settled,
    maskedSettle d [] emptyImports 4 h i1 emptyTree = Done settled /\
    StateMatches d settled s2 /\
    extractOutputs ports_out s2 = Done out1.
Proof.
  (* Prove via direct settled check + trsI_matches_settled *)
  assert (Hms : exists settled, maskedSettle d [] emptyImports 4 h i1 emptyTree = Done settled)
    by (eexists; vm_compute; reflexivity).
  destruct Hms as [settled Hms].
  assert (HoutP : extractPartialOutputs ports_out settled = Done out1).
  { assert (Hdef : exists x, maskedSettle d [] emptyImports 4 h i1 emptyTree = Done x /\
      extractPartialOutputs ports_out x = Done out1).
    { eexists. split; vm_compute; reflexivity. }
    destruct Hdef as [x [Hx Ho]]. rewrite Hx in Hms. injection Hms as <-. exact Ho. }
  assert (Hfit0 : PatchFits.FlopsFit d emptyEtrs (rootInstance d) emptyTree)
    by (apply checkMaskedNativeState_sound; vm_compute; reflexivity).
  assert (HfitPrev : EventStateFit d s_prev).
  { assert (He : initEventState d emptyTree = Done (rootMap [(0, v1 0); (1, v1 0); (2, v1 0)]))
      by (vm_compute; reflexivity).
    destruct (initEventState_sound d emptyTree _ Hfit0 He) as [FitI _].
    assert (Hw : applyWriteEvent d (rootMap [(0, v1 0); (1, v1 0); (2, v1 0)])
      (scoped [] (RootAt bitLayout (InstanceSlot (SymId 1))) (v1 1)) = Done s_prev)
      by (vm_compute; reflexivity).
    eapply applyWriteEvent_preserves_fit; [exact FitI | | exact Hw].
    intros owner Po; inversion Po; subst.
    exists (SymId 1); eexists; split; [vm_compute; reflexivity | split; [vm_compute; reflexivity | exists 2%nat; apply layoutOf_sound; vm_compute; reflexivity]]. }
  assert (HdeclPrev : AllDeclaredPresent d s_prev).
  { assert (He : initEventState d emptyTree = Done (rootMap [(0, v1 0); (1, v1 0); (2, v1 0)]))
      by (vm_compute; reflexivity).
    destruct (initEventState_sound d emptyTree _ Hfit0 He) as [_ [DeclI _]].
    assert (Hw : applyWriteEvent d (rootMap [(0, v1 0); (1, v1 0); (2, v1 0)])
      (scoped [] (RootAt bitLayout (InstanceSlot (SymId 1))) (v1 1)) = Done s_prev)
      by (vm_compute; reflexivity).
    exact (applyWriteEvent_preserves_allDeclared d _ _ _ DeclI Hw). }
  assert (HfmPrev : FlopsMatch d s_prev emptyTree).
  { split.
    - intro path. destruct path; [split; intro H; eexists; reflexivity | split; intro H; destruct H as [n H]; destruct n; cbn in H; rewrite ?PositiveMap.gempty in H; discriminate].
    - intros path owner nr ns _ Hnr _ k v Fk.
      destruct path as [|j0 rest0].
      + cbn [descend emptyTree] in Hnr. injection Hnr as <-.
        cbn [emptyTree variables] in Fk. rewrite PositiveMap.gempty in Fk. discriminate.
      + cbn [descend emptyTree child] in Hnr. rewrite PositiveMap.gempty in Hnr. discriminate. }
  assert (HconsPrev : AllCombConsistent d [] h s_prev).
  { intros drv Hin. rewrite s2_enum_drivers in Hin.
    destruct Hin as [<- | [<- | []]].
    - exists [scoped [] (RootAt bitLayout (InstanceSlot (SymId 1))) (v1 1)], s_prev.
      split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity | apply eventStateEq_refl].
    - exists [scoped [] (RootAt bitLayout (InstanceSlot (SymId 2))) (v1 0)], s_prev.
      split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity | apply eventStateEq_refl]. }
  destruct (trsI_matches_settled d [] 4 h ports_out i1 emptyTree settled out1 s_prev s2
    s2_valid eq_refl HfitPrev HdeclPrev HfmPrev Hfit0 HconsPrev Hms HoutP s2_glitch_schedule_trsI)
    as (_ & _ & _ & _ & _ & Hmatch & Hout).
  destruct (trsI_observational_confluence d [] 4 h ports_out i1 emptyTree settled out1
    s_prev s2 s2 s2_valid eq_refl HfitPrev HdeclPrev HfmPrev Hfit0 HconsPrev Hms HoutP
    s2_glitch_schedule_trsI s2_clean_schedule_trsI)
    as (_ & _ & _ & _).
  exists settled. exact (conj Hms (conj Hmatch Hout)).
Qed.

End S2_GlitchFault.

(* ========================================================================= *)
(* Scenario 2B: Transient StepCombExhausted Fault & Recovery                 *)
(* (b = ~a; always_comb if (a == b) for (; ;) ; else y = a: spurious         *)
(*  evaluation before b updates hits StepCombExhausted, recording drv_y in   *)
(*  cfg_faults; drv_b updates b and re-triggers drv_y; clean StepCombDone    *)
(*  flushes cfg_faults back to [] and reaches Quiescent)                     *)
(* ========================================================================= *)

Module S2b_TransientExhausted.
Import EvHelpers.

Definition syms : FiniteTable SymbolId Symbol :=
  [mkSym 0 0 "a" bitT InputStorage;
   mkSym 0 1 "b" bitT MutableVariable;
   mkSym 0 2 "y" bitT OutputStorage].

Definition ps : FiniteTable PortId PortDecl :=
  [mkPort 0 0 "a" bitT PortInput;
   mkPort 0 2 "y" bitT PortOutput].

Definition expr_b : Expr := un1 UBitNot (rd1 0).
Definition proc_y : ProcessId * Process :=
  mkComb 0 (SIf (mkAnn 0) NoQualifier (bin1 BEq (rd1 0) (rd1 1))
    (SFor (mkAnn 0) (ScId 0) SNil None SNil (SNull (mkAnn 0)))
    (Some (blk (dst1 2) (rd1 0)))).

Definition d : TypedDesign :=
  singleDesign syms ps [proc_y] [cont (dst1 1) expr_b].
Definition h : nat := 2.

Example s2b_check_ok : checkDesign d = Ok.
Proof. vm_compute. reflexivity. Qed.

Lemma s2b_valid : StaticValid d.
Proof. apply checkDesign_sound. exact s2b_check_ok. Qed.

Definition ports_out : list PortDescriptor :=
  [Build_PortDescriptor "y" bitLayout (SymId 2)].

Definition drv_y : LocatedDriver := mkCombProcDriver (ProcId 0).
Definition drv_b : LocatedDriver := mkContDriver (InstId 0) (dst1 1) expr_b.

Definition s_prev : EventState := rootMap [(0, v1 0); (1, v1 1); (2, v1 0)].
Definition i1 : InputsState := rootMap [(0, v1 1)].
Definition s0 : EventState := rootMap [(0, v1 1); (1, v1 1); (2, v1 0)].
Definition s1 : EventState := rootMap [(0, v1 1); (1, v1 0); (2, v1 0)].
Definition s2 : EventState := rootMap [(0, v1 1); (1, v1 0); (2, v1 1)].
Definition eff_b : CombEffect := [scoped [] (RootAt bitLayout (InstanceSlot (SymId 1))) (v1 0)].
Definition eff_y : CombEffect := [scoped [] (RootAt bitLayout (InstanceSlot (SymId 2))) (v1 1)].
Definition out1 : OutputsState := rootMap [(2, v1 1)].

Example s2b_write_inputs : writeRootInputs d [] s_prev i1 = Done s0.
Proof. vm_compute. reflexivity. Qed.

Example s2b_initial_trigger : triggeredComb d [] s_prev s0 = [drv_y; drv_b].
Proof. vm_compute. reflexivity. Qed.

Example s2b_spurious_exhausted : runDriver d [] emptyComb h drv_y (fullOf s0) = Exhausted.
Proof. vm_compute. reflexivity. Qed.

Example s2b_b_step_done :
  runDriver d [] emptyComb h drv_b (fullOf s0) = Done eff_b /\
  applyEffectEvent d s0 eff_b = Done s1 /\
  triggeredComb d [] s0 s1 = [drv_y].
Proof. repeat split; vm_compute; reflexivity. Qed.

Example s2b_y_retry_done :
  runDriver d [] emptyComb h drv_y (fullOf s1) = Done eff_y /\
  applyEffectEvent d s1 eff_y = Done s2 /\
  triggeredComb d [] s1 s2 = [] /\
  removeDriver drv_y [drv_y] = [].
Proof. repeat split; vm_compute; reflexivity. Qed.

Theorem s2b_exhausted_fault_and_recovery :
  TrsI d [] h i1 s_prev s2 /\
  extractOutputs ports_out s2 = Done out1.
Proof.
  split; [|vm_compute; reflexivity].
  exists s0, (mkEventConfig s2 [] [] []).
  split; [exact s2b_write_inputs|].
  split; [|reflexivity].
  rewrite s2b_initial_trigger. cbn [map].
  split; [|repeat split; reflexivity].
  eapply execSteps_trans.
  - apply execSteps_step.
    exact (StepCombExhausted d [] h s0 [] [EvComb drv_b] drv_y [] [] s2b_spurious_exhausted).
  - cbn [app addDriver].
    replace (addDriver drv_y []) with [drv_y] by (vm_compute; reflexivity).
    eapply execSteps_trans.
    + apply execSteps_step.
      destruct s2b_b_step_done as [Hb [Hab _]].
      exact (StepCombDone d [] h s0 [] [] drv_b [] [drv_y] eff_b s1 Hb Hab).
    + rewrite (proj2 (proj2 s2b_b_step_done)). cbn [app map].
      replace (removeDriver drv_b [drv_y]) with [drv_y] by (vm_compute; reflexivity).
      apply execSteps_step.
      destruct s2b_y_retry_done as [Hy [Hay [Htr Hrm]]].
      pose proof (StepCombDone d [] h s1 [] [] drv_y [] [drv_y] eff_y s2 Hy Hay) as Hstep.
      rewrite Htr, Hrm in Hstep. exact Hstep.
Qed.

End S2b_TransientExhausted.

(* ========================================================================= *)
(* Scenario 3: Self-Triggering Combinational Driver                          *)
(* (x = ~x: ChangedLane overlaps DriverReadLane of drv_self, so              *)
(*  triggeredComb re-queues drv_self itself!)                                *)
(* ========================================================================= *)

Module S3_SelfTrigger.
Import EvHelpers.

Definition syms : FiniteTable SymbolId Symbol :=
  [mkSym 0 0 "x" bitT MutableVariable].

Definition d : TypedDesign :=
  singleDesign syms [] [] [cont (dst1 0) (un1 UBitNot (rd1 0))].
Definition h : nat := 2.

Example s3_check_ok : checkDesign d = Ok.
Proof. vm_compute. reflexivity. Qed.

Definition drv_self : LocatedDriver := mkContDriver (InstId 0) (dst1 0) (un1 UBitNot (rd1 0)).
Definition s0 : EventState := rootMap [(0, v1 0)].
Definition s1 : EventState := rootMap [(0, v1 1)].
Definition eff0 : CombEffect := [scoped [] (RootAt bitLayout (InstanceSlot (SymId 0))) (v1 1)].

Example s3_enum : enumerateDrivers d [] (fun _ => false) = [drv_self].
Proof. vm_compute. reflexivity. Qed.

Lemma s3_changed_lane : ChangedLane s0 s1 [] (SymId 0) 0%N.
Proof.
  unfold ChangedLane.
  assert (H0 : laneObservation (fullOf s0) [] (symbolKey (SymId 0)) 0%N = Some false)
    by (vm_compute; reflexivity).
  assert (H1 : laneObservation (fullOf s1) [] (symbolKey (SymId 0)) 0%N = Some true)
    by (vm_compute; reflexivity).
  rewrite H0, H1. discriminate.
Qed.

Lemma s3_read_lane : DriverReadLane d drv_self [] (SymId 0) 0%N.
Proof.
  exists (BitsOf (SymId 0) 0%N 1%N).
  split; [left; reflexivity|].
  repeat split; try reflexivity; lia.
Qed.

Example s3_self_requeued : triggeredComb d [] s0 s1 = [drv_self].
Proof. vm_compute. reflexivity. Qed.

Theorem s3_self_in_triggered : In drv_self (triggeredComb d [] s0 s1).
Proof.
  apply in_triggeredComb. split.
  - rewrite s3_enum. now left.
  - exists [], (SymId 0), 0%N. exact (conj s3_changed_lane s3_read_lane).
Qed.

Theorem s3_self_trigger_step :
  ExecStep d [] h
    (mkEventConfig s0 [EvComb drv_self] [] [])
    (mkEventConfig s1 [EvComb drv_self] [] []).
Proof.
  assert (Hr : runDriver d [] emptyComb h drv_self (fullOf s0) = Done eff0)
    by (vm_compute; reflexivity).
  assert (Ha : applyEffectEvent d s0 eff0 = Done s1)
    by (vm_compute; reflexivity).
  pose proof (StepCombDone d [] h s0 [] [] drv_self [] [] eff0 s1 Hr Ha) as Hstep.
  rewrite s3_self_requeued in Hstep. cbn [app map removeDriver] in Hstep. exact Hstep.
Qed.

End S3_SelfTrigger.

(* ========================================================================= *)
(* Scenario 4: always_ff Mixing Blocking (=) and Nonblocking (<=)            *)
(* Feeding an Acyclic Combinational Cone                                     *)
(* (t = a; q <= t + 2'd1; c1 = ~t; y = c1 ^ q)                               *)
(* Discharges ActiveDrainsAfterBlockers via blockerConeAcyclicb_sound.       *)
(* ========================================================================= *)

Module S4_MixedBlockNba.
Import EvHelpers.

Definition syms : FiniteTable SymbolId Symbol :=
  [mkSym 0 0 "clk" bitT InputStorage;
   mkSym 0 1 "a" vec2T InputStorage;
   mkSym 0 2 "t" vec2T MutableVariable;
   mkSym 0 3 "q" vec2T MutableVariable;
   mkSym 0 4 "c1" vec2T MutableVariable;
   mkSym 0 5 "y" vec2T OutputStorage].

Definition ps : FiniteTable PortId PortDecl :=
  [mkPort 0 0 "clk" bitT PortInput;
   mkPort 0 1 "a" vec2T PortInput;
   mkPort 0 5 "y" vec2T PortOutput].

Definition proc_ff : ProcessId * Process :=
  mkEdge 0 0 (seq2
    (blk (dst2 2) (rd2 1))
    (nba (dst2 3) (bin2 BAdd (rd2 2) (lit2 Bit1 Bit0)))).

Definition c1_item : Item := cont (dst2 4) (un2 UBitNot (rd2 2)).
Definition y_item : Item := cont (dst2 5) (bin2 BXor (rd2 4) (rd2 3)).

Definition d : TypedDesign := singleDesign syms ps [proc_ff] [c1_item; y_item].
Definition clocks : list SymbolId := [SymId 0].
Definition h : nat := 2.
Definition n_rounds : nat := 5.

Example s4_check_ok : checkDesign d = Ok.
Proof. vm_compute. reflexivity. Qed.

Lemma s4_valid : StaticValid d.
Proof. apply checkDesign_sound. exact s4_check_ok. Qed.

Lemma s4_clocks : CycleClocks d clocks.
Proof.
  right. exists (SymId 0), Rising.
  assert (Htop : In (SymId 0) (topPins d)) by (vm_compute; auto).
  assert (Hcl : closedb d Rising [SymId 0] = true) by (vm_compute; reflexivity).
  assert (Hset : clockSet d Rising (SymId 0) = [SymId 0]) by (vm_compute; reflexivity).
  assert (Hdom : ClockDomain d Rising (SymId 0) [SymId 0]).
  { refine (conj Htop (conj _ (closedb_sound d Rising [SymId 0] Hcl))).
    intro x. rewrite <- Hset. exact (clockSet_domain d Rising (SymId 0) Htop Hcl x). }
  refine (conj Hdom (conj _ (conj _ _))).
  - intros u Hu. cbn [demands] in Hu.
    destruct Hu as [<-|[]]. split; [reflexivity|].
    apply ClockRoot; [exact Htop | now left].
  - apply (noUse_sound "ClockWrite"). vm_compute. reflexivity.
  - apply (noUse_sound "ClockData"). vm_compute. reflexivity.
Qed.

Definition rt : ConcreteCycleRuntime := {|
  concrete_design := d;
  concrete_static_valid := s4_valid;
  concrete_clocks := clocks;
  concrete_clock_domain := s4_clocks;
  concrete_imports := emptyImports
|}.

Definition ports_out : list PortDescriptor :=
  [Build_PortDescriptor "y" vec2Layout (SymId 5)].

Example s4_outputs_eq : concreteOutputs rt = Done ports_out.
Proof. vm_compute. reflexivity. Qed.

Example s4_blockers_nonempty : all_blockers d = [BitsOf (SymId 2) 0%N 2%N].
Proof. vm_compute. reflexivity. Qed.

Example s4_blocker_cone_acyclic : blockerConeAcyclicb d clocks = true.
Proof. vm_compute. reflexivity. Qed.

Definition drv_c1 : LocatedDriver := mkContDriver (InstId 0) (dst2 4) (un2 UBitNot (rd2 2)).
Definition drv_y : LocatedDriver := mkContDriver (InstId 0) (dst2 5) (bin2 BXor (rd2 4) (rd2 3)).

Example s4_enum : enumerateDrivers d clocks (fun _ => false) = [drv_c1; drv_y].
Proof. vm_compute. reflexivity. Qed.

Lemma s4_find_vec2_prop s sym :
  EventStateFit d s ->
  AllDeclaredPresent d s ->
  (sym = SymId 2 \/ sym = SymId 3 \/ sym = SymId 4 \/ sym = SymId 5) ->
  exists node sz,
    descend [] s = Some node /\
    PositiveMap.find (symbolKey sym) (variables node) = Some (VBits sz) /\
    szWidth sz = 2%positive.
Proof.
  intros Fit Decl Hsym.
  assert (Hroot : exists node, descend [] s = Some node).
  { destruct s as [m ch]. eexists. reflexivity. }
  destruct Hroot as [node Hd].
  assert (Hds : exists decl, DeclaredStaticSymbol d (InstId 0) sym decl /\
    shapeOf d (symbol_type decl) = Some vec2Layout).
  { destruct Hsym as [-> | [-> | [-> | ->]]]; eexists; split;
      repeat split; vm_compute; reflexivity. }
  destruct Hds as [decl [Hdecl Hsh]].
  destruct (Decl [] (InstId 0) node sym decl vec2Layout (Here d (InstId 0)) Hd Hdecl Hsh)
    as [v Fv].
  destruct (eventStateFit_descend_owner d s [] node Fit Hd) as [owner [Po Envs]].
  assert (owner = InstId 0) by (inversion Po; subst; reflexivity). subst owner.
  assert (Hcf : conforms vec2Layout v = true).
  { exact (envFits_lookup_layout d (InstId 0) (enter node) sym v decl vec2Layout
      (proj1 s4_valid) Envs ltac:(cbn [lookup enter own]; exact Fv) (proj1 Hdecl) Hsh). }
  destruct v as [sz|]; [|discriminate].
  cbn [conforms vec2Layout packed_width pinfo] in Hcf. apply Pos.eqb_eq in Hcf.
  exists node, sz. exact (conj Hd (conj Fv Hcf)).
Qed.

Lemma s4_comb_step_enabled s drv :
  EventStateFit d s ->
  AllDeclaredPresent d s ->
  InBlockerCone d clocks drv ->
  CombStepEnabled d clocks h s drv.
Proof.
  assert (Hread_any : forall (m : ValueMap) ch sym v,
    PositiveMap.find (symbolKey sym) m = Some v ->
    partialLookup (fullEnv (enter (Node m ch))) (InstanceSlot sym) = Some (fullValue v)).
  { intros m ch sym v Fv.
    unfold partialLookup. cbn [lookup partialData fullEnv enter own variables].
    rewrite Fv.
    rewrite (fullEnv_mask (enter (Node m ch)) (InstanceSlot sym) v
      ltac:(cbn [lookup enter own variables]; exact Fv)).
    reflexivity. }
  intros Fit Decl [InDrv _].
  unfold CombStepEnabled. rewrite s4_enum in InDrv.
  destruct InDrv as [<- | [<- | []]].
  - destruct (s4_find_vec2_prop s (SymId 2) Fit Decl (or_introl eq_refl)) as [node [sz [Hd [Fv Hw]]]].
    destruct s as [m ch]. cbn [descend] in Hd. injection Hd as <-.
    destruct sz as [w d2]. cbn [szWidth] in Hw. subst w.
    pose proof (Hread_any m ch (SymId 2) (VBits (Build_SzBits 2 d2)) Fv) as Hr2.
    unfold runDriver, drv_c1, mkContDriver. cbn [driver_body driver_path continuous_target continuous_value].
    rewrite partialNode_fullOf. cbn [descend next].
    change (resolveTarget d (InstId 0) h (fullEnv (enter (Node m ch))) (dst2 4))
      with (Done (RootAt vec2Layout (InstanceSlot (SymId 4)))).
    cbn [next].
    destruct (vec2_cases d2) as [-> | [-> | [-> | ->]]];
      (replace (runExpr d (InstId 0) h (fullEnv (enter (Node m ch))) (un2 UBitNot (rd2 2)))
         with (Done (v2 (Z.lxor (Zmod.unsigned _) 3%Z)))
         || (unfold runExpr, evalDemand, un2, rd2, rd; cbn [evalPartial];
             change (shapeOf d (exprType (ERead (mkEa 0 vec2T) (SymId 2)))) with (Some vec2Layout);
             change (table_lookup symbol_id_eq_dec (SymId 2) (symbol_table d)) with
               (Some (snd (mkSym 0 2 "t" vec2T MutableVariable)));
             change (shapeOf d (exprType (EUnary (mkEa 0 vec2T) UBitNot (ERead (mkEa 0 vec2T) (SymId 2))))) with (Some vec2Layout);
             cbn [static_value mkSym snd require next];
             replace (slotOf (InstId 0) (SymId 2) _) with (Some (InstanceSlot (SymId 2))) by (vm_compute; reflexivity);
             cbn [require next];
             rewrite Hr2; cbn [next];
             unfold store, checked; vm_compute; discriminate)).
  - destruct (s4_find_vec2_prop s (SymId 4) Fit Decl (or_intror (or_intror (or_introl eq_refl))))
      as [node [sz4 [Hd [Fv4 Hw4]]]].
    destruct (s4_find_vec2_prop s (SymId 3) Fit Decl (or_intror (or_introl eq_refl)))
      as [n3 [sz3 [Hd3 [Fv3 Hw3]]]].
    destruct s as [m ch]. cbn [descend] in Hd, Hd3. injection Hd as <-. injection Hd3 as <-.
    destruct sz4 as [w4 d4]. cbn [szWidth] in Hw4. subst w4.
    destruct sz3 as [w3 d3]. cbn [szWidth] in Hw3. subst w3.
    pose proof (Hread_any m ch (SymId 4) (VBits (Build_SzBits 2 d4)) Fv4) as Hr4.
    pose proof (Hread_any m ch (SymId 3) (VBits (Build_SzBits 2 d3)) Fv3) as Hr3.
    unfold runDriver, drv_y, mkContDriver. cbn [driver_body driver_path continuous_target continuous_value].
    rewrite partialNode_fullOf. cbn [descend next].
    change (resolveTarget d (InstId 0) h (fullEnv (enter (Node m ch))) (dst2 5))
      with (Done (RootAt vec2Layout (InstanceSlot (SymId 5)))).
    cbn [next].
    destruct (vec2_cases d4) as [-> | [-> | [-> | ->]]];
    destruct (vec2_cases d3) as [-> | [-> | [-> | ->]]];
      (unfold runExpr, evalDemand, bin2, rd2, rd; cbn [evalPartial];
       change (shapeOf d (exprType (ERead (mkEa 0 vec2T) (SymId 4)))) with (Some vec2Layout);
       change (shapeOf d (exprType (ERead (mkEa 0 vec2T) (SymId 3)))) with (Some vec2Layout);
       change (shapeOf d (exprType (EBinary (mkEa 0 vec2T) BXor (ERead (mkEa 0 vec2T) (SymId 4)) (ERead (mkEa 0 vec2T) (SymId 3))))) with (Some vec2Layout);
       change (table_lookup symbol_id_eq_dec (SymId 4) (symbol_table d)) with
         (Some (snd (mkSym 0 4 "c1" vec2T MutableVariable)));
       change (table_lookup symbol_id_eq_dec (SymId 3) (symbol_table d)) with
         (Some (snd (mkSym 0 3 "q" vec2T MutableVariable)));
       cbn [static_value mkSym snd require next];
       replace (slotOf (InstId 0) (SymId 4) _) with (Some (InstanceSlot (SymId 4))) by (vm_compute; reflexivity);
       replace (slotOf (InstId 0) (SymId 3) _) with (Some (InstanceSlot (SymId 3))) by (vm_compute; reflexivity);
       cbn [require next];
       rewrite Hr4, Hr3; cbn [next];
       unfold store, checked; vm_compute; discriminate).
Qed.

Theorem s4_active_drains : ActiveDrainsAfterBlockers d clocks h.
Proof.
  exact (blockerConeAcyclicb_sound d clocks h s4_valid eq_refl
    s4_blocker_cone_acyclic s4_comb_step_enabled).
Qed.

Definition in_a2 : InputsState := rootMap [(1, v2 2)].
Definition q0 : FlopsState := rootMap [(2, v2 0); (3, v2 0)].
Definition u_q1 : FlopsUpdate := rootMap [(2, v2 2); (3, v2 3)].
Definition out_y : OutputsState := rootMap [(5, v2 3)].

Lemma s4_q0_fit : PatchFits.FlopsFit d emptyEtrs (rootInstance d) q0.
Proof. apply checkMaskedNativeState_sound. vm_compute. reflexivity. Qed.

Example s4_cycle_run :
  concreteMaskedCycleRun rt n_rounds h in_a2 q0 = Done (u_q1, out_y).
Proof. vm_compute. reflexivity. Qed.

Theorem s4_cycle_equiv_with_blockers :
  exists s_init s_mid s_next,
    TrsInit d clocks h q0 s_init /\
    TrsI d clocks h in_a2 s_init s_mid /\
    extractOutputs ports_out s_mid = Done out_y /\
    TrsC d clocks h s_mid s_next /\
    EventStateFit d s_next /\
    AllDeclaredPresent d s_next /\
    AllCombConsistent d clocks h s_next /\
    FlopsMatch d s_next (trsT q0 u_q1) /\
    InputsMatch d clocks s_next in_a2.
Proof.
  assert (Hms0 : exists st0, maskedSettle d clocks emptyImports n_rounds h (zeroInputs d clocks) q0 = Done st0)
    by (eexists; vm_compute; reflexivity).
  destruct Hms0 as [st0 Hst0].
  destruct (maskedSettle_unique_flags d clocks emptyImports n_rounds h (zeroInputs d clocks) q0 st0 Hst0)
    as [Huniq _].
  destruct (trsInit_exists d clocks h n_rounds q0 st0 s4_valid Huniq s4_q0_fit Hst0)
    as [s_init (Hinit & Fit0 & Decl0 & _ & Cons0 & Fm0 & _)].
  assert (Hms1 : exists st1, maskedSettle d clocks emptyImports n_rounds h in_a2 (trsT q0 u_q1) = Done st1)
    by (eexists; vm_compute; reflexivity).
  destruct Hms1 as [st1 Hst1].
  assert (Hpost : PostNbaSettled d clocks h in_a2 (trsT q0 u_q1))
    by (exists n_rounds, st1; exact Hst1).
  destruct (cycle_event_equivalence rt n_rounds h in_a2 q0 u_q1 out_y ports_out s_init
    eq_refl s4_outputs_eq s4_cycle_run s4_q0_fit Fit0 Decl0 Fm0 Cons0)
    as [settled [_ [_ [_ [_ Hex]]]]].
  destruct (Hex s4_active_drains Hpost)
    as [s_mid [s_next (Hi & Hout & Hc & FitN & DeclN & ConsN & FmN & ImN & _)]].
  exists s_init, s_mid, s_next.
  exact (conj Hinit (conj Hi (conj Hout (conj Hc (conj FitN (conj DeclN (conj ConsN (conj FmN ImN)))))))).
Qed.

End S4_MixedBlockNba.

(* ========================================================================= *)
(* Scenario 5: Mixed Edge+Comb Same-Symbol Lanes + 2A Dead-Latch Confluence  *)
(* ========================================================================= *)

Module S5_MixedAndDeadLatch.
Import EvHelpers.

(* Part 5A: 2-bit symbol v where bit 0 is edge-owned and bit 1 is comb-owned *)
Definition ma_syms : FiniteTable SymbolId Symbol :=
  [mkSym 0 0 "clk" bitT InputStorage;
   mkSym 0 1 "d" bitT InputStorage;
   mkSym 0 2 "v" vec2T MutableVariable;
   mkSym 0 3 "y" vec2T OutputStorage].

Definition ma_ps : FiniteTable PortId PortDecl :=
  [mkPort 0 0 "clk" bitT PortInput;
   mkPort 0 1 "d" bitT PortInput;
   mkPort 0 3 "y" vec2T PortOutput].

Definition ma_ff : ProcessId * Process :=
  mkEdge 0 0 (nba (slice1 2 0%Z) (rd1 1)).
Definition ma_c1 : Item := cont (slice1 2 1%Z) (rd1 1).
Definition ma_cy : Item := cont (dst2 3) (rd2 2).

Definition ma_d : TypedDesign := singleDesign ma_syms ma_ps [ma_ff] [ma_c1; ma_cy].
Definition ma_clocks : list SymbolId := [SymId 0].
Definition ma_h : nat := 2.

Example s5a_check_ok : checkDesign ma_d = Ok.
Proof. vm_compute. reflexivity. Qed.

Lemma s5a_valid : StaticValid ma_d.
Proof. apply checkDesign_sound. exact s5a_check_ok. Qed.

Lemma s5a_clocks : CycleClocks ma_d ma_clocks.
Proof.
  right. exists (SymId 0), Rising.
  assert (Htop : In (SymId 0) (topPins ma_d)) by (vm_compute; auto).
  assert (Hcl : closedb ma_d Rising [SymId 0] = true) by (vm_compute; reflexivity).
  assert (Hset : clockSet ma_d Rising (SymId 0) = [SymId 0]) by (vm_compute; reflexivity).
  assert (Hdom : ClockDomain ma_d Rising (SymId 0) [SymId 0]).
  { refine (conj Htop (conj _ (closedb_sound ma_d Rising [SymId 0] Hcl))).
    intro x. rewrite <- Hset. exact (clockSet_domain ma_d Rising (SymId 0) Htop Hcl x). }
  refine (conj Hdom (conj _ (conj _ _))).
  - intros u Hu. cbn [demands] in Hu.
    destruct Hu as [<-|[]]. split; [reflexivity|].
    apply ClockRoot; [exact Htop | now left].
  - apply (noUse_sound "ClockWrite"). vm_compute. reflexivity.
  - apply (noUse_sound "ClockData"). vm_compute. reflexivity.
Qed.

Definition ma_rt : ConcreteCycleRuntime := {|
  concrete_design := ma_d;
  concrete_static_valid := s5a_valid;
  concrete_clocks := ma_clocks;
  concrete_clock_domain := s5a_clocks;
  concrete_imports := emptyImports
|}.

Example s5a_persistent_mask_nontrivial :
  persistentMask ma_d (InstId 0) (SymId 2) = 1%N /\
  persistentMask ma_d (InstId 0) (SymId 2) <> 0%N /\
  persistentMask ma_d (InstId 0) (SymId 2) <> 3%N.
Proof. repeat split; vm_compute; (reflexivity || discriminate). Qed.

Definition ma_ports : list PortDescriptor :=
  [Build_PortDescriptor "y" vec2Layout (SymId 3)].
Definition ma_in1 : InputsState := rootMap [(1, v1 1)].
Definition ma_r0 : FlopsState := rootMap [(2, v2 0)].
Definition ma_u1 : FlopsUpdate := rootMap [(2, v2 1)].
Definition ma_o2 : OutputsState := rootMap [(3, v2 2)].

Example s5a_outputs_eq : concreteOutputs ma_rt = Done ma_ports.
Proof. vm_compute. reflexivity. Qed.

Lemma s5a_r0_fit : PatchFits.FlopsFit ma_d emptyEtrs (rootInstance ma_d) ma_r0.
Proof. apply checkMaskedNativeState_sound. vm_compute. reflexivity. Qed.

Example s5a_cycle_run :
  concreteMaskedCycleRun ma_rt 4 ma_h ma_in1 ma_r0 = Done (ma_u1, ma_o2).
Proof. vm_compute. reflexivity. Qed.

(* Even when comb bit 1 is 1 (v = 2), canonicalization clears bit 1 and matches r0 (v = 0). *)
Example s5a_flopsMatch_nontrivial_comb_bit :
  FlopsMatch ma_d (rootMap [(0, v1 0); (1, v1 0); (2, v2 2); (3, v2 2)]) ma_r0.
Proof.
  split.
  - intro path. destruct path; [split; intro H; eexists; reflexivity | split; intro H; destruct H as [n H]; destruct n; cbn in H; rewrite ?PositiveMap.gempty in H; discriminate].
  - intros path owner nr ns Po Hnr Hns k v Fk.
    assert (Hp : path = []).
    { inversion Po as [|? occ j rest ? Ei Hj]; subst; [reflexivity|].
      cbn [entry table_lookup ma_d singleDesign mkInst selected_children] in Ei.
      injection Ei as <-. cbn [selected_children] in Hj. contradiction. }
    subst path. assert (Ho : owner = InstId 0) by (inversion Po; subst; reflexivity). subst owner.
    cbn [descend] in Hnr, Hns. injection Hnr as <-. injection Hns as <-.
    assert (Hk : k = symbolKey (SymId 2) /\ v = v2 0).
    { unfold ma_r0, rootMap, save, envOf, bind, emptyEnv, emptyTree in Fk.
      cbn [fold_right fst snd own variables] in Fk.
      destruct (Pos.eq_dec k (symbolKey (SymId 2))) as [->|N].
      - split; [reflexivity|]. rewrite PositiveMap.gss in Fk. congruence.
      - rewrite PositiveMap.gso in Fk by congruence. rewrite PositiveMap.gempty in Fk. discriminate. }
    destruct Hk as [-> ->].
    exists (v2 2). split; vm_compute; reflexivity.
Qed.

Theorem s5a_mixed_lane_event_equiv :
  exists s_init s_mid s_next,
    TrsInit ma_d ma_clocks ma_h ma_r0 s_init /\
    TrsI ma_d ma_clocks ma_h ma_in1 s_init s_mid /\
    extractOutputs ma_ports s_mid = Done ma_o2 /\
    TrsC ma_d ma_clocks ma_h s_mid s_next /\
    FlopsMatch ma_d s_next (trsT ma_r0 ma_u1) /\
    InputsMatch ma_d ma_clocks s_next ma_in1.
Proof.
  assert (Hms0 : exists st0, maskedSettle ma_d ma_clocks emptyImports 4 ma_h (zeroInputs ma_d ma_clocks) ma_r0 = Done st0)
    by (eexists; vm_compute; reflexivity).
  destruct Hms0 as [st0 Hst0].
  destruct (maskedSettle_unique_flags ma_d ma_clocks emptyImports 4 ma_h (zeroInputs ma_d ma_clocks) ma_r0 st0 Hst0)
    as [Huniq _].
  destruct (trsInit_exists ma_d ma_clocks ma_h 4 ma_r0 st0 s5a_valid Huniq s5a_r0_fit Hst0)
    as [s_init (Hinit & Fit0 & Decl0 & _ & Cons0 & Fm0 & _)].
  assert (HnoBlk : all_blockers ma_d = []).
  { apply all_blockers_nil_of_edgeRows. intros id p Hin.
    cbn [edgeRows ma_d singleDesign filter process_table edgeProcess snd] in Hin.
    destruct Hin as [Heq|[]]. injection Heq as <- <-. vm_compute. reflexivity. }
  assert (Hdrain : ActiveDrainsAfterBlockers ma_d ma_clocks ma_h)
    by exact (activeDrains_of_no_blocking_writes ma_d ma_clocks ma_h HnoBlk).
  assert (Hms1 : exists st1, maskedSettle ma_d ma_clocks emptyImports 4 ma_h ma_in1 (trsT ma_r0 ma_u1) = Done st1)
    by (eexists; vm_compute; reflexivity).
  destruct Hms1 as [st1 Hst1].
  assert (Hpost : PostNbaSettled ma_d ma_clocks ma_h ma_in1 (trsT ma_r0 ma_u1))
    by (exists 4%nat, st1; exact Hst1).
  destruct (cycle_event_equivalence ma_rt 4 ma_h ma_in1 ma_r0 ma_u1 ma_o2 ma_ports s_init
    eq_refl s5a_outputs_eq s5a_cycle_run s5a_r0_fit Fit0 Decl0 Fm0 Cons0)
    as [settled [_ [_ [_ [_ Hex]]]]].
  destruct (Hex Hdrain Hpost)
    as [s_mid [s_next (Hi & Hout & Hc & _ & _ & _ & FmN & ImN & _)]].
  exists s_init, s_mid, s_next.
  exact (conj Hinit (conj Hi (conj Hout (conj Hc (conj FmN ImN))))).
Qed.

(* Part 5B: Option 2A dead-latch observational confluence *)
(* b = ~en; always_comb if (en == b) latch = 1'b1; y = en *)
(* From en=0, b=1, latch=0, y=0 with input en=1:
   - Schedule 1 (drv_b before drv_latch) leaves latch = 0.
   - Schedule 2 (drv_latch before drv_b) transiently sets latch = 1, then retains 1.
   Both reach quiescent TrsI states matching settled and outputting y = 1! *)

Definition dl_syms : FiniteTable SymbolId Symbol :=
  [mkSym 0 0 "en" bitT InputStorage;
   mkSym 0 1 "b" bitT MutableVariable;
   mkSym 0 2 "latch" bitT MutableVariable;
   mkSym 0 3 "y" bitT OutputStorage].

Definition dl_ps : FiniteTable PortId PortDecl :=
  [mkPort 0 0 "en" bitT PortInput;
   mkPort 0 3 "y" bitT PortOutput].

Definition dl_proc : ProcessId * Process :=
  mkComb 0 (SIf (mkAnn 0) NoQualifier (bin1 BEq (rd1 0) (rd1 1))
    (blk (dst1 2) (lit1 Bit1)) None).

Definition dl_d : TypedDesign :=
  singleDesign dl_syms dl_ps [dl_proc]
    [cont (dst1 1) (un1 UBitNot (rd1 0)); cont (dst1 3) (rd1 0)].
Definition dl_h : nat := 2.

Example s5b_check_ok : checkDesign dl_d = Ok.
Proof. vm_compute. reflexivity. Qed.

Lemma s5b_valid : StaticValid dl_d.
Proof. apply checkDesign_sound. exact s5b_check_ok. Qed.

Lemma s5b_clocks : CycleClocks dl_d [].
Proof. left. split; reflexivity. Qed.

Definition dl_rt : ConcreteCycleRuntime := {|
  concrete_design := dl_d;
  concrete_static_valid := s5b_valid;
  concrete_clocks := [];
  concrete_clock_domain := s5b_clocks;
  concrete_imports := emptyImports
|}.

Definition dl_ports : list PortDescriptor :=
  [Build_PortDescriptor "y" bitLayout (SymId 3)].

Definition dl_drv_l : LocatedDriver := mkCombProcDriver (ProcId 0).
Definition dl_drv_b : LocatedDriver := mkContDriver (InstId 0) (dst1 1) (un1 UBitNot (rd1 0)).
Definition dl_drv_y : LocatedDriver := mkContDriver (InstId 0) (dst1 3) (rd1 0).

Definition dl_prev : EventState := rootMap [(0, v1 0); (1, v1 1); (2, v1 0); (3, v1 0)].
Definition dl_in : InputsState := rootMap [(0, v1 1)].
Definition dl_s0 : EventState := rootMap [(0, v1 1); (1, v1 1); (2, v1 0); (3, v1 0)].
Definition dl_s1_a : EventState := rootMap [(0, v1 1); (1, v1 0); (2, v1 0); (3, v1 0)].
Definition dl_mid1 : EventState := rootMap [(0, v1 1); (1, v1 0); (2, v1 0); (3, v1 1)].
Definition dl_s1_b : EventState := rootMap [(0, v1 1); (1, v1 1); (2, v1 1); (3, v1 0)].
Definition dl_s2_b : EventState := rootMap [(0, v1 1); (1, v1 0); (2, v1 1); (3, v1 0)].
Definition dl_mid2 : EventState := rootMap [(0, v1 1); (1, v1 0); (2, v1 1); (3, v1 1)].
Definition dl_out : OutputsState := rootMap [(3, v1 1)].

Example s5b_enum : enumerateDrivers dl_d [] (fun _ => false) = [dl_drv_l; dl_drv_b; dl_drv_y].
Proof. vm_compute. reflexivity. Qed.

Example s5b_init_write : writeRootInputs dl_d [] dl_prev dl_in = Done dl_s0.
Proof. vm_compute. reflexivity. Qed.

Example s5b_init_trig : triggeredComb dl_d [] dl_prev dl_s0 = [dl_drv_l; dl_drv_b; dl_drv_y].
Proof. vm_compute. reflexivity. Qed.

Definition dl_eff_b0 : CombEffect := [scoped [] (RootAt bitLayout (InstanceSlot (SymId 1))) (v1 0)].
Definition dl_eff_l1 : CombEffect := [scoped [] (RootAt bitLayout (InstanceSlot (SymId 2))) (v1 1)].
Definition dl_eff_y1 : CombEffect := [scoped [] (RootAt bitLayout (InstanceSlot (SymId 3))) (v1 1)].

Theorem s5b_trsI_latch0 : TrsI dl_d [] dl_h dl_in dl_prev dl_mid1.
Proof.
  exists dl_s0, (mkEventConfig dl_mid1 [] [] []).
  split; [exact s5b_init_write|]. split; [|reflexivity].
  rewrite s5b_init_trig. split; [|repeat split; reflexivity].
  eapply execSteps_trans.
  - apply execSteps_step.
    exact (StepCombDone dl_d [] dl_h dl_s0 [EvComb dl_drv_l] [EvComb dl_drv_y] dl_drv_b [] []
      dl_eff_b0 dl_s1_a ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
  - replace (triggeredComb dl_d [] dl_s0 dl_s1_a) with [dl_drv_l] by (vm_compute; reflexivity).
    cbn [app map removeDriver].
    eapply execSteps_trans.
    + apply execSteps_step.
      exact (StepCombDone dl_d [] dl_h dl_s1_a [] [EvComb dl_drv_y; EvComb dl_drv_l] dl_drv_l [] []
        [] dl_s1_a ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
    + rewrite (triggeredComb_nil_of_no_change dl_d [] dl_s1_a dl_s1_a (fun p s b => ChangedLane_irrefl dl_s1_a p s b)).
      cbn [app map removeDriver].
      eapply execSteps_trans.
      * apply execSteps_step.
        exact (StepCombDone dl_d [] dl_h dl_s1_a [] [EvComb dl_drv_l] dl_drv_y [] []
          dl_eff_y1 dl_mid1 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
      * replace (triggeredComb dl_d [] dl_s1_a dl_mid1) with (@nil LocatedDriver) by (vm_compute; reflexivity).
        cbn [app map removeDriver].
        apply execSteps_step.
        pose proof (StepCombDone dl_d [] dl_h dl_mid1 [] [] dl_drv_l [] []
          [] dl_mid1 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)) as Hst.
        rewrite (triggeredComb_nil_of_no_change dl_d [] dl_mid1 dl_mid1 (fun p s b => ChangedLane_irrefl dl_mid1 p s b)) in Hst.
        cbn [app map removeDriver] in Hst. exact Hst.
Qed.

Theorem s5b_trsI_latch1 : TrsI dl_d [] dl_h dl_in dl_prev dl_mid2.
Proof.
  exists dl_s0, (mkEventConfig dl_mid2 [] [] []).
  split; [exact s5b_init_write|]. split; [|reflexivity].
  rewrite s5b_init_trig. split; [|repeat split; reflexivity].
  eapply execSteps_trans.
  - apply execSteps_step.
    exact (StepCombDone dl_d [] dl_h dl_s0 [] [EvComb dl_drv_b; EvComb dl_drv_y] dl_drv_l [] []
      dl_eff_l1 dl_s1_b ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
  - replace (triggeredComb dl_d [] dl_s0 dl_s1_b) with (@nil LocatedDriver) by (vm_compute; reflexivity).
    cbn [app map removeDriver].
    eapply execSteps_trans.
    + apply execSteps_step.
      exact (StepCombDone dl_d [] dl_h dl_s1_b [] [EvComb dl_drv_y] dl_drv_b [] []
        dl_eff_b0 dl_s2_b ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
    + replace (triggeredComb dl_d [] dl_s1_b dl_s2_b) with [dl_drv_l] by (vm_compute; reflexivity).
      cbn [app map removeDriver].
      eapply execSteps_trans.
      * apply execSteps_step.
        exact (StepCombDone dl_d [] dl_h dl_s2_b [] [EvComb dl_drv_l] dl_drv_y [] []
          dl_eff_y1 dl_mid2 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)).
      * replace (triggeredComb dl_d [] dl_s2_b dl_mid2) with (@nil LocatedDriver) by (vm_compute; reflexivity).
        cbn [app map removeDriver].
        apply execSteps_step.
        pose proof (StepCombDone dl_d [] dl_h dl_mid2 [] [] dl_drv_l [] []
          [] dl_mid2 ltac:(vm_compute; reflexivity) ltac:(vm_compute; reflexivity)) as Hst.
        rewrite (triggeredComb_nil_of_no_change dl_d [] dl_mid2 dl_mid2 (fun p s b => ChangedLane_irrefl dl_mid2 p s b)) in Hst.
        cbn [app map removeDriver] in Hst. exact Hst.
Qed.

Theorem s5b_dead_latch_observational_confluence :
  ~ EventStateEq dl_mid1 dl_mid2 /\
  exists settled,
    maskedSettle dl_d [] emptyImports 4 dl_h dl_in emptyTree = Done settled /\
    StateMatches dl_d settled dl_mid1 /\
    StateMatches dl_d settled dl_mid2 /\
    extractOutputs dl_ports dl_mid1 = Done dl_out /\
    extractOutputs dl_ports dl_mid2 = Done dl_out.
Proof.
  split.
  - intro Heq.
    destruct Heq as [_ Hobs].
    pose proof (Hobs [] dl_mid1 dl_mid2 (symbolKey (SymId 2)) eq_refl eq_refl) as H0.
    vm_compute in H0. discriminate.
  - assert (Hfit0 : PatchFits.FlopsFit dl_d emptyEtrs (rootInstance dl_d) emptyTree)
      by (apply checkMaskedNativeState_sound; vm_compute; reflexivity).
    assert (He0 : initEventState dl_d emptyTree = Done (rootMap [(0, v1 0); (1, v1 0); (2, v1 0); (3, v1 0)]))
      by (vm_compute; reflexivity).
    destruct (initEventState_sound dl_d emptyTree _ Hfit0 He0) as [FitI [DeclI _]].
    assert (Hw : applyWriteEvent dl_d (rootMap [(0, v1 0); (1, v1 0); (2, v1 0); (3, v1 0)])
      (scoped [] (RootAt bitLayout (InstanceSlot (SymId 1))) (v1 1)) = Done dl_prev)
      by (vm_compute; reflexivity).
    assert (HfitP : EventStateFit dl_d dl_prev).
    { eapply applyWriteEvent_preserves_fit; [exact FitI | | exact Hw].
      intros owner Po; inversion Po; subst.
      exists (SymId 1); eexists; split; [vm_compute; reflexivity | split; [vm_compute; reflexivity | exists 2%nat; apply layoutOf_sound; vm_compute; reflexivity]]. }
    assert (HdeclP : AllDeclaredPresent dl_d dl_prev)
      by exact (applyWriteEvent_preserves_allDeclared dl_d _ _ _ DeclI Hw).
    assert (HfmP : FlopsMatch dl_d dl_prev emptyTree).
    { split.
      - intro path. destruct path; [split; intro H; eexists; reflexivity | split; intro H; destruct H as [n H]; destruct n; cbn in H; rewrite ?PositiveMap.gempty in H; discriminate].
      - intros path owner nr ns _ Hnr _ k v Fk.
        destruct path as [|j0 rest0].
      + cbn [descend emptyTree] in Hnr. injection Hnr as <-.
        cbn [emptyTree variables] in Fk. rewrite PositiveMap.gempty in Fk. discriminate.
      + cbn [descend emptyTree child] in Hnr. rewrite PositiveMap.gempty in Hnr. discriminate. }
    assert (HconsP : AllCombConsistent dl_d [] dl_h dl_prev).
    { intros drv Hin. rewrite s5b_enum in Hin.
      destruct Hin as [<- | [<- | [<- | []]]].
      - exists [], dl_prev. split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity | apply eventStateEq_refl].
      - exists [scoped [] (RootAt bitLayout (InstanceSlot (SymId 1))) (v1 1)], dl_prev.
        split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity | apply eventStateEq_refl].
      - exists [scoped [] (RootAt bitLayout (InstanceSlot (SymId 3))) (v1 0)], dl_prev.
        split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity | apply eventStateEq_refl]. }
    assert (Hms : exists settled, maskedSettle dl_d [] emptyImports 4 dl_h dl_in emptyTree = Done settled)
      by (eexists; vm_compute; reflexivity).
    destruct Hms as [settled Hms].
    assert (HoutP : extractPartialOutputs dl_ports settled = Done dl_out).
    { assert (Hdef : exists x, maskedSettle dl_d [] emptyImports 4 dl_h dl_in emptyTree = Done x /\
        extractPartialOutputs dl_ports x = Done dl_out).
      { eexists. split; vm_compute; reflexivity. }
      destruct Hdef as [x [Hx Ho]]. rewrite Hx in Hms. injection Hms as <-. exact Ho. }
    destruct (trsI_observational_confluence dl_d [] 4 dl_h dl_ports dl_in emptyTree settled dl_out
      dl_prev dl_mid1 dl_mid2 s5b_valid eq_refl HfitP HdeclP HfmP Hfit0 HconsP Hms HoutP
      s5b_trsI_latch0 s5b_trsI_latch1)
      as [HM1 [HM2 [HO1 [HO2 _]]]].
    exists settled. exact (conj Hms (conj HM1 (conj HM2 (conj HO1 HO2)))).
Qed.

End S5_MixedAndDeadLatch.

(* ========================================================================= *)
(* Scenario 6: Certified MTrs Multi-Cycle Trace + Stage 3B Black-Box         *)
(* Hierarchy Corollary                                                       *)
(* ========================================================================= *)

Module S6_BlackBoxAndCertifiedMTrs.
Import EvHelpers.

(* Part 6A: Certified MTrs multi-cycle trace on Scenario 1's counter *)
#[local] Instance s1InFormat : StructuredState bool :=
  {| decodeState := decodeBoolBit 1;
     encodeState := boolBitMap 1;
     decode_encode := decode_encode_boolBit 1 |}.

#[local] Instance s1FlopFormat : StructuredState Fin4 :=
  {| decodeState := decodeFin4 2;
     encodeState := fin4Map 2;
     decode_encode := decode_encode_fin4 2 |}.

Lemma s1_all_8_sufficient b q :
  PatchFits.FlopsFit S1_CounterChain.d emptyEtrs (rootInstance S1_CounterChain.d) (fin4Map 2 q) /\
  exists u o, concreteCycleRun S1_CounterChain.rt S1_CounterChain.n_rounds S1_CounterChain.h
                (boolBitMap 1 b) (fin4Map 2 q) = Done (u, o).
Proof.
  destruct b, q; split;
    try (apply checkMaskedNativeState_sound; vm_compute; reflexivity);
    (eexists; eexists; vm_compute; reflexivity).
Qed.

(* Generic extensionality on flat 1-instance designs: two root FlopsStates with
   identical PositiveMap.elements on variables and empty children produce identical
   FlopsFit and identical concreteCycleRun results. *)
Definition SamePartialEnv (e1 e2 : PartialEnv) : Prop :=
  (forall k, lookup (partialData e1) k = lookup (partialData e2) k) /\
  partialMasks e1 = partialMasks e2 /\
  localMasks e1 = localMasks e2.

Definition SameRootPartial (p1 p2 : PartialHMap) : Prop :=
  children (treeData p1) = PositiveMap.empty HMap /\
  children (treeData p2) = PositiveMap.empty HMap /\
  (forall k, PositiveMap.find k (variables (treeData p1)) =
             PositiveMap.find k (variables (treeData p2))) /\
  treeMasks p1 = treeMasks p2.

Lemma elements_eq_find_eq {A : Type} (t1 t2 : PositiveMap.tree A) :
  PositiveMap.elements t1 = PositiveMap.elements t2 ->
  forall k, PositiveMap.find k t1 = PositiveMap.find k t2.
Proof.
  intros Hel k.
  destruct (PositiveMap.find k t1) as [v1|] eqn:F1;
  destruct (PositiveMap.find k t2) as [v2|] eqn:F2; try reflexivity.
  - apply PositiveMap.elements_correct in F1. rewrite Hel in F1.
    apply PositiveMap.elements_complete in F1. congruence.
  - apply PositiveMap.elements_correct in F1. rewrite Hel in F1.
    apply PositiveMap.elements_complete in F1. congruence.
  - apply PositiveMap.elements_correct in F2. rewrite <- Hel in F2.
    apply PositiveMap.elements_complete in F2. congruence.
Qed.

Lemma samePartialEnv_sym e1 e2 : SamePartialEnv e1 e2 -> SamePartialEnv e2 e1.
Proof.
  intros [Hlk [Hpm Hlm]]. split; [intro k; symmetry; exact (Hlk k) | split; symmetry; assumption].
Qed.

Lemma samePartialEnv_maskAt e1 e2 :
  SamePartialEnv e1 e2 -> forall k, maskAt e1 k = maskAt e2 k.
Proof.
  intros [Hlk [Hpm Hlm]] k. unfold maskAt, maskEntry.
  rewrite Hlk. destruct k; [rewrite Hpm | rewrite Hlm]; reflexivity.
Qed.

Lemma samePartialEnv_layoutExt d e1 e2 :
  SamePartialEnv e1 e2 -> LayoutExtension d e1 e2.
Proof.
  intros Hse k. pose proof (proj1 Hse k) as Hlk. pose proof (samePartialEnv_maskAt e1 e2 Hse k) as Hmk.
  unfold SlotExtension. rewrite Hlk, Hmk.
  destruct (lookup (partialData e2) k) as [v|]; [apply valueLaneLe_refl | exact I].
Qed.

Lemma samePartialEnv_bindPartial e1 e2 k v m :
  SamePartialEnv e1 e2 ->
  SamePartialEnv (bindPartial e1 k v m) (bindPartial e2 k v m).
Proof.
  intros [Hlk [Hpm Hlm]].
  destruct k as [s|s]; cbn [bindPartial partialData partialMasks localMasks];
    (split; [|rewrite Hpm, Hlm; split; reflexivity]);
    intros [s'|s']; cbn [lookup bind partialData own locals];
    [destruct (Pos.eq_dec (symbolKey s') (symbolKey s)) as [Heq|Hne];
     [rewrite Heq, !PositiveMap.gss; reflexivity
     |rewrite !PositiveMap.gso by congruence; exact (Hlk (InstanceSlot s'))]
    |exact (Hlk (LocalSlot s'))
    |exact (Hlk (InstanceSlot s'))
    |destruct (Pos.eq_dec (symbolKey s') (symbolKey s)) as [Heq|Hne];
     [rewrite Heq, !PositiveMap.gss; reflexivity
     |rewrite !PositiveMap.gso by congruence; exact (Hlk (LocalSlot s'))]].
Qed.

Lemma samePartialEnv_freshPartial e1 e2 :
  SamePartialEnv e1 e2 ->
  SamePartialEnv (freshPartial e1) (freshPartial e2).
Proof.
  intros [Hlk [Hpm _]]. unfold freshPartial.
  split; [|split; [exact Hpm | reflexivity]].
  intros [s|s]; [exact (Hlk (InstanceSlot s)) | reflexivity].
Qed.

Lemma samePartialEnv_depositOne_result d e1 e2 w :
  SamePartialEnv e1 e2 ->
  match depositOne d e1 w, depositOne d e2 w with
  | Done e1', Done e2' => SamePartialEnv e1' e2'
  | r1, r2 => r1 = r2
  end.
Proof.
  intro Hse. unfold depositOne.
  assert (Halloc : match allocateSlot d e1 (slot (leaf (region w))),
                         allocateSlot d e2 (slot (leaf (region w))) with
                   | Done s1, Done s2 => SamePartialEnv s1 s2
                   | r1, r2 => r1 = r2
                   end).
  { unfold allocateSlot. rewrite <- (proj1 Hse _).
    destruct (lookup (partialData e1) _); [exact Hse|].
    destruct (table_lookup symbol_id_eq_dec _ (symbol_table d)) as [sym|];
      cbn [require next]; [|reflexivity].
    destruct (shapeOf d (symbol_type sym)) as [l|];
      cbn [require next]; [exact (samePartialEnv_bindPartial _ _ _ _ _ Hse) | reflexivity]. }
  destruct (allocateSlot d e1 _) as [st1| | | |];
  destruct (allocateSlot d e2 _) as [st2| | | |];
    cbn [next]; try discriminate; try reflexivity.
  rewrite <- (proj1 Halloc _).
  destruct (lookup (partialData st1) _) as [old|]; cbn [fetch next]; [|reflexivity].
  destruct (pathOffset _ old) as [off|]; cbn [require next]; [|reflexivity].
  pose proof (FlatObsEquiv.depositOne_obs_eq (partialData st1) (partialData st2) w (proj1 Halloc)) as Hp.
  destruct (Prepare.depositOne (partialData st1) w) as [a1| | | |];
  destruct (Prepare.depositOne (partialData st2) w) as [a2| | | |];
    cbn [next]; try discriminate; try reflexivity.
  rewrite <- (Hp _).
  destruct (lookup a1 _) as [v|]; cbn [fetch next]; [|reflexivity].
  rewrite (samePartialEnv_maskAt st1 st2 Halloc _).
  exact (samePartialEnv_bindPartial _ _ _ _ _ Halloc).
Qed.

Lemma samePartialEnv_deposit_result d ws :
  forall e1 e2,
    SamePartialEnv e1 e2 ->
    match deposit d e1 ws, deposit d e2 ws with
    | Done e1', Done e2' => SamePartialEnv e1' e2'
    | r1, r2 => r1 = r2
    end.
Proof.
  induction ws as [|w rest IH]; intros e1 e2 Hse; cbn [deposit]; [exact Hse|].
  pose proof (samePartialEnv_depositOne_result d e1 e2 w Hse) as H1.
  destruct (depositOne d e1 w) as [m1| | | |];
  destruct (depositOne d e2 w) as [m2| | | |];
    cbn [next]; try discriminate; try reflexivity.
  exact (IH m1 m2 H1).
Qed.

Lemma samePartialEnv_store_result d e1 e2 a v :
  SamePartialEnv e1 e2 ->
  match store d e1 a v, store d e2 a v with
  | Done e1', Done e2' => SamePartialEnv e1' e2'
  | r1, r2 => r1 = r2
  end.
Proof.
  intro Hse. unfold store.
  destruct a as [l k | l b u | l bs].
  - destruct (checked l v) as [x| | | |]; cbn [next]; try reflexivity.
    exact (samePartialEnv_bindPartial _ _ _ _ _ Hse).
  - destruct (prepare (Within l b u) v) as [ws| | | |]; cbn [next]; try reflexivity.
    exact (samePartialEnv_deposit_result d ws e1 e2 Hse).
  - destruct (prepare (Joined l bs) v) as [ws| | | |]; cbn [next]; try reflexivity.
    exact (samePartialEnv_deposit_result d ws e1 e2 Hse).
Qed.

Lemma samePartialEnv_fullProjection e1 e2 :
  SamePartialEnv e1 e2 ->
  fullProjection e1 = fullProjection e2.
Proof.
  intros [Hlk [Hpm Hlm]]. unfold fullProjection, projectMap. f_equal.
  - rewrite !PositiveMap.fold_1, Hpm.
    rewrite (positiveMap_elements_ext (own (partialData e1)) (own (partialData e2))).
    + reflexivity.
    + intro k. rewrite <- (symbolOfKey_inverse k). exact (Hlk (InstanceSlot (symbolOfKey k))).
  - rewrite !PositiveMap.fold_1, Hlm.
    rewrite (positiveMap_elements_ext (locals (partialData e1)) (locals (partialData e2))).
    + reflexivity.
    + intro k. rewrite <- (symbolOfKey_inverse k). exact (Hlk (LocalSlot (symbolOfKey k))).
Qed.

Lemma samePartialEnv_projectPersistent d owner e1 e2 :
  SamePartialEnv e1 e2 ->
  projectPersistent d owner e1 = projectPersistent d owner e2.
Proof.
  intro Hse. unfold projectPersistent.
  assert (Hel : PositiveMap.elements (own (partialData e1)) =
                PositiveMap.elements (own (partialData e2))).
  { apply positiveMap_elements_ext. intro k.
    rewrite <- (symbolOfKey_inverse k). exact (proj1 Hse (InstanceSlot (symbolOfKey k))). }
  rewrite Hel.
  assert (Hrows : forall rows,
    projectPersistentRows d owner e1 rows = projectPersistentRows d owner e2 rows).
  { induction rows as [|[k v] rest IH]; [reflexivity|].
    cbn [projectPersistentRows]. rewrite IH, (samePartialEnv_maskAt e1 e2 Hse _). reflexivity. }
  rewrite Hrows. reflexivity.
Qed.

Lemma sameRootPartial_partialEnter p1 p2 :
  SameRootPartial p1 p2 ->
  SamePartialEnv (partialEnter p1) (partialEnter p2).
Proof.
  intros (_ & _ & Hf & Hm).
  unfold partialEnter.
  split; [|split; [rewrite Hm; reflexivity | reflexivity]].
  intros [s|s]; [exact (Hf (symbolKey s)) | reflexivity].
Qed.

Lemma sameRootPartial_obs p1 p2 :
  SameRootPartial p1 p2 ->
  forall path k bit, laneObservation p1 path k bit = laneObservation p2 path k bit.
Proof.
  intros (Hc1 & Hc2 & Hf & Hm) path k bit.
  unfold laneObservation.
  destruct path as [|j rest].
  - cbn [descend]. rewrite Hf, Hm. reflexivity.
  - destruct (treeData p1) as [v1 c1] eqn:E1.
    destruct (treeData p2) as [v2 c2] eqn:E2.
    cbn [children] in Hc1, Hc2. subst c1 c2.
    cbn [descend child]. rewrite !PositiveMap.gempty. reflexivity.
Qed.

Lemma sameRootPartial_refines p1 p2 :
  SameRootPartial p1 p2 ->
  SnapshotRefines p1 p2 /\ SnapshotRefines p2 p1.
Proof.
  intro H. pose proof (sameRootPartial_obs p1 p2 H) as Ho.
  split; intros path k bit b Hb; [rewrite <- Ho | rewrite Ho]; exact Hb.
Qed.

Lemma sameRootPartial_knownCount p1 p2 :
  SameRootPartial p1 p2 -> knownCount p1 = knownCount p2.
Proof.
  intro H. destruct (sameRootPartial_refines p1 p2 H) as [R12 R21].
  destruct H as (Hc1 & Hc2 & Hf & _).
  apply SettlingBridge.knownCount_refines_eq; [| |exact R12 | exact R21].
  - intro path. unfold pathExists. destruct path as [|j rest].
    + destruct (treeData p1), (treeData p2); split; intros _; eexists; reflexivity.
    + destruct (treeData p1) as [v1 c1], (treeData p2) as [v2 c2].
      cbn [children] in Hc1, Hc2. subst c1 c2.
      cbn [descend child]. rewrite !PositiveMap.gempty. split; intros [? ?]; discriminate.
  - intros path n1 n2 k D1 D2. destruct path as [|j rest].
    + cbn [descend] in D1, D2. injection D1 as <-. injection D2 as <-. rewrite Hf.
      split; (intros v Fv; exists v; split; [exact Fv | reflexivity]).
    + destruct (treeData p1) as [v1 c1]. cbn [children] in Hc1. subst c1.
      cbn [descend child] in D1. rewrite PositiveMap.gempty in D1. discriminate.
Qed.

Lemma sameRootPartial_initialCapacityN p1 p2 :
  SameRootPartial p1 p2 ->
  initialCapacityN (treeData p1) = initialCapacityN (treeData p2).
Proof.
  intros (Hc1 & Hc2 & Hf & _).
  destruct (treeData p1) as [v1 c1], (treeData p2) as [v2 c2].
  cbn [variables children] in Hc1, Hc2, Hf. subst c1 c2.
  cbn [initialCapacityN]. rewrite !PositiveMap.fold_1.
  rewrite (positiveMap_elements_ext v1 v2 Hf). reflexivity.
Qed.

Lemma sameRootPartial_partialOutputsBound d p1 p2 :
  SameRootPartial p1 p2 ->
  partialOutputsBound d p1 = partialOutputsBound d p2.
Proof.
  intro H. unfold partialOutputsBound.
  destruct H as (Hc1 & Hc2 & Hf & Hm).
  assert (Hfp : fullProjection (partialEnter p1) = fullProjection (partialEnter p2))
    by exact (samePartialEnv_fullProjection _ _ (sameRootPartial_partialEnter p1 p2 (conj Hc1 (conj Hc2 (conj Hf Hm))))).
  unfold partialNode. cbn [descend require next].
  change (mkPartialEnv (enter (treeData p1)) (PositiveMap.map linearValue (variables (treeMasks p1))) (PositiveMap.empty N))
    with (partialEnter p1).
  change (mkPartialEnv (enter (treeData p2)) (PositiveMap.map linearValue (variables (treeMasks p2))) (PositiveMap.empty N))
    with (partialEnter p2).
  rewrite Hfp.
  destruct (treeData p1) as [v1 c1], (treeData p2) as [v2 c2].
  cbn [children] in Hc1, Hc2. subst c1 c2. reflexivity.
Qed.

Lemma sameRootPartial_extractPartialOutputs ports p1 p2 :
  SameRootPartial p1 p2 ->
  extractPartialOutputs ports p1 = extractPartialOutputs ports p2.
Proof.
  intro H. unfold extractPartialOutputs.
  rewrite (samePartialEnv_fullProjection _ _ (sameRootPartial_partialEnter p1 p2 H)).
  reflexivity.
Qed.

Lemma sameRootPartial_applyWrite_result d p1 p2 w :
  SameRootPartial p1 p2 ->
  match Publication.applyWrite d p1 w, Publication.applyWrite d p2 w with
  | Done q1, Done q2 => SameRootPartial q1 q2
  | r1, r2 => r1 = r2
  end.
Proof.
  intro Hsr. pose proof Hsr as (Hc1 & Hc2 & Hf & Hm).
  unfold Publication.applyWrite.
  destruct (write_path w) as [|j rest].
  - unfold partialNode. cbn [descend require next].
    change (mkPartialEnv (enter (treeData p1)) (PositiveMap.map linearValue (variables (treeMasks p1))) (PositiveMap.empty N))
      with (partialEnter p1).
    change (mkPartialEnv (enter (treeData p2)) (PositiveMap.map linearValue (variables (treeMasks p2))) (PositiveMap.empty N))
      with (partialEnter p2).
    pose proof (samePartialEnv_store_result d (partialEnter p1) (partialEnter p2)
      (write_address w) (write_value w) (sameRootPartial_partialEnter p1 p2 Hsr)) as Hst.
    destruct (store d (partialEnter p1) (write_address w) (write_value w)) as [aft1| | | |];
    destruct (store d (partialEnter p2) (write_address w) (write_value w)) as [aft2| | | |];
      cbn [next]; try discriminate; try reflexivity.
    unfold savePartialNode. cbn [updateAt next].
    destruct (treeData p1) as [v1 c1], (treeData p2) as [v2 c2].
    cbn [variables children] in Hc1, Hc2, Hf. subst c1 c2.
    cbn [treeData treeMasks save variables children].
    split; [reflexivity | split; [reflexivity|]].
    assert (Hfeq : forall k, PositiveMap.find k (own (partialData aft1)) =
                             PositiveMap.find k (own (partialData aft2))).
    { intro k. rewrite <- (symbolOfKey_inverse k). exact (proj1 Hst (InstanceSlot (symbolOfKey k))). }
    split; [exact Hfeq|].
    cbn [treeMasks]. rewrite Hm. destruct (treeMasks p2) as [mv mc]. f_equal.
    rewrite !PositiveMap.fold_1, (proj1 (proj2 Hst)).
    rewrite (positiveMap_elements_ext _ _ Hfeq). reflexivity.
  - unfold partialNode.
    destruct (treeData p1) as [v1 c1], (treeData p2) as [v2 c2].
    cbn [children] in Hc1, Hc2. subst c1 c2.
    cbn [descend child require next]. rewrite !PositiveMap.gempty. reflexivity.
Qed.

Lemma sameRootPartial_applyEffect d ws :
  forall p1 p2 q1,
    SameRootPartial p1 p2 ->
    Publication.applyEffect d p1 ws = Done q1 ->
    exists q2, Publication.applyEffect d p2 ws = Done q2 /\ SameRootPartial q1 q2.
Proof.
  induction ws as [|w rest IH]; intros p1 p2 q1 Hsr Hae; cbn [Publication.applyEffect] in Hae |- *.
  - injection Hae as <-. eauto.
  - apply next_done in Hae as [m1 [Hw1 Hrest]].
    pose proof (sameRootPartial_applyWrite_result d p1 p2 w Hsr) as Hr.
    rewrite Hw1 in Hr.
    destruct (Publication.applyWrite d p2 w) as [m2| | | |]; try discriminate.
    cbn [next]. exact (IH m1 m2 q1 Hr Hrest).
Qed.

Lemma sameRootPartial_mergeEffects d p1 p2 es q1 :
  SameRootPartial p1 p2 ->
  mergeEffects d p1 es = Done q1 ->
  exists q2, mergeEffects d p2 es = Done q2 /\ SameRootPartial q1 q2.
Proof.
  intros Hsr Hme. unfold mergeEffects in Hme |- *.
  apply next_done in Hme as [m1 [Hmu1 Hchk1]].
  assert (Hmu2 : exists m2, mergeEffectsUnchecked d p2 es = Done m2 /\ SameRootPartial m1 m2).
  { unfold mergeEffectsUnchecked in Hmu1 |- *.
    destruct (disjointEffects (CombCanonical.canonicalEffects es)); [|discriminate].
    set (ws := concat (CombCanonical.canonicalEffects es)) in *.
    assert (Hhr : CombSettling.hardErrors (map (Publication.applyWrite d p2) ws) =
                  CombSettling.hardErrors (map (Publication.applyWrite d p1) ws)).
    { clear Hmu1 Hchk1. induction ws as [|w rest IH]; [reflexivity|].
      unfold CombSettling.hardErrors in *. cbn [map fold_right]. rewrite IH.
      f_equal. pose proof (sameRootPartial_applyWrite_result d p1 p2 w Hsr) as Hr.
      destruct (Publication.applyWrite d p1 w), (Publication.applyWrite d p2 w);
        try discriminate; reflexivity. }
    rewrite Hhr.
    destruct (CombSettling.hardErrors (map (Publication.applyWrite d p1) ws)) as [|[|[|?]]];
      try discriminate.
    exact (sameRootPartial_applyEffect d ws p1 p2 m1 Hsr Hmu1). }
  destruct Hmu2 as [m2 [Hmu2 Hm]]. rewrite Hmu2. cbn [next].
  destruct (informationCheckAt (treeDepth (treeData p1)) [] p1 m1) eqn:Hi1; [|discriminate].
  assert (Href1 : SnapshotRefines p1 m1)
    by exact (informationCheck_sound p1 m1 Hi1).
  assert (Href2 : SnapshotRefines p2 m2).
  { eapply snapshotRefines_trans; [exact (proj2 (sameRootPartial_refines p1 p2 Hsr))|].
    eapply snapshotRefines_trans; [exact Href1 | exact (proj1 (sameRootPartial_refines m1 m2 Hm))]. }
  rewrite (SettlingBridge.informationCheck_complete p2 m2 Href2).
  rewrite <- (sameRootPartial_knownCount p1 p2 Hsr), <- (sameRootPartial_knownCount m1 m2 Hm).
  destruct (Nat.ltb (knownCount p1) (knownCount m1)).
  - injection Hchk1 as <-. exists m2. exact (conj eq_refl Hm).
  - destruct (informationCheckAt (treeDepth (treeData m1)) [] m1 p1) eqn:Hi2; [|discriminate].
    assert (Href1' : SnapshotRefines m1 p1) by exact (informationCheck_sound m1 p1 Hi2).
    assert (Href2' : SnapshotRefines m2 p2).
    { eapply snapshotRefines_trans; [exact (proj2 (sameRootPartial_refines m1 m2 Hm))|].
      eapply snapshotRefines_trans; [exact Href1' | exact (proj1 (sameRootPartial_refines p1 p2 Hsr))]. }
    rewrite (SettlingBridge.informationCheck_complete m2 p2 Href2').
    injection Hchk1 as <-. exists p2. exact (conj eq_refl Hsr).
Qed.

Lemma resultLe_eq_antisym {A : Type} (r1 r2 : Result A) :
  ResultLe eq r1 r2 -> ResultLe eq r2 r1 -> r1 = r2.
Proof.
  destruct r1, r2; cbn [ResultLe]; intros H1 H2;
    try reflexivity;
    try (destruct H1 as [H1|H1]; [discriminate | exact (False_rect _ H1)]);
    try (destruct H2 as [H2|H2]; [discriminate | exact (False_rect _ H2)]).
  destruct H1 as [H1|H1]; [discriminate | now subst].
Qed.

Lemma sameRootPartial_layoutExt_both d p1 p2 :
  SameRootPartial p1 p2 ->
  KeysDeclared d (partialEnter p1) ->
  SnapshotLayoutExt d p1 p2 /\ SnapshotLayoutExt d p2 p1.
Proof.
  intros Hsr Hkd1. pose proof Hsr as (Hc1 & Hc2 & Hf & Hm).
  assert (Hkd2 : KeysDeclared d (partialEnter p2)).
  { intros [s|s] v Lk.
    - apply (Hkd1 (InstanceSlot s) v). cbn [lookup partialData partialEnter enter own] in Lk |- *.
      rewrite Hf. exact Lk.
    - cbn [lookup partialData partialEnter enter locals] in Lk.
      rewrite PositiveMap.gempty in Lk. discriminate. }
  split; intro path; destruct path as [|j rest];
    [unfold partialNode; cbn [descend require next];
     change (mkPartialEnv (enter (treeData p1)) (PositiveMap.map linearValue (variables (treeMasks p1))) (PositiveMap.empty N)) with (partialEnter p1);
     change (mkPartialEnv (enter (treeData p2)) (PositiveMap.map linearValue (variables (treeMasks p2))) (PositiveMap.empty N)) with (partialEnter p2);
     exact (conj Hkd2 (samePartialEnv_layoutExt d _ _ (sameRootPartial_partialEnter p1 p2 Hsr)))
    |unfold partialNode;
     destruct (treeData p1) as [v1 c1], (treeData p2) as [v2 c2];
     cbn [children] in Hc1, Hc2; subst c1 c2;
     cbn [descend child require next]; rewrite !PositiveMap.gempty; reflexivity
    |unfold partialNode; cbn [descend require next];
     change (mkPartialEnv (enter (treeData p1)) (PositiveMap.map linearValue (variables (treeMasks p1))) (PositiveMap.empty N)) with (partialEnter p1);
     change (mkPartialEnv (enter (treeData p2)) (PositiveMap.map linearValue (variables (treeMasks p2))) (PositiveMap.empty N)) with (partialEnter p2);
     exact (conj Hkd1 (samePartialEnv_layoutExt d _ _ (samePartialEnv_sym _ _ (sameRootPartial_partialEnter p1 p2 Hsr))))
    |unfold partialNode;
     destruct (treeData p1) as [v1 c1], (treeData p2) as [v2 c2];
     cbn [children] in Hc1, Hc2; subst c1 c2;
     cbn [descend child require next]; rewrite !PositiveMap.gempty; reflexivity].
Qed.

Lemma flat_root_flopsFit_ext d r1 r2 :
  PositiveMap.elements (variables r1) = PositiveMap.elements (variables r2) ->
  PositiveMap.elements (children r1) = [] ->
  PositiveMap.elements (children r2) = [] ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r1 ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r2.
Proof.
  intros Hev Hc1 Hc2 [Htree Hkeys].
  pose proof (elements_eq_find_eq _ _ Hev) as Hfv.
  pose proof (elements_nil_find_none _ Hc1) as Hnc1.
  pose proof (elements_nil_find_none _ Hc2) as Hnc2.
  assert (Hch1 : forall j, child r1 j = None)
    by (intro j; destruct r1; cbn [child children] in *; exact (Hnc1 _)).
  assert (Hch2 : forall j, child r2 j = None)
    by (intro j; destruct r2; cbn [child children] in *; exact (Hnc2 _)).
  inversion Htree as [|Hext e He Henv Hsc Hsub]; subst; [discriminate|].
  inversion Hkeys as [|? Hloc Hck]; subst; [discriminate|].
  split.
  - eapply FitsInline; [reflexivity | exact He | | |].
    + intros [s|s] v Lk; [apply (Henv (InstanceSlot s) v); cbn [lookup enter own] in *; rewrite Hfv; exact Lk
                        |cbn [lookup enter locals] in Lk; rewrite PositiveMap.gempty in Lk; discriminate].
    + intro j. rewrite Hch2. rewrite Hsc, Hch1. reflexivity.
    + intros j t Ht. rewrite Hch2 in Ht. discriminate.
  - apply PatchFits.FlopsInline; [reflexivity| |].
    + intros k v Fk. apply (Hloc k v). rewrite Hfv. exact Fk.
    + intros j t Ht. rewrite Hch2 in Ht. discriminate.
Qed.

Lemma flat_root_cycle_ext rt n h i r1 r2 u o :
  let d := concrete_design rt in
  let clocks := concrete_clocks rt in
  concrete_imports rt = emptyImports ->
  (exists e, entry d (rootInstance d) = Some e /\ selected_children e = []) ->
  routeAEligibleb d (fun _ => None) (List.length (instance_table d)) (rootInstance d) = true ->
  (forall p drv eff,
     In drv (enumerateDrivers d clocks (fun _ => false)) ->
     runDriver d clocks emptyComb h drv p = Done eff ->
     forall w, In w eff ->
       write_path w = [] /\
       exists l sym, write_address w = RootAt l (InstanceSlot sym) /\
         exists decl l0,
           table_lookup symbol_id_eq_dec sym (symbol_table d) = Some decl /\
           shapeOf d (symbol_type decl) = Some l0) ->
  forallb (fun row => match shapeOf d (symbol_type (snd row)) with Some _ => true | None => false end)
    (symbol_table d) = true ->
  PositiveMap.elements (variables r1) = PositiveMap.elements (variables r2) ->
  PositiveMap.elements (children r1) = [] ->
  PositiveMap.elements (children r2) = [] ->
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r1 ->
  concreteCycleRun rt n h i r1 = Done (u, o) ->
  concreteCycleRun rt n h i r2 = Done (u, o).
Proof.
  intros d clocks Hflat [e0 [He0 Hsc0]] HrouteA Hdrv_root Hshb Hev Hc1 Hc2 Hfit1 Hrun1.
  pose proof (concrete_static_valid rt) as Valid.
  pose proof (proj1 Valid) as W.
  assert (Hsh : AllSymbolsShaped d).
  { rewrite forallb_forall in Hshb. intros sym decl Hlk.
    pose proof (Hshb (sym, decl) (lookup_in _ _ _ _ Hlk)) as H. cbn [snd] in H.
    destruct (shapeOf d (symbol_type decl)) as [l|]; [exists l; reflexivity | discriminate]. }
  pose proof (elements_eq_find_eq _ _ Hev) as Hfv.
  pose proof (elements_nil_find_none _ Hc1) as Hnc1.
  pose proof (elements_nil_find_none _ Hc2) as Hnc2.
  assert (Hrun1' : concreteMaskedCycleRun rt n h i r1 = Done (u, o)) by exact Hrun1.
  apply concreteMaskedCycleRun_exact in Hrun1'
    as [ins [ports [Hins [Hports Hst1]]]].
  apply maskedStages_exact in Hst1.
  unfold runMasked in Hst1. rewrite Hflat in Hst1.
  apply next_done in Hst1 as [settled1 [Hms1 Hedge1]].
  destruct (Simulation.maskedSettle_unpack d clocks n h i r1 settled1 Hms1)
    as [start1 [Hinit1 [Hrc1 [_ [Hiok [Hnoc Ifit]]]]]].
  assert (Hinit_pair : exists start2,
    initialMaskedCycle d clocks (fun _ => None) i r2 = Done start2 /\
    SameRootPartial start1 start2 /\
    KeysDeclared d (partialEnter start1)).
  { rewrite (initialMaskedCycle_routeA_checked d clocks (fun _ => None) i r1 HrouteA) in Hinit1.
    rewrite (initialMaskedCycle_routeA_checked d clocks (fun _ => None) i r2 HrouteA).
    apply next_done in Hinit1 as [st1 [Hic1 Hst1eq]]. injection Hst1eq as <-.
    unfold initialCycle in Hic1 |- *.
    replace (routeAEligiblebWith d (combWrittenMap d) (fun _ => None) (List.length (instance_table d)) (rootInstance d))
      with true in Hic1 |- * by exact (eq_sym HrouteA).
    cbn [andb] in Hic1 |- *.
    assert (Hdj : disjointValues i r2 = disjointValues i r1).
    { unfold disjointValues.
      induction (PositiveMap.elements (variables i)) as [|[k v] rest IH]; cbn [forallb];
        [reflexivity | rewrite Hfv, IH; reflexivity]. }
    rewrite Hdj.
    destruct (localCheck d (rootInstance d) (inputKeyb d clocks (rootInstance d)) i && noChildren i && disjointValues i r1) eqn:Hchk;
      [|discriminate].
    assert (Hlen : exists m, List.length (instance_table d) = S m).
    { destruct (instance_table d) as [|hd tl] eqn:Et;
        [unfold entry in He0; rewrite Et in He0; discriminate | exists (List.length tl); reflexivity]. }
    destruct Hlen as [m Hlen]. rewrite Hlen in Hic1 |- *.
    unfold assembleFlopsWith in Hic1 |- *. cbn [assembleFlopsWith] in Hic1 |- *.
    rewrite He0 in Hic1 |- *.
    assert (Hlc : localCheck d (rootInstance d) (flopsKeybIndexed (symbolMap (symbol_table d)) (combWrittenMap d) (edgeWrittenMap d (rootInstance d)) (rootInstance d)) r2 =
                  localCheck d (rootInstance d) (flopsKeybIndexed (symbolMap (symbol_table d)) (combWrittenMap d) (edgeWrittenMap d (rootInstance d)) (rootInstance d)) r1).
    { unfold localCheck. rewrite Hev. reflexivity. }
    rewrite Hlc.
    destruct r1 as [v1 c1], r2 as [v2 c2]. cbn [variables children] in Hev, Hfv, Hc1, Hc2, Hnc1, Hnc2, Hlc.
    rewrite Hc1 in Hic1. rewrite Hc2.
    destruct (localCheck _ _ _ (Node v1 c1)) eqn:Hlc1; [|discriminate].
    cbn [forallb andb] in Hic1 |- *.
    rewrite Hsc0 in Hic1 |- *. cbn [collect next fold_right] in Hic1 |- *.
    injection Hic1 as <-.
    eexists. split; [reflexivity|].
    split.
    - unfold SameRootPartial. cbn [treeData treeMasks save enter own variables children].
      split; [reflexivity | split; [reflexivity | split; [|reflexivity]]].
      intro k. rewrite !overlayValues_find, Hfv. reflexivity.
    - intros [s|s] v Lk; [|cbn [lookup partialData partialEnter enter locals] in Lk; rewrite PositiveMap.gempty in Lk; discriminate].
      cbn [lookup partialData partialEnter treeData enter own save variables] in Lk.
      rewrite overlayValues_find in Lk.
      destruct (PositiveMap.find (symbolKey s) (variables i)) as [vi|] eqn:Fi.
      + injection Lk as <-.
        destruct (localCheck_present d (rootInstance d) (inputKeyb d clocks (rootInstance d)) i (symbolKey s) vi Hiok Fi)
          as [_ [decl [_ [Td _]]]].
        rewrite symbolOfKey_symbolKey in Td.
        destruct (Hsh s decl Td) as [l0 Hl0]. exists decl, l0. exact (conj Td Hl0).
      + destruct Hfit1 as [Htr1 _]. inversion Htr1 as [|? ? ? Henv1 _ _]; subst; [discriminate|].
        destruct (Henv1 (InstanceSlot s) v ltac:(cbn [lookup enter own variables]; exact Lk)) as [l [[sym0 [decl [Td [So _]]]] _]].
        pose proof (slotOf_slotSymbol _ sym0 decl (InstanceSlot s) So) as Hs0. cbn [slotSymbol] in Hs0. subst sym0.
        destruct (Hsh s decl Td) as [l0 Hl0]. exists decl, l0. exact (conj Td Hl0). }
  destruct Hinit_pair as [start2 [Hinit2 [Hsr0 Hkd0]]].
  assert (Hround_ext : forall p1 p2 q1 b,
    SameRootPartial p1 p2 ->
    KeysDeclared d (partialEnter p1) ->
    round d clocks emptyComb h p1 = Done (q1, b) ->
    exists q2, round d clocks emptyComb h p2 = Done (q2, b) /\
               SameRootPartial q1 q2 /\
               KeysDeclared d (partialEnter q1)).
  { intros p1 p2 q1 b Hsr Hkd Hr1.
    assert (Hmap_eq : map (fun drv => runDriver d clocks emptyComb h drv p2)
                          (enumerateDrivers d clocks (fun _ => false)) =
                      map (fun drv => runDriver d clocks emptyComb h drv p1)
                          (enumerateDrivers d clocks (fun _ => false))).
    { apply map_ext_in. intros drv Indrv.
      destruct (sameRootPartial_layoutExt_both d p1 p2 Hsr Hkd) as [L12 L21].
      pose proof (enumerateDrivers_no_external d clocks drv Valid Indrv) as Hnoext.
      symmetry. apply resultLe_eq_antisym.
      - exact (inline_driver_result_le d clocks emptyComb h drv p1 p2 Hsh L12 Hnoext).
      - exact (inline_driver_result_le d clocks emptyComb h drv p2 p1 Hsh L21 Hnoext). }
    unfold round in Hr1 |- *.
    change (selectedExternal emptyComb) with (fun _ : InstanceId => false) in Hr1 |- *.
    rewrite Hmap_eq.
    unfold finishRound, finishEffects in Hr1 |- *.
    set (rs := map (fun drv => runDriver d clocks emptyComb h drv p1)
                   (enumerateDrivers d clocks (fun _ => false))) in *.
    destruct (mergeEffects d p1 (CombSettling.effects rs)) as [m1| | | |] eqn:Hm1;
      [|cbn [CombSettling.hardRank] in Hr1; destruct (Nat.max _ _) as [|[|[|?]]]; discriminate..].
    destruct (sameRootPartial_mergeEffects d p1 p2 (CombSettling.effects rs) m1 Hsr Hm1)
      as [m2 [Hm2 Hsm]].
    rewrite Hm2. cbn [next].
    cbn [CombSettling.hardRank] in Hr1 |- *.
    destruct (Nat.max (CombSettling.hardErrors rs) 0) as [|[|[|r]]] eqn:Er;
      unfold CombSettling.raiseHard in Hr1 |- *; try discriminate.
    injection Hr1 as <- <-.
    exists m2. split; [reflexivity | split; [exact Hsm|]].
    unfold mergeEffects in Hm1. apply next_done in Hm1 as [m1' [Hmu1 Hchk1]].
    destruct (informationCheckAt (treeDepth (treeData p1)) [] p1 m1'); [|discriminate].
    destruct (Nat.ltb (knownCount p1) (knownCount m1'));
      [|destruct (informationCheckAt (treeDepth (treeData m1')) [] m1' p1); [|discriminate];
        injection Hchk1 as <-; exact Hkd].
    injection Hchk1 as <-.
    unfold mergeEffectsUnchecked in Hmu1.
    destruct (disjointEffects (CombCanonical.canonicalEffects (CombSettling.effects rs))); [|discriminate].
    destruct (CombSettling.hardErrors _) as [|[|[|?]]]; unfold CombSettling.raiseHard in Hmu1; try discriminate.
    assert (HallW : forall w, In w (concat (CombCanonical.canonicalEffects (CombSettling.effects rs))) ->
      write_path w = [] /\
      exists l sym, write_address w = RootAt l (InstanceSlot sym) /\
        exists decl l0,
          table_lookup symbol_id_eq_dec sym (symbol_table d) = Some decl /\
          shapeOf d (symbol_type decl) = Some l0).
    { intros w HinW. apply in_concat in HinW as [eff [HinEff HinW]].
      pose proof (Permutation_in _ (Permutation_sym (CombCanonical.canonicalEffects_permutation _)) HinEff) as HinEff0.
      assert (HinRes : In (Done eff) rs).
      { clear -HinEff0. induction rs as [|r rest IH]; cbn [CombSettling.effects] in HinEff0; [contradiction|].
        destruct r; [destruct HinEff0 as [<- | Hin]; [now left | right; exact (IH Hin)] | right; exact (IH HinEff0)..]. }
      unfold rs in HinRes. apply in_map_iff in HinRes as [drv [HeqDrv Indrv]].
      exact (Hdrv_root p1 drv eff Indrv HeqDrv w HinW). }
    assert (Hkd_eff : forall ws a b0,
      KeysDeclared d (partialEnter a) ->
      (forall w, In w ws ->
         write_path w = [] /\
         exists l sym, write_address w = RootAt l (InstanceSlot sym) /\
           exists decl l0,
             table_lookup symbol_id_eq_dec sym (symbol_table d) = Some decl /\
             shapeOf d (symbol_type decl) = Some l0) ->
      Publication.applyEffect d a ws = Done b0 ->
      KeysDeclared d (partialEnter b0)).
    { induction ws as [|w rest IHw]; intros a b0 Hka Hwa Hae; cbn [Publication.applyEffect] in Hae.
      - injection Hae as <-. exact Hka.
      - apply next_done in Hae as [mid [Haw Hrest]].
        apply (IHw mid b0); [|intros w0 Hw0; exact (Hwa w0 (or_intror Hw0)) | exact Hrest].
        destruct (Hwa w (or_introl eq_refl)) as [Hwp [l [sym [Hwa0 [decl [l0 [HTd Hsh0]]]]]]].
        unfold Publication.applyWrite in Haw. rewrite Hwp, Hwa0 in Haw.
        unfold partialNode, store in Haw. cbn [descend require next] in Haw.
        destruct (checked l (write_value w)) as [x| | | |]; cbn [next] in Haw; try discriminate.
        unfold savePartialNode in Haw. cbn [updateAt next] in Haw.
        injection Haw as <-.
        intros [s|s] v Lk; [|cbn [lookup partialData partialEnter enter locals] in Lk; rewrite PositiveMap.gempty in Lk; discriminate].
        destruct (treeData a) as [va ca] eqn:Ea.
        cbn [lookup partialData partialEnter treeData enter own save variables bindFull bindPartial bind] in Lk.
        destruct (Pos.eq_dec (symbolKey s) (symbolKey sym)) as [Heq|Hne].
        + apply (f_equal symbolOfKey) in Heq. rewrite !symbolOfKey_symbolKey in Heq. subst s.
          exists decl, l0. exact (conj HTd Hsh0).
        + rewrite PositiveMap.gso in Lk by congruence.
          apply (Hka (InstanceSlot s) v).
          cbn [lookup partialData partialEnter enter own]. rewrite Ea. exact Lk. }
    exact (Hkd_eff _ p1 _ Hkd HallW Hmu1). }
  assert (Hloop_ext : forall steps cap p1 p2 s1,
    SameRootPartial p1 p2 ->
    KeysDeclared d (partialEnter p1) ->
    settleLoop partialIdentical (partialOutputsBound d)
      (capacityRound d clocks emptyComb h cap) steps p1 = Done s1 ->
    exists s2,
      settleLoop partialIdentical (partialOutputsBound d)
        (capacityRound d clocks emptyComb h cap) steps p2 = Done s2 /\
      SameRootPartial s1 s2 /\
      KeysDeclared d (partialEnter s1)).
  { induction steps as [|k IH]; intros cap p1 p2 s1 Hsr Hkd Hlp; cbn [settleLoop] in Hlp |- *; [discriminate|].
    unfold capacityRound in Hlp |- *.
    destruct (round d clocks emptyComb h p1) as [[q1 pend1]| | | |] eqn:Hr1;
      cbn [next fst] in Hlp; try discriminate.
    destruct (Hround_ext p1 p2 q1 pend1 Hsr Hkd Hr1) as [q2 [Hr2 [Hsq Hkdq]]].
    rewrite Hr2. cbn [next fst].
    unfold informationRankN in Hlp |- *.
    rewrite <- (sameRootPartial_knownCount q1 q2 Hsq).
    destruct (N.leb (N.of_nat (knownCount q1)) cap); cbn [next fst snd] in Hlp |- *; [|discriminate].
    assert (Hid : partialIdentical q2 p2 = partialIdentical q1 p1).
    { destruct (partialIdentical q1 p1) eqn:E1.
      - apply partialIdentical_spec in E1. subst q1.
        apply partialIdentical_spec.
        apply (round_no_growth_identical d clocks emptyComb h p2 q2 pend1 Hr2).
        rewrite <- (sameRootPartial_knownCount p1 q2 Hsq), <- (sameRootPartial_knownCount p1 p2 Hsr). lia.
      - destruct (partialIdentical q2 p2) eqn:E2; [|reflexivity].
        apply partialIdentical_spec in E2. subst q2.
        assert (Hne1 : q1 <> p1) by (intro E; subst; pose proof (proj2 (partialIdentical_spec p1 p1) eq_refl); congruence).
        pose proof (round_strict_growth d clocks emptyComb h p1 q1 pend1 Hr1 Hne1) as Hlt.
        rewrite (sameRootPartial_knownCount q1 p2 Hsq), <- (sameRootPartial_knownCount p1 p2 Hsr) in Hlt. lia. }
    rewrite Hid.
    destruct (partialIdentical q1 p1).
    - destruct pend1; [discriminate|].
      rewrite <- (sameRootPartial_partialOutputsBound d p1 p2 Hsr).
      destruct (partialOutputsBound d p1); [|discriminate].
      injection Hlp as <-. exists p2. exact (conj eq_refl (conj Hsr Hkd)).
    - exact (IH cap q1 q2 s1 Hsq Hkdq Hlp). }
  assert (Hms2 : exists settled2,
    maskedSettle d clocks emptyImports n h i r2 = Done settled2 /\
    SameRootPartial settled1 settled2 /\
    KeysDeclared d (partialEnter settled1)).
  { unfold maskedSettle, runCapacityDesign in Hrc1 |- *.
    change (importedComb emptyImports) with emptyComb.
    change (cycleChecks emptyImports) with (fun _ : InstanceId => @None (HMap -> bool)).
    destruct (uniqueInputTargets d && uniqueActivePortInternals d); [|discriminate].
    cbn [next] in Hrc1. rewrite Hinit2. cbn [next].
    unfold settleCapacityFrom in Hrc1 |- *.
    unfold settlingCapacityN, informationRankN in Hrc1 |- *.
    rewrite <- (sameRootPartial_initialCapacityN start1 start2 Hsr0),
            <- (sameRootPartial_knownCount start1 start2 Hsr0).
    destruct (N.leb _ _); [|discriminate].
    exact (Hloop_ext n _ start1 start2 settled1 Hsr0 Hkd0 Hrc1). }
  destruct Hms2 as [settled2 [Hms2 [HsrS HkdS]]].
  unfold concreteCycleRun, runCycle, runMasked.
  change (concrete_design rt) with d. change (concrete_clocks rt) with clocks.
  rewrite Hflat.
  unfold concreteInputs, concreteOutputs in Hins, Hports.
  change (concrete_design rt) with d in Hins, Hports. change (concrete_clocks rt) with clocks in Hins.
  rewrite Hins, Hports. cbn [next]. rewrite Hms2. cbn [next].
  unfold EdgePhase in Hedge1 |- *.
  change (externalUpdate d clocks emptyImports h settled1) with emptyExternalUpdate in Hedge1.
  change (externalUpdate d clocks emptyImports h settled2) with emptyExternalUpdate.
  rewrite <- (sameRootPartial_extractPartialOutputs ports settled1 settled2 HsrS).
  assert (Htree_eq :
    edgeTree d emptyExternalUpdate (List.length (instance_table d)) h (rootInstance d) settled2 =
    edgeTree d emptyExternalUpdate (List.length (instance_table d)) h (rootInstance d) settled1).
  { destruct (instance_table d) eqn:Et;
      [unfold entry in He0; rewrite Et in He0; discriminate|].
    cbn [List.length edgeTree]. rewrite He0, Hsc0. cbn [map].
    assert (Hloc_eq : edgeLocal d (rootInstance d) h settled2 =
                      edgeLocal d (rootInstance d) h settled1).
    { unfold edgeLocal, edgeLocalWith.
      assert (Hiso_eq : map (isolatedEdge d h (partialEnter settled2)) (localEdges d (rootInstance d)) =
                        map (isolatedEdge d h (partialEnter settled1)) (localEdges d (rootInstance d))).
      { apply map_ext. intro proc.
        assert (Le12 : LayoutExtension d (partialEnter settled1) (partialEnter settled2))
          by exact (samePartialEnv_layoutExt d _ _ (sameRootPartial_partialEnter _ _ HsrS)).
        assert (Le21 : LayoutExtension d (partialEnter settled2) (partialEnter settled1))
          by exact (samePartialEnv_layoutExt d _ _ (samePartialEnv_sym _ _ (sameRootPartial_partialEnter _ _ HsrS))).
        assert (Hkd2 : KeysDeclared d (partialEnter settled2)).
        { intros [s|s] v Lk; [|cbn [lookup partialData partialEnter enter locals] in Lk; rewrite PositiveMap.gempty in Lk; discriminate].
          apply (HkdS (InstanceSlot s) v). cbn [lookup partialData partialEnter enter own] in Lk |- *.
          rewrite (proj1 (proj2 (proj2 HsrS))). exact Lk. }
        symmetry. apply resultLe_eq_antisym; unfold isolatedEdge.
        - apply resultLe_bind with (R := fun r1 r2 =>
            snd r1 = snd r2 /\ snd (fst r1) = snd (fst r2) /\ LayoutExtension d (fst (fst r1)) (fst (fst r2))).
          + exact (activateFootprintChecked_result d h proc _ _ Hsh Hkd2 Le12).
          + intros [[a1 b1] n1] [[a2 b2] n2] [Hn [Hb _]]. cbn in Hn, Hb. subst. apply resultLe_eq_refl.
        - apply resultLe_bind with (R := fun r1 r2 =>
            snd r1 = snd r2 /\ snd (fst r1) = snd (fst r2) /\ LayoutExtension d (fst (fst r1)) (fst (fst r2))).
          + exact (activateFootprintChecked_result d h proc _ _ Hsh HkdS Le21).
          + intros [[a1 b1] n1] [[a2 b2] n2] [Hn [Hb _]]. cbn in Hn, Hb. subst. apply resultLe_eq_refl. }
      rewrite Hiso_eq.
      destruct (aggregate (map (isolatedEdge d h (partialEnter settled1)) (localEdges d (rootInstance d))))
        as [effs| | | |]; cbn [next]; try reflexivity.
      unfold replayEffects.
      destruct (effectsDisjoint d (canonicalEdgeEffects effs)) as [[]| | | |]; cbn [next]; try reflexivity.
      assert (Hcw : forall ws e1 e2,
        SamePartialEnv e1 e2 ->
        match commitWrites d e1 ws, commitWrites d e2 ws with
        | Done a1, Done a2 => SamePartialEnv a1 a2
        | r1, r2 => r1 = r2
        end).
      { induction ws as [|[a v] rest IH]; intros e1 e2 Hse; cbn [commitWrites]; [exact Hse|].
        pose proof (samePartialEnv_store_result d e1 e2 a v Hse) as Hst.
        destruct (store d e1 a v) as [m1| | | |]; destruct (store d e2 a v) as [m2| | | |];
          cbn [next]; try discriminate; try reflexivity.
        exact (IH m1 m2 Hst). }
      assert (Hrb : forall es e1 e2,
        SamePartialEnv e1 e2 ->
        match replayBlocking d e1 es, replayBlocking d e2 es with
        | Done a1, Done a2 => SamePartialEnv a1 a2
        | r1, r2 => r1 = r2
        end).
      { induction es as [|ef rest IH]; intros e1 e2 Hse; cbn [replayBlocking]; [exact Hse|].
        pose proof (Hcw (fst ef) e1 e2 Hse) as H1.
        destruct (commitWrites d e1 (fst ef)) as [m1| | | |];
        destruct (commitWrites d e2 (fst ef)) as [m2| | | |];
          cbn [next]; try discriminate; try reflexivity.
        exact (IH m1 m2 H1). }
      assert (Hrn : forall es e1 e2,
        SamePartialEnv e1 e2 ->
        match replayNBA d e1 es, replayNBA d e2 es with
        | Done a1, Done a2 => SamePartialEnv a1 a2
        | r1, r2 => r1 = r2
        end).
      { induction es as [|ef rest IH]; intros e1 e2 Hse; cbn [replayNBA]; [exact Hse|].
        pose proof (Hcw (snd ef) e1 e2 Hse) as H1.
        destruct (commitWrites d e1 (snd ef)) as [m1| | | |];
        destruct (commitWrites d e2 (snd ef)) as [m2| | | |];
          cbn [next]; try discriminate; try reflexivity.
        exact (IH m1 m2 H1). }
      pose proof (Hrb (canonicalEdgeEffects effs) (partialEnter settled1) (partialEnter settled2)
        (sameRootPartial_partialEnter _ _ HsrS)) as Hbl.
      destruct (replayBlocking d (partialEnter settled1) (canonicalEdgeEffects effs)) as [a1| | | |];
      destruct (replayBlocking d (partialEnter settled2) (canonicalEdgeEffects effs)) as [a2| | | |];
        cbn [next]; try discriminate; try reflexivity.
      pose proof (Hrn (canonicalEdgeEffects effs) (freshPartial a1) (freshPartial a2)
        (samePartialEnv_freshPartial _ _ Hbl)) as Hnb.
      destruct (replayNBA d (freshPartial a1) (canonicalEdgeEffects effs)) as [b1| | | |];
      destruct (replayNBA d (freshPartial a2) (canonicalEdgeEffects effs)) as [b2| | | |];
        cbn [next]; try discriminate; try reflexivity.
      symmetry. exact (samePartialEnv_projectPersistent d (rootInstance d) b1 b2 Hnb). }
    rewrite Hloc_eq. reflexivity. }
  rewrite Htree_eq. exact Hedge1.
Qed.

Lemma s1_drv_root p drv eff :
  In drv (enumerateDrivers S1_CounterChain.d S1_CounterChain.clocks (fun _ => false)) ->
  runDriver S1_CounterChain.d S1_CounterChain.clocks emptyComb S1_CounterChain.h drv p = Done eff ->
  forall w, In w eff ->
    write_path w = [] /\
    exists l sym, write_address w = RootAt l (InstanceSlot sym) /\
      exists decl l0,
        table_lookup symbol_id_eq_dec sym (symbol_table S1_CounterChain.d) = Some decl /\
        shapeOf S1_CounterChain.d (symbol_type decl) = Some l0.
Proof.
  intros Indrv Hrun w Hin.
  assert (He : enumerateDrivers S1_CounterChain.d S1_CounterChain.clocks (fun _ => false) =
    [mkContDriver (InstId 0) (dst2 3) (bin2 BXor (rd2 2) (lit2 Bit1 Bit0));
     mkContDriver (InstId 0) (dst2 4) (un2 UBitNot (rd2 3))]) by (vm_compute; reflexivity).
  rewrite He in Indrv.
  destruct Indrv as [<- | [<- | []]];
    (unfold runDriver, mkContDriver in Hrun; cbn [driver_body driver_path continuous_target continuous_value] in Hrun;
     apply next_done in Hrun as [ep [_ Hrun]];
     (change (resolveTarget S1_CounterChain.d (InstId 0) S1_CounterChain.h ep (dst2 3))
        with (Done (RootAt vec2Layout (InstanceSlot (SymId 3)))) in Hrun ||
      change (resolveTarget S1_CounterChain.d (InstId 0) S1_CounterChain.h ep (dst2 4))
        with (Done (RootAt vec2Layout (InstanceSlot (SymId 4)))) in Hrun);
     cbn [next] in Hrun;
     apply next_done in Hrun as [v [_ Hrun]];
     apply next_done in Hrun as [_ [_ Heq]];
     injection Heq as <-; destruct Hin as [<- | []];
     split; [reflexivity | eexists; eexists; split; [reflexivity | eexists; eexists; split; vm_compute; reflexivity]]).
Qed.

Lemma s1_concrete_sufficient :
  @ConcreteSufficient bool Fin4 s1InFormat s1FlopFormat defaultPre
    S1_CounterChain.rt S1_CounterChain.n_rounds S1_CounterChain.h.
Proof.
  intros i s [b [q [Hb [Hq _]]]].
  apply decodeBoolBit_eq in Hb. subst i.
  destruct (decodeFin4_elements 2 s q Hq) as [Hev Hec].
  destruct (s1_all_8_sufficient b q) as [Hfit [u [o Hrun]]].
  split.
  - exact (flat_root_flopsFit_ext S1_CounterChain.d (fin4Map 2 q) s (eq_sym Hev) eq_refl Hec Hfit).
  - exists u, o.
    exact (flat_root_cycle_ext S1_CounterChain.rt S1_CounterChain.n_rounds S1_CounterChain.h
      (boolBitMap 1 b) (fin4Map 2 q) s u o eq_refl
      ltac:(eexists; split; vm_compute; reflexivity)
      ltac:(vm_compute; reflexivity)
      s1_drv_root ltac:(vm_compute; reflexivity) (eq_sym Hev) eq_refl Hec Hfit Hrun).
Qed.

Lemma s1_honest_imports :
  @HonestImports bool Fin4 s1InFormat s1FlopFormat defaultPre
    S1_CounterChain.rt S1_CounterChain.h.
Proof.
  split; [reflexivity|].
  intros n i s settled _ _ j u Hext. discriminate.
Qed.

Definition s1_mtrs : MTrs :=
  match @concreteMTrs_rep_n bool Fin4 s1InFormat s1FlopFormat
          S1_CounterChain.rt S1_CounterChain.n_rounds S1_CounterChain.h with
  | Done m => m
  | _ => {| mtrs_inputs := []; mtrs_outputs := []; mtrs_func := fun _ _ => (emptyTree, emptyTree) |}
  end.

Lemma s1_pack_eq :
  @concreteMTrs_rep_n bool Fin4 s1InFormat s1FlopFormat
    S1_CounterChain.rt S1_CounterChain.n_rounds S1_CounterChain.h = Done s1_mtrs.
Proof.
  unfold s1_mtrs, concreteMTrs_rep_n.
  assert (Hi : exists ins, concreteInputs S1_CounterChain.rt = Done ins)
    by (eexists; vm_compute; reflexivity).
  destruct Hi as [ins Hins]. rewrite Hins. cbn [next].
  rewrite S1_CounterChain.s1_outputs_eq. cbn [next]. reflexivity.
Qed.

Theorem s1_certified_mtrs :
  @CycleMTrsOf bool Fin4 s1InFormat s1FlopFormat defaultPre
    S1_CounterChain.rt S1_CounterChain.h s1_mtrs.
Proof.
  exact (concreteMTrs_rep_n_certified defaultPre S1_CounterChain.rt
    S1_CounterChain.n_rounds S1_CounterChain.h s1_mtrs s1_honest_imports
    s1_concrete_sufficient s1_pack_eq).
Qed.

Definition s1_ins : list InputsState :=
  [boolBitMap 1 true; boolBitMap 1 false; boolBitMap 1 true].

Lemma s1_q0_complete : FlopsComplete S1_CounterChain.d S1_CounterChain.q0.
Proof.
  apply (maskedFlopsComplete_sound S1_CounterChain.d 1%nat S1_CounterChain.q0).
  vm_compute. reflexivity.
Qed.

Lemma s1_decodes_complete r q :
  @decodeState Fin4 s1FlopFormat r = Some q ->
  FlopsComplete S1_CounterChain.d r.
Proof.
  intro Hq. destruct (decodeFin4_elements 2 r q Hq) as [Hev _].
  pose proof (elements_eq_find_eq _ _ Hev) as Hfv.
  intros path owner Po.
  assert (Hp : path = []).
  { inversion Po as [|? occ j rest ? Ei Hj]; subst; [reflexivity|].
    cbn [entry table_lookup S1_CounterChain.d singleDesign mkInst selected_children] in Ei.
    injection Ei as <-. cbn [selected_children] in Hj. contradiction. }
  subst path.
  assert (Ho : owner = InstId 0) by (inversion Po; subst; reflexivity). subst owner.
  exists r. split; [reflexivity|].
  intros sym Hkey.
  assert (Hsym : sym = SymId 2).
  { unfold maskedFlopsKeyb, flopsKeybIndexed in Hkey.
    apply andb_true_iff in Hkey as [Hedge Htab].
    unfold writtenb in Hedge.
    assert (Hmap : edgeWrittenMap S1_CounterChain.d (InstId 0) =
      PositiveMap.add (symbolKey (SymId 2)) tt (PositiveMap.empty unit)) by (vm_compute; reflexivity).
    rewrite Hmap in Hedge.
    destruct (Pos.eq_dec (symbolKey sym) (symbolKey (SymId 2))) as [Heq|Hne].
    - apply (f_equal symbolOfKey) in Heq. rewrite !symbolOfKey_symbolKey in Heq. exact Heq.
    - rewrite PositiveMap.gso in Hedge by exact Hne. rewrite PositiveMap.gempty in Hedge. discriminate. }
  subst sym. rewrite Hfv.
  exists (v2 (fin4ToZ q)). unfold fin4Map, rootMap, save, envOf, bind, emptyEnv, emptyTree.
  cbn [fold_right fst snd own variables]. apply PositiveMap.gss.
Qed.

Lemma s1_flops_fit_complete_decodes r :
  PatchFits.FlopsFit S1_CounterChain.d emptyEtrs (rootInstance S1_CounterChain.d) r ->
  FlopsComplete S1_CounterChain.d r ->
  exists q, @decodeState Fin4 s1FlopFormat r = Some q.
Proof.
  intros [Htree Hkeys] Hcomp.
  inversion Htree as [|Hext e He Henv Hsc _]; subst; [discriminate|].
  inversion Hkeys as [|? Hloc Hck]; subst; [discriminate|].
  destruct (Hcomp [] (InstId 0) (Here _ _)) as [nr [Hdnr Hneed]].
  cbn [descend] in Hdnr. injection Hdnr as <-.
  destruct (Hneed (SymId 2) ltac:(vm_compute; reflexivity)) as [v Fv].
  assert (Honly : forall j u, PositiveMap.find j (variables r) = Some u -> j = symbolKey (SymId 2)).
  { intros j u Fj. destruct (Hloc j u Fj) as [Hm _].
    unfold maskedFlopsKeyb, flopsKeybIndexed in Hm.
    apply andb_true_iff in Hm as [Hedge _]. unfold writtenb in Hedge.
    assert (Hmap : edgeWrittenMap S1_CounterChain.d (InstId 0) =
      PositiveMap.add (symbolKey (SymId 2)) tt (PositiveMap.empty unit)) by (vm_compute; reflexivity).
    change (rootInstance S1_CounterChain.d) with (InstId 0) in Hedge.
    rewrite Hmap, symbolKey_symbolOfKey in Hedge.
    destruct (Pos.eq_dec j (symbolKey (SymId 2))) as [->|Hne]; [reflexivity|].
    rewrite PositiveMap.gso in Hedge by exact Hne. rewrite PositiveMap.gempty in Hedge. discriminate. }
  assert (Hv_el : PositiveMap.elements (variables r) = [(symbolKey (SymId 2), v)])
    by exact (elements_of_find_singleton (variables r) (symbolKey (SymId 2)) v Fv Honly).
  assert (Hc_el : PositiveMap.elements (children r) = []).
  { destruct (PositiveMap.elements (children r)) as [|[cj cv] rest] eqn:Ec; [reflexivity|].
    exfalso. destruct r as [rv rc]. cbn [children] in Ec.
    assert (Fc : child (Node rv rc) (instanceOfKey cj) = Some cv)
      by (cbn [child]; rewrite instanceOfKey_inverse;
          apply PositiveMap.elements_2; rewrite Ec; left; split; reflexivity).
    destruct (Hck (instanceOfKey cj) cv Fc) as [[e0 [He0 Hj]] _].
    cbn [entry table_lookup S1_CounterChain.d singleDesign mkInst selected_children] in He0.
    injection He0 as <-. cbn [selected_children] in Hj. contradiction. }
  assert (Hcf : conforms vec2Layout v = true).
  { eapply envFits_lookup_layout;
      [exact (proj1 S1_CounterChain.s1_valid) | exact Henv | | |];
      [cbn [lookup enter own]; exact Fv | vm_compute; reflexivity | vm_compute; reflexivity]. }
  destruct v as [[w d2]|]; [|discriminate].
  cbn [conforms vec2Layout packed_width pinfo szWidth] in Hcf. apply Pos.eqb_eq in Hcf. subst w.
  unfold decodeState, s1FlopFormat, decodeFin4. rewrite Hv_el, Hc_el, Pos.eqb_refl.
  destruct (vec2_cases d2) as [-> | [-> | [-> | ->]]];
    [exists Q0 | exists Q1 | exists Q2 | exists Q3]; vm_compute; reflexivity.
Qed.

Lemma s1_hold_closed :
  @HoldClosedPre bool Fin4 s1InFormat s1FlopFormat defaultPre
    S1_CounterChain.rt S1_CounterChain.h.
Proof.
  exact (holdClosedPre_defaultPre_of_complete S1_CounterChain.rt S1_CounterChain.h
    eq_refl s1_decodes_complete s1_flops_fit_complete_decodes).
Qed.

Lemma s1_ins_admissible :
  @InputsAdmissible bool Fin4 s1InFormat s1FlopFormat defaultPre
    s1_mtrs S1_CounterChain.q0 s1_ins.
Proof.
  apply (inputsAdmissible_defaultPre_of_complete S1_CounterChain.rt S1_CounterChain.h s1_mtrs
    eq_refl s1_certified_mtrs s1_flops_fit_complete_decodes s1_ins S1_CounterChain.q0
    S1_CounterChain.s1_q0_fit s1_q0_complete).
  unfold s1_ins.
  repeat (constructor; [eexists; vm_compute; reflexivity|]).
  constructor.
Qed.

Theorem s6a_certified_mtrs_event_trace :
  let d := S1_CounterChain.d in
  let clocks := S1_CounterChain.clocks in
  let h := S1_CounterChain.h in
  let ports := mtrs_outputs s1_mtrs in
  let trace := fst (runMTrsTrace s1_mtrs S1_CounterChain.q0 s1_ins) in
  let r_end := snd (runMTrsTrace s1_mtrs S1_CounterChain.q0 s1_ins) in
  forall h', (h <= h')%nat ->
    (forall s_init trace' s_end,
       TrsInit d clocks h' S1_CounterChain.q0 s_init ->
       EventTrace d clocks h' ports s_init trace' s_end ->
       map fst trace' = s1_ins ->
       trace' = trace /\
       EventStateFit d s_end /\
       AllDeclaredPresent d s_end /\
       AllCombConsistent d clocks h' s_end /\
       FlopsMatch d s_end r_end) /\
    (exists s_init s_end,
       TrsInit d clocks h' S1_CounterChain.q0 s_init /\
       EventTrace d clocks h' ports s_init trace s_end /\
       EventStateFit d s_end /\
       AllDeclaredPresent d s_end /\
       AllCombConsistent d clocks h' s_end /\
       FlopsMatch d s_end r_end).
Proof.
  intros d clocks h ports trace r_end h' Hle.
  assert (Hz : decodeBoolBit 1 (zeroInputs d clocks) = Some false) by (vm_compute; reflexivity).
  assert (Hq : decodeFin4 2 S1_CounterChain.q0 = Some Q0) by (vm_compute; reflexivity).
  assert (Huniq : uniqueInputTargets d = true) by (vm_compute; reflexivity).
  assert (Hdrain : ActiveDrainsAfterBlockers d clocks h')
    by exact (activeDrains_of_no_blocking_writes d clocks h' S1_CounterChain.s1_no_blockers).
  destruct (certified_mtrs_event_trace_equiv defaultPre S1_CounterChain.rt h s1_mtrs
    S1_CounterChain.q0 s1_ins eq_refl s1_certified_mtrs S1_CounterChain.s1_q0_fit
    s1_ins_admissible h' Hle)
    as [Hconf Hex].
  split; [exact (Hconf Huniq)|].
  exact (Hex s1_hold_closed (ex_intro _ false (ex_intro _ Q0 (conj Hz (conj Hq I)))) Hdrain).
Qed.

(* Direct instantiation of certified_mtrs_defaultPre_event_trace_equiv on
   clocked sequential S1_CounterChain.rt with s1InFormat/s1FlopFormat and
   FlopsComplete discharged via maskedFlopsComplete_sound. *)
Theorem s6a_s1_defaultPre_event_trace :
  let d := S1_CounterChain.d in
  let clocks := S1_CounterChain.clocks in
  let h := S1_CounterChain.h in
  let ports := mtrs_outputs s1_mtrs in
  let trace := fst (runMTrsTrace s1_mtrs S1_CounterChain.q0 s1_ins) in
  let r_end := snd (runMTrsTrace s1_mtrs S1_CounterChain.q0 s1_ins) in
  forall h', (h <= h')%nat ->
    (forall s_init trace' s_end,
       TrsInit d clocks h' S1_CounterChain.q0 s_init ->
       EventTrace d clocks h' ports s_init trace' s_end ->
       map fst trace' = s1_ins ->
       trace' = trace /\
       EventStateFit d s_end /\
       AllDeclaredPresent d s_end /\
       AllCombConsistent d clocks h' s_end /\
       FlopsMatch d s_end r_end) /\
    (exists s_init s_end,
       TrsInit d clocks h' S1_CounterChain.q0 s_init /\
       EventTrace d clocks h' ports s_init trace s_end /\
       EventStateFit d s_end /\
       AllDeclaredPresent d s_end /\
       AllCombConsistent d clocks h' s_end /\
       FlopsMatch d s_end r_end).
Proof.
  intros d clocks h ports trace r_end h' Hle.
  assert (Huniq : uniqueInputTargets d = true) by (vm_compute; reflexivity).
  assert (Hdrain : ActiveDrainsAfterBlockers d clocks h')
    by exact (activeDrains_of_no_blocking_writes d clocks h' S1_CounterChain.s1_no_blockers).
  assert (Hz : exists di, @decodeState bool s1InFormat (zeroInputs d clocks) = Some di)
    by (exists false; vm_compute; reflexivity).
  assert (Hins : Forall (fun i => exists di, @decodeState bool s1InFormat i = Some di) s1_ins).
  { unfold s1_ins. repeat (constructor; [eexists; vm_compute; reflexivity|]). constructor. }
  destruct (certified_mtrs_defaultPre_event_trace_equiv S1_CounterChain.rt h s1_mtrs
    S1_CounterChain.q0 s1_ins eq_refl s1_certified_mtrs S1_CounterChain.s1_q0_fit
    s1_q0_complete s1_flops_fit_complete_decodes Hins h' Hle)
    as [Hconf Hex].
  split; [exact (Hconf Huniq) | exact (Hex Hz Hdrain)].
Qed.

(* Direct instantiation of certified_mtrs_defaultPre_event_trace_equiv on
   the clockless 2-stage comb chain (where emptyTree is the unique FlopsFit state). *)
Definition decodeEmptyTree (m : HMap) : option unit :=
  match PositiveMap.elements (variables m), PositiveMap.elements (children m) with
  | [], [] => Some tt
  | _, _ => None
  end.

Lemma decode_encode_emptyTree (u : unit) : decodeEmptyTree emptyTree = Some u.
Proof. destruct u. vm_compute. reflexivity. Qed.

Lemma flopsFit_lf_of_elements_nil s :
  PositiveMap.elements (variables s) = [] ->
  PositiveMap.elements (children s) = [] ->
  PatchFits.FlopsFit S1_CounterChain.lf_d emptyEtrs (rootInstance S1_CounterChain.lf_d) s.
Proof.
  intros Hv Hc. destruct s as [vs cs]. cbn [variables children] in Hv, Hc.
  split.
  - eapply FitsInline; [reflexivity | reflexivity | | |].
    + intros [sym|sym] v Lk; cbn [lookup enter own locals variables] in Lk;
        [rewrite (elements_nil_find_none _ Hv (symbolKey sym)) in Lk; discriminate
        |rewrite PositiveMap.gempty in Lk; discriminate].
    + intro j. cbn [selected_children child]. split; [intros []|].
      intros [t Ht]. rewrite (elements_nil_find_none _ Hc _) in Ht. discriminate.
    + intros j t Ht. cbn [child] in Ht. rewrite (elements_nil_find_none _ Hc _) in Ht. discriminate.
  - eapply PatchFits.FlopsInline; [reflexivity | |].
    + intros k v Fk. cbn [variables] in Fk. rewrite (elements_nil_find_none _ Hv k) in Fk. discriminate.
    + intros j t Ht. cbn [child] in Ht. rewrite (elements_nil_find_none _ Hc _) in Ht. discriminate.
Qed.

#[local] Instance lfFlopFormat : StructuredState unit :=
  {| decodeState := decodeEmptyTree;
     encodeState := fun _ => emptyTree;
     decode_encode := decode_encode_emptyTree |}.

Inductive Vec4 := W0 | W1 | W2 | W3.
Definition vec4ToZ (w : Vec4) : Z :=
  match w with W0 => 0%Z | W1 => 1%Z | W2 => 2%Z | W3 => 3%Z end.
Definition vec4Map (sym : N) (w : Vec4) : HMap := rootMap [(sym, v2 (vec4ToZ w))].
Definition decodeVec4 (sym : N) (m : HMap) : option Vec4 :=
  if flat_hmap_eqb m (vec4Map sym W0) then Some W0
  else if flat_hmap_eqb m (vec4Map sym W1) then Some W1
  else if flat_hmap_eqb m (vec4Map sym W2) then Some W2
  else if flat_hmap_eqb m (vec4Map sym W3) then Some W3
  else None.
Lemma decode_encode_vec4 sym w : decodeVec4 sym (vec4Map sym w) = Some w.
Proof.
  unfold decodeVec4, vec4Map, vec4ToZ, v2.
  destruct w;
    repeat (rewrite flat_hmap_eqb_root_single_refl ||
            rewrite flat_hmap_eqb_root_single_diff by (vm_compute; reflexivity));
    reflexivity.
Qed.
Lemma decodeVec4_eq sym m w : decodeVec4 sym m = Some w -> m = vec4Map sym w.
Proof.
  unfold decodeVec4.
  destruct (flat_hmap_eqb m (vec4Map sym W0)) eqn:E0;
    [intro H; injection H as <-; exact (flat_hmap_eqb_eq _ _ E0)|].
  destruct (flat_hmap_eqb m (vec4Map sym W1)) eqn:E1;
    [intro H; injection H as <-; exact (flat_hmap_eqb_eq _ _ E1)|].
  destruct (flat_hmap_eqb m (vec4Map sym W2)) eqn:E2;
    [intro H; injection H as <-; exact (flat_hmap_eqb_eq _ _ E2)|].
  destruct (flat_hmap_eqb m (vec4Map sym W3)) eqn:E3;
    [intro H; injection H as <-; exact (flat_hmap_eqb_eq _ _ E3) | discriminate].
Qed.

#[local] Instance lfInFormat : StructuredState Vec4 :=
  {| decodeState := decodeVec4 0;
     encodeState := vec4Map 0;
     decode_encode := decode_encode_vec4 0 |}.

Lemma lf_flops_fit_eq_empty r :
  PatchFits.FlopsFit S1_CounterChain.lf_d emptyEtrs (rootInstance S1_CounterChain.lf_d) r ->
  exists u, @decodeState unit lfFlopFormat r = Some u.
Proof.
  intros [_ Hkeys].
  inversion Hkeys as [| Hext Hloc HchK]; [discriminate|].
  assert (Hv : PositiveMap.elements (variables r) = []).
  { destruct (PositiveMap.elements (variables r)) as [|[k v] rest] eqn:E; [reflexivity|].
    exfalso.
    assert (Fk : PositiveMap.find k (variables r) = Some v)
      by (apply PositiveMap.elements_2; rewrite E; left; split; reflexivity).
    destruct (Hloc k v Fk) as [Hm _].
    unfold maskedFlopsKeyb, flopsKeybIndexed in Hm.
    change (edgeWrittenMap S1_CounterChain.lf_d (InstId 0)) with (PositiveMap.empty unit) in Hm.
    unfold writtenb in Hm. rewrite PositiveMap.gempty in Hm. discriminate. }
  assert (Hc : PositiveMap.elements (children r) = []).
  { destruct (PositiveMap.elements (children r)) as [|[cj cv] rest] eqn:E; [reflexivity|].
    exfalso.
    destruct r as [rv rc]. cbn [children] in E.
    assert (Fc : child (Node rv rc) (instanceOfKey cj) = Some cv)
      by (cbn [child]; rewrite instanceOfKey_inverse;
          apply PositiveMap.elements_2; rewrite E; left; split; reflexivity).
    destruct (HchK (instanceOfKey cj) cv Fc) as [[e0 [He0 Hj]] _].
    cbn [entry table_lookup S1_CounterChain.lf_d singleDesign mkInst selected_children] in He0.
    injection He0 as <-. cbn [selected_children] in Hj. contradiction. }
  exists tt. unfold decodeState, lfFlopFormat, decodeEmptyTree. rewrite Hv, Hc. reflexivity.
Qed.

Definition lf_mtrs : MTrs :=
  match @concreteMTrs_rep_n Vec4 unit lfInFormat lfFlopFormat S1_CounterChain.lf_rt 4 2 with
  | Done m => m
  | _ => {| mtrs_inputs := []; mtrs_outputs := []; mtrs_func := fun _ _ => (emptyTree, emptyTree) |}
  end.

Lemma overlayValues_empty_left (t1 t2 : PositiveMap.tree Value) :
  (forall k, PositiveMap.find k t1 = None) ->
  forall k, PositiveMap.find k (overlayValues t1 t2) = PositiveMap.find k t2.
Proof.
  intros Hnone k. rewrite overlayValues_find.
  destruct (PositiveMap.find k t2); [reflexivity | exact (Hnone k)].
Qed.

Lemma lf_empty_node_find_eq vs cs w :
  PositiveMap.elements vs = [] ->
  PositiveMap.elements cs = [] ->
  exists st, initialCycle S1_CounterChain.lf_d [] (fun _ => None) (vec4Map 0 w) (Node vs cs) = Done st /\
    (forall k, PositiveMap.find k (variables st) = PositiveMap.find k (variables (vec4Map 0 w))) /\
    (forall j, child st j = None).
Proof.
  intros Ev Ec.
  assert (Hno_vs : forall k, PositiveMap.find k vs = None) by exact (elements_nil_find_none _ Ev).
  assert (Hno_cs : forall k, PositiveMap.find k cs = None) by exact (elements_nil_find_none _ Ec).
  assert (Hasm : assembleFlopsWith S1_CounterChain.lf_d (combWrittenMap S1_CounterChain.lf_d)
    (symbolMap (symbol_table S1_CounterChain.lf_d)) (fun _ => None)
    (List.length (instance_table S1_CounterChain.lf_d)) (rootInstance S1_CounterChain.lf_d)
    (Node vs cs) = Done (Node vs (PositiveMap.empty HMap))).
  { unfold assembleFlopsWith.
    cbn [List.length instance_table S1_CounterChain.lf_d singleDesign mkInst rootInstance].
    unfold localCheck. cbn [variables]. rewrite Ev, Ec. cbn [forallb andb].
    cbn [entry table_lookup S1_CounterChain.lf_d singleDesign mkInst selected_children].
    reflexivity. }
  unfold initialCycle.
  change (routeAEligiblebWith S1_CounterChain.lf_d (combWrittenMap S1_CounterChain.lf_d)
    (fun _ => None) (List.length (instance_table S1_CounterChain.lf_d))
    (rootInstance S1_CounterChain.lf_d)) with true.
  cbn [andb].
  assert (Hchk : localCheck S1_CounterChain.lf_d (rootInstance S1_CounterChain.lf_d)
    (inputKeyb S1_CounterChain.lf_d [] (rootInstance S1_CounterChain.lf_d)) (vec4Map 0 w) = true)
    by (destruct w; vm_compute; reflexivity).
  assert (Hnc : noChildren (vec4Map 0 w) = true) by (destruct w; vm_compute; reflexivity).
  assert (Hdj : disjointValues (vec4Map 0 w) (Node vs cs) = true).
  { unfold disjointValues. rewrite forallb_forall. intros [k v] _.
    cbn [variables]. rewrite Hno_vs. reflexivity. }
  rewrite Hchk, Hnc, Hdj. cbn [andb]. rewrite Hasm. cbn [next].
  eexists. split; [reflexivity|].
  split.
  - intro k. cbn [save enter own variables].
    exact (overlayValues_empty_left vs (variables (vec4Map 0 w)) Hno_vs k).
  - intro j. cbn [save child]. apply PositiveMap.gempty.
Qed.

Lemma pos_add_idemp {A : Type} (k : positive) (v : A) :
  forall t, PositiveMap.add k v (PositiveMap.add k v t) = PositiveMap.add k v t.
Proof.
  induction k as [k IH | k IH |]; intros [|l o r]; cbn [PositiveMap.add];
    try rewrite IH; reflexivity.
Qed.

Lemma pos_add_comm_23 {A : Type} (v1 v2 : A) (t : PositiveMap.tree A) :
  PositiveMap.add 2%positive v1 (PositiveMap.add 3%positive v2 t) =
  PositiveMap.add 3%positive v2 (PositiveMap.add 2%positive v1 t).
Proof. destruct t; reflexivity. Qed.

Lemma lf_round_eval (vs : ValueMap) (ms : PositiveMap.tree Value) (w : Vec4) :
  PositiveMap.find 1%positive vs = Some (v2 (vec4ToZ w)) ->
  exists vmid vy,
    vmid = v2 (Z.lxor (vec4ToZ w) 1%Z) /\
    vy = v2 (Z.lxor (Z.lxor (vec4ToZ w) 1%Z) 3%Z) /\
    conforms vec2Layout vmid = true /\
    conforms vec2Layout vy = true.
Proof.
  intros _. destruct w; eexists; eexists; repeat split; vm_compute; reflexivity.
Qed.

Lemma elements_of_find_singleton {A : Type} (t : PositiveMap.tree A) k v :
  PositiveMap.find k t = Some v ->
  (forall j u, PositiveMap.find j t = Some u -> j = k) ->
  PositiveMap.elements t = [(k, v)].
Proof.
  intros Hk Honly.
  assert (Hin : SetoidList.InA (PositiveMap.eq_key_elt (A:=A)) (k, v) (PositiveMap.elements t))
    by exact (PositiveMap.elements_1 Hk).
  assert (Hnd : SetoidList.NoDupA (PositiveMap.eq_key (A:=A)) (PositiveMap.elements t))
    by exact (PositiveMap.elements_3w t).
  assert (Hall : forall p, In p (PositiveMap.elements t) -> p = (k, v)).
  { intros [j u] Hju.
    assert (Fj : PositiveMap.find j t = Some u).
    { apply PositiveMap.elements_2. apply SetoidList.InA_alt. exists (j, u). split; [split; reflexivity | exact Hju]. }
    pose proof (Honly j u Fj) as ->. rewrite Hk in Fj. congruence. }
  apply SetoidList.InA_alt in Hin as [[k' v'] [[Ek Ev] Hin]]. cbn in Ek, Ev. rewrite <- Ek, <- Ev in Hin.
  destruct (PositiveMap.elements t) as [|p rest] eqn:E; [contradiction|].
  assert (Hp : p = (k, v)) by exact (Hall p (or_introl eq_refl)). subst p.
  destruct rest as [|q rest']; [reflexivity|].
  exfalso. assert (Hq : q = (k, v)) by exact (Hall q (or_intror (or_introl eq_refl))). subst q.
  inversion Hnd as [|? ? Hni _]; subst.
  apply Hni. apply SetoidList.InA_alt. eexists. split; [reflexivity | now left].
Qed.

Lemma lf_settle_empty vs cs w :
  PositiveMap.elements vs = [] ->
  PositiveMap.elements cs = [] ->
  exists settled,
    maskedSettle S1_CounterChain.lf_d [] emptyImports 4%nat 2%nat (vec4Map 0 w) (Node vs cs) = Done settled /\
    extractPartialOutputs S1_CounterChain.lf_ports settled =
      Done (rootMap [(2, v2 (Z.lxor (Z.lxor (vec4ToZ w) 1%Z) 3%Z))]) /\
    edgeTree S1_CounterChain.lf_d emptyExternalUpdate
      (List.length (instance_table S1_CounterChain.lf_d)) 2%nat
      (rootInstance S1_CounterChain.lf_d) settled = Done emptyTree.
Proof.
  intros Ev Ec.
  destruct (lf_empty_node_find_eq vs cs w Ev Ec) as [st [Hic [Hvs Hch]]].
  assert (Hfind0 : PositiveMap.find 1%positive (variables st) = Some (v2 (vec4ToZ w))).
  { rewrite Hvs. destruct w; vm_compute; reflexivity. }
  assert (Hfind1 : PositiveMap.find 2%positive (variables st) = None).
  { rewrite Hvs. destruct w; vm_compute; reflexivity. }
  assert (Hfind2 : PositiveMap.find 3%positive (variables st) = None).
  { rewrite Hvs. destruct w; vm_compute; reflexivity. }
  assert (Honly0 : forall j u, PositiveMap.find j (variables st) = Some u -> j = 1%positive).
  { intros j u Fj. rewrite Hvs in Fj.
    unfold vec4Map, rootMap, save, envOf, bind, emptyEnv, emptyTree in Fj.
    cbn [fold_right fst snd own variables] in Fj.
    destruct (Pos.eq_dec j 1%positive) as [->|N]; [reflexivity|].
    change (symbolKey (SymId 0)) with 1%positive in Fj.
    rewrite PositiveMap.gso in Fj by congruence.
    rewrite PositiveMap.gempty in Fj. discriminate. }
  assert (Hcs_st : children st = PositiveMap.empty HMap).
  { unfold initialCycle in Hic.
    destruct (routeAEligiblebWith _ _ _ _ _); [|discriminate].
    cbn [andb] in Hic.
    destruct (_ && _ && _); [|discriminate].
    destruct (assembleFlopsWith _ _ _ _ _ _ _) as [a| | | |] eqn:Ha; cbn [next] in Hic; try discriminate.
    injection Hic as <-.
    unfold assembleFlopsWith in Ha.
    cbn [List.length instance_table S1_CounterChain.lf_d singleDesign mkInst rootInstance] in Ha.
    unfold localCheck in Ha. cbn [variables] in Ha. rewrite Ev, Ec in Ha. cbn [forallb andb] in Ha.
    cbn [entry table_lookup S1_CounterChain.lf_d singleDesign mkInst selected_children] in Ha.
    injection Ha as <-. reflexivity. }
  destruct st as [sv sc]. cbn [variables children] in Hfind0, Hfind1, Hfind2, Honly0, Hcs_st.
  subst sc.
  set (vmid := v2 (Z.lxor (vec4ToZ w) 1%Z)).
  set (vy := v2 (Z.lxor (Z.lxor (vec4ToZ w) 1%Z) 3%Z)).
  set (sv1 := PositiveMap.add 2%positive vmid sv).
  set (sv2 := PositiveMap.add 3%positive vy sv1).
  set (sm0 := PositiveMap.empty Value).
  set (sm1 := PositiveMap.add 1%positive (v2 3%Z) (PositiveMap.add 2%positive (v2 3%Z) (PositiveMap.empty Value))).
  set (sm2 := PositiveMap.add 1%positive (v2 3%Z) (PositiveMap.add 2%positive (v2 3%Z) (PositiveMap.add 3%positive (v2 3%Z) (PositiveMap.empty Value)))).
  set (snap0 := mkPartialHMap (Node sv (PositiveMap.empty HMap)) emptyTree).
  set (snap1 := mkPartialHMap (Node sv1 (PositiveMap.empty HMap)) (Node sm1 (PositiveMap.empty HMap))).
  set (snap2 := mkPartialHMap (Node sv2 (PositiveMap.empty HMap)) (Node sm2 (PositiveMap.empty HMap))).
  assert (Hel0 : PositiveMap.elements sv = [(1%positive, v2 (vec4ToZ w))])
    by exact (elements_of_find_singleton sv 1%positive _ Hfind0 Honly0).
  assert (Hel1 : PositiveMap.elements sv1 = [(2%positive, vmid); (1%positive, v2 (vec4ToZ w))]).
  { assert (Heq_el : forall x, In x (PositiveMap.elements sv1) <-> In x [(2%positive, vmid); (1%positive, v2 (vec4ToZ w))]).
    { intros [j u]. split.
      - intro Hin.
        assert (Fj : PositiveMap.find j sv1 = Some u).
        { apply PositiveMap.elements_2. apply SetoidList.InA_alt. exists (j, u). split; [split; reflexivity | exact Hin]. }
        unfold sv1 in Fj. destruct (Pos.eq_dec j 2%positive) as [->|N].
        + rewrite PositiveMap.gss in Fj. injection Fj as <-. now left.
        + rewrite PositiveMap.gso in Fj by congruence. pose proof (Honly0 j u Fj) as ->.
          rewrite Hfind0 in Fj. injection Fj as <-. right. now left.
      - intros [Heq | [Heq | []]]; injection Heq as <- <-.
        + assert (HinA : SetoidList.InA (PositiveMap.eq_key_elt (A:=Value)) (2%positive, vmid) (PositiveMap.elements sv1))
            by exact (PositiveMap.elements_1 (PositiveMap.gss 2%positive vmid sv)).
          apply SetoidList.InA_alt in HinA as [[j' u'] [[Ej Eu] Hinx]]. cbn in Ej, Eu. rewrite <- Ej, <- Eu in Hinx. exact Hinx.
        + assert (HinA : SetoidList.InA (PositiveMap.eq_key_elt (A:=Value)) (1%positive, v2 (vec4ToZ w)) (PositiveMap.elements sv1))
            by exact (PositiveMap.elements_1 (ltac:(unfold sv1; rewrite PositiveMap.gso by discriminate; exact Hfind0) : PositiveMap.find 1%positive sv1 = Some (v2 (vec4ToZ w)))).
          apply SetoidList.InA_alt in HinA as [[j' u'] [[Ej Eu] Hinx]]. cbn in Ej, Eu. rewrite <- Ej, <- Eu in Hinx. exact Hinx. }
    assert (Hsort_lt : forall x y r,
      Sorted.Sorted (PositiveMap.lt_key (A:=Value)) (x :: y :: r) -> PositiveMap.E.bits_lt (fst x) (fst y)).
    { intros x y r Hsr. inversion Hsr as [|? ? Hsub Hhd]. inversion Hhd as [|? ? Hlt]. exact Hlt. }
    assert (Hsort := PositiveMap.elements_3 sv1).
    destruct (PositiveMap.elements sv1) as [|a [|b [|c rest]]] eqn:Es.
    - exfalso. exact (proj2 (Heq_el (2%positive, vmid)) (or_introl eq_refl)).
    - exfalso. pose proof (proj1 (Heq_el a) (or_introl eq_refl)) as Ha0. cbn in Ha0.
      destruct Ha0 as [<- | [<- | []]].
      + pose proof (proj2 (Heq_el (1%positive, v2 (vec4ToZ w))) (or_intror (or_introl eq_refl))) as [E|[]]. discriminate.
      + pose proof (proj2 (Heq_el (2%positive, vmid)) (or_introl eq_refl)) as [E|[]]. discriminate.
    - pose proof (Hsort_lt a b [] Hsort) as Hab.
      pose proof (proj1 (Heq_el a) (or_introl eq_refl)) as Ha0. cbn in Ha0.
      pose proof (proj1 (Heq_el b) (or_intror (or_introl eq_refl))) as Hb0. cbn in Hb0.
      destruct Ha0 as [<- | [<- | []]]; destruct Hb0 as [<- | [<- | []]];
        cbn in Hab; try reflexivity; contradiction.
    - exfalso.
      pose proof (Hsort_lt a b (c :: rest) Hsort) as Hab.
      assert (Hs1 : Sorted.Sorted (PositiveMap.lt_key (A:=Value)) (b :: c :: rest)) by (inversion Hsort; assumption).
      pose proof (Hsort_lt b c rest Hs1) as Hbc.
      pose proof (proj1 (Heq_el a) (or_introl eq_refl)) as Ha0. cbn in Ha0.
      pose proof (proj1 (Heq_el b) (or_intror (or_introl eq_refl))) as Hb0. cbn in Hb0.
      pose proof (proj1 (Heq_el c) (or_intror (or_intror (or_introl eq_refl)))) as Hc0. cbn in Hc0.
      destruct Ha0 as [<- | [<- | []]]; destruct Hb0 as [<- | [<- | []]]; destruct Hc0 as [<- | [<- | []]];
        cbn in Hab, Hbc; contradiction. }
  assert (Hel2 : PositiveMap.elements sv2 = [(2%positive, vmid); (1%positive, v2 (vec4ToZ w)); (3%positive, vy)]).
  { assert (Heq_el : forall x, In x (PositiveMap.elements sv2) <->
      In x [(2%positive, vmid); (1%positive, v2 (vec4ToZ w)); (3%positive, vy)]).
    { intros [j u]. split.
      - intro Hin.
        assert (Fj : PositiveMap.find j sv2 = Some u).
        { apply PositiveMap.elements_2. apply SetoidList.InA_alt. exists (j, u). split; [split; reflexivity | exact Hin]. }
        unfold sv2, sv1 in Fj.
        destruct (Pos.eq_dec j 3%positive) as [->|N3]; [rewrite PositiveMap.gss in Fj; injection Fj as <-; cbn; auto|].
        rewrite PositiveMap.gso in Fj by congruence.
        destruct (Pos.eq_dec j 2%positive) as [->|N2]; [rewrite PositiveMap.gss in Fj; injection Fj as <-; cbn; auto|].
        rewrite PositiveMap.gso in Fj by congruence.
        pose proof (Honly0 j u Fj) as ->. rewrite Hfind0 in Fj. injection Fj as <-. cbn; auto.
      - intros [Heq | [Heq | [Heq | []]]]; injection Heq as <- <-.
        + assert (HinA : SetoidList.InA (PositiveMap.eq_key_elt (A:=Value)) (2%positive, vmid) (PositiveMap.elements sv2))
            by exact (PositiveMap.elements_1 (ltac:(unfold sv2, sv1; rewrite PositiveMap.gso by discriminate; apply PositiveMap.gss) : PositiveMap.find 2%positive sv2 = Some vmid)).
          apply SetoidList.InA_alt in HinA as [[j' u'] [[Ej Eu] Hinx]]. cbn in Ej, Eu. rewrite <- Ej, <- Eu in Hinx. exact Hinx.
        + assert (HinA : SetoidList.InA (PositiveMap.eq_key_elt (A:=Value)) (1%positive, v2 (vec4ToZ w)) (PositiveMap.elements sv2))
            by exact (PositiveMap.elements_1 (ltac:(unfold sv2, sv1; rewrite !PositiveMap.gso by discriminate; exact Hfind0) : PositiveMap.find 1%positive sv2 = Some (v2 (vec4ToZ w)))).
          apply SetoidList.InA_alt in HinA as [[j' u'] [[Ej Eu] Hinx]]. cbn in Ej, Eu. rewrite <- Ej, <- Eu in Hinx. exact Hinx.
        + assert (HinA : SetoidList.InA (PositiveMap.eq_key_elt (A:=Value)) (3%positive, vy) (PositiveMap.elements sv2))
            by exact (PositiveMap.elements_1 (PositiveMap.gss 3%positive vy sv1)).
          apply SetoidList.InA_alt in HinA as [[j' u'] [[Ej Eu] Hinx]]. cbn in Ej, Eu. rewrite <- Ej, <- Eu in Hinx. exact Hinx. }
    assert (Hsort := PositiveMap.elements_3 sv2).
    assert (Hsorted_lt : forall x y r,
      Sorted.Sorted (PositiveMap.lt_key (A:=Value)) (x :: y :: r) -> PositiveMap.E.bits_lt (fst x) (fst y)).
    { intros x y r Hsr. inversion Hsr as [|? ? Hsub Hhd]. inversion Hhd as [|? ? Hlt]. exact Hlt. }
    destruct (PositiveMap.elements sv2) as [|a [|b [|c [|d rest]]]] eqn:Es.
    - exfalso. exact (proj2 (Heq_el (2%positive, vmid)) (or_introl eq_refl)).
    - exfalso. pose proof (proj1 (Heq_el a) (or_introl eq_refl)) as Ha. cbn in Ha.
      destruct Ha as [<-|[<-|[<-|[]]]];
        [pose proof (proj2 (Heq_el (1%positive, v2 (vec4ToZ w))) (or_intror (or_introl eq_refl))) as [E|[]]; discriminate
        |pose proof (proj2 (Heq_el (2%positive, vmid)) (or_introl eq_refl)) as [E|[]]; discriminate
        |pose proof (proj2 (Heq_el (2%positive, vmid)) (or_introl eq_refl)) as [E|[]]; discriminate].
    - exfalso.
      pose proof (proj1 (Heq_el a) (or_introl eq_refl)) as Ha. cbn in Ha.
      pose proof (proj1 (Heq_el b) (or_intror (or_introl eq_refl))) as Hb. cbn in Hb.
      destruct Ha as [<-|[<-|[<-|[]]]]; destruct Hb as [<-|[<-|[<-|[]]]];
        first [pose proof (proj2 (Heq_el (3%positive, vy)) (or_intror (or_intror (or_introl eq_refl)))) as [E|[E|[]]]; discriminate
              |pose proof (proj2 (Heq_el (1%positive, v2 (vec4ToZ w))) (or_intror (or_introl eq_refl))) as [E|[E|[]]]; discriminate
              |pose proof (proj2 (Heq_el (2%positive, vmid)) (or_introl eq_refl)) as [E|[E|[]]]; discriminate].
    - pose proof (Hsorted_lt a b [c] Hsort) as Hab.
      assert (Hs' : Sorted.Sorted (PositiveMap.lt_key (A:=Value)) (b :: [c])) by (inversion Hsort; assumption).
      pose proof (Hsorted_lt b c [] Hs') as Hbc.
      pose proof (proj1 (Heq_el a) (or_introl eq_refl)) as Ha. cbn in Ha.
      pose proof (proj1 (Heq_el b) (or_intror (or_introl eq_refl))) as Hb. cbn in Hb.
      pose proof (proj1 (Heq_el c) (or_intror (or_intror (or_introl eq_refl)))) as Hc. cbn in Hc.
      destruct Ha as [<-|[<-|[<-|[]]]]; destruct Hb as [<-|[<-|[<-|[]]]]; destruct Hc as [<-|[<-|[<-|[]]]];
        cbn in Hab, Hbc; try reflexivity; contradiction.
    - exfalso.
      pose proof (Hsorted_lt a b (c :: d :: rest) Hsort) as Hab.
      assert (Hs1 : Sorted.Sorted (PositiveMap.lt_key (A:=Value)) (b :: c :: d :: rest)) by (inversion Hsort; assumption).
      pose proof (Hsorted_lt b c (d :: rest) Hs1) as Hbc.
      assert (Hs2 : Sorted.Sorted (PositiveMap.lt_key (A:=Value)) (c :: d :: rest)) by (inversion Hs1; assumption).
      pose proof (Hsorted_lt c d rest Hs2) as Hcd.
      pose proof (proj1 (Heq_el a) (or_introl eq_refl)) as Ha. cbn in Ha.
      pose proof (proj1 (Heq_el b) (or_intror (or_introl eq_refl))) as Hb. cbn in Hb.
      pose proof (proj1 (Heq_el c) (or_intror (or_intror (or_introl eq_refl)))) as Hc. cbn in Hc.
      pose proof (proj1 (Heq_el d) (or_intror (or_intror (or_intror (or_introl eq_refl))))) as Hd. cbn in Hd.
      destruct Ha as [<-|[<-|[<-|[]]]]; destruct Hb as [<-|[<-|[<-|[]]]];
      destruct Hc as [<-|[<-|[<-|[]]]]; destruct Hd as [<-|[<-|[<-|[]]]];
        cbn in Hab, Hbc, Hcd; contradiction. }
  assert (Hms0 : forall ms,
    (PositiveMap.find 1%positive ms = None \/ PositiveMap.find 1%positive ms = Some (v2 3%Z)) ->
    forall m, PositiveMap.find 1%positive m = Some (v2 (vec4ToZ w)) ->
    runDriver S1_CounterChain.lf_d [] emptyComb 2%nat
      (mkContDriver (InstId 0) (dst2 1) (bin2 BXor (rd2 0) (lit2 Bit1 Bit0)))
      (mkPartialHMap (Node m (PositiveMap.empty HMap)) (Node ms (PositiveMap.empty HMap))) =
    Done [scoped [] (RootAt vec2Layout (InstanceSlot (SymId 1))) vmid]).
  { intros ms Hms1 m Hm.
    unfold runDriver, mkContDriver. cbn [driver_body driver_path continuous_target continuous_value].
    unfold partialNode. cbn [treeData treeMasks descend require next].
    change (resolveTarget S1_CounterChain.lf_d (InstId 0) 2%nat _ (dst2 1))
      with (Done (RootAt vec2Layout (InstanceSlot (SymId 1)))).
    cbn [next].
    unfold runExpr, evalDemand, bin2, rd2, rd. cbn [evalPartial].
    change (shapeOf S1_CounterChain.lf_d (exprType _)) with (Some vec2Layout).
    change (table_lookup symbol_id_eq_dec (SymId 0) (symbol_table S1_CounterChain.lf_d)) with
      (Some (snd (mkSym 0 0 "a" vec2T InputStorage))).
    cbn [static_value mkSym snd require next].
    replace (slotOf (InstId 0) (SymId 0) _) with (Some (InstanceSlot (SymId 0))) by (vm_compute; reflexivity).
    cbn [require next].
    unfold partialLookup, maskAt, maskEntry. cbn [lookup partialData partialMasks enter own variables].
    change (symbolKey (SymId 0)) with 1%positive. rewrite Hm.
    unfold PositiveMap.map. rewrite PositiveMap.gmapi.
    destruct Hms1 as [Hms1 | Hms1]; rewrite Hms1; destruct w; vm_compute; reflexivity. }
  assert (Hdrv_y_miss : runDriver S1_CounterChain.lf_d [] emptyComb 2%nat
    (mkContDriver (InstId 0) (dst2 2) (un2 UBitNot (rd2 1))) snap0 = Missing).
  { unfold runDriver, mkContDriver, snap0. cbn [driver_body driver_path continuous_target continuous_value].
    unfold partialNode. cbn [treeData treeMasks descend require next].
    change (resolveTarget S1_CounterChain.lf_d (InstId 0) 2%nat _ (dst2 2))
      with (Done (RootAt vec2Layout (InstanceSlot (SymId 2)))).
    cbn [next]. unfold runExpr, evalDemand, un2, rd2, rd. cbn [evalPartial].
    change (shapeOf S1_CounterChain.lf_d (exprType _)) with (Some vec2Layout).
    change (table_lookup symbol_id_eq_dec (SymId 1) (symbol_table S1_CounterChain.lf_d)) with
      (Some (snd (mkSym 0 1 "mid" vec2T MutableVariable))).
    cbn [static_value mkSym snd require next].
    replace (slotOf (InstId 0) (SymId 1) _) with (Some (InstanceSlot (SymId 1))) by (vm_compute; reflexivity).
    cbn [require next].
    unfold partialLookup. cbn [lookup partialData enter own variables].
    change (symbolKey (SymId 1)) with 2%positive. rewrite Hfind1. reflexivity. }
  assert (Hdrv_y_done : forall m ms,
    PositiveMap.find 2%positive m = Some vmid ->
    PositiveMap.find 2%positive ms = Some (v2 3%Z) ->
    runDriver S1_CounterChain.lf_d [] emptyComb 2%nat
      (mkContDriver (InstId 0) (dst2 2) (un2 UBitNot (rd2 1)))
      (mkPartialHMap (Node m (PositiveMap.empty HMap)) (Node ms (PositiveMap.empty HMap))) =
    Done [scoped [] (RootAt vec2Layout (InstanceSlot (SymId 2))) vy]).
  { intros m ms Hm Hms.
    unfold runDriver, mkContDriver. cbn [driver_body driver_path continuous_target continuous_value].
    unfold partialNode. cbn [treeData treeMasks descend require next].
    change (resolveTarget S1_CounterChain.lf_d (InstId 0) 2%nat _ (dst2 2))
      with (Done (RootAt vec2Layout (InstanceSlot (SymId 2)))).
    cbn [next]. unfold runExpr, evalDemand, un2, rd2, rd. cbn [evalPartial].
    change (shapeOf S1_CounterChain.lf_d (exprType _)) with (Some vec2Layout).
    change (table_lookup symbol_id_eq_dec (SymId 1) (symbol_table S1_CounterChain.lf_d)) with
      (Some (snd (mkSym 0 1 "mid" vec2T MutableVariable))).
    cbn [static_value mkSym snd require next].
    replace (slotOf (InstId 0) (SymId 1) _) with (Some (InstanceSlot (SymId 1))) by (vm_compute; reflexivity).
    cbn [require next].
    unfold partialLookup, maskAt, maskEntry. cbn [lookup partialData partialMasks enter own variables].
    change (symbolKey (SymId 1)) with 2%positive. rewrite Hm.
    unfold PositiveMap.map. rewrite PositiveMap.gmapi, Hms.
    destruct w; vm_compute; reflexivity. }
  assert (Henum : enumerateDrivers S1_CounterChain.lf_d [] (selectedExternal emptyComb) =
    [mkContDriver (InstId 0) (dst2 1) (bin2 BXor (rd2 0) (lit2 Bit1 Bit0));
     mkContDriver (InstId 0) (dst2 2) (un2 UBitNot (rd2 1))]) by (vm_compute; reflexivity).
  assert (Hdepth0 : treeDepth (Node sv (PositiveMap.empty HMap)) = 1%nat) by reflexivity.
  assert (Hdepth1 : treeDepth (Node sv1 (PositiveMap.empty HMap)) = 1%nat) by reflexivity.
  assert (Hdepth2 : treeDepth (Node sv2 (PositiveMap.empty HMap)) = 1%nat) by reflexivity.
  assert (Hkc0 : knownCount snap0 = 2%nat).
  { unfold knownCount, snap0. cbn [treeData]. rewrite Hdepth0. unfold knownCountAt.
    cbn [treeData treeMasks descend variables]. rewrite Hel0.
    unfold laneObservation. cbn [map fst snd fold_right treeData treeMasks descend variables].
    rewrite Hfind0. destruct w; vm_compute; reflexivity. }
  assert (Hkc1 : knownCount snap1 = 4%nat).
  { unfold knownCount, snap1. cbn [treeData]. rewrite Hdepth1. unfold knownCountAt.
    cbn [treeData treeMasks descend variables]. rewrite Hel1.
    unfold laneObservation. cbn [map fst snd fold_right treeData treeMasks descend variables].
    unfold sv1, sm1.
    rewrite (PositiveMap.gss 2%positive vmid sv).
    rewrite (PositiveMap.gso _ _ (ltac:(discriminate) : 1%positive <> 2%positive)), Hfind0.
    destruct w; vm_compute; reflexivity. }
  assert (Hkc2 : knownCount snap2 = 6%nat).
  { unfold knownCount, snap2. cbn [treeData]. rewrite Hdepth2. unfold knownCountAt.
    cbn [treeData treeMasks descend variables]. rewrite Hel2.
    unfold laneObservation. cbn [map fst snd fold_right treeData treeMasks descend variables].
    assert (Hf1 : PositiveMap.find 1%positive sv2 = Some (v2 (vec4ToZ w)))
      by (unfold sv2, sv1; rewrite !PositiveMap.gso by discriminate; exact Hfind0).
    assert (Hf2 : PositiveMap.find 2%positive sv2 = Some vmid)
      by (unfold sv2, sv1; rewrite PositiveMap.gso by discriminate; apply PositiveMap.gss).
    assert (Hf3 : PositiveMap.find 3%positive sv2 = Some vy)
      by (unfold sv2; apply PositiveMap.gss).
    rewrite Hf1, Hf2, Hf3.
    destruct w; vm_compute; reflexivity. }
  assert (Hround0 : round S1_CounterChain.lf_d [] emptyComb 2%nat snap0 = Done (snap1, true)).
  { unfold round. rewrite Henum. cbn [map].
    rewrite Hdrv_y_miss.
    unfold snap0, snap1, sv1, sm1, emptyTree.
    rewrite (Hms0 (PositiveMap.empty Value) (or_introl eq_refl) sv Hfind0).
    assert (Happly_mid0 : applyWrite S1_CounterChain.lf_d
      (mkPartialHMap (Node sv (PositiveMap.empty HMap)) (Node (PositiveMap.empty Value) (PositiveMap.empty HMap)))
      (scoped [] (RootAt vec2Layout (InstanceSlot (SymId 1))) vmid) =
      Done (mkPartialHMap (Node sv1 (PositiveMap.empty HMap)) (Node sm1 (PositiveMap.empty HMap)))).
    { unfold applyWrite, store, checked, savePartialNode.
      cbn [scoped write_path write_address write_value partialNode treeData treeMasks descend require next].
      assert (Hvmid_ok : conforms vec2Layout vmid = true) by (destruct w; vm_compute; reflexivity).
      rewrite Hvmid_ok. cbn [next].
      unfold bindFull, bindPartial, bind, fullMask. cbn [partialData partialMasks enter own variables].
      change (symbolKey (SymId 1)) with 2%positive.
      change (PositiveMap.add 2%positive vmid sv) with sv1.
      rewrite PositiveMap.fold_1, Hel1. unfold sm1. destruct w; vm_compute; reflexivity. }
    assert (Hmerge0 : mergeEffects S1_CounterChain.lf_d
      (mkPartialHMap (Node sv (PositiveMap.empty HMap)) (Node (PositiveMap.empty Value) (PositiveMap.empty HMap)))
      [[scoped [] (RootAt vec2Layout (InstanceSlot (SymId 1))) vmid]] =
      Done (mkPartialHMap (Node sv1 (PositiveMap.empty HMap)) (Node sm1 (PositiveMap.empty HMap)))).
    { unfold mergeEffects.
      assert (Hmu0 : mergeEffectsUnchecked S1_CounterChain.lf_d
        (mkPartialHMap (Node sv (PositiveMap.empty HMap)) (Node (PositiveMap.empty Value) (PositiveMap.empty HMap)))
        [[scoped [] (RootAt vec2Layout (InstanceSlot (SymId 1))) vmid]] =
        Done (mkPartialHMap (Node sv1 (PositiveMap.empty HMap)) (Node sm1 (PositiveMap.empty HMap)))).
      { unfold mergeEffectsUnchecked.
        assert (Hcan : CombCanonical.canonicalEffects [[scoped [] (RootAt vec2Layout (InstanceSlot (SymId 1))) vmid]] =
          [[scoped [] (RootAt vec2Layout (InstanceSlot (SymId 1))) vmid]]) by (destruct w; vm_compute; reflexivity).
        assert (Hdj : disjointEffects [[scoped [] (RootAt vec2Layout (InstanceSlot (SymId 1))) vmid]] = true) by (destruct w; vm_compute; reflexivity).
        rewrite Hcan, Hdj. cbn [concat app map applyEffect].
        rewrite Happly_mid0. cbn [hardErrors next]. reflexivity. }
      rewrite Hmu0. cbn [next treeData].
      assert (Hinfo01 : informationCheckAt (treeDepth (Node sv (PositiveMap.empty HMap))) []
        (mkPartialHMap (Node sv (PositiveMap.empty HMap)) (Node (PositiveMap.empty Value) (PositiveMap.empty HMap)))
        (mkPartialHMap (Node sv1 (PositiveMap.empty HMap)) (Node sm1 (PositiveMap.empty HMap))) = true).
      { rewrite Hdepth0. unfold informationCheckAt.
        destruct (subtreeSame _ _ []); [reflexivity|].
        cbn [treeData treeMasks descend variables]. rewrite Hel0.
        unfold laneAgrees, laneObservation. cbn [forallb fst snd treeData treeMasks descend variables].
        unfold sv1, sm1.
        rewrite (PositiveMap.gso _ _ (ltac:(discriminate) : 1%positive <> 2%positive)), Hfind0.
        destruct w; vm_compute; reflexivity. }
      rewrite Hinfo01.
      change (knownCount (mkPartialHMap (Node sv (PositiveMap.empty HMap)) (Node (PositiveMap.empty Value) (PositiveMap.empty HMap)))) with (knownCount snap0).
      change (knownCount (mkPartialHMap (Node sv1 (PositiveMap.empty HMap)) (Node sm1 (PositiveMap.empty HMap)))) with (knownCount snap1).
      rewrite Hkc0, Hkc1. reflexivity. }
    unfold finishRound, finishEffects.
    cbn [CombSettling.effects CombSettling.hardErrors CombSettling.pending].
    change (list ScopedWrite) with CombEffect in Hmerge0.
    rewrite Hmerge0. cbn [CombSettling.hardRank raiseHard next Nat.max]. unfold sv1, sm1. reflexivity. }
  assert (Hround1 : round S1_CounterChain.lf_d [] emptyComb 2%nat snap1 = Done (snap2, false)).
  { unfold round. rewrite Henum. cbn [map].
    unfold snap1, snap2.
    rewrite (Hms0 sm1 (or_intror ltac:(unfold sm1; apply PositiveMap.gss))
      sv1 ltac:(unfold sv1; rewrite PositiveMap.gso by discriminate; exact Hfind0)).
    rewrite (Hdrv_y_done sv1 sm1 ltac:(unfold sv1; apply PositiveMap.gss) ltac:(unfold sm1; rewrite PositiveMap.gso by discriminate; apply PositiveMap.gss)).
    assert (Hmerge1 : mergeEffects S1_CounterChain.lf_d
      (mkPartialHMap (Node sv1 (PositiveMap.empty HMap)) (Node sm1 (PositiveMap.empty HMap)))
      [[scoped [] (RootAt vec2Layout (InstanceSlot (SymId 1))) vmid];
       [scoped [] (RootAt vec2Layout (InstanceSlot (SymId 2))) vy]] =
      Done (mkPartialHMap (Node sv2 (PositiveMap.empty HMap)) (Node sm2 (PositiveMap.empty HMap)))).
    { unfold mergeEffects.
      assert (Hmu1 : mergeEffectsUnchecked S1_CounterChain.lf_d
        (mkPartialHMap (Node sv1 (PositiveMap.empty HMap)) (Node sm1 (PositiveMap.empty HMap)))
        [[scoped [] (RootAt vec2Layout (InstanceSlot (SymId 1))) vmid];
         [scoped [] (RootAt vec2Layout (InstanceSlot (SymId 2))) vy]] =
        Done (mkPartialHMap (Node sv2 (PositiveMap.empty HMap)) (Node sm2 (PositiveMap.empty HMap)))).
      { unfold mergeEffectsUnchecked.
        assert (Hcan : CombCanonical.canonicalEffects [[scoped [] (RootAt vec2Layout (InstanceSlot (SymId 1))) vmid];
          [scoped [] (RootAt vec2Layout (InstanceSlot (SymId 2))) vy]] =
          [[scoped [] (RootAt vec2Layout (InstanceSlot (SymId 1))) vmid];
           [scoped [] (RootAt vec2Layout (InstanceSlot (SymId 2))) vy]]) by (destruct w; vm_compute; reflexivity).
        assert (Hdj : disjointEffects [[scoped [] (RootAt vec2Layout (InstanceSlot (SymId 1))) vmid];
          [scoped [] (RootAt vec2Layout (InstanceSlot (SymId 2))) vy]] = true) by (destruct w; vm_compute; reflexivity).
        rewrite Hcan, Hdj. cbn [concat app map].
        assert (Hw1 : applyWrite S1_CounterChain.lf_d
          (mkPartialHMap (Node sv1 (PositiveMap.empty HMap)) (Node sm1 (PositiveMap.empty HMap)))
          (scoped [] (RootAt vec2Layout (InstanceSlot (SymId 1))) vmid) =
          Done (mkPartialHMap (Node sv1 (PositiveMap.empty HMap)) (Node sm1 (PositiveMap.empty HMap)))).
        { unfold applyWrite, store, checked, savePartialNode.
          cbn [scoped write_path write_address write_value partialNode treeData treeMasks descend require next].
          assert (Hok : conforms vec2Layout vmid = true) by (destruct w; vm_compute; reflexivity).
          rewrite Hok. cbn [next].
          unfold bindFull, bindPartial, bind, fullMask. cbn [partialData partialMasks enter own variables].
          change (symbolKey (SymId 1)) with 2%positive.
          unfold sv1. rewrite pos_add_idemp.
          rewrite PositiveMap.fold_1.
          change (PositiveMap.add 2%positive vmid sv) with sv1.
          rewrite Hel1. unfold sm1. destruct w; vm_compute; reflexivity. }
        assert (Hw2 : applyWrite S1_CounterChain.lf_d
          (mkPartialHMap (Node sv1 (PositiveMap.empty HMap)) (Node sm1 (PositiveMap.empty HMap)))
          (scoped [] (RootAt vec2Layout (InstanceSlot (SymId 2))) vy) =
          Done (mkPartialHMap (Node sv2 (PositiveMap.empty HMap)) (Node sm2 (PositiveMap.empty HMap)))).
        { unfold applyWrite, store, checked, savePartialNode.
          cbn [scoped write_path write_address write_value partialNode treeData treeMasks descend require next].
          assert (Hok : conforms vec2Layout vy = true) by (destruct w; vm_compute; reflexivity).
          rewrite Hok. cbn [next].
          unfold bindFull, bindPartial, bind, fullMask. cbn [partialData partialMasks enter own variables].
          change (symbolKey (SymId 2)) with 3%positive.
          change (PositiveMap.add 3%positive vy sv1) with sv2.
          rewrite PositiveMap.fold_1, Hel2. unfold sm1, sm2. destruct w; vm_compute; reflexivity. }
        rewrite Hw1, Hw2. cbn [CombSettling.hardErrors hardRank applyEffect next]. rewrite Hw1. cbn [next]. exact Hw2. }
      rewrite Hmu1. cbn [next treeData].
      assert (Hinfo12 : informationCheckAt (treeDepth (Node sv1 (PositiveMap.empty HMap))) []
        (mkPartialHMap (Node sv1 (PositiveMap.empty HMap)) (Node sm1 (PositiveMap.empty HMap)))
        (mkPartialHMap (Node sv2 (PositiveMap.empty HMap)) (Node sm2 (PositiveMap.empty HMap))) = true).
      { rewrite Hdepth1. unfold informationCheckAt.
        destruct (subtreeSame _ _ []); [reflexivity|].
        cbn [treeData treeMasks descend variables]. rewrite Hel1.
        unfold laneAgrees, laneObservation. cbn [forallb fst snd treeData treeMasks descend variables].
        unfold sv2, sv1, sm1, sm2.
        rewrite (PositiveMap.gso _ _ (ltac:(discriminate) : 1%positive <> 3%positive)).
        rewrite (PositiveMap.gso _ _ (ltac:(discriminate) : 1%positive <> 2%positive)), Hfind0.
        rewrite (PositiveMap.gso _ _ (ltac:(discriminate) : 2%positive <> 3%positive)), PositiveMap.gss.
        destruct w; vm_compute; reflexivity. }
      rewrite Hinfo12.
      change (knownCount (mkPartialHMap (Node sv1 (PositiveMap.empty HMap)) (Node sm1 (PositiveMap.empty HMap)))) with (knownCount snap1).
      change (knownCount (mkPartialHMap (Node sv2 (PositiveMap.empty HMap)) (Node sm2 (PositiveMap.empty HMap)))) with (knownCount snap2).
      rewrite Hkc1, Hkc2. reflexivity. }
    unfold finishRound, finishEffects.
    cbn [CombSettling.effects CombSettling.hardErrors CombSettling.pending].
    change (list ScopedWrite) with CombEffect in Hmerge1.
    rewrite Hmerge1. cbn [CombSettling.hardRank raiseHard next Nat.max]. unfold sv2, sm2. reflexivity. }
  assert (Hround2 : round S1_CounterChain.lf_d [] emptyComb 2%nat snap2 = Done (snap2, false)).
  { unfold round. rewrite Henum. cbn [map].
    unfold snap2.
    rewrite (Hms0 sm2 (or_intror ltac:(unfold sm2; apply PositiveMap.gss))
      sv2 ltac:(unfold sv2, sv1; rewrite !PositiveMap.gso by discriminate; exact Hfind0)).
    rewrite (Hdrv_y_done sv2 sm2
      ltac:(unfold sv2, sv1; rewrite PositiveMap.gso by discriminate; apply PositiveMap.gss)
      ltac:(unfold sm2; rewrite PositiveMap.gso by discriminate; apply PositiveMap.gss)).
    assert (Hmerge2 : mergeEffects S1_CounterChain.lf_d
      (mkPartialHMap (Node sv2 (PositiveMap.empty HMap)) (Node sm2 (PositiveMap.empty HMap)))
      [[scoped [] (RootAt vec2Layout (InstanceSlot (SymId 1))) vmid];
       [scoped [] (RootAt vec2Layout (InstanceSlot (SymId 2))) vy]] =
      Done (mkPartialHMap (Node sv2 (PositiveMap.empty HMap)) (Node sm2 (PositiveMap.empty HMap)))).
    { unfold mergeEffects.
      assert (Hmu2 : mergeEffectsUnchecked S1_CounterChain.lf_d
        (mkPartialHMap (Node sv2 (PositiveMap.empty HMap)) (Node sm2 (PositiveMap.empty HMap)))
        [[scoped [] (RootAt vec2Layout (InstanceSlot (SymId 1))) vmid];
         [scoped [] (RootAt vec2Layout (InstanceSlot (SymId 2))) vy]] =
        Done (mkPartialHMap (Node sv2 (PositiveMap.empty HMap)) (Node sm2 (PositiveMap.empty HMap)))).
      { unfold mergeEffectsUnchecked.
        assert (Hcan : CombCanonical.canonicalEffects [[scoped [] (RootAt vec2Layout (InstanceSlot (SymId 1))) vmid];
          [scoped [] (RootAt vec2Layout (InstanceSlot (SymId 2))) vy]] =
          [[scoped [] (RootAt vec2Layout (InstanceSlot (SymId 1))) vmid];
           [scoped [] (RootAt vec2Layout (InstanceSlot (SymId 2))) vy]]) by (destruct w; vm_compute; reflexivity).
        assert (Hdj : disjointEffects [[scoped [] (RootAt vec2Layout (InstanceSlot (SymId 1))) vmid];
          [scoped [] (RootAt vec2Layout (InstanceSlot (SymId 2))) vy]] = true) by (destruct w; vm_compute; reflexivity).
        rewrite Hcan, Hdj. cbn [concat app map].
        assert (Hw1 : applyWrite S1_CounterChain.lf_d
          (mkPartialHMap (Node sv2 (PositiveMap.empty HMap)) (Node sm2 (PositiveMap.empty HMap)))
          (scoped [] (RootAt vec2Layout (InstanceSlot (SymId 1))) vmid) =
          Done (mkPartialHMap (Node sv2 (PositiveMap.empty HMap)) (Node sm2 (PositiveMap.empty HMap)))).
        { unfold applyWrite, store, checked, savePartialNode.
          cbn [scoped write_path write_address write_value partialNode treeData treeMasks descend require next].
          assert (Hok : conforms vec2Layout vmid = true) by (destruct w; vm_compute; reflexivity).
          rewrite Hok. cbn [next].
          unfold bindFull, bindPartial, bind, fullMask. cbn [partialData partialMasks enter own variables].
          change (symbolKey (SymId 1)) with 2%positive.
          unfold sv2, sv1. rewrite pos_add_comm_23, pos_add_idemp.
          rewrite PositiveMap.fold_1.
          change (PositiveMap.add 3%positive vy (PositiveMap.add 2%positive vmid sv)) with sv2.
          rewrite Hel2. unfold sm2. destruct w; vm_compute; reflexivity. }
        assert (Hw2 : applyWrite S1_CounterChain.lf_d
          (mkPartialHMap (Node sv2 (PositiveMap.empty HMap)) (Node sm2 (PositiveMap.empty HMap)))
          (scoped [] (RootAt vec2Layout (InstanceSlot (SymId 2))) vy) =
          Done (mkPartialHMap (Node sv2 (PositiveMap.empty HMap)) (Node sm2 (PositiveMap.empty HMap)))).
        { unfold applyWrite, store, checked, savePartialNode.
          cbn [scoped write_path write_address write_value partialNode treeData treeMasks descend require next].
          assert (Hok : conforms vec2Layout vy = true) by (destruct w; vm_compute; reflexivity).
          rewrite Hok. cbn [next].
          unfold bindFull, bindPartial, bind, fullMask. cbn [partialData partialMasks enter own variables].
          change (symbolKey (SymId 2)) with 3%positive.
          unfold sv2. rewrite pos_add_idemp.
          rewrite PositiveMap.fold_1.
          change (PositiveMap.add 3%positive vy sv1) with sv2.
          rewrite Hel2. unfold sm2. destruct w; vm_compute; reflexivity. }
        rewrite Hw1, Hw2. cbn [CombSettling.hardErrors hardRank applyEffect next]. rewrite Hw1. cbn [next]. exact Hw2. }
      rewrite Hmu2. cbn [next treeData].
      assert (Hinfo22 : informationCheckAt (treeDepth (Node sv2 (PositiveMap.empty HMap))) []
        (mkPartialHMap (Node sv2 (PositiveMap.empty HMap)) (Node sm2 (PositiveMap.empty HMap)))
        (mkPartialHMap (Node sv2 (PositiveMap.empty HMap)) (Node sm2 (PositiveMap.empty HMap))) = true).
      { rewrite Hdepth2. unfold informationCheckAt.
        replace (subtreeSame _ _ []) with true; [reflexivity|].
        unfold subtreeSame, optionalTreeSame. cbn [descend treeData treeMasks].
        symmetry; apply andb_true_intro; split; apply snapshotIdentical_spec; reflexivity. }
      rewrite Hinfo22, Nat.ltb_irrefl. reflexivity. }
    unfold finishRound, finishEffects.
    cbn [CombSettling.effects CombSettling.hardErrors CombSettling.pending].
    change (list ScopedWrite) with CombEffect in Hmerge2.
    rewrite Hmerge2. cbn [CombSettling.hardRank raiseHard next Nat.max]. unfold sv2, sm2. reflexivity. }
  exists snap2. split.
  - unfold maskedSettle, runCapacityDesign, runTypedDesign.
    change (uniqueInputTargets S1_CounterChain.lf_d && uniqueActivePortInternals S1_CounterChain.lf_d) with true.
    change (importedComb emptyImports) with emptyComb.
    unfold initialMaskedCycle.
    change (cycleChecks emptyImports) with (fun _ : InstanceId => @None (HMap -> bool)).
    change (routeAEligibleb S1_CounterChain.lf_d (fun _ => None)
      (List.length (instance_table S1_CounterChain.lf_d))
      (rootInstance S1_CounterChain.lf_d)) with true.
    rewrite Hic. cbn [next].
    change (mkPartialHMap (Node sv (PositiveMap.empty HMap)) emptyTree) with snap0.
    unfold settleCapacityFrom.
    assert (Hcap : settlingCapacityN S1_CounterChain.lf_d snap0 = 8%N).
    { unfold settlingCapacityN, initialCapacityN, snap0. cbn [treeData].
      rewrite PositiveMap.fold_1, Hel0.
      change (designCapacityN S1_CounterChain.lf_d) with 6%N.
      destruct w; vm_compute; reflexivity. }
    assert (Hr0 : informationRankN snap0 = 2%N) by (unfold informationRankN; rewrite Hkc0; reflexivity).
    assert (Hr1 : informationRankN snap1 = 4%N) by (unfold informationRankN; rewrite Hkc1; reflexivity).
    assert (Hr2 : informationRankN snap2 = 6%N) by (unfold informationRankN; rewrite Hkc2; reflexivity).
    rewrite Hcap, Hr0. change (N.leb 2%N 8%N) with true. cbn [settleLoop].
    unfold capacityRound. rewrite Hround0. cbn [next fst]. rewrite Hr1.
    change (N.leb 4%N 8%N) with true. cbn [next fst snd].
    assert (Hne01 : partialIdentical snap1 snap0 = false).
    { destruct (partialIdentical snap1 snap0) eqn:E; [|reflexivity].
      apply partialIdentical_spec in E.
      assert (H2 := f_equal (fun p => PositiveMap.find 2%positive (variables (treeData p))) E).
      unfold snap1, snap0, sv1 in H2. cbn [treeData variables] in H2. rewrite PositiveMap.gss, Hfind1 in H2. discriminate. }
    rewrite Hne01. unfold capacityRound. rewrite Hround1. cbn [next fst]. rewrite Hr2.
    change (N.leb 6%N 8%N) with true. cbn [next fst snd].
    assert (Hne12 : partialIdentical snap2 snap1 = false).
    { destruct (partialIdentical snap2 snap1) eqn:E; [|reflexivity].
      apply partialIdentical_spec in E.
      assert (H3 := f_equal (fun p => PositiveMap.find 3%positive (variables (treeData p))) E).
      unfold snap2, snap1, sv2, sv1 in H3. cbn [treeData variables] in H3.
      rewrite PositiveMap.gss, PositiveMap.gso in H3 by discriminate. rewrite Hfind2 in H3. discriminate. }
    rewrite Hne12. unfold capacityRound. rewrite Hround2. cbn [next fst]. rewrite Hr2.
    change (N.leb 6%N 8%N) with true. cbn [next fst snd].
    assert (Heq22 : partialIdentical snap2 snap2 = true) by (apply partialIdentical_spec; reflexivity).
    rewrite Heq22.
    assert (Hbnd : partialOutputsBound S1_CounterChain.lf_d snap2 = true).
    { unfold partialOutputsBound, partialNode, snap2.
      cbn [treeData treeMasks descend require next].
      unfold fullProjection, projectMap. cbn [own partialData partialMasks enter variables].
      rewrite PositiveMap.fold_1, Hel2. unfold sm2.
      destruct w; vm_compute; reflexivity. }
    rewrite Hbnd. reflexivity.
  - split.
    + unfold extractPartialOutputs, partialEnter, S1_CounterChain.lf_ports, snap2.
      cbn [treeData treeMasks descend require next].
      unfold fullProjection, projectMap. cbn [own partialData partialMasks enter variables].
      rewrite PositiveMap.fold_1, Hel2. unfold sm2.
      destruct w; vm_compute; reflexivity.
    + unfold edgeTree, emptyExternalUpdate.
      change (List.length (instance_table S1_CounterChain.lf_d)) with 1%nat.
      change (rootInstance S1_CounterChain.lf_d) with (InstId 0).
      cbn [edgeTree].
      destruct (entry S1_CounterChain.lf_d (InstId 0)) as [occ|] eqn:He;
        [|vm_compute in He; discriminate].
      replace (selected_children occ) with (@nil InstanceId)
        by (vm_compute in He; injection He as <-; vm_compute; reflexivity).
      unfold edgeLocal, edgeLocalWith.
      replace (localEdges S1_CounterChain.lf_d (InstId 0))
        with (@nil Process) by (vm_compute; reflexivity).
      cbn [selected_children aggregate map concat next fold_right fst snd joinFailure failure].
      assert (Hrep : forall d e, replayEffects d e [] = Done (freshPartial e))
        by (intros d0 e0; unfold replayEffects; cbn; reflexivity).
      rewrite !Hrep.
      cbn [next joinFailure failure].
      unfold projectPersistent, freshPartial, freshFrame, partialEnter, snap2.
      cbn [own partialData partialMasks enter variables treeData treeMasks descend next].
      rewrite Hel2. unfold sm2. destruct w; vm_compute; reflexivity.
Qed.

Lemma lf_mtrs_certified :
  @CycleMTrsOf Vec4 unit lfInFormat lfFlopFormat defaultPre S1_CounterChain.lf_rt 2 lf_mtrs.
Proof.
  apply (concreteMTrs_rep_n_certified defaultPre S1_CounterChain.lf_rt 4 2 lf_mtrs).
  - split; [reflexivity | intros; discriminate].
  - intros i s [w [u [Hw [Hu _]]]].
    apply decodeVec4_eq in Hw. subst i.
    unfold decodeState, lfFlopFormat, decodeEmptyTree in Hu.
    destruct (PositiveMap.elements (variables s)) eqn:Ev; [|discriminate].
    destruct (PositiveMap.elements (children s)) eqn:Ec; [|discriminate].
    split; [exact (flopsFit_lf_of_elements_nil s Ev Ec)|].
    destruct s as [vs cs]. cbn [variables children] in Ev, Ec.
    destruct (lf_settle_empty vs cs w Ev Ec) as [settled [Hms [Hout Hedge]]].
    eexists; eexists.
    unfold concreteCycleRun, runCycle, runMasked.
    change (concrete_design S1_CounterChain.lf_rt) with S1_CounterChain.lf_d.
    change (concrete_clocks S1_CounterChain.lf_rt) with (@nil SymbolId).
    change (concrete_imports S1_CounterChain.lf_rt) with emptyImports.
    change (describePorts S1_CounterChain.lf_d (dataInputs S1_CounterChain.lf_d [] (rootInstance S1_CounterChain.lf_d)))
      with (Done [Build_PortDescriptor "a" vec2Layout (SymId 0)]).
    change (describePorts S1_CounterChain.lf_d (dataOutputs S1_CounterChain.lf_d (rootInstance S1_CounterChain.lf_d)))
      with (Done S1_CounterChain.lf_ports).
    cbn [next].
    rewrite Hms. cbn [next].
    unfold EdgePhase. cbn [externalUpdate].
    change (externalUpdate S1_CounterChain.lf_d [] emptyImports 2%nat settled) with emptyExternalUpdate.
    rewrite Hedge, Hout. reflexivity.
  - unfold lf_mtrs, concreteMTrs_rep_n.
    assert (Hi : exists ins, concreteInputs S1_CounterChain.lf_rt = Done ins)
      by (eexists; vm_compute; reflexivity).
    destruct Hi as [ins Hins]. rewrite Hins. cbn [next].
    rewrite S1_CounterChain.s1_lf_outputs_eq. cbn [next]. reflexivity.
Qed.

Theorem s6a_lf_defaultPre_event_trace :
  let d := S1_CounterChain.lf_d in
  let ports := mtrs_outputs lf_mtrs in
  let ins := [vec4Map 0 W1; vec4Map 0 W3] in
  let trace := fst (runMTrsTrace lf_mtrs emptyTree ins) in
  let r_end := snd (runMTrsTrace lf_mtrs emptyTree ins) in
  forall h', (2 <= h')%nat ->
    (forall s_init trace' s_end,
       TrsInit d [] h' emptyTree s_init ->
       EventTrace d [] h' ports s_init trace' s_end ->
       map fst trace' = ins ->
       trace' = trace /\
       EventStateFit d s_end /\
       AllDeclaredPresent d s_end /\
       AllCombConsistent d [] h' s_end /\
       FlopsMatch d s_end r_end) /\
    (exists s_init s_end,
       TrsInit d [] h' emptyTree s_init /\
       EventTrace d [] h' ports s_init trace s_end /\
       EventStateFit d s_end /\
       AllDeclaredPresent d s_end /\
       AllCombConsistent d [] h' s_end /\
       FlopsMatch d s_end r_end).
Proof.
  intros d ports ins trace r_end h' Hle.
  assert (Huniq : uniqueInputTargets d = true) by (vm_compute; reflexivity).
  assert (Hdrain : ActiveDrainsAfterBlockers d [] h').
  { apply activeDrains_of_no_blocking_writes. apply all_blockers_nil_of_edgeRows. intros id p Hin. inversion Hin. }
  assert (Hcomp0 : FlopsComplete d emptyTree)
    by exact (maskedFlopsComplete_sound d 1%nat emptyTree ltac:(vm_compute; reflexivity)).
  assert (Hz : decodeState (StructuredState := lfInFormat) (zeroInputs d []) = Some W0)
    by (unfold d; vm_compute; reflexivity).
  assert (Hins : Forall (fun i => exists di, @decodeState Vec4 lfInFormat i = Some di) ins).
  { constructor; [exists W1; vm_compute; reflexivity | constructor; [exists W3; vm_compute; reflexivity | constructor]]. }
  destruct (certified_mtrs_defaultPre_event_trace_equiv S1_CounterChain.lf_rt 2 lf_mtrs
    emptyTree ins eq_refl lf_mtrs_certified S1_CounterChain.s1_lf_empty_fit
    Hcomp0
    (fun r Hfit _ => lf_flops_fit_eq_empty r Hfit)
    Hins h' Hle)
    as [Hconf Hex].
  split; [exact (Hconf Huniq) | exact (Hex (ex_intro _ W0 Hz) Hdrain)].
Qed.

(* Part 6B: Stage 3B modular black-box hierarchy corollary *)
(* Parent InstId 0 wraps child InstId 1 (1-bit register c_q <= c_d; c_y = c_q). *)
Definition c_syms : FiniteTable SymbolId Symbol :=
  [mkSym 1 10 "c_clk" bitT InputStorage;
   mkSym 1 11 "c_d" bitT InputStorage;
   mkSym 1 12 "c_q" bitT MutableVariable;
   mkSym 1 13 "c_y" bitT OutputStorage].

Definition c_ps : FiniteTable PortId PortDecl :=
  [mkPort 1 10 "c_clk" bitT PortInput;
   mkPort 1 11 "c_d" bitT PortInput;
   mkPort 1 13 "c_y" bitT PortOutput].

Definition c_ff : ProcessId * Process :=
  mkProc 1 0 AlwaysFF (trigRise 10) (nba (dst1 12) (rd1 11)).
Definition c_cy : Item := cont (dst1 13) (rd1 12).

Definition child_d : TypedDesign :=
  Build_TypedDesign baseTypes [] c_syms [mkScope 1 c_syms] baseDefs [] [] [c_ff] c_ps
    [mkInst 1 None "child" c_syms c_ps [] [ProcessItem (ProcId 0); c_cy] []]
    (Build_NonEmpty _ (InstId 1) []).

Definition p_syms : FiniteTable SymbolId Symbol :=
  [mkSym 0 0 "clk" bitT InputStorage;
   mkSym 0 1 "d" bitT InputStorage;
   mkSym 0 2 "y" bitT OutputStorage].

Definition p_ps : FiniteTable PortId PortDecl :=
  [mkPort 0 0 "clk" bitT PortInput;
   mkPort 0 1 "d" bitT PortInput;
   mkPort 0 2 "y" bitT PortOutput].

Definition conn (pt : N) (b : PortBinding) : PortAssociation :=
  Build_PortAssociation (PtId pt) Named b (mkAnn 0).

Definition parent_d : TypedDesign :=
  Build_TypedDesign baseTypes [] (p_syms ++ c_syms)%list
    [mkScope 0 p_syms; mkScope 1 c_syms] baseDefs [] [] [c_ff] (p_ps ++ c_ps)%list
    [mkInst 0 None "top" p_syms p_ps [] [] [InstId 1];
     mkInst 1 (Some (InstId 0)) "child" c_syms c_ps
       [conn 10 (InputValue (rd1 0));
        conn 11 (InputValue (rd1 1));
        conn 13 (OutputValue (dst1 2) (ChildResult bitT))]
       [ProcessItem (ProcId 0); c_cy] []]
    (Build_NonEmpty _ (InstId 0) []).

Example s6b_child_check_ok : checkDesign child_d = Ok.
Proof. vm_compute. reflexivity. Qed.

Example s6b_parent_check_ok : checkDesign parent_d = Ok.
Proof. vm_compute. reflexivity. Qed.

Lemma s6b_child_valid : StaticValid child_d.
Proof. apply checkDesign_sound. exact s6b_child_check_ok. Qed.

Lemma s6b_parent_valid : StaticValid parent_d.
Proof. apply checkDesign_sound. exact s6b_parent_check_ok. Qed.

Lemma s6b_child_clocks : CycleClocks child_d [SymId 10].
Proof.
  right. exists (SymId 10), Rising.
  assert (Htop : In (SymId 10) (topPins child_d)) by (vm_compute; auto).
  assert (Hcl : closedb child_d Rising [SymId 10] = true) by (vm_compute; reflexivity).
  assert (Hset : clockSet child_d Rising (SymId 10) = [SymId 10]) by (vm_compute; reflexivity).
  assert (Hdom : ClockDomain child_d Rising (SymId 10) [SymId 10]).
  { refine (conj Htop (conj _ (closedb_sound child_d Rising [SymId 10] Hcl))).
    intro x. rewrite <- Hset. exact (clockSet_domain child_d Rising (SymId 10) Htop Hcl x). }
  refine (conj Hdom (conj _ (conj _ _))).
  - intros u Hu. cbn [demands] in Hu.
    destruct Hu as [<-|[]]. split; [reflexivity|].
    apply ClockRoot; [exact Htop | now left].
  - apply (noUse_sound "ClockWrite"). vm_compute. reflexivity.
  - apply (noUse_sound "ClockData"). vm_compute. reflexivity.
Qed.

Lemma s6b_parent_clocks : CycleClocks parent_d [SymId 0; SymId 10].
Proof.
  right. exists (SymId 0), Rising.
  assert (Htop : In (SymId 0) (topPins parent_d)) by (vm_compute; auto).
  assert (Hcl : closedb parent_d Rising [SymId 0; SymId 10] = true) by (vm_compute; reflexivity).
  assert (Hset : clockSet parent_d Rising (SymId 0) = [SymId 10; SymId 0]) by (vm_compute; reflexivity).
  assert (Hdom : ClockDomain parent_d Rising (SymId 0) [SymId 0; SymId 10]).
  { refine (conj Htop (conj _ (closedb_sound parent_d Rising [SymId 0; SymId 10] Hcl))).
    intro x.
    assert (Hiff : In x [SymId 0; SymId 10] <-> In x [SymId 10; SymId 0]) by (cbn; tauto).
    rewrite Hiff, <- Hset. exact (clockSet_domain parent_d Rising (SymId 0) Htop Hcl x). }
  refine (conj Hdom (conj _ (conj _ _))).
  - intros u Hu. cbn [demands] in Hu.
    destruct Hu as [<-|[]]. split; [reflexivity|].
    exact (ClockStep parent_d Rising (SymId 0) [SymId 0; SymId 10] (SymId 10) (SymId 0)
      ltac:(vm_compute; auto) (or_intror (or_introl eq_refl))
      (ClockRoot parent_d Rising (SymId 0) [SymId 0; SymId 10] Htop (or_introl eq_refl))).
  - apply (noUse_sound "ClockWrite"). vm_compute. reflexivity.
  - apply (noUse_sound "ClockData"). vm_compute. reflexivity.
Qed.

Definition child_rt : ConcreteCycleRuntime := {|
  concrete_design := child_d;
  concrete_static_valid := s6b_child_valid;
  concrete_clocks := [SymId 10];
  concrete_clock_domain := s6b_child_clocks;
  concrete_imports := emptyImports
|}.

#[local] Instance cInFormat : StructuredState bool :=
  {| decodeState := decodeBoolBit 11;
     encodeState := boolBitMap 11;
     decode_encode := decode_encode_boolBit 11 |}.

#[local] Instance cFlopFormat : StructuredState bool :=
  {| decodeState := decodeBoolBit 12;
     encodeState := boolBitMap 12;
     decode_encode := decode_encode_boolBit 12 |}.

Definition c_in_ports : list PortDescriptor :=
  [Build_PortDescriptor "c_d" bitLayout (SymId 11)].
Definition c_out_ports : list PortDescriptor :=
  [Build_PortDescriptor "c_y" bitLayout (SymId 13)].

Definition child_mtrs : MTrs := {|
  mtrs_inputs := c_in_ports;
  mtrs_outputs := c_out_ports;
  mtrs_func := fun i s =>
    match concreteMaskedCycleRun child_rt 4 2 i s with
    | Done r => r
    | _ => (emptyTree, emptyTree)
    end
|}.

Lemma child_update_preserves_state old upd :
  (old = boolBitMap 12 false \/ old = boolBitMap 12 true) ->
  (upd = emptyTree \/ upd = boolBitMap 12 false \/ upd = boolBitMap 12 true) ->
  trsT old upd = boolBitMap 12 false \/ trsT old upd = boolBitMap 12 true.
Proof.
  intros [ -> | -> ] [ -> | [ -> | -> ] ]; vm_compute; auto.
Qed.

Definition child_boundary : CheckedBoundary := {|
  checked_boundary := {|
    boundary_state := fun m => m = boolBitMap 12 false \/ m = boolBitMap 12 true;
    boundary_patch := fun u => u = emptyTree \/ u = boolBitMap 12 false \/ u = boolBitMap 12 true;
    boundary_preserves := child_update_preserves_state
  |};
  check_state := fun m => flat_hmap_eqb m (boolBitMap 12 false) || flat_hmap_eqb m (boolBitMap 12 true);
  check_state_sound := fun m H =>
    match orb_prop _ _ H with
    | or_introl E => or_introl (flat_hmap_eqb_eq _ _ E)
    | or_intror E => or_intror (flat_hmap_eqb_eq _ _ E)
    end
|}.

Definition child_import : CycleImport := {|
  imported_mtrs := child_mtrs;
  imported_state := child_boundary
|}.

Definition parent_imports : CycleImports :=
  fun j => if instance_id_eq_dec j (InstId 1) then Some child_import else None.

Definition parent_rt : ConcreteCycleRuntime := {|
  concrete_design := parent_d;
  concrete_static_valid := s6b_parent_valid;
  concrete_clocks := [SymId 0; SymId 10];
  concrete_clock_domain := s6b_parent_clocks;
  concrete_imports := parent_imports
|}.

Definition child_impl : Implementation := {|
  sub_rt := child_rt;
  sub_rounds := 4;
  sub_height := 2;
  input_type := bool;
  state_type := bool;
  input_format := cInFormat;
  state_format := cFlopFormat;
  pre_child := defaultPre;
  renaming := identityRenaming;
  local_inputs := c_in_ports;
  local_outputs := c_out_ports
|}.

Definition s6b_spec : Architecture := fun _ => child_impl.

Lemma s6b_interfaces : Interfaces parent_rt.
Proof.
  intros j c Hj. unfold parent_rt, parent_imports in Hj. cbn [concrete_imports] in Hj.
  destruct (instance_id_eq_dec j (InstId 1)) as [->|]; [|discriminate].
  injection Hj as <-. vm_compute. reflexivity.
Qed.

Lemma s6b_table_iso : SubTables.TableIso child_d parent_d identityRenaming (InstId 1).
Proof.
  apply (SubTables.checkTableIso_sound child_d parent_d identityRenaming 2 (InstId 1)).
  vm_compute. reflexivity.
Qed.

Lemma s6b_boundary_ports :
  BoundaryPorts (Standalone child_rt) parent_d [SymId 0; SymId 10] (InstId 1)
    c_in_ports c_out_ports c_in_ports c_out_ports.
Proof.
  constructor.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - vm_compute. reflexivity.
  - split; [constructor; [intro H; inversion H | constructor]|].
    split; [constructor; [intro H; inversion H | constructor]|].
    intros nm l; split; auto.
  - split; [constructor; [intro H; inversion H | constructor]|].
    split; [constructor; [intro H; inversion H | constructor]|].
    intros nm l; split; auto.
Qed.

Lemma s6b_certified_cut : CertifiedCut parent_rt s6b_spec.
Proof.
  split; [exact s6b_interfaces|].
  intros j c Hj. unfold parent_rt, parent_imports in Hj. cbn [concrete_imports] in Hj.
  destruct (instance_id_eq_dec j (InstId 1)) as [->|]; [|discriminate].
  injection Hj as <-.
  split.
  - intros i s [b [q [Hb [Hq _]]]].
    apply decodeBoolBit_eq in Hb. apply decodeBoolBit_eq in Hq. subst i s.
    destruct b, q; cbn [child_mtrs mtrs_func]; vm_compute; reflexivity.
  - apply (imported_correspondence child_rt parent_d [SymId 0; SymId 10] (InstId 1)
      identityRenaming (childDomain child_impl) c_in_ports c_out_ports c_in_ports c_out_ports 4 2).
    + split; [reflexivity | exact s6b_table_iso].
    + exact s6b_boundary_ports.
    + intros i s [b [q [Hb [Hq _]]]].
      apply decodeBoolBit_eq in Hb. apply decodeBoolBit_eq in Hq. subst i s.
      exists (boolBitMap 12 b), (boolBitMap 13 q), (boolBitMap 12 b), (boolBitMap 13 q).
      split; [destruct b, q; vm_compute; reflexivity|].
      split.
      { assert (Hfs : exists t, flatSettleAt parent_d [SymId 0; SymId 10] (InstId 1) 4%nat 2%nat (boolBitMap 11 b) (boolBitMap 12 q) = Done t)
          by (destruct b, q; eexists; vm_compute; reflexivity).
        destruct Hfs as [t Ht].
        exists 4%nat, 2%nat, t, c_out_ports.
        split; [exact Ht|].
        split; [vm_compute; reflexivity|].
        destruct b, q; vm_compute in Ht; injection Ht as <-; split; vm_compute; reflexivity. }
      split.
      * apply same_port_values.
        split; [constructor; [intro H; inversion H | constructor]|].
        split; [constructor; [intro H; inversion H | constructor]|].
        intros nm l; tauto.
      * destruct b, q; vm_compute; reflexivity.
Qed.

(* Concrete 2-cycle hierarchy trace: d = [1; 0], starting at c_q = 0 *)
Definition p_in (b : bool) : InputsState := boolBitMap 1 b.
Definition p_out (b : bool) : OutputsState := boolBitMap 2 b.
Definition p_state (q : bool) : FlopsState := Node (PositiveMap.empty Value) (PositiveMap.add (instanceKey (InstId 1)) (boolBitMap 12 q) (PositiveMap.empty HMap)).
Definition p_upd (q : bool) : FlopsUpdate := Node (PositiveMap.empty Value) (PositiveMap.add (instanceKey (InstId 1)) (boolBitMap 12 q) (PositiveMap.empty HMap)).
Definition p_ports_out : list PortDescriptor := [Build_PortDescriptor "y" bitLayout (SymId 2)].

Example s6b_parent_outputs : concreteOutputs parent_rt = Done p_ports_out.
Proof. vm_compute. reflexivity. Qed.

Lemma s6b_parent_iso q : ParentIso parent_rt s6b_spec (p_state q) (p_state q).
Proof.
  split.
  - split.
    + eapply FitsInline; [reflexivity | reflexivity | | |].
      * intros k v Lk. destruct k; cbn [lookup enter own p_state variables locals] in Lk;
          rewrite PositiveMap.gempty in Lk; discriminate.
      * intro j. cbn [selected_children p_state child].
        split.
        -- intros [<-|[]]. exists (boolBitMap 12 q). apply PositiveMap.gss.
        -- intros [t Ht]. destruct (instance_id_eq_dec j (InstId 1)) as [->|N]; [now left|].
           rewrite PositiveMap.gso in Ht by (intro E; apply N; apply (f_equal instanceOfKey) in E; rewrite !instanceOfKey_instanceKey in E; exact E).
           rewrite PositiveMap.gempty in Ht. discriminate.
      * intros j t Ht. cbn [p_state child] in Ht. destruct (instance_id_eq_dec j (InstId 1)) as [->|N].
        -- rewrite PositiveMap.gss in Ht. injection Ht as <-.
           apply (FitsOpaque parent_d (rtStates parent_rt) (InstId 1) (boolBitMap 12 q) (checked_boundary child_boundary));
             [vm_compute; reflexivity | destruct q; [right | left]; reflexivity].
        -- rewrite PositiveMap.gso in Ht by (intro E; apply N; apply (f_equal instanceOfKey) in E; rewrite !instanceOfKey_instanceKey in E; exact E).
           rewrite PositiveMap.gempty in Ht. discriminate.
    + eapply PatchFits.FlopsInline; [reflexivity | |].
      * intros k v Fk. cbn [p_state variables] in Fk. rewrite PositiveMap.gempty in Fk. discriminate.
      * intros j t Ht. cbn [p_state child] in Ht. destruct (instance_id_eq_dec j (InstId 1)) as [->|N].
        -- rewrite PositiveMap.gss in Ht. injection Ht as <-.
           split; [eexists; split; [reflexivity | now left]|].
           apply (PatchFits.FlopsOpaque parent_d (rtStates parent_rt) (InstId 1) (boolBitMap 12 q) (checked_boundary child_boundary));
             [vm_compute; reflexivity | destruct q; [right | left]; reflexivity].
        -- rewrite PositiveMap.gso in Ht by (intro E; apply N; apply (f_equal instanceOfKey) in E; rewrite !instanceOfKey_instanceKey in E; exact E).
           rewrite PositiveMap.gempty in Ht. discriminate.
  - split.
    + apply checkMaskedNativeState_sound. destruct q; vm_compute; reflexivity.
    + eapply CutInline; [reflexivity | reflexivity | reflexivity|].
      intros k [<-|[]]. exists (boolBitMap 12 q), (boolBitMap 12 q).
      split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
      apply CutOpaque; [vm_compute; reflexivity|].
      split; [split; [reflexivity | exact s6b_table_iso] | destruct q; vm_compute; reflexivity].
Qed.

Lemma s6b_causal_cut b q : CausalCut parent_rt s6b_spec (p_in b) (p_state q) (p_state q).
Proof.
  assert (Hms_box : exists gated, maskedSettle parent_d [SymId 0; SymId 10] parent_imports 4 2 (p_in b) (p_state q) = Done gated)
    by (destruct b, q; eexists; vm_compute; reflexivity).
  destruct Hms_box as [gated Hgated].
  assert (Hms_flat : exists flat0, maskedSettle parent_d [SymId 0; SymId 10] (fun _ => None) 4 2 (p_in b) (p_state q) = Done flat0)
    by (destruct b, q; eexists; vm_compute; reflexivity).
  destruct Hms_flat as [flat0 Hflat0].
  exists 4%nat, 2%nat, gated.
  split; [exact Hgated|].
  split.
  - intros j res u Hext ->.
    unfold externalUpdate, parent_imports in Hext.
    destruct (instance_id_eq_dec j (InstId 1)) as [->|N].
    + exists (checked_boundary child_boundary). split; [vm_compute; reflexivity|].
      destruct b, q; vm_compute in Hgated; injection Hgated as <-;
        vm_compute in Hext; injection Hext as <-;
        cbn [boundary_patch checked_boundary child_boundary];
        [right; right | right; right | right; left | right; left]; vm_compute; reflexivity.
    + unfold importedComb, concrete_imports, parent_rt, parent_imports in Hext.
      destruct (instance_id_eq_dec j (InstId 1)); [contradiction | discriminate].
  - split; [vm_compute; reflexivity|].
    intros nf hf flat Hflat.
    assert (Hfeq : flat = flat0).
    { destruct (Nat.le_ge_cases hf 2%nat) as [Hle | Hge].
      - eapply (FlatAt_unique parent_d [SymId 0; SymId 10] (InstId 0) nf 4%nat 2%nat);
          unfold flatSettleAt; replace (projectRoot parent_d (InstId 0)) with parent_d by (vm_compute; reflexivity).
        + exact (maskedSettle_height _ _ _ _ hf 2%nat _ _ _ Hle Hflat).
        + exact Hflat0.
      - eapply (FlatAt_unique parent_d [SymId 0; SymId 10] (InstId 0) nf 4%nat hf);
          unfold flatSettleAt; replace (projectRoot parent_d (InstId 0)) with parent_d by (vm_compute; reflexivity).
        + exact Hflat.
        + exact (maskedSettle_height _ _ _ _ 2%nat hf _ _ _ Hge Hflat0). }
    subst flat.
    eapply frame_open_obs; [reflexivity | reflexivity | reflexivity | | |].
    + intro ports. unfold extractPartialOutputs.
      f_equal. f_equal.
      destruct b, q; vm_compute in Hgated; injection Hgated as <-;
        vm_compute in Hflat0; injection Hflat0 as <-; vm_compute; reflexivity.
    + intros u Hu.
      destruct b, q; vm_compute in Hgated; injection Hgated as <-;
        vm_compute in Hflat0; injection Hflat0 as <-;
        unfold edgeLocal, edgeLocalWith in Hu |- *;
        replace (localEdges parent_d (InstId 0)) with (@nil Process) in Hu |- * by (vm_compute; reflexivity);
        cbn [map aggregate] in Hu |- *;
        vm_compute in Hu; injection Hu as <-; vm_compute; reflexivity.
    + intros k [<-|[]].
      assert (Hgc : exists xg, partialChild gated (InstId 1) = Done xg)
        by (destruct b, q; vm_compute in Hgated; injection Hgated as <-; eexists; vm_compute; reflexivity).
      assert (Hfc : exists xf, partialChild flat0 (InstId 1) = Done xf)
        by (destruct b, q; vm_compute in Hflat0; injection Hflat0 as <-; eexists; vm_compute; reflexivity).
      destruct Hgc as [xg Hxg]. destruct Hfc as [xf Hxf].
      exists (boolBitMap 12 q), (boolBitMap 12 q), xg, xf.
      split; [vm_compute; reflexivity|]. split; [vm_compute; reflexivity|].
      split; [exact Hxg|]. split; [exact Hxf|].
      apply frame_cut; [vm_compute; reflexivity|].
      exists child_import, (boolBitMap 11 b).
      split; [reflexivity|].
      split; [destruct b, q; vm_compute in Hgated; injection Hgated as <-; vm_compute in Hxg; injection Hxg as <-; vm_compute; reflexivity|].
      split; [exists b, q; exact (conj (decode_encode_boolBit 11 b) (conj (decode_encode_boolBit 12 q) I))|].
      split; [split; [split; [reflexivity | exact s6b_table_iso] | destruct q; vm_compute; reflexivity]|].
      split; [apply same_port_values; split; [constructor; [intro H; inversion H | constructor]|];
              split; [constructor; [intro H; inversion H | constructor]|]; intros; tauto|].
      split; [destruct b, q; vm_compute in Hgated; injection Hgated as <-; vm_compute; reflexivity|].
      intros n0 k0 u0 Hedge.
      assert (Huc : u0 = boolBitMap 12 b).
      { change (concrete_design parent_rt) with parent_d in Hedge.
        destruct n0 as [|n1]; [cbn [edgeTree] in Hedge; discriminate|].
        assert (Hbase : edgeTree parent_d (fun _ => None) (S n1) 2%nat (InstId 1) xf = Done (boolBitMap 12 b)).
        { destruct b, q; vm_compute in Hflat0; injection Hflat0 as <-;
            vm_compute in Hxf; injection Hxf as <-;
            cbn [edgeTree]; vm_compute; reflexivity. }
        destruct (Nat.le_ge_cases k0 2%nat) as [Hle | Hge].
        - pose proof (edgeTree_height parent_d (fun _ => None) (fun _ => None) (S n1) k0 2%nat (InstId 1) xf u0 Hle ltac:(intro; exact I) Hedge) as Hl.
          rewrite Hbase in Hl. injection Hl as <-. reflexivity.
        - pose proof (edgeTree_height parent_d (fun _ => None) (fun _ => None) (S n1) 2%nat k0 (InstId 1) xf (boolBitMap 12 b) Hge ltac:(intro; exact I) Hbase) as Hr.
          rewrite Hedge in Hr. injection Hr as <-. reflexivity. }
      subst u0.
      assert (Hfs : exists t, flatSettleAt parent_d [SymId 0; SymId 10] (InstId 1) 4%nat 2%nat (boolBitMap 11 b) (boolBitMap 12 q) = Done t)
        by (destruct b, q; eexists; vm_compute; reflexivity).
      destruct Hfs as [t Ht].
      exists (boolBitMap 13 q), 4%nat, 2%nat, t, c_out_ports.
      split; [exact Ht|]. split; [vm_compute; reflexivity|].
      destruct b, q; vm_compute in Ht; injection Ht as <-; split; vm_compute; reflexivity.
Qed.

Theorem s6b_blackbox_single_cycle :
  exists v h0,
    MaskedDesignCycle parent_rt (p_in true) (p_state false) v (p_out false) /\
    ParentIso parent_rt s6b_spec (trsT (p_state false) v) (trsT (p_state false) (p_upd true)) /\
    forall h, (h0 <= h)%nat ->
      forall s_prev,
        EventStateFit parent_d s_prev ->
        AllDeclaredPresent parent_d s_prev ->
        FlopsMatch parent_d s_prev (p_state false) ->
        AllCombConsistent parent_d [SymId 0; SymId 10] h s_prev ->
        exists s_mid,
          TrsI parent_d [SymId 0; SymId 10] h (p_in true) s_prev s_mid /\
          extractOutputs p_ports_out s_mid = Done (p_out false) /\
          FlopsMatch parent_d s_mid (p_state false).
Proof.
  assert (Hflat : MaskedDesignCycle (inlineVersion parent_rt) (p_in true) (p_state false) (p_upd true) (p_out false))
    by (exists 4%nat, 2%nat; vm_compute; reflexivity).
  destruct (blackbox_step_event_equivalence parent_rt s6b_spec (p_in true) (p_state false) (p_state false)
    (p_upd true) (p_out false) p_ports_out s6b_certified_cut (s6b_parent_iso false)
    (s6b_causal_cut true false) s6b_parent_outputs Hflat)
    as [v [h0 [Hbox [HnextIso Hstep]]]].
  exists v, h0. split; [exact Hbox|]. split; [exact HnextIso|].
  intros h Hle s_prev FitP DeclP FmP ConsP.
  destruct (Hstep h Hle s_prev FitP DeclP FmP ConsP)
    as [[s_mid (Hi & _ & _ & Ho & _ & FmM & _)] _].
  exists s_mid. exact (conj Hi (conj Ho FmM)).
Qed.

Definition s6b_trace : list (InputsState * OutputsState) :=
  [(p_in true, p_out false); (p_in false, p_out true)].

Definition s6b_rows : list (InputsState * OutputsState * OutputsState) :=
  [(p_in true, p_out false, p_out false);
   (p_in false, p_out true, p_out true)].

Lemma s6b_trace_checks :
  TraceChecks parent_rt s6b_spec (p_state false) (p_state false)
    s6b_rows (p_state false) (p_state false).
Proof.
  assert (Hstep1_flat : MaskedDesignCycle (inlineVersion parent_rt) (p_in true) (p_state false) (p_upd true) (p_out false))
    by (exists 4%nat, 2%nat; vm_compute; reflexivity).
  assert (Hstep2_flat : MaskedDesignCycle (inlineVersion parent_rt) (p_in false) (p_state true) (p_upd false) (p_out true))
    by (exists 4%nat, 2%nat; vm_compute; reflexivity).
  assert (Hstep1_box : MaskedDesignCycle parent_rt (p_in true) (p_state false) (p_upd true) (p_out false))
    by (exists 4%nat, 2%nat; vm_compute; reflexivity).
  assert (Hstep2_box : MaskedDesignCycle parent_rt (p_in false) (p_state true) (p_upd false) (p_out true))
    by (exists 4%nat, 2%nat; vm_compute; reflexivity).
  unfold s6b_rows.
  eapply trace_step; [exact (s6b_causal_cut true false) | exact Hstep1_box | exact Hstep1_flat |].
  replace (trsT (p_state false) (p_upd true)) with (p_state true) by (vm_compute; reflexivity).
  eapply trace_step; [exact (s6b_causal_cut false true) | exact Hstep2_box | exact Hstep2_flat |].
  replace (trsT (p_state true) (p_upd false)) with (p_state false) by (vm_compute; reflexivity).
  apply trace_nil.
Qed.

Theorem s6b_blackbox_trace_checks_equiv :
  Forall (fun row => snd (fst row) = snd row) s6b_rows /\
  ParentIso parent_rt s6b_spec (p_state false) (p_state false) /\
  exists h0, forall h, (h0 <= h)%nat ->
    (forall s_init trace' s_end,
       TrsInit parent_d [SymId 0; SymId 10] h (p_state false) s_init ->
       EventTrace parent_d [SymId 0; SymId 10] h p_ports_out s_init trace' s_end ->
       map fst trace' = map fst s6b_trace ->
       trace' = s6b_trace /\
       EventStateFit parent_d s_end /\
       AllDeclaredPresent parent_d s_end /\
       AllCombConsistent parent_d [SymId 0; SymId 10] h s_end /\
       FlopsMatch parent_d s_end (p_state false)) /\
    (exists s_init s_end,
       TrsInit parent_d [SymId 0; SymId 10] h (p_state false) s_init /\
       EventTrace parent_d [SymId 0; SymId 10] h p_ports_out s_init s6b_trace s_end /\
       EventStateFit parent_d s_end /\
       AllDeclaredPresent parent_d s_end /\
       AllCombConsistent parent_d [SymId 0; SymId 10] h s_end /\
       FlopsMatch parent_d s_end (p_state false)).
Proof.
  assert (Hstep1_flat : MaskedDesignCycle (inlineVersion parent_rt) (p_in true) (p_state false) (p_upd true) (p_out false))
    by (exists 4%nat, 2%nat; vm_compute; reflexivity).
  assert (Hstep2_flat : MaskedDesignCycle (inlineVersion parent_rt) (p_in false) (p_state true) (p_upd false) (p_out true))
    by (exists 4%nat, 2%nat; vm_compute; reflexivity).
  destruct (blackbox_trace_event_equiv parent_rt s6b_spec p_ports_out
    (p_state false) (p_state false) s6b_rows (p_state false) (p_state false)
    s6b_certified_cut (s6b_parent_iso false) s6b_parent_outputs s6b_trace_checks)
    as [Hrows [Hiso [h0 Hev]]].
  split; [exact Hrows | split; [exact Hiso|]].
  exists (Nat.max h0 2%nat). intros h Hle.
  destruct (Hev h ltac:(lia)) as [Hconf Hex].
  split.
  - exact (Hconf ltac:(vm_compute; reflexivity)).
  - assert (Hdrain : ActiveDrainsAfterBlockers parent_d [SymId 0; SymId 10] h).
    { apply activeDrains_of_no_blocking_writes. apply all_blockers_nil_of_edgeRows.
      intros id p Hin. cbn [edgeRows parent_d filter process_table c_ff mkProc snd] in Hin.
      destruct Hin as [Heq|[]]. injection Heq as <- <-. vm_compute. reflexivity. }
    assert (Hpost0 : PostNbaSettled parent_d [SymId 0; SymId 10] h (zeroInputs parent_d [SymId 0; SymId 10]) (p_state false)).
    { exists 4%nat. eexists. apply (maskedSettle_height _ _ _ 4%nat 2%nat h); [lia | vm_compute; reflexivity]. }
    assert (Hpost : forall s i u o,
      CycleStepIn (inlineVersion parent_rt) (p_state false) s6b_trace s i u o ->
      PostNbaSettled parent_d [SymId 0; SymId 10] h i (trsT s u)).
    { intros s i u o Hcsi.
      inversion Hcsi as [? ? ? ? ? Hmd | ? ? ? u0 ? ? ? ? ? Hmd Htail]; subst.
      - destruct (MaskedDesignCycle_deterministic _ _ _ _ _ _ _ Hmd Hstep1_flat) as [-> _].
        exists 4%nat. eexists. apply (maskedSettle_height _ _ _ 4%nat 2%nat h); [lia | vm_compute; reflexivity].
      - destruct (MaskedDesignCycle_deterministic _ _ _ _ _ _ _ Hmd Hstep1_flat) as [-> _].
        replace (trsT (p_state false) (p_upd true)) with (p_state true) in Htail by (vm_compute; reflexivity).
        inversion Htail as [? ? ? ? ? Hmd2 | ? ? ? ? ? ? ? ? ? _ Hnil]; [subst | inversion Hnil].
        destruct (MaskedDesignCycle_deterministic _ _ _ _ _ _ _ Hmd2 Hstep2_flat) as [-> _].
        exists 4%nat. eexists. apply (maskedSettle_height _ _ _ 4%nat 2%nat h); [lia | vm_compute; reflexivity]. }
    exact (Hex Hdrain Hpost0 Hpost).
Qed.

Theorem s6b_blackbox_multi_cycle_trace :
  exists final h0,
    Cycles parent_rt (p_state false) s6b_trace final /\
    ParentIso parent_rt s6b_spec final (p_state false) /\
    forall h, (h0 <= h)%nat ->
      (forall s_init trace' s_end,
         TrsInit parent_d [SymId 0; SymId 10] h (p_state false) s_init ->
         EventTrace parent_d [SymId 0; SymId 10] h p_ports_out s_init trace' s_end ->
         map fst trace' = map fst s6b_trace ->
         trace' = s6b_trace /\
         EventStateFit parent_d s_end /\
         AllDeclaredPresent parent_d s_end /\
         AllCombConsistent parent_d [SymId 0; SymId 10] h s_end /\
         FlopsMatch parent_d s_end (p_state false)) /\
      (exists s_init s_end,
         TrsInit parent_d [SymId 0; SymId 10] h (p_state false) s_init /\
         EventTrace parent_d [SymId 0; SymId 10] h p_ports_out s_init s6b_trace s_end /\
         EventStateFit parent_d s_end /\
         AllDeclaredPresent parent_d s_end /\
         AllCombConsistent parent_d [SymId 0; SymId 10] h s_end /\
         FlopsMatch parent_d s_end (p_state false)).
Proof.
  assert (Hstep1_flat : MaskedDesignCycle (inlineVersion parent_rt) (p_in true) (p_state false) (p_upd true) (p_out false))
    by (exists 4%nat, 2%nat; vm_compute; reflexivity).
  assert (Hstep2_flat : MaskedDesignCycle (inlineVersion parent_rt) (p_in false) (p_state true) (p_upd false) (p_out true))
    by (exists 4%nat, 2%nat; vm_compute; reflexivity).
  assert (Hstep1_box : MaskedDesignCycle parent_rt (p_in true) (p_state false) (p_upd true) (p_out false))
    by (exists 4%nat, 2%nat; vm_compute; reflexivity).
  assert (Hstep2_box : MaskedDesignCycle parent_rt (p_in false) (p_state true) (p_upd false) (p_out true))
    by (exists 4%nat, 2%nat; vm_compute; reflexivity).
  assert (Hcyc : Cycles (inlineVersion parent_rt) (p_state false) s6b_trace (p_state false)).
  { unfold s6b_trace.
    eapply cycles_cons; [exact Hstep1_flat|].
    replace (trsT (p_state false) (p_upd true)) with (p_state true) by (vm_compute; reflexivity).
    eapply cycles_cons; [exact Hstep2_flat|].
    replace (trsT (p_state true) (p_upd false)) with (p_state false) by (vm_compute; reflexivity).
    apply cycles_nil. }
  destruct (blackbox_cycle parent_rt s6b_spec (p_in true) (p_state false) (p_state false)
    (p_upd true) (p_out false) s6b_certified_cut (s6b_parent_iso false)
    (s6b_causal_cut true false) Hstep1_flat) as [v1 [Hv1 Hnext1]].
  destruct (MaskedDesignCycle_deterministic parent_rt _ _ _ _ _ _ Hv1 Hstep1_box) as [-> _].
  replace (trsT (p_state false) (p_upd true)) with (p_state true) in Hnext1 by (vm_compute; reflexivity).
  destruct (blackbox_cycle parent_rt s6b_spec (p_in false) (p_state true) (p_state true)
    (p_upd false) (p_out true) s6b_certified_cut Hnext1
    (s6b_causal_cut false true) Hstep2_flat) as [v2 [Hv2 Hnext2]].
  destruct (MaskedDesignCycle_deterministic parent_rt _ _ _ _ _ _ Hv2 Hstep2_box) as [-> _].
  replace (trsT (p_state true) (p_upd false)) with (p_state false) in Hnext2 by (vm_compute; reflexivity).
  assert (HboxCyc : Cycles parent_rt (p_state false) s6b_trace (p_state false)).
  { unfold s6b_trace.
    eapply cycles_cons; [exact Hv1|].
    replace (trsT (p_state false) (p_upd true)) with (p_state true) by (vm_compute; reflexivity).
    eapply cycles_cons; [exact Hv2|].
    replace (trsT (p_state true) (p_upd false)) with (p_state false) by (vm_compute; reflexivity).
    apply cycles_nil. }
  destruct (flat_cycles_event_trace_equiv parent_rt p_ports_out (p_state false) s6b_trace (p_state false)
    s6b_parent_outputs (proj1 (proj2 (s6b_parent_iso false))) Hcyc)
    as [h0 Hev].
  exists (p_state false), (Nat.max h0 2%nat). split; [exact HboxCyc|]. split; [exact Hnext2|].
  intros h Hle.
  destruct (Hev h ltac:(lia)) as [Hconf Hex].
  split; [exact (Hconf eq_refl)|].
  assert (Hdrain : ActiveDrainsAfterBlockers parent_d [SymId 0; SymId 10] h).
  { apply activeDrains_of_no_blocking_writes. apply all_blockers_nil_of_edgeRows.
    intros id p Hin. cbn [edgeRows parent_d filter process_table c_ff mkProc snd] in Hin.
    destruct Hin as [Heq|[]]. injection Heq as <- <-. vm_compute. reflexivity. }
  assert (Hpost0 : PostNbaSettled parent_d [SymId 0; SymId 10] h (zeroInputs parent_d [SymId 0; SymId 10]) (p_state false)).
  { exists 4%nat. eexists. apply (maskedSettle_height _ _ _ 4%nat 2%nat h); [lia | vm_compute; reflexivity]. }
  assert (Hpost : forall s i u o,
    CycleStepIn (inlineVersion parent_rt) (p_state false) s6b_trace s i u o ->
    PostNbaSettled parent_d [SymId 0; SymId 10] h i (trsT s u)).
  { intros s i u o Hcsi.
    inversion Hcsi as [? ? ? ? ? Hmd | ? ? ? u0 ? ? ? ? ? Hmd Htail]; subst.
    - destruct (MaskedDesignCycle_deterministic _ _ _ _ _ _ _ Hmd Hstep1_flat) as [-> _].
      exists 4%nat. eexists. apply (maskedSettle_height _ _ _ 4%nat 2%nat h); [lia | vm_compute; reflexivity].
    - destruct (MaskedDesignCycle_deterministic _ _ _ _ _ _ _ Hmd Hstep1_flat) as [-> _].
      replace (trsT (p_state false) (p_upd true)) with (p_state true) in Htail by (vm_compute; reflexivity).
      inversion Htail as [? ? ? ? ? Hmd2 | ? ? ? ? ? ? ? ? ? _ Hnil]; [subst | inversion Hnil].
      destruct (MaskedDesignCycle_deterministic _ _ _ _ _ _ _ Hmd2 Hstep2_flat) as [-> _].
      exists 4%nat. eexists. apply (maskedSettle_height _ _ _ 4%nat 2%nat h); [lia | vm_compute; reflexivity]. }
  exact (Hex Hdrain Hpost0 Hpost).
Qed.

End S6_BlackBoxAndCertifiedMTrs.

(* ========================================================================= *)
(* Scenario 7: One-Hot `unique case (sel)` (No `default`) — TrsInit Unsat    *)
(*             on `zeroInputs` vs. Non-Vacuous TrsInitAt + Certified MTrs    *)
(* ========================================================================= *)

Module S7_OneHotTrsInitAt.
Import EvHelpers.

(* Hardware:
   module top (input bit clk, input bit [1:0] sel, output bit y);
     bit q;
     always_ff @(posedge clk) q <= y;
     always_comb
       unique case (sel)
         2'b01: y = ~q;
         2'b10: y = q;
       endcase
   endmodule

   At sel = 2'b00 (zeroInputs), `unique case (sel)` has no matching arm and
   no `default`, so combinational evaluation returns `Unsafe` and `TrsInit`
   cannot reach quiescence. Parameterizing time-zero initialization with a
   valid one-hot input `i0` (sel = 2'b01) via `TrsInitAt` settles cleanly and
   supports full multi-cycle `certified_mtrs_event_trace_equiv_at`. *)

Definition syms : FiniteTable SymbolId Symbol :=
  [mkSym 0 0 "clk" bitT InputStorage;
   mkSym 0 1 "sel" vec2T InputStorage;
   mkSym 0 2 "q" bitT MutableVariable;
   mkSym 0 3 "y" bitT OutputStorage].

Definition ps : FiniteTable PortId PortDecl :=
  [mkPort 0 0 "clk" bitT PortInput;
   mkPort 0 1 "sel" vec2T PortInput;
   mkPort 0 3 "y" bitT PortOutput].

Definition proc_ff : ProcessId * Process :=
  mkEdge 0 0 (nba (dst1 2) (rd1 3)).

Definition proc_comb : ProcessId * Process :=
  mkComb 1
    (SCase (mkAnn 0) ExactCase Unique (rd2 1)
      (CACons (mkAnn 0) (Build_NonEmpty _ (ValueLabel (lit2 Bit1 Bit0)) [])
        (blk (dst1 3) (un1 UBitNot (rd1 2)))
        (CACons (mkAnn 0) (Build_NonEmpty _ (ValueLabel (lit2 Bit0 Bit1)) [])
          (blk (dst1 3) (rd1 2))
          CANil))).

Definition d : TypedDesign := singleDesign syms ps [proc_ff; proc_comb] [].
Definition clocks : list SymbolId := [SymId 0].
Definition h : nat := 3.
Definition n_rounds : nat := 4.

Example s7_check_ok : checkDesign d = Ok.
Proof. vm_compute. reflexivity. Qed.

Lemma s7_valid : StaticValid d.
Proof. apply checkDesign_sound. exact s7_check_ok. Qed.

Lemma s7_clocks : CycleClocks d clocks.
Proof.
  right. exists (SymId 0), Rising.
  assert (Htop : In (SymId 0) (topPins d)) by (vm_compute; auto).
  assert (Hcl : closedb d Rising [SymId 0] = true) by (vm_compute; reflexivity).
  assert (Hset : clockSet d Rising (SymId 0) = [SymId 0]) by (vm_compute; reflexivity).
  assert (Hdom : ClockDomain d Rising (SymId 0) [SymId 0]).
  { refine (conj Htop (conj _ (closedb_sound d Rising [SymId 0] Hcl))).
    intro x. rewrite <- Hset. exact (clockSet_domain d Rising (SymId 0) Htop Hcl x). }
  refine (conj Hdom (conj _ (conj _ _))).
  - intros u Hu. cbn [demands] in Hu.
    destruct Hu as [<-|[]]. split; [reflexivity|].
    apply ClockRoot; [exact Htop | now left].
  - apply (noUse_sound "ClockWrite"). vm_compute. reflexivity.
  - apply (noUse_sound "ClockData"). vm_compute. reflexivity.
Qed.

Definition rt : ConcreteCycleRuntime := {|
  concrete_design := d;
  concrete_static_valid := s7_valid;
  concrete_clocks := clocks;
  concrete_clock_domain := s7_clocks;
  concrete_imports := emptyImports
|}.

Definition ports_out : list PortDescriptor :=
  [Build_PortDescriptor "y" bitLayout (SymId 3)].

Example s7_outputs_eq : concreteOutputs rt = Done ports_out.
Proof. vm_compute. reflexivity. Qed.

Lemma s7_no_blockers : all_blockers d = [].
Proof.
  apply all_blockers_nil_of_edgeRows. intros id p Hin.
  cbn [edgeRows d singleDesign filter process_table edgeProcess snd] in Hin.
  destruct Hin as [Heq|[]]. injection Heq as <- <-. vm_compute. reflexivity.
Qed.

Inductive Sel2 := S00 | S01 | S10 | S11.

Definition sel2ToZ (w : Sel2) : Z :=
  match w with S00 => 0%Z | S01 => 1%Z | S10 => 2%Z | S11 => 3%Z end.

Definition sel2Map (sym : N) (w : Sel2) : HMap :=
  rootMap [(sym, v2 (sel2ToZ w))].

Definition decodeSel2 (sym : N) (m : HMap) : option Sel2 :=
  if flat_hmap_eqb m (sel2Map sym S00) then Some S00
  else if flat_hmap_eqb m (sel2Map sym S01) then Some S01
  else if flat_hmap_eqb m (sel2Map sym S10) then Some S10
  else if flat_hmap_eqb m (sel2Map sym S11) then Some S11
  else None.

Lemma decode_encode_sel2 sym w : decodeSel2 sym (sel2Map sym w) = Some w.
Proof.
  unfold decodeSel2, sel2Map, sel2ToZ, v2.
  destruct w;
    repeat (rewrite flat_hmap_eqb_root_single_refl ||
            rewrite flat_hmap_eqb_root_single_diff by (vm_compute; reflexivity));
    reflexivity.
Qed.

Lemma decodeSel2_eq sym m w : decodeSel2 sym m = Some w -> m = sel2Map sym w.
Proof.
  unfold decodeSel2.
  destruct (flat_hmap_eqb m (sel2Map sym S00)) eqn:E0;
    [intro H; injection H as <-; exact (flat_hmap_eqb_eq _ _ E0)|].
  destruct (flat_hmap_eqb m (sel2Map sym S01)) eqn:E1;
    [intro H; injection H as <-; exact (flat_hmap_eqb_eq _ _ E1)|].
  destruct (flat_hmap_eqb m (sel2Map sym S10)) eqn:E2;
    [intro H; injection H as <-; exact (flat_hmap_eqb_eq _ _ E2)|].
  destruct (flat_hmap_eqb m (sel2Map sym S11)) eqn:E3;
    [intro H; injection H as <-; exact (flat_hmap_eqb_eq _ _ E3) | discriminate].
Qed.

#[local] Instance s7InFormat : StructuredState Sel2 :=
  {| decodeState := decodeSel2 1;
     encodeState := sel2Map 1;
     decode_encode := decode_encode_sel2 1 |}.

#[local] Instance s7FlopFormat : StructuredState bool :=
  {| decodeState := decodeBoolBit 2;
     encodeState := boolBitMap 2;
     decode_encode := decode_encode_boolBit 2 |}.

Definition ohPre (w : Sel2) (_ : bool) : Prop := w = S01 \/ w = S10.

Definition q0 : FlopsState := boolBitMap 2 false.
Definition i0 : InputsState := sel2Map 1 S01.
Definition drv_comb : LocatedDriver := mkCombProcDriver (ProcId 1).

Lemma s7_q0_fit : PatchFits.FlopsFit d emptyEtrs (rootInstance d) q0.
Proof. apply checkMaskedNativeState_sound. vm_compute. reflexivity. Qed.

(* 1. `zeroInputs` (sel = 2'b00) triggers `Unsafe` and makes `TrsInit` unsatisfiable *)

Example s7_zeroInputs_eq : zeroInputs d clocks = sel2Map 1 S00.
Proof. vm_compute. reflexivity. Qed.

Example s7_enum_drivers :
  enumerateDrivers d clocks (fun _ => false) = [drv_comb].
Proof. vm_compute. reflexivity. Qed.

Example s7_zeroInputs_settle_unsafe :
  maskedSettle d clocks emptyImports n_rounds h (zeroInputs d clocks) q0 = Unsafe.
Proof. vm_compute. reflexivity. Qed.

Definition s0_zero : EventState :=
  match initEventState d q0 with
  | Done s => s
  | _ => emptyTree
  end.

Example s7_initEventState_eq : initEventState d q0 = Done s0_zero.
Proof. vm_compute. reflexivity. Qed.

Example s7_zeroInputs_driver_unsafe :
  runDriver d clocks emptyComb h drv_comb (fullOf s0_zero) = Unsafe.
Proof. vm_compute. reflexivity. Qed.

Theorem s7_trsInit_unsat :
  forall s_init, ~ TrsInit d clocks h q0 s_init.
Proof.
  intros s_init [s0 [c1 [Hinit [[Hsteps Hq] _]]]].
  rewrite s7_initEventState_eq in Hinit. injection Hinit as <-.
  rewrite s7_enum_drivers in Hsteps. cbn [map] in Hsteps.
  assert (Hsingle : forall (A : Type) (l1 l2 : list A) (x y : A),
    (l1 ++ x :: l2)%list = [y] -> l1 = [] /\ x = y /\ l2 = []).
  { intros A [|a r] l2 x y Heq; cbn [app] in Heq.
    - injection Heq as -> ->. auto.
    - injection Heq as _ Htl. destruct r; discriminate. }
  assert (Hinv : forall c_start c,
    ExecSteps d clocks h c_start c ->
    c_start = mkEventConfig s0_zero [EvComb drv_comb] [] [] ->
    c = mkEventConfig s0_zero [EvComb drv_comb] [] [] \/
    c = mkEventConfig s0_zero [] [] [drv_comb]).
  { intros c_start c Hst.
    induction Hst as [c0 | c_a c_b c_c _ IH Hstep] using execSteps_ind_right; intro Hstart; subst c_a || subst c0.
    - left. reflexivity.
    - destruct (IH eq_refl) as [-> | ->].
      + inversion Hstep; subst;
          match goal with
          | Heq : (?l1 ++ ?ev :: ?l2)%list = [EvComb drv_comb] |- _ =>
              destruct (Hsingle _ l1 l2 ev (EvComb drv_comb) Heq) as [-> [Hev ->]];
              try discriminate;
              injection Hev as ->;
              try (rewrite s7_zeroInputs_driver_unsafe in *; discriminate);
              right; reflexivity
          | Hne : [] <> [] |- _ => contradiction
          end.
      + exfalso. inversion Hstep; subst;
          match goal with
          | Heq : (?l1 ++ _ :: _)%list = [] |- _ => destruct l1; discriminate
          | Hne : [] <> [] |- _ => contradiction
          end. }
  destruct (Hinv _ c1 Hsteps eq_refl) as [-> | ->]; destruct Hq as [Ha [_ Hf]];
    cbn [cfg_active cfg_faults] in Ha, Hf; discriminate.
Qed.

(* 2. Valid one-hot `i0` (sel = 2'b01) settles and yields non-vacuous `TrsInitAt` *)

Lemma s7_initAt_settled :
  exists settled0,
    maskedSettle d clocks emptyImports n_rounds h i0 q0 = Done settled0.
Proof. eexists. vm_compute. reflexivity. Qed.

Theorem s7_trsInitAt_exists :
  exists s_init,
    TrsInitAt d clocks h i0 q0 s_init /\
    EventStateFit d s_init /\
    AllDeclaredPresent d s_init /\
    AllCombConsistent d clocks h s_init /\
    FlopsMatch d s_init q0 /\
    InputsMatch d clocks s_init i0.
Proof.
  destruct s7_initAt_settled as [settled0 Hms0].
  destruct (maskedSettle_unique_flags d clocks emptyImports n_rounds h i0 q0 settled0 Hms0)
    as [Huniq _].
  destruct (trsInitAt_exists d clocks h n_rounds i0 q0 settled0 s7_valid Huniq s7_q0_fit Hms0)
    as [s_init (Hi & Fit & Decl & _ & Cons & Fm & Im)].
  exists s_init. exact (conj Hi (conj Fit (conj Decl (conj Cons (conj Fm Im))))).
Qed.

(* 3. Certified MTrs under one-hot precondition `ohPre` + multi-cycle `_at` equivalence *)

Lemma s7_honest_imports :
  @HonestImports Sel2 bool s7InFormat s7FlopFormat ohPre rt h.
Proof.
  split; [reflexivity|].
  intros n i s settled _ _ j u Hext. discriminate.
Qed.

Lemma s7_concrete_sufficient :
  @ConcreteSufficient Sel2 bool s7InFormat s7FlopFormat ohPre rt n_rounds h.
Proof.
  intros i s [w [q [Hw [Hq Hpre]]]].
  apply decodeSel2_eq in Hw. apply decodeBoolBit_eq in Hq. subst i s.
  destruct Hpre as [-> | ->]; destruct q;
    split;
    try (apply checkMaskedNativeState_sound; vm_compute; reflexivity);
    (eexists; eexists; vm_compute; reflexivity).
Qed.

Definition s7_mtrs : MTrs :=
  match @concreteMTrs_rep_n Sel2 bool s7InFormat s7FlopFormat rt n_rounds h with
  | Done m => m
  | _ => {| mtrs_inputs := []; mtrs_outputs := []; mtrs_func := fun _ _ => (emptyTree, emptyTree) |}
  end.

Lemma s7_pack_eq :
  @concreteMTrs_rep_n Sel2 bool s7InFormat s7FlopFormat rt n_rounds h = Done s7_mtrs.
Proof.
  unfold s7_mtrs, concreteMTrs_rep_n.
  assert (Hi : exists ins, concreteInputs rt = Done ins)
    by (eexists; vm_compute; reflexivity).
  destruct Hi as [ins Hins]. rewrite Hins. cbn [next].
  rewrite s7_outputs_eq. cbn [next]. reflexivity.
Qed.

Theorem s7_certified_mtrs :
  @CycleMTrsOf Sel2 bool s7InFormat s7FlopFormat ohPre rt h s7_mtrs.
Proof.
  exact (concreteMTrs_rep_n_certified ohPre rt n_rounds h s7_mtrs
    s7_honest_imports s7_concrete_sufficient s7_pack_eq).
Qed.

Lemma s7_hold_closed :
  @HoldClosedPre Sel2 bool s7InFormat s7FlopFormat ohPre rt h.
Proof.
  intros n i r0 u o _ [w [q [Hw [Hq Hpre]]]] Hrun.
  apply decodeSel2_eq in Hw. apply decodeBoolBit_eq in Hq. subst i r0.
  assert (Hmdc : MaskedDesignCycle rt (sel2Map 1 w) (boolBitMap 2 q) u o)
    by (exists n, h; exact Hrun).
  destruct Hpre as [-> | ->]; destruct q.
  - assert (Href : MaskedDesignCycle rt (sel2Map 1 S01) (boolBitMap 2 true) (boolBitMap 2 false) (boolBitMap 3 false))
      by (exists n_rounds, h; vm_compute; reflexivity).
    destruct (MaskedDesignCycle_deterministic rt _ _ _ _ _ _ Hmdc Href) as [-> _].
    exists S01, false. repeat split; try (vm_compute; reflexivity); left; reflexivity.
  - assert (Href : MaskedDesignCycle rt (sel2Map 1 S01) (boolBitMap 2 false) (boolBitMap 2 true) (boolBitMap 3 true))
      by (exists n_rounds, h; vm_compute; reflexivity).
    destruct (MaskedDesignCycle_deterministic rt _ _ _ _ _ _ Hmdc Href) as [-> _].
    exists S01, true. repeat split; try (vm_compute; reflexivity); left; reflexivity.
  - assert (Href : MaskedDesignCycle rt (sel2Map 1 S10) (boolBitMap 2 true) (boolBitMap 2 true) (boolBitMap 3 true))
      by (exists n_rounds, h; vm_compute; reflexivity).
    destruct (MaskedDesignCycle_deterministic rt _ _ _ _ _ _ Hmdc Href) as [-> _].
    exists S10, true. repeat split; try (vm_compute; reflexivity); right; reflexivity.
  - assert (Href : MaskedDesignCycle rt (sel2Map 1 S10) (boolBitMap 2 false) (boolBitMap 2 false) (boolBitMap 3 false))
      by (exists n_rounds, h; vm_compute; reflexivity).
    destruct (MaskedDesignCycle_deterministic rt _ _ _ _ _ _ Hmdc Href) as [-> _].
    exists S10, false. repeat split; try (vm_compute; reflexivity); right; reflexivity.
Qed.

Definition s7_ins : list InputsState :=
  [sel2Map 1 S01; sel2Map 1 S10; sel2Map 1 S01].

Example s7_trace_values :
  runMTrsTrace s7_mtrs q0 s7_ins =
  ([(sel2Map 1 S01, boolBitMap 3 true);
    (sel2Map 1 S10, boolBitMap 3 true);
    (sel2Map 1 S01, boolBitMap 3 false)],
   boolBitMap 2 false).
Proof. vm_compute. reflexivity. Qed.

Lemma s7_ins_admissible :
  @InputsAdmissible Sel2 bool s7InFormat s7FlopFormat ohPre s7_mtrs q0 s7_ins.
Proof.
  unfold s7_ins.
  apply IA_cons; [exists S01, false; repeat split; try (vm_compute; reflexivity); left; reflexivity|].
  replace (trsT q0 (fst (mtrs_func s7_mtrs (sel2Map 1 S01) q0))) with (boolBitMap 2 true)
    by (vm_compute; reflexivity).
  apply IA_cons; [exists S10, true; repeat split; try (vm_compute; reflexivity); right; reflexivity|].
  replace (trsT (boolBitMap 2 true) (fst (mtrs_func s7_mtrs (sel2Map 1 S10) (boolBitMap 2 true))))
    with (boolBitMap 2 true) by (vm_compute; reflexivity).
  apply IA_cons; [exists S01, true; repeat split; try (vm_compute; reflexivity); left; reflexivity|].
  apply IA_nil.
Qed.

Theorem s7_certified_mtrs_event_trace_at :
  let ports := mtrs_outputs s7_mtrs in
  let trace := fst (runMTrsTrace s7_mtrs q0 s7_ins) in
  let r_end := snd (runMTrsTrace s7_mtrs q0 s7_ins) in
  forall h', (h <= h')%nat ->
    (forall s_init trace' s_end,
       TrsInitAt d clocks h' i0 q0 s_init ->
       EventTrace d clocks h' ports s_init trace' s_end ->
       map fst trace' = s7_ins ->
       trace' = trace /\
       EventStateFit d s_end /\
       AllDeclaredPresent d s_end /\
       AllCombConsistent d clocks h' s_end /\
       FlopsMatch d s_end r_end) /\
    (exists s_init s_end,
       TrsInitAt d clocks h' i0 q0 s_init /\
       EventTrace d clocks h' ports s_init trace s_end /\
       EventStateFit d s_end /\
       AllDeclaredPresent d s_end /\
       AllCombConsistent d clocks h' s_end /\
       FlopsMatch d s_end r_end).
Proof.
  intros ports trace r_end h' Hle.
  assert (Huniq : uniqueInputTargets d = true) by (vm_compute; reflexivity).
  assert (Hdrain : ActiveDrainsAfterBlockers d clocks h')
    by exact (activeDrains_of_no_blocking_writes d clocks h' s7_no_blockers).
  assert (Hdec0 : @Decodes Sel2 bool s7InFormat s7FlopFormat ohPre i0 q0)
    by (exists S01, false; repeat split; try (vm_compute; reflexivity); left; reflexivity).
  destruct (certified_mtrs_event_trace_equiv_at ohPre rt h s7_mtrs i0 q0 s7_ins
    eq_refl s7_certified_mtrs s7_q0_fit s7_ins_admissible h' Hle)
    as [Hconf Hex].
  split; [exact (Hconf Huniq) | exact (Hex s7_hold_closed Hdec0 Hdrain)].
Qed.

End S7_OneHotTrsInitAt.
