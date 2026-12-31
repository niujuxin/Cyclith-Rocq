From Stdlib Require Import List Bool NArith ZArith String FMapPositive Lia.
Require Export Cyclith.IR.IR.
Require Import Cyclith.Check.Core.Layout.
Require Import Cyclith.Check.Core.CoreWF.
Require Export Cyclith.Activation.Masked.Storage.
Require Export Cyclith.Activation.Masked.MonoLayout.
Require Export Cyclith.Activation.Masked.MonoResult.
Require Export Cyclith.Activation.Masked.LaneLaws.
Require Import Cyclith.Activation.Masked.Laws.
Require Import Cyclith.Activation.Masked.StorageLaws.
Require Import Cyclith.Activation.Proofs.Operands.
Require Import Cyclith.Activation.Proofs.StorageLaws.
Require Import Cyclith.Activation.Proofs.RegionLaws.
Require Import Cyclith.Activation.Proofs.InstanceState.
Require Export Cyclith.Runtime.Core.Initial.
Require Export Cyclith.Runtime.Core.Persistence.
Require Export Cyclith.Runtime.Core.PatchFits.
Require Export Cyclith.Runtime.Core.State.
Require Import Cyclith.Runtime.Trace.LayoutBounds.
Require Export Cyclith.Runtime.Comb.ConcreteCombBase.
Require Export Cyclith.Runtime.Comb.ExternalComb.
Require Export Cyclith.Runtime.Comb.Publication.
Require Export Cyclith.Runtime.Comb.DriverResult.
Require Export Cyclith.Runtime.Comb.DriverGrowth.
Require Export Cyclith.Runtime.Comb.Frame.
Require Import Cyclith.Runtime.Comb.SettlingBridge.
Require Export Cyclith.Runtime.Edge.EdgePhaseBase.
Require Export Cyclith.Runtime.Edge.EdgePhase.
Require Import Cyclith.Runtime.Edge.Output.
Require Export Cyclith.Runtime.Cycle.MTrsBase.
Require Import Cyclith.Runtime.Composition.FlatObsEquiv.
Import ListNotations.

(* ========================================================================= *)
(* 1. Core Event-Driven State Types and Defaults                             *)
(* ========================================================================= *)

Definition EventState := HMap.

Definition fullOf (s : EventState) : PartialHMap :=
  mkPartialHMap s emptyTree.

Definition emptyComb : CombExternals := fun _ => None.

Definition emptyImports : CycleImports := fun _ => None.

Definition emptyExternalUpdate : InstanceId -> option (Result FlopsUpdate) :=
  fun _ => None.

(* ========================================================================= *)
(* 2. Constructive Equality Decision for LocatedDriver                       *)
(* ========================================================================= *)

Definition option_eq_dec_local {A} (dec : forall x y : A, {x = y} + {x <> y})
    (a b : option A) : {a = b} + {a <> b}.
Proof. decide equality. Defined.

Definition StaticBit_eq_dec : forall a b : StaticBit, {a = b} + {a <> b}.
Proof. decide equality. Defined.

Fixpoint StaticValue_eq_dec (a b : StaticValue) {struct a} : {a = b} + {a <> b}.
Proof.
  destruct a as [ba | ea], b as [bb | eb]; try (right; discriminate).
  - destruct (list_eq_dec StaticBit_eq_dec ba bb) as [->|N];
      [left; reflexivity | right; congruence].
  - revert eb. induction ea as [|x xs IH]; intros [|y ys];
      try (left; reflexivity); try (right; discriminate).
    destruct (StaticValue_eq_dec x y) as [->|N].
    + destruct (IH ys) as [E|N];
        [left; injection E as ->; reflexivity | right; congruence].
    + right; congruence.
Defined.

Definition TypedConstant_eq_dec : forall a b : TypedConstant, {a = b} + {a <> b}.
Proof. decide equality; solve [apply StaticValue_eq_dec | apply type_id_eq_dec]. Defined.

Definition nonEmpty_eq_dec {A} (dec : forall x y : A, {x = y} + {x <> y})
    (a b : NonEmpty A) : {a = b} + {a <> b}.
Proof.
  destruct a as [ha ta], b as [hb tb].
  destruct (dec ha hb) as [->|N]; [|right; congruence].
  destruct (list_eq_dec dec ta tb) as [->|N]; [left; reflexivity | right; congruence].
Defined.

Definition SourceSpan_eq_dec : forall a b : SourceSpan, {a = b} + {a <> b}.
Proof.
  destruct a as [fa ba ea], b as [fb bb eb].
  destruct (file_id_eq_dec fa fb) as [->|N]; [|right; congruence].
  destruct (N.eq_dec ba bb) as [->|N]; [|right; congruence].
  destruct (N.eq_dec ea eb) as [->|N]; [left; reflexivity | right; congruence].
Defined.

Definition SourceAnchor_eq_dec : forall a b : SourceAnchor, {a = b} + {a <> b}.
Proof. decide equality; solve [apply SourceSpan_eq_dec | apply source_occurrence_id_eq_dec]. Defined.

Definition DerivedRole_eq_dec : forall a b : DerivedRole, {a = b} + {a <> b}.
Proof. decide equality. Defined.

Definition NoSourceKind_eq_dec : forall a b : NoSourceKind, {a = b} + {a <> b}.
Proof. decide equality; apply String.string_dec. Defined.

Definition Origin_eq_dec : forall a b : Origin, {a = b} + {a <> b}.
Proof.
  decide equality;
    solve [ apply NoSourceKind_eq_dec
          | apply (option_eq_dec_local instance_id_eq_dec)
          | apply (nonEmpty_eq_dec SourceAnchor_eq_dec)
          | apply DerivedRole_eq_dec
          | apply SourceAnchor_eq_dec ].
Defined.

Definition NodeAnn_eq_dec : forall a b : NodeAnn, {a = b} + {a <> b}.
Proof. decide equality; solve [apply Origin_eq_dec | apply occurrence_id_eq_dec]. Defined.

Definition ExprAnn_eq_dec : forall a b : ExprAnn, {a = b} + {a <> b}.
Proof. decide equality; solve [apply type_id_eq_dec | apply NodeAnn_eq_dec]. Defined.

Definition ConversionKind_eq_dec : forall a b : ConversionKind, {a = b} + {a <> b}.
Proof. decide equality. Defined.

Definition Conversion_eq_dec : forall a b : Conversion, {a = b} + {a <> b}.
Proof.
  decide equality;
    solve [ apply Origin_eq_dec
          | apply ConversionKind_eq_dec
          | apply type_id_eq_dec ].
Defined.

Definition UnaryOp_eq_dec : forall a b : UnaryOp, {a = b} + {a <> b}.
Proof. decide equality. Defined.

Definition BinaryOp_eq_dec : forall a b : BinaryOp, {a = b} + {a <> b}.
Proof. decide equality. Defined.

Definition BuiltinValueOp_eq_dec : forall a b : BuiltinValueOp, {a = b} + {a <> b}.
Proof. decide equality. Defined.

Definition PatternForm_eq_dec : forall a b : PatternForm, {a = b} + {a <> b}.
Proof. decide equality. Defined.

Definition AggregateSlot_eq_dec : forall a b : AggregateSlot, {a = b} + {a <> b}.
Proof. decide equality; solve [apply Z.eq_dec | apply field_id_eq_dec]. Defined.

Definition AggregatePlacement_eq_dec : forall a b : AggregatePlacement, {a = b} + {a <> b}.
Proof. decide equality; solve [apply (list_eq_dec AggregateSlot_eq_dec) | apply type_id_eq_dec]. Defined.

Definition DeclRange_eq_dec : forall a b : DeclRange, {a = b} + {a <> b}.
Proof. decide equality; apply Z.eq_dec. Defined.

Definition Edge_eq_dec : forall a b : Edge, {a = b} + {a <> b}.
Proof. decide equality. Defined.

Definition OpenReason_eq_dec : forall a b : OpenReason, {a = b} + {a <> b}.
Proof. decide equality. Defined.

Fixpoint Expr_eq_dec (a b : Expr) {struct a} : {a = b} + {a <> b}
with ExprSeq_eq_dec (a b : ExprSeq) {struct a} : {a = b} + {a <> b}
with Selection_eq_dec (a b : Selection) {struct a} : {a = b} + {a <> b}.
Proof.
  - destruct a as [a1 c1 | a1 s1 | a1 cv1 e1 | a1 op1 e1 | a1 op1 l1 r1
                  | a1 c1 t1 f1 | a1 es1 | a1 n1 e1 | a1 b1 sel1
                  | a1 b1 fl1 | a1 fn1 args1 | a1 op1 e1 | a1 pf1 pl1 es1],
             b as [a2 c2 | a2 s2 | a2 cv2 e2 | a2 op2 e2 | a2 op2 l2 r2
                  | a2 c2 t2 f2 | a2 es2 | a2 n2 e2 | a2 b2 sel2
                  | a2 b2 fl2 | a2 fn2 args2 | a2 op2 e2 | a2 pf2 pl2 es2];
      try (right; discriminate).
    + destruct (ExprAnn_eq_dec a1 a2) as [->|N]; [|right; congruence].
      destruct (TypedConstant_eq_dec c1 c2) as [->|N];
        [left; reflexivity | right; congruence].
    + destruct (ExprAnn_eq_dec a1 a2) as [->|N]; [|right; congruence].
      destruct (symbol_id_eq_dec s1 s2) as [->|N];
        [left; reflexivity | right; congruence].
    + destruct (ExprAnn_eq_dec a1 a2) as [->|N]; [|right; congruence].
      destruct (Conversion_eq_dec cv1 cv2) as [->|N]; [|right; congruence].
      destruct (Expr_eq_dec e1 e2) as [->|N];
        [left; reflexivity | right; congruence].
    + destruct (ExprAnn_eq_dec a1 a2) as [->|N]; [|right; congruence].
      destruct (UnaryOp_eq_dec op1 op2) as [->|N]; [|right; congruence].
      destruct (Expr_eq_dec e1 e2) as [->|N];
        [left; reflexivity | right; congruence].
    + destruct (ExprAnn_eq_dec a1 a2) as [->|N]; [|right; congruence].
      destruct (BinaryOp_eq_dec op1 op2) as [->|N]; [|right; congruence].
      destruct (Expr_eq_dec l1 l2) as [->|N]; [|right; congruence].
      destruct (Expr_eq_dec r1 r2) as [->|N];
        [left; reflexivity | right; congruence].
    + destruct (ExprAnn_eq_dec a1 a2) as [->|N]; [|right; congruence].
      destruct (Expr_eq_dec c1 c2) as [->|N]; [|right; congruence].
      destruct (Expr_eq_dec t1 t2) as [->|N]; [|right; congruence].
      destruct (Expr_eq_dec f1 f2) as [->|N];
        [left; reflexivity | right; congruence].
    + destruct (ExprAnn_eq_dec a1 a2) as [->|N]; [|right; congruence].
      destruct (ExprSeq_eq_dec es1 es2) as [->|N];
        [left; reflexivity | right; congruence].
    + destruct (ExprAnn_eq_dec a1 a2) as [->|N]; [|right; congruence].
      destruct (N.eq_dec n1 n2) as [->|N]; [|right; congruence].
      destruct (Expr_eq_dec e1 e2) as [->|N];
        [left; reflexivity | right; congruence].
    + destruct (ExprAnn_eq_dec a1 a2) as [->|N]; [|right; congruence].
      destruct (Expr_eq_dec b1 b2) as [->|N]; [|right; congruence].
      destruct (Selection_eq_dec sel1 sel2) as [->|N];
        [left; reflexivity | right; congruence].
    + destruct (ExprAnn_eq_dec a1 a2) as [->|N]; [|right; congruence].
      destruct (Expr_eq_dec b1 b2) as [->|N]; [|right; congruence].
      destruct (field_id_eq_dec fl1 fl2) as [->|N];
        [left; reflexivity | right; congruence].
    + destruct (ExprAnn_eq_dec a1 a2) as [->|N]; [|right; congruence].
      destruct (function_id_eq_dec fn1 fn2) as [->|N]; [|right; congruence].
      destruct (ExprSeq_eq_dec args1 args2) as [->|N];
        [left; reflexivity | right; congruence].
    + destruct (ExprAnn_eq_dec a1 a2) as [->|N]; [|right; congruence].
      destruct (BuiltinValueOp_eq_dec op1 op2) as [->|N]; [|right; congruence].
      destruct (Expr_eq_dec e1 e2) as [->|N];
        [left; reflexivity | right; congruence].
    + destruct (ExprAnn_eq_dec a1 a2) as [->|N]; [|right; congruence].
      destruct (PatternForm_eq_dec pf1 pf2) as [->|N]; [|right; congruence].
      destruct (AggregatePlacement_eq_dec pl1 pl2) as [->|N]; [|right; congruence].
      destruct (ExprSeq_eq_dec es1 es2) as [->|N];
        [left; reflexivity | right; congruence].
  - destruct a as [|h1 t1], b as [|h2 t2]; try (right; discriminate).
    + left; reflexivity.
    + destruct (Expr_eq_dec h1 h2) as [->|N]; [|right; congruence].
      destruct (ExprSeq_eq_dec t1 t2) as [->|N];
        [left; reflexivity | right; congruence].
  - destruct a as [i1 | r1 | b1 w1 | b1 w1], b as [i2 | r2 | b2 w2 | b2 w2];
      try (right; discriminate).
    + destruct (Expr_eq_dec i1 i2) as [->|N];
        [left; reflexivity | right; congruence].
    + destruct (DeclRange_eq_dec r1 r2) as [->|N];
        [left; reflexivity | right; congruence].
    + destruct (Expr_eq_dec b1 b2) as [->|N]; [|right; congruence].
      destruct (Pos.eq_dec w1 w2) as [->|N];
        [left; reflexivity | right; congruence].
    + destruct (Expr_eq_dec b1 b2) as [->|N]; [|right; congruence].
      destruct (Pos.eq_dec w1 w2) as [->|N];
        [left; reflexivity | right; congruence].
Defined.

Fixpoint LValue_eq_dec (a b : LValue) {struct a} : {a = b} + {a <> b}
with LValueSeq_eq_dec (a b : LValueSeq) {struct a} : {a = b} + {a <> b}.
Proof.
  - destruct a as [a1 s1 | a1 b1 sel1 | a1 b1 fl1 | a1 ts1],
             b as [a2 s2 | a2 b2 sel2 | a2 b2 fl2 | a2 ts2];
      try (right; discriminate).
    + destruct (ExprAnn_eq_dec a1 a2) as [->|N]; [|right; congruence].
      destruct (symbol_id_eq_dec s1 s2) as [->|N];
        [left; reflexivity | right; congruence].
    + destruct (ExprAnn_eq_dec a1 a2) as [->|N]; [|right; congruence].
      destruct (LValue_eq_dec b1 b2) as [->|N]; [|right; congruence].
      destruct (Selection_eq_dec sel1 sel2) as [->|N];
        [left; reflexivity | right; congruence].
    + destruct (ExprAnn_eq_dec a1 a2) as [->|N]; [|right; congruence].
      destruct (LValue_eq_dec b1 b2) as [->|N]; [|right; congruence].
      destruct (field_id_eq_dec fl1 fl2) as [->|N];
        [left; reflexivity | right; congruence].
    + destruct (ExprAnn_eq_dec a1 a2) as [->|N]; [|right; congruence].
      destruct (LValueSeq_eq_dec ts1 ts2) as [->|N];
        [left; reflexivity | right; congruence].
  - destruct a as [|h1 t1], b as [|h2 t2]; try (right; discriminate).
    + left; reflexivity.
    + destruct (LValue_eq_dec h1 h2) as [->|N]; [|right; congruence].
      destruct (LValueSeq_eq_dec t1 t2) as [->|N];
        [left; reflexivity | right; congruence].
Defined.

Definition OutputContext_eq_dec : forall a b : OutputContext, {a = b} + {a <> b}.
Proof. decide equality; solve [apply Conversion_eq_dec | apply type_id_eq_dec]. Defined.

Definition PortBinding_eq_dec : forall a b : PortBinding, {a = b} + {a <> b}.
Proof.
  decide equality;
    solve [ apply Edge_eq_dec
          | apply symbol_id_eq_dec
          | apply OpenReason_eq_dec
          | apply OutputContext_eq_dec
          | apply LValue_eq_dec
          | apply Expr_eq_dec ].
Defined.

Definition Continuous_eq_dec : forall a b : Continuous, {a = b} + {a <> b}.
Proof. decide equality; solve [apply NodeAnn_eq_dec | apply Expr_eq_dec | apply LValue_eq_dec]. Defined.

Definition CombDriver_eq_dec : forall a b : CombDriver, {a = b} + {a <> b}.
Proof.
  decide equality;
    solve [ apply PortBinding_eq_dec
          | apply port_id_eq_dec
          | apply process_id_eq_dec
          | apply Continuous_eq_dec
          | apply instance_id_eq_dec ].
Defined.

Definition LocatedDriver_eq_dec : forall a b : LocatedDriver, {a = b} + {a <> b}.
Proof. decide equality; solve [apply CombDriver_eq_dec | apply (list_eq_dec instance_id_eq_dec)]. Defined.

(* ========================================================================= *)
(* 3. Core Predicates on Event States                                        *)
(* ========================================================================= *)

Definition PathOwner (d : TypedDesign) (path : list InstanceId) (owner : InstanceId) : Prop :=
  Selected d (rootInstance d) path owner.

Definition EventStateFit (d : TypedDesign) (s : EventState) : Prop :=
  TreeFits d (rootInstance d) s.

Definition DeclaredStaticSymbol (d : TypedDesign) (owner : InstanceId)
    (s : SymbolId) (decl : Symbol) : Prop :=
  table_lookup symbol_id_eq_dec s (symbol_table d) = Some decl /\
  symbol_lifetime decl = StaticLifetime /\
  static_value decl = None /\
  slotOf owner s decl = Some (InstanceSlot s).

Definition AllDeclaredPresent (d : TypedDesign) (s : EventState) : Prop :=
  forall path owner ns sym decl l,
    PathOwner d path owner ->
    descend path s = Some ns ->
    DeclaredStaticSymbol d owner sym decl ->
    shapeOf d (symbol_type decl) = Some l ->
    exists v, PositiveMap.find (symbolKey sym) (variables ns) = Some v.

Definition StateMatches (d : TypedDesign) (p : PartialHMap) (s : EventState) : Prop :=
  EventStateFit d s /\
  sameSkeleton (treeData p) s /\
  SnapshotLayoutExt d p (fullOf s).

Definition FlopsMatch (d : TypedDesign) (s : EventState) (r : FlopsState) : Prop :=
  sameSkeleton s r /\
  forall path owner nr ns,
    PathOwner d path owner ->
    descend path r = Some nr ->
    descend path s = Some ns ->
    forall k v,
      PositiveMap.find k (variables nr) = Some v ->
      exists vs,
        PositiveMap.find k (variables ns) = Some vs /\
        canonicalize d owner (symbolOfKey k) vs = v.

Definition InputsMatch (d : TypedDesign) (clocks : list SymbolId)
    (s : EventState) (i : InputsState) : Prop :=
  forall k v,
    PositiveMap.find k (variables i) = Some v ->
    PositiveMap.find k (variables s) = Some v.

Definition ChangedLane (s1 s2 : EventState) (path : list InstanceId)
    (sym : SymbolId) (bit : N) : Prop :=
  laneObservation (fullOf s1) path (symbolKey sym) bit <>
  laneObservation (fullOf s2) path (symbolKey sym) bit.

Definition EventStateEq (s1 s2 : EventState) : Prop :=
  sameSkeleton s1 s2 /\
  forall path n1 n2 k,
    descend path s1 = Some n1 ->
    descend path s2 = Some n2 ->
    PositiveMap.find k (variables n1) = PositiveMap.find k (variables n2).

Definition WriteTargetsFit (d : TypedDesign) (owner : InstanceId)
    (a : Address) (v : Value) : Prop :=
  match a with
  | RootAt l k => SlotLayout d owner k l
  | _ => forall pieces, prepare a v = Done pieces ->
      forall p, In p pieces -> exists l, SlotLayout d owner (slot (leaf (region p))) l
  end.

(* ========================================================================= *)
(* 4. State Transition Operations                                            *)
(* ========================================================================= *)

Definition applyWriteEvent (d : TypedDesign) (s : EventState) (w : ScopedWrite)
    : Result EventState :=
  take node <- require (descend (write_path w) s);
  take after <- store d (fullEnv (enter node)) (write_address w) (write_value w);
  updateAt (write_path w) (fun n => Done (save n (partialData after))) s.

Fixpoint applyEffectEvent (d : TypedDesign) (s : EventState) (eff : CombEffect)
    : Result EventState :=
  match eff with
  | [] => Done s
  | w :: rest =>
      take mid <- applyWriteEvent d s w;
      applyEffectEvent d mid rest
  end.

Definition applyWritesAtPath (d : TypedDesign) (path : list InstanceId)
    (s : EventState) (ws : Writes) : Result EventState :=
  take node <- require (descend path s);
  take after <- commitWrites d (fullEnv (enter node)) ws;
  updateAt path (fun n => Done (save n (partialData after))) s.

Definition declaredZeroMap (d : TypedDesign) (owner : InstanceId) : ValueMap :=
  fold_right (fun row m =>
    let sym := fst row in
    match table_lookup symbol_id_eq_dec sym (symbol_table d) with
    | Some decl =>
        match symbol_lifetime decl, static_value decl, slotOf owner sym decl with
        | StaticLifetime, None, Some (InstanceSlot _) =>
            match shapeOf d (symbol_type decl) with
            | Some l => PositiveMap.add (symbolKey sym) (zeroValue l) m
            | None => m
            end
        | _, _, _ => m
        end
    | None => m
    end) (PositiveMap.empty Value) (symbol_table d).

Fixpoint initEventTree (d : TypedDesign) (owner : InstanceId) (r : HMap)
    {struct r} : Result HMap :=
  match entry d owner with
  | None => Invalid
  | Some e =>
      let 'Node rv rc := r in
      let fix map_tree (p : positive -> InstanceId) (t : PositiveMap.tree HMap)
          {struct t} : Result (PositiveMap.tree HMap) :=
        match t with
        | PositiveMap.Leaf _ => Done (PositiveMap.Leaf HMap)
        | PositiveMap.Node l v r0 =>
            take l' <- map_tree (fun q => p (xO q)) l;
            take v' <- match v with
              | None => Done None
              | Some sub =>
                  take sub' <- initEventTree d (p xH) sub;
                  Done (Some sub')
              end;
            take r' <- map_tree (fun q => p (xI q)) r0;
            Done (PositiveMap.Node l' v' r')
        end in
      take cs <- map_tree instanceOfKey rc;
      if forallb (fun j => match PositiveMap.find (instanceKey j) cs with
                           | Some _ => true | None => false end) (selected_children e) &&
         forallb (fun kv => memberb instance_id_eq_dec (instanceOfKey (fst kv))
                            (selected_children e)) (PositiveMap.elements rc)
      then Done (Node (overlayValues (declaredZeroMap d owner) rv) cs)
      else Invalid
  end.

Definition initEventState (d : TypedDesign) (r0 : FlopsState) : Result EventState :=
  initEventTree d (rootInstance d) r0.

Definition zeroInputs (d : TypedDesign) (clocks : list SymbolId) : InputsState :=
  let root := rootInstance d in
  Node (fold_right (fun row m =>
    let p := snd row in
    let s := port_internal p in
    if inputKeyb d clocks root s then
      match table_lookup symbol_id_eq_dec s (symbol_table d) with
      | Some decl =>
          match shapeOf d (symbol_type decl) with
          | Some l => PositiveMap.add (symbolKey s) (zeroValue l) m
          | None => m
          end
      | None => m
      end
    else m) (PositiveMap.empty Value) (port_table d)) (PositiveMap.empty HMap).

Definition writeRootInputs (d : TypedDesign) (clocks : list SymbolId)
    (s : EventState) (i : InputsState) : Result EventState :=
  if localCheck d (rootInstance d) (inputKeyb d clocks (rootInstance d)) i &&
     noChildren i
  then Done (save s (Build_Env (overlayValues (variables s) (variables i))
                               (PositiveMap.empty Value)))
  else Invalid.

Definition initEventStateAt (d : TypedDesign) (clocks : list SymbolId)
    (i0 : InputsState) (r0 : FlopsState) : Result EventState :=
  take s0 <- initEventState d r0;
  writeRootInputs d clocks s0 i0.

(* ========================================================================= *)
(* 5. Basic Helpers: Keys, Observations, Masks, Values, and EventStateEq     *)
(* ========================================================================= *)

Lemma symbolOfKey_symbolKey s : symbolOfKey (symbolKey s) = s.
Proof. apply symbolKey_inj. apply symbolOfKey_inverse. Qed.

Lemma instanceOfKey_instanceKey j : instanceOfKey (instanceKey j) = j.
Proof.
  destruct j as [n]. unfold instanceOfKey, instanceKey.
  now rewrite N.pos_pred_succ.
Qed.

Lemma slotOf_instance_slot owner s decl sym :
  slotOf owner s decl = Some (InstanceSlot sym) -> sym = s.
Proof.
  unfold slotOf.
  destruct (value_role decl), (symbol_owner decl); try discriminate;
    destruct (instance_id_eq_dec _ _); try discriminate; congruence.
Qed.

Lemma zeroValue_valueFits l : ValueFits l (zeroValue l).
Proof.
  induction l as [p|r el IH]; cbn [zeroValue ValueFits].
  - reflexivity.
  - split; [rewrite repeat_length; lia|].
    apply Forall_forall. intros x Hx.
    apply repeat_spec in Hx. subst x. exact IH.
Qed.

Lemma zeroValue_conforms l : conforms l (zeroValue l) = true.
Proof. apply conforms_exact. apply zeroValue_valueFits. Qed.

Lemma table_lookup_in {I A : Type} (dec : forall x y : I, {x = y} + {x <> y})
    k (xs : list (I * A)) v :
  table_lookup dec k xs = Some v -> In (k, v) xs.
Proof.
  induction xs as [|[k0 v0] xs IH]; cbn [table_lookup]; [discriminate|].
  destruct (dec k k0) as [->|D].
  - intros [= <-]. now left.
  - intro H. right. exact (IH H).
Qed.

Lemma valueWidth_eq_linearWidth v : valueWidth v = linearWidth v.
Proof. symmetry. apply linearWidth_eq_valueWidth. Qed.

Lemma partialNode_fullOf path s :
  partialNode path (fullOf s) =
  match descend path s with
  | Some node => Done (fullEnv (enter node))
  | None => Invalid
  end.
Proof.
  unfold partialNode, fullOf. cbn [treeData treeMasks].
  destruct (descend path s) as [node|]; cbn [require next]; [|reflexivity].
  assert (Hempty : match descend path emptyTree with
    | Some n => variables n | None => PositiveMap.empty Value end = PositiveMap.empty Value).
  { destruct path; [reflexivity | cbn [descend]; rewrite child_empty; reflexivity]. }
  rewrite Hempty. reflexivity.
Qed.

Lemma partialEnter_fullOf s :
  partialEnter (fullOf s) = fullEnv (enter s).
Proof. reflexivity. Qed.

Lemma maskAt_fullEnv_present e k v :
  lookup e k = Some v -> maskAt (fullEnv e) k = fullMask v.
Proof. apply fullEnv_mask. Qed.

Lemma maskAt_fullEnv_absent e k :
  lookup e k = None -> maskAt (fullEnv e) k = 0%N.
Proof. intro H. apply absent_data_unknown. exact H. Qed.

Lemma canonicalEnv_fullEnv e : CanonicalEnv (fullEnv e).
Proof.
  intro k. unfold CanonicalSlot.
  destruct (lookup (partialData (fullEnv e)) k) as [v|] eqn:E; [|exact I].
  rewrite (fullEnv_mask e k v E).
  apply canonicalValue_known, coversWidth_iff, N.land_diag.
Qed.

Lemma laneObservation_fullOf_present s path key bit n v :
  descend path s = Some n ->
  PositiveMap.find key (variables n) = Some v ->
  (bit < linearWidth v)%N ->
  laneObservation (fullOf s) path key bit = Some (N.testbit (linearValue v) bit).
Proof.
  intros Dn Fv Hbit. unfold laneObservation, fullOf. cbn [treeData treeMasks].
  rewrite Dn, Fv.
  assert (Hm : match descend path emptyTree with
    | None => N.ones (linearWidth v)
    | Some ms => match PositiveMap.find key (variables ms) with
      | None => N.ones (linearWidth v) | Some m => linearValue m end end =
    N.ones (linearWidth v)).
  { destruct path; cbn [descend variables emptyTree];
      [rewrite PositiveMap.gempty | rewrite child_empty]; reflexivity. }
  rewrite Hm.
  apply N.ltb_lt in Hbit as Hlt. rewrite Hlt.
  rewrite N.ones_spec_low by exact Hbit.
  reflexivity.
Qed.

Lemma laneObservation_fullOf_absent s path key bit :
  (descend path s = None \/
   exists n, descend path s = Some n /\ PositiveMap.find key (variables n) = None) ->
  laneObservation (fullOf s) path key bit = None.
Proof.
  intros [None | [n [Dn Fn]]]; unfold laneObservation, fullOf; cbn [treeData treeMasks].
  - now rewrite None.
  - now rewrite Dn, Fn.
Qed.

Lemma ChangedLane_dec s1 s2 path sym bit :
  {ChangedLane s1 s2 path sym bit} + {~ ChangedLane s1 s2 path sym bit}.
Proof.
  unfold ChangedLane.
  destruct (option_eq_dec_local Bool.bool_dec
    (laneObservation (fullOf s1) path (symbolKey sym) bit)
    (laneObservation (fullOf s2) path (symbolKey sym) bit)) as [E|N].
  - right. intro C. exact (C E).
  - left. exact N.
Defined.

Lemma ChangedLane_sym s1 s2 path sym bit :
  ChangedLane s1 s2 path sym bit <-> ChangedLane s2 s1 path sym bit.
Proof. unfold ChangedLane. split; intro H; intro E; apply H; now symmetry. Qed.

Lemma ChangedLane_irrefl s path sym bit : ~ ChangedLane s s path sym bit.
Proof. unfold ChangedLane. auto. Qed.

Lemma eventStateEq_refl s : EventStateEq s s.
Proof. split; [apply sameSkeleton_refl | intros; congruence]. Qed.

Lemma eventStateEq_sym s1 s2 : EventStateEq s1 s2 -> EventStateEq s2 s1.
Proof.
  intros [Sk Eq]. split; [intro p; symmetry; apply Sk|].
  intros p n2 n1 k D2 D1. symmetry. exact (Eq p n1 n2 k D1 D2).
Qed.

Lemma eventStateEq_trans s1 s2 s3 :
  EventStateEq s1 s2 -> EventStateEq s2 s3 -> EventStateEq s1 s3.
Proof.
  intros [S12 E12] [S23 E23]. split; [eapply sameSkeleton_trans; eauto|].
  intros p n1 n3 k D1 D3.
  destruct (proj1 (S12 p) (ex_intro _ n1 D1)) as [n2 D2].
  transitivity (PositiveMap.find k (variables n2)).
  - exact (E12 p n1 n2 k D1 D2).
  - exact (E23 p n2 n3 k D2 D3).
Qed.

Lemma applyWriteEvent_eq_applyWrite d s w :
  applyWriteEvent d s w =
  (take p <- Publication.applyWrite d (fullOf s) w; Done (treeData p)).
Proof.
  unfold applyWriteEvent, Publication.applyWrite.
  rewrite partialNode_fullOf.
  destruct (descend (write_path w) s) as [node|]; cbn [require next]; [|reflexivity].
  destruct (store d (fullEnv (enter node)) (write_address w) (write_value w))
    as [after| | | |]; cbn [next]; try reflexivity.
  unfold savePartialNode, fullOf. cbn [treeData].
  destruct (updateAt (write_path w) _ s); reflexivity.
Qed.

(* ========================================================================= *)
(* 6. TreeFits / EventStateFit / PathOwner Lemmas                            *)
(* ========================================================================= *)

Lemma treeFits_descend_selected d root path owner m n :
  TreeFits d root m ->
  descend path m = Some n ->
  Selected d root path owner ->
  TreeFits d owner n.
Proof.
  intros Fit D Sel. revert m n Fit D.
  induction Sel as [i | i e j rest k Ei J Sel IH]; intros m n Fit D.
  - cbn [descend] in D. now injection D as <-.
  - cbn [descend] in D.
    destruct (child m j) as [t|] eqn:C; [|discriminate].
    inversion Fit as [e' Ei' Env' Ch' Sub']; subst.
    exact (IH t n (Sub' j t C) D).
Qed.

Lemma eventStateFit_descend_owner d s path n :
  EventStateFit d s ->
  descend path s = Some n ->
  exists owner, PathOwner d path owner /\ EnvFits d owner (enter n).
Proof.
  intro Fit. unfold EventStateFit, PathOwner in *.
  revert s Fit.
  generalize (rootInstance d) as root.
  induction path as [|j rest IH]; intros root s Fit D.
  - cbn [descend] in D. injection D as <-.
    inversion Fit as [e E Env Ch Sub]; subst.
    exists root. split; [constructor | exact Env].
  - cbn [descend] in D.
    destruct (child s j) as [t|] eqn:C; [|discriminate].
    inversion Fit as [e E Env Ch Sub]; subst.
    assert (Jin : In j (selected_children e)) by (apply Ch; eauto).
    destruct (IH j t (Sub j t C) D) as [owner [Sel Envo]].
    exists owner. split; [eapply Below; eauto | exact Envo].
Qed.

Lemma pathOwner_det d path o1 o2 :
  PathOwner d path o1 -> PathOwner d path o2 -> o1 = o2.
Proof.
  unfold PathOwner. revert o1 o2.
  generalize (rootInstance d) as root.
  induction path as [|j rest IH]; intros r a b H1 H2.
  - inversion H1; inversion H2; congruence.
  - inversion H1 as [|? ? ? ? ? ? ? S1]; inversion H2 as [|? ? ? ? ? ? ? S2]; subst.
    exact (IH j a b S1 S2).
Qed.

Lemma treeFits_sameSkeleton d root m1 m2 :
  TreeFits d root m1 -> TreeFits d root m2 -> sameSkeleton m1 m2.
Proof.
  intros F1. revert m2.
  induction F1 as [i m1 e E1 Env1 Ch1 Sub1 IH]; intros m2 F2 path.
  inversion F2 as [e2 E2 Env2 Ch2 Sub2]; subst.
  assert (e2 = e) by congruence. subst e2.
  destruct path as [|j rest].
  - unfold pathExists; cbn [descend]. split; intros _; eauto.
  - unfold pathExists; cbn [descend]. split.
    + intros [n D]. destruct (child m1 j) as [t1|] eqn:C1; [|discriminate].
      assert (Jin : In j (selected_children e)) by (apply Ch1; eauto).
      destruct (proj1 (Ch2 j) Jin) as [t2 C2]. setoid_rewrite C2.
      exact (proj1 (IH j t1 C1 t2 (Sub2 j t2 C2) rest) (ex_intro _ n D)).
    + intros [n D]. destruct (child m2 j) as [t2|] eqn:C2; [|discriminate].
      assert (Jin : In j (selected_children e)) by (apply Ch2; eauto).
      destruct (proj1 (Ch1 j) Jin) as [t1 C1]. setoid_rewrite C1.
      exact (proj2 (IH j t1 C1 t2 (Sub2 j t2 C2) rest) (ex_intro _ n D)).
Qed.

Lemma eventStateFit_sameSkeleton d s1 s2 :
  EventStateFit d s1 -> EventStateFit d s2 -> sameSkeleton s1 s2.
Proof. apply treeFits_sameSkeleton. Qed.

Lemma treeFitsEtrs_empty_sameSkeleton d i m1 m2 :
  TreeFitsEtrs d emptyEtrs i m1 -> TreeFits d i m2 -> sameSkeleton m1 m2.
Proof.
  intro F1. apply TreeFitsEtrs_empty in F1. apply treeFits_sameSkeleton; assumption.
Qed.

Lemma envFits_lookup_layout d owner e s v decl l :
  WF d ->
  EnvFits d owner e ->
  lookup e (InstanceSlot s) = Some v ->
  table_lookup symbol_id_eq_dec s (symbol_table d) = Some decl ->
  shapeOf d (symbol_type decl) = Some l ->
  conforms l v = true.
Proof.
  intros [[TU [FU _]] _] Env Lk Td Sh.
  destruct (Env (InstanceSlot s) v Lk) as [l0 [SL Vf]].
  destruct SL as [sym [decl0 [Td0 [So At]]]].
  pose proof (slotOf_instance_slot owner sym decl0 s So) as <-.
  assert (decl0 = decl) by congruence. subst decl0.
  destruct At as [h Hh].
  apply layoutOf_sound in Sh.
  assert (l0 = l) by exact (layout_unique d TU FU _ _ _ _ _ Hh Sh).
  subst l0. apply conforms_exact. exact Vf.
Qed.

Lemma slotOf_slotSymbol owner s decl k :
  slotOf owner s decl = Some k -> slotSymbol k = s.
Proof.
  unfold slotOf.
  destruct (value_role decl), (symbol_owner decl); try discriminate;
    try (destruct (instance_id_eq_dec _ _); try discriminate);
    intros [= <-]; reflexivity.
Qed.

Lemma envFits_keysDeclared_fullEnv d owner e :
  WF d ->
  EnvFits d owner e ->
  KeysDeclared d (fullEnv e) /\ LayoutWellTypedEnv d (fullEnv e).
Proof.
  intros W Env. split.
  - intros k v Lk. destruct (Env k v Lk) as [l [SL _]].
    destruct SL as [sym [decl [Td [So At]]]].
    rewrite (slotOf_slotSymbol owner sym decl k So).
    exists decl, l. exact (conj Td (shape_complete d (symbol_type decl) l W At)).
  - intros k v decl l Lk Td Sh.
    destruct (Env k v Lk) as [l0 [SL Vf]].
    destruct SL as [sym [decl0 [Td0 [So At]]]].
    rewrite (slotOf_slotSymbol owner sym decl0 k So) in Td.
    assert (decl0 = decl) by congruence. subst decl0.
    destruct W as [[TU [FU _]] _].
    destruct At as [h Hh]. apply layoutOf_sound in Sh.
    assert (l0 = l) by exact (layout_unique d TU FU _ _ _ _ _ Hh Sh).
    subst l0. apply conforms_exact. exact Vf.
Qed.

Lemma eventStateFit_node_props d s path e :
  WF d ->
  EventStateFit d s ->
  partialNode path (fullOf s) = Done e ->
  KeysDeclared d e /\ LayoutWellTypedEnv d e /\ CanonicalEnv e.
Proof.
  intros W Fit Pn. rewrite partialNode_fullOf in Pn.
  destruct (descend path s) as [n|] eqn:Dn; [|discriminate].
  injection Pn as <-.
  destruct (eventStateFit_descend_owner d s path n Fit Dn) as [owner [_ Env]].
  destruct (envFits_keysDeclared_fullEnv d owner (enter n) W Env) as [Kd Wt].
  exact (conj Kd (conj Wt (canonicalEnv_fullEnv (enter n)))).
Qed.

(* ========================================================================= *)
(* 7. StateMatches Transport & Observational Equivalence                     *)
(* ========================================================================= *)

Lemma valueLaneLe_linear_bit v1 m1 v2 m2 bit :
  ValueLaneLe v1 m1 v2 m2 ->
  (bit < valueWidth v1)%N ->
  N.testbit m1 bit = true ->
  N.testbit m2 bit = true /\
  N.testbit (linearValue v1) bit = N.testbit (linearValue v2) bit.
Proof.
  revert v1 m1 v2 m2 bit. fix IH 1.
  intros [x|xs] m1 [y|ys] m2 bit H B Hm1; cbn in H, B |- *; try contradiction.
  - destruct H as [W L].
    pose proof (L (Z.of_N bit) ltac:(cbn [szWidth]; lia) ltac:(rewrite N2Z.id; exact Hm1))
      as [Hm2 Eq].
    rewrite N2Z.id in Hm2. split; [exact Hm2|].
    unfold lane in Eq.
    pose proof (bits.unsigned_range (szValue x) ltac:(lia)) as Hx.
    pose proof (bits.unsigned_range (szValue y) ltac:(lia)) as Hy.
    change (N.testbit (Z.to_N (Zmod.unsigned (szValue x))) bit =
            N.testbit (Z.to_N (Zmod.unsigned (szValue y))) bit).
    rewrite <- (Z2N.id (Zmod.unsigned (szValue x))) in Eq by exact (proj1 Hx).
    rewrite <- (Z2N.id (Zmod.unsigned (szValue y))) in Eq by exact (proj1 Hy).
    rewrite !Z.testbit_of_N' in Eq by lia. rewrite N2Z.id in Eq. exact Eq.
  - assert (Go : forall as1 as2 off bit0,
      (fix go (as1 as2 : list Value) (off : N) : Prop :=
        match as1, as2 with
        | [], [] => True
        | a :: t1, b :: t2 =>
            ValueLaneLe a (N.shiftr m1 off) b (N.shiftr m2 off) /\
            go t1 t2 (off + valueWidth a)%N
        | _, _ => False
        end) as1 as2 off ->
      (bit0 < fold_right (fun v n => (valueWidth v + n)%N) 0%N as1)%N ->
      N.testbit (N.shiftr m1 off) bit0 = true ->
      N.testbit (N.shiftr m2 off) bit0 = true /\
      N.testbit (fold_right (fun x n => N.lor (linearValue x) (N.shiftl n (linearWidth x))) 0%N as1) bit0 =
      N.testbit (fold_right (fun x n => N.lor (linearValue x) (N.shiftl n (linearWidth x))) 0%N as2) bit0).
    { induction as1 as [|a t1 T]; intros [|b t2] off bit0 P B0 Hm0;
        cbn in P, B0 |- *; try contradiction; [lia|].
      destruct P as [AB Pt].
      pose proof (valueLaneLe_width _ _ _ _ AB) as Wa.
      rewrite (linearWidth_eq_valueWidth a), (linearWidth_eq_valueWidth b), <- Wa.
      rewrite !N.lor_spec.
      destruct (N.lt_ge_cases bit0 (valueWidth a)) as [Lt|Ge].
      - destruct (IH _ _ _ _ bit0 AB Lt Hm0) as [Hm2 Eq].
        split; [exact Hm2|].
        rewrite !N.shiftl_spec_low by exact Lt. rewrite !Bool.orb_false_r. exact Eq.
      - assert (Hm0' : N.testbit (N.shiftr m1 (off + valueWidth a)) (bit0 - valueWidth a) = true).
        { rewrite N.shiftr_spec' in Hm0 |- *.
          now replace (bit0 - valueWidth a + (off + valueWidth a))%N with (bit0 + off)%N by lia. }
        destruct (T t2 (off + valueWidth a)%N (bit0 - valueWidth a)%N Pt ltac:(lia) Hm0') as [Hm2 Eq].
        split.
        + rewrite N.shiftr_spec' in Hm2 |- *.
          now replace (bit0 + off)%N with (bit0 - valueWidth a + (off + valueWidth a))%N by lia.
        + rewrite (linearValue_high a bit0) by (rewrite linearWidth_eq_valueWidth; lia).
          rewrite (linearValue_high b bit0) by (rewrite linearWidth_eq_valueWidth; lia).
          rewrite !Bool.orb_false_l.
          rewrite !N.shiftl_spec_high' by exact Ge. exact Eq. }
    pose proof (Go xs ys 0%N bit H B ltac:(now rewrite N.shiftr_0_r)) as [Hm2 Eq].
    rewrite N.shiftr_0_r in Hm2. exact (conj Hm2 Eq).
Qed.

Lemma valueLaneLe_refl v m : ValueLaneLe v m v m.
Proof.
  revert v m. fix IH 1. intros [x|xs] m; cbn [ValueLaneLe].
  - split; [reflexivity|]. intros i _ Hm. auto.
  - assert (Go : forall ys off,
      (fix go (as1 as2 : list Value) (off0 : N) : Prop :=
        match as1, as2 with
        | [], [] => True
        | a :: t1, b :: t2 =>
            ValueLaneLe a (N.shiftr m off0) b (N.shiftr m off0) /\
            go t1 t2 (off0 + valueWidth a)%N
        | _, _ => False
        end) ys ys off).
    { induction ys as [|a t IHt]; intro off; [exact I|].
      exact (conj (IH a (N.shiftr m off)) (IHt (off + valueWidth a)%N)). }
    exact (Go xs 0%N).
Qed.

Lemma stateMatches_refl_fullOf d s :
  WF d ->
  EventStateFit d s ->
  StateMatches d (fullOf s) s.
Proof.
  intros W Fit. split; [exact Fit|]. split; [apply sameSkeleton_refl|].
  intro path. rewrite partialNode_fullOf.
  destruct (descend path s) as [n|] eqn:Dn; [|reflexivity].
  destruct (eventStateFit_node_props d s path (fullEnv (enter n)) W Fit
    ltac:(rewrite partialNode_fullOf, Dn; reflexivity)) as [Kd [Wt _]].
  split; [exact Kd|].
  apply layoutExtension_of_wellTyped; [exact Wt|].
  intro k. destruct (lookup (partialData (fullEnv (enter n))) k) as [v|] eqn:Lk; [|exact I].
  apply valueLaneLe_refl.
Qed.

Lemma stateMatches_refines d p s :
  StateMatches d p s -> SnapshotRefines p (fullOf s).
Proof.
  intros [_ [_ Ext]] path key bit b Obs.
  unfold laneObservation in Obs.
  destruct (descend path (treeData p)) as [np|] eqn:Dp; [|discriminate].
  destruct (PositiveMap.find key (variables np)) as [v1|] eqn:V1; [|discriminate].
  destruct (N.ltb bit (linearWidth v1) && N.testbit _ bit) eqn:Cond; [|discriminate].
  apply andb_true_iff in Cond as [Hlt Hm1]. apply N.ltb_lt in Hlt.
  injection Obs as Eqb.
  pose proof (Ext path) as Ep.
  rewrite partialNode_fullOf in Ep.
  destruct (partialNode path p) as [ep| | | |] eqn:Pnp;
    [|unfold partialNode in Pnp; rewrite Dp in Pnp; discriminate..].
  destruct (descend path s) as [ns|] eqn:Ds; [|discriminate].
  assert (Hep : ep = mkPartialEnv (enter np)
    (PositiveMap.map linearValue
      (match descend path (treeMasks p) with Some n => variables n | None => PositiveMap.empty Value end))
    (PositiveMap.empty N)).
  { unfold partialNode in Pnp. rewrite Dp in Pnp. cbn [require next] in Pnp.
    injection Pnp as <-. reflexivity. }
  destruct Ep as [_ Lext].
  set (k := InstanceSlot (symbolOfKey key)).
  pose proof (Lext k) as Skext. unfold SlotExtension in Skext.
  assert (Lk1 : lookup (partialData ep) k = Some v1).
  { subst ep. unfold k. cbn [lookup partialData enter own]. now rewrite symbolOfKey_inverse, V1. }
  rewrite Lk1 in Skext.
  destruct (lookup (partialData (fullEnv (enter ns))) k) as [v2|] eqn:Lk2; [|contradiction].
  assert (V2 : PositiveMap.find key (variables ns) = Some v2).
  { unfold k in Lk2. cbn [lookup partialData fullEnv enter own] in Lk2.
    now rewrite symbolOfKey_inverse in Lk2. }
  assert (Hbit1 : (bit < valueWidth v1)%N) by (rewrite valueWidth_eq_linearWidth; exact Hlt).
  assert (Hbit2 : (bit < linearWidth v2)%N).
  { rewrite <- valueWidth_eq_linearWidth.
    rewrite <- (valueLaneLe_width _ _ _ _ Skext). exact Hbit1. }
  assert (Hm1' : N.testbit (maskAt ep k) bit = true).
  { unfold maskAt, maskEntry. rewrite Lk1. subst ep. unfold k. cbn [partialMasks].
    unfold PositiveMap.map. rewrite PositiveMap.gmapi. rewrite symbolOfKey_inverse.
    destruct (descend path (treeMasks p)) as [ms|].
    - destruct (PositiveMap.find key (variables ms)) as [mv|];
        [exact Hm1 | unfold fullMask; rewrite valueWidth_eq_linearWidth; exact Hm1].
    - rewrite PositiveMap.gempty. unfold fullMask. rewrite valueWidth_eq_linearWidth; exact Hm1. }
  destruct (valueLaneLe_linear_bit _ _ _ _ bit Skext Hbit1 Hm1') as [_ EqBit].
  rewrite (laneObservation_fullOf_present s path key bit ns v2 Ds V2 Hbit2).
  subst b. f_equal. exact (eq_sym EqBit).
Qed.

Lemma stateMatches_node_growth d p s :
  StateMatches d p s -> NodeGrowth d p (fullOf s).
Proof.
  intros [_ [_ Ext]] path.
  specialize (Ext path).
  destruct (partialNode path p) as [e1| | | |];
  destruct (partialNode path (fullOf s)) as [e2| | | |];
    cbn [ResultLe] in *; try discriminate;
    try (intros z Z; discriminate).
  destruct Ext as [_ Lext].
  intros z [= <-]. exists e2. split; [reflexivity|].
  exact (layoutExtension_contextual d e1 e2 Lext).
Qed.

Lemma stateMatches_of_refines d p s :
  WF d ->
  EventStateFit d s ->
  sameSkeleton (treeData p) s ->
  (forall path ep, partialNode path p = Done ep ->
    KeysDeclared d ep /\ LayoutWellTypedEnv d ep) ->
  (forall path np ns k v,
    descend path (treeData p) = Some np ->
    descend path s = Some ns ->
    PositiveMap.find k (variables np) = Some v ->
    exists vs, PositiveMap.find k (variables ns) = Some vs) ->
  SnapshotRefines p (fullOf s) ->
  StateMatches d p s.
Proof.
  intros W Fit Sk Props Present Ref.
  split; [exact Fit|]. split; [exact Sk|].
  intro path.
  pose proof (Sk path) as SkP. unfold pathExists in SkP.
  rewrite partialNode_fullOf.
  destruct (descend path (treeData p)) as [np|] eqn:Dp;
  destruct (descend path s) as [ns|] eqn:Ds.
  - assert (Pnp : partialNode path p = Done (mkPartialEnv (enter np)
      (PositiveMap.map linearValue
        (match descend path (treeMasks p) with Some m => variables m | None => PositiveMap.empty Value end))
      (PositiveMap.empty N))) by (unfold partialNode; now rewrite Dp).
    rewrite Pnp.
    destruct (Props path _ Pnp) as [Kd WtP].
    destruct (eventStateFit_node_props d s path (fullEnv (enter ns)) W Fit
      ltac:(rewrite partialNode_fullOf, Ds; reflexivity)) as [KdS [WtS _]].
    split; [exact KdS|].
    apply layoutExtension_of_wellTyped; [exact WtS|].
    intro k. destruct k as [sym|sym];
      [|cbn [lookup partialData enter]; rewrite PositiveMap.gempty; exact I].
    cbn [lookup partialData fullEnv enter own].
    destruct (PositiveMap.find (symbolKey sym) (variables np)) as [v1|] eqn:V1; [|exact I].
    destruct (Present path np ns (symbolKey sym) v1 Dp Ds V1) as [v2 V2].
    rewrite V2.
    destruct (Kd (InstanceSlot sym) v1 V1) as [decl [l [Td Sh]]].
    pose proof (WtP (InstanceSlot sym) v1 decl l V1 Td Sh) as Cf1.
    pose proof (WtS (InstanceSlot sym) v2 decl l V2 Td Sh) as Cf2.
    apply (valueLaneLe_of_conforms_observations l v1 v2 _ _ Cf1 Cf2).
    intros bit Bit Hm1.
    assert (Obs1 : laneObservation p path (symbolKey sym) bit = Some (N.testbit (linearValue v1) bit)).
    { unfold laneObservation. rewrite Dp, V1.
      rewrite linearWidth_eq_valueWidth. apply N.ltb_lt in Bit as Hlt. rewrite Hlt.
      unfold maskAt, maskEntry in Hm1. cbn [lookup partialData partialMasks enter own] in Hm1.
      rewrite V1 in Hm1.
      destruct (descend path (treeMasks p)) as [mp|] eqn:Mp.
      - unfold PositiveMap.map in Hm1. rewrite PositiveMap.gmapi in Hm1.
        destruct (PositiveMap.find (symbolKey sym) (variables mp)) as [mv|];
          [cbn [option_map] in Hm1; now rewrite Hm1
          |cbn [option_map] in Hm1; unfold fullMask in Hm1; now rewrite Hm1].
      - cbn [variables emptyTree] in Hm1. rewrite PositiveMap.gempty in Hm1.
        unfold fullMask in Hm1. now rewrite Hm1. }
    pose proof (Ref path (symbolKey sym) bit _ Obs1) as Obs2.
    assert (Bit2 : (bit < linearWidth v2)%N).
    { rewrite (linearWidth_conforms l v2 Cf2).
      rewrite <- (linearWidth_conforms l v1 Cf1).
      rewrite linearWidth_eq_valueWidth. exact Bit. }
    rewrite (laneObservation_fullOf_present s path (symbolKey sym) bit ns v2 Ds V2 Bit2) in Obs2.
    injection Obs2 as EqBit.
    split.
    + rewrite (fullEnv_mask (enter ns) (InstanceSlot sym) v2 V2).
      unfold fullMask. apply N.ones_spec_low. rewrite <- linearWidth_eq_valueWidth. exact Bit2.
    + symmetry. exact EqBit.
  - exfalso. destruct (proj1 SkP (ex_intro _ np eq_refl)); discriminate.
  - exfalso. destruct (proj2 SkP (ex_intro _ ns eq_refl)); discriminate.
  - unfold partialNode. rewrite Dp. reflexivity.
Qed.

Lemma stateMatches_of_refines_all_declared d p s :
  WF d ->
  EventStateFit d s ->
  AllDeclaredPresent d s ->
  sameSkeleton (treeData p) s ->
  (forall path ep, partialNode path p = Done ep ->
    KeysDeclared d ep /\ LayoutWellTypedEnv d ep) ->
  (forall path owner np k v,
    PathOwner d path owner ->
    descend path (treeData p) = Some np ->
    PositiveMap.find k (variables np) = Some v ->
    exists decl, DeclaredStaticSymbol d owner (symbolOfKey k) decl) ->
  SnapshotRefines p (fullOf s) ->
  StateMatches d p s.
Proof.
  intros W Fit Decl Sk Props Static Ref.
  apply (stateMatches_of_refines d p s W Fit Sk Props); [|exact Ref].
  intros path np ns k v Dp Ds V.
  destruct (eventStateFit_descend_owner d s path ns Fit Ds) as [owner [Own _]].
  destruct (Static path owner np k v Own Dp V) as [decl DsSym].
  assert (Pnp : partialNode path p = Done (mkPartialEnv (enter np)
    (PositiveMap.map linearValue
      (match descend path (treeMasks p) with Some m => variables m | None => PositiveMap.empty Value end))
    (PositiveMap.empty N))) by (unfold partialNode; now rewrite Dp).
  destruct (Props path _ Pnp) as [Kd _].
  destruct (Kd (InstanceSlot (symbolOfKey k)) v
    ltac:(cbn [lookup partialData enter own]; now rewrite symbolOfKey_inverse, V))
    as [decl0 [l [Td Sh]]].
  assert (decl0 = decl) by (destruct DsSym as [Td1 _]; cbn [slotSymbol] in Td; congruence).
  subst decl0.
  rewrite <- (symbolOfKey_inverse k).
  exact (Decl path owner ns (symbolOfKey k) decl l Own Ds DsSym Sh).
Qed.

(* ========================================================================= *)
(* 8. Initial Masked Cycle Matching                                          *)
(* ========================================================================= *)

Lemma maskValue_conforms l m v :
  conforms l v = true -> conforms l (maskValue m v) = true.
Proof.
  revert m v. induction l as [p|r el IH]; intros m [x|xs] C; cbn in C |- *; try discriminate.
  - exact C.
  - apply andb_true_iff in C as [Len All]. apply andb_true_iff. split.
    + clear -Len. apply N.eqb_eq in Len. apply N.eqb_eq.
      assert (Hlen : forall ys k,
        List.length ((fix go (zs : list Value) (k0 : N) : list Value :=
          match zs with [] => []
          | x0 :: tail => maskValue k0 x0 :: go tail (N.shiftr k0 (valueBits x0))
          end) ys k) = List.length ys).
      { induction ys as [|y ys IHy]; intro k; cbn; auto. }
      rewrite Hlen. exact Len.
    + clear -IH All.
      assert (Hall : forall ys k,
        forallb (conforms el) ys = true ->
        forallb (conforms el) ((fix go (zs : list Value) (k0 : N) : list Value :=
          match zs with [] => []
          | x0 :: tail => maskValue k0 x0 :: go tail (N.shiftr k0 (valueBits x0))
          end) ys k) = true).
      { induction ys as [|y ys IHy]; intros k H; cbn in H |- *; [reflexivity|].
        apply andb_true_iff in H as [Hy Ht].
        apply andb_true_iff. exact (conj (IH k y Hy) (IHy _ Ht)). }
      exact (Hall xs m All).
Qed.

Lemma linearValue_maskValue_bit v m bit :
  (bit < valueWidth v)%N ->
  N.testbit (linearValue (maskValue m v)) bit =
  (N.testbit (linearValue v) bit && N.testbit m bit)%bool.
Proof.
  revert v m bit. fix IH 1. intros [b|xs] m bit H;
    cbn [maskValue linearValue valueWidth] in H |- *.
  - change (N.testbit (Z.to_N (Zmod.unsigned (Zmod.and (szValue b)
      (bits.of_Z (Z.pos (szWidth b)) (Z.of_N m))))) bit =
      (N.testbit (Z.to_N (Zmod.unsigned (szValue b))) bit && N.testbit m bit)%bool).
    pose proof (bits.unsigned_range (szValue b) ltac:(lia)) as Hb.
    pose proof (bits.unsigned_range (Zmod.and (szValue b) (bits.of_Z (Z.pos (szWidth b)) (Z.of_N m))) ltac:(lia)) as Ha.
    assert (Htb : forall z n, (0 <= z)%Z -> N.testbit (Z.to_N z) n = Z.testbit z (Z.of_N n)).
    { intros z n Hz. rewrite <- (Z2N.id z Hz) at 2. rewrite Z.testbit_of_N' by lia. now rewrite N2Z.id. }
    rewrite !Htb by lia.
    rewrite bits.unsigned_and, Z.land_spec, bits.unsigned_of_Z.
    rewrite Z.mod_pow2_bits_low by lia.
    rewrite Z.testbit_of_N' by lia. now rewrite N2Z.id.
  - assert (Go : forall ys k bit0,
      (bit0 < fold_right (fun x n => (valueWidth x + n)%N) 0%N ys)%N ->
      N.testbit (fold_right (fun x n => N.lor (linearValue x) (N.shiftl n (linearWidth x))) 0%N
        ((fix go (ys0 : list Value) (k0 : N) : list Value :=
          match ys0 with
          | [] => []
          | x :: tail => maskValue k0 x :: go tail (N.shiftr k0 (valueBits x))
          end) ys k)) bit0 =
      (N.testbit (fold_right (fun x n => N.lor (linearValue x) (N.shiftl n (linearWidth x))) 0%N ys) bit0
        && N.testbit k bit0)%bool).
    { induction ys as [|x rest IHt]; intros k bit0 B; cbn in B |- *; [lia|].
      assert (Wx : linearWidth (maskValue k x) = linearWidth x).
      { rewrite !linearWidth_eq_valueWidth, <- !valueBits_eq_valueWidth. apply maskValue_size. }
      rewrite !N.lor_spec, Wx, (linearWidth_eq_valueWidth x).
      destruct (N.lt_ge_cases bit0 (valueWidth x)) as [Lt|Ge].
      - rewrite !N.shiftl_spec_low by exact Lt. rewrite !Bool.orb_false_r.
        exact (IH x k bit0 Lt).
      - rewrite (linearValue_high (maskValue k x) bit0)
          by (rewrite Wx, linearWidth_eq_valueWidth; exact Ge).
        rewrite (linearValue_high x bit0)
          by (rewrite linearWidth_eq_valueWidth; exact Ge).
        rewrite !Bool.orb_false_l. rewrite !N.shiftl_spec_high' by exact Ge.
        rewrite (IHt (N.shiftr k (valueBits x)) (bit0 - valueWidth x)%N ltac:(lia)).
        f_equal. rewrite N.shiftr_spec'. rewrite (valueBits_eq_valueWidth x). f_equal. lia. }
    exact (Go xs m bit H).
Qed.

Lemma buildMaskValue_linearWidth v m :
  linearWidth (buildMaskValue v m) = linearWidth v.
Proof.
  revert v m. fix IH 1. intros [b|xs] m; cbn; [reflexivity|].
  revert m. induction xs as [|x xs IHx]; intro m; cbn; [reflexivity|].
  now rewrite IH, IHx.
Qed.

Lemma buildMaskValue_linearValue_bit v m bit :
  (bit < linearWidth v)%N ->
  N.testbit (linearValue (buildMaskValue v m)) bit = N.testbit m bit.
Proof.
  revert v m bit. fix IH 1. intros [b|xs] m bit H;
    cbn [buildMaskValue linearWidth linearValue] in H |- *.
  - change (N.testbit (Z.to_N (Zmod.unsigned (bits.of_Z (Z.pos (szWidth b)) (Z.of_N m)))) bit =
            N.testbit m bit).
    pose proof (bits.unsigned_range (bits.of_Z (Z.pos (szWidth b)) (Z.of_N m)) ltac:(lia)) as Hr.
    assert (Htb : forall z n, (0 <= z)%Z -> N.testbit (Z.to_N z) n = Z.testbit z (Z.of_N n)).
    { intros z n Hz. rewrite <- (Z2N.id z Hz) at 2. rewrite Z.testbit_of_N' by lia. now rewrite N2Z.id. }
    rewrite Htb by lia.
    rewrite bits.unsigned_of_Z, Z.mod_pow2_bits_low by lia.
    rewrite Z.testbit_of_N' by lia. now rewrite N2Z.id.
  - assert (Go : forall ys k bit0,
      (bit0 < fold_right (fun x n => (linearWidth x + n)%N) 0%N ys)%N ->
      N.testbit (fold_right (fun x n => N.lor (linearValue x) (N.shiftl n (linearWidth x))) 0%N
        ((fix go (ys0 : list Value) (m0 : N) : list Value :=
          match ys0 with
          | [] => []
          | x :: rest => buildMaskValue x m0 :: go rest (N.shiftr m0 (linearWidth x))
          end) ys k)) bit0 = N.testbit k bit0).
    { induction ys as [|x rest IHt]; intros k bit0 B; cbn in B |- *; [lia|].
      rewrite N.lor_spec, buildMaskValue_linearWidth.
      destruct (N.lt_ge_cases bit0 (linearWidth x)) as [Lt|Ge].
      - rewrite N.shiftl_spec_low by exact Lt. rewrite Bool.orb_false_r.
        exact (IH x k bit0 Lt).
      - rewrite linearValue_high by (rewrite buildMaskValue_linearWidth; exact Ge).
        rewrite Bool.orb_false_l. rewrite N.shiftl_spec_high' by exact Ge.
        rewrite (IHt (N.shiftr k (linearWidth x)) (bit0 - linearWidth x)%N ltac:(lia)).
        rewrite N.shiftr_spec'. f_equal. lia. }
    exact (Go xs m bit H).
Qed.

Lemma nodeLocalMasks_present d i vs k v :
  PositiveMap.find k vs = Some v ->
  writtenb (combWrittenMap d) (symbolOfKey k) = true ->
  maskedFlopsKeyb d i (symbolOfKey k) = true ->
  PositiveMap.find k (nodeLocalMasks d i vs) =
    Some (buildMaskValue v (persistentMask d i (symbolOfKey k))).
Proof.
  intros Fv C M. unfold nodeLocalMasks.
  pose proof (PositiveMap.elements_correct vs k Fv) as Hin.
  pose proof (elements_keys_NoDup vs) as Nd.
  revert Hin Nd. induction (PositiveMap.elements vs) as [|[j w] xs IH];
    intros Hin Nd; [contradiction|].
  inversion Nd as [|? ? Fresh Nd']; subst. cbn [fold_right fst snd].
  destruct Hin as [Eq|Hin].
  - injection Eq as -> ->. rewrite C, M. cbn [andb]. apply PositiveMap.gss.
  - assert (Ne : k <> j).
    { intro E. subst j. apply Fresh. exact (in_map fst xs (k, v) Hin). }
    destruct (writtenb (combWrittenMap d) (symbolOfKey j) && maskedFlopsKeyb d i (symbolOfKey j));
      [rewrite PositiveMap.gso by exact Ne|]; exact (IH Hin Nd').
Qed.

Lemma nodeLocalMasks_non_mixed d i vs k :
  (writtenb (combWrittenMap d) (symbolOfKey k) && maskedFlopsKeyb d i (symbolOfKey k))%bool = false ->
  PositiveMap.find k (nodeLocalMasks d i vs) = None.
Proof.
  intro Hf. unfold nodeLocalMasks.
  induction (PositiveMap.elements vs) as [|[j w] xs IH]; cbn [fold_right fst snd].
  - apply PositiveMap.gempty.
  - destruct (Pos.eq_dec k j) as [->|Ne].
    + rewrite Hf. exact IH.
    + destruct (writtenb (combWrittenMap d) (symbolOfKey j) && maskedFlopsKeyb d i (symbolOfKey j));
        [rewrite PositiveMap.gso by congruence |]; exact IH.
Qed.

Lemma child_masksTree_none d n root asm j sub :
  child asm j = Some sub ->
  child (masksTree d (fun _ => None) (S n) root asm) j =
  Some (masksTree d (fun _ => None) n j sub).
Proof.
  intro C.
  destruct asm as [vs cs]. cbn [masksTree child] in C |- *.
  rewrite PositiveMap.gmapi, C. cbn [option_map].
  now rewrite instanceOfKey_instanceKey.
Qed.

Lemma collect_tree_vars_and_children ids (f : InstanceId -> Result HMap) pairs :
  collect (fun j => take t <- f j; Done (j, t)) ids = Done pairs ->
  forall vs,
    variables (fold_right (fun jt m => install m (fst jt) (snd jt))
      (Node vs (PositiveMap.empty HMap)) pairs) = vs /\
    (forall j t,
      child (fold_right (fun jt m => install m (fst jt) (snd jt))
        (Node vs (PositiveMap.empty HMap)) pairs) j = Some t ->
      f j = Done t).
Proof.
  intro Hc. pose proof (collect_tree_boundary ids f pairs Hc) as [_ [_ Pres]].
  intro vs.
  assert (Shape : fold_right (fun jt m => install m (fst jt) (snd jt))
      (Node vs (PositiveMap.empty HMap)) pairs =
    save (fold_right (fun jt m => install m (fst jt) (snd jt)) emptyTree pairs)
      (Build_Env vs (PositiveMap.empty Value))).
  { clear Pres Hc.
    induction pairs as [|[j t] ps IH]; cbn [fold_right fst snd]; [reflexivity|].
    rewrite IH. destruct (fold_right (fun jt m => install m (fst jt) (snd jt)) emptyTree ps).
    reflexivity. }
  rewrite Shape. split.
  - destruct (fold_right (fun jt m => install m (fst jt) (snd jt)) emptyTree pairs); reflexivity.
  - intros j t T. rewrite child_save in T. exact (Pres j t T).
Qed.

Lemma assembleFlops_descend_props d fuel root r0 asm :
  assembleFlops d (fun _ => None) fuel root r0 = Done asm ->
  forall path owner nasm,
    Selected d root path owner ->
    descend path asm = Some nasm ->
    (match descend path r0 with
     | Some nr => variables nasm = variables nr
     | None => variables nasm = PositiveMap.empty Value
     end) /\
    localCheck d owner (flopsKeyb d owner) nasm = true.
Proof.
  revert root r0 asm.
  induction fuel as [|n IH]; intros root r0 asm Hasm;
    cbn [assembleFlops assembleFlopsWith] in Hasm; [discriminate|].
  destruct (entry d root) as [e|] eqn:E; [|discriminate].
  destruct (_ && _) eqn:Chk; [|discriminate].
  apply andb_true_iff in Chk as [Loc Allow].
  destruct (collect _ _) as [ts| | | |] eqn:Ts; cbn [next] in Hasm; try discriminate.
  injection Hasm as <-.
  pose proof (collect_tree_vars_and_children _
    (fun j => assembleFlops d (fun _ => None) n j
      (match child r0 j with Some t => t | None => emptyTree end))
    ts Ts (variables r0)) as [Vars Ch].
  intros path owner nasm Sel D.
  inversion Sel as [i | i e' j rest k Ei Jin Sel']; subst.
  - cbn [descend] in D |- *. injection D as <-. split.
    + exact Vars.
    + unfold localCheck in Loc |- *.
      rewrite Vars.
      exact Loc.
  - cbn [descend] in D |- *.
    destruct (child _ j) as [sub|] eqn:Csub; [|discriminate].
    pose proof (Ch j sub Csub) as Hsub.
    destruct (child r0 j) as [sub0|] eqn:C0.
    + exact (IH j sub0 sub Hsub rest owner nasm Sel' D).
    + pose proof (IH j emptyTree sub Hsub rest owner nasm Sel' D) as [Hv Hl].
      split; [|exact Hl].
      destruct rest as [|j0 rest0]; cbn [descend] in Hv |- *;
        [exact Hv | rewrite child_empty in Hv; exact Hv].
Qed.

Lemma assembleMaskedFlops_descend_props d fuel root r0 asm :
  assembleMaskedFlops d (fun _ => None) fuel root r0 = Done asm ->
  forall path owner nasm,
    Selected d root path owner ->
    descend path asm = Some nasm ->
    (match descend path r0 with
     | Some nr => variables nasm = variables nr
     | None => variables nasm = PositiveMap.empty Value
     end) /\
    localCanonicalCheck d owner nasm = true /\
    (match descend path (masksTree d (fun _ => None) fuel root asm) with
     | Some nm => variables nm = nodeLocalMasks d owner (variables nasm)
     | None => False
     end).
Proof.
  revert root r0 asm.
  induction fuel as [|n IH]; intros root r0 asm Hasm;
    cbn [assembleMaskedFlops assembleMaskedFlopsWith] in Hasm; [discriminate|].
  destruct (entry d root) as [e|] eqn:E; [|discriminate].
  destruct (_ && _) eqn:Chk; [|discriminate].
  apply andb_true_iff in Chk as [Loc Allow].
  destruct (collect _ _) as [ts| | | |] eqn:Ts; cbn [next] in Hasm; try discriminate.
  injection Hasm as <-.
  pose proof (collect_tree_vars_and_children _
    (fun j => assembleMaskedFlops d (fun _ => None) n j
      (match child r0 j with Some t => t | None => emptyTree end))
    ts Ts (variables r0)) as [Vars Ch].
  intros path owner nasm Sel D.
  inversion Sel as [i | i e' j rest k Ei Jin Sel']; subst.
  - cbn [descend] in D |- *. injection D as <-.
    split; [exact Vars|]. split.
    + unfold localCanonicalCheck, localCheck, localCanonicalb in Loc |- *.
      now rewrite Vars.
    + destruct (fold_right _ _ ts) as [vs0 cs0]. cbn [masksTree descend variables] in Vars |- *.
      subst vs0. reflexivity.
  - cbn [descend] in D |- *.
    destruct (child _ j) as [sub|] eqn:Csub; [|discriminate].
    pose proof (Ch j sub Csub) as Hsub.
    pose proof (child_masksTree_none d n root _ j sub Csub) as Cm.
    cbn [descend]. rewrite Cm.
    destruct (child r0 j) as [sub0|] eqn:C0.
    + exact (IH j sub0 sub Hsub rest owner nasm Sel' D).
    + pose proof (IH j emptyTree sub Hsub rest owner nasm Sel' D) as [Hv [Hl Hm]].
      split; [|exact (conj Hl Hm)].
      destruct rest as [|j0 rest0]; cbn [descend] in Hv |- *;
        [exact Hv | rewrite child_empty in Hv; exact Hv].
Qed.

Lemma assembleFlops_no_external_sound d n i old m :
  assembleFlops d (fun _ => None) n i old = Done m ->
  TreeFits d i m.
Proof.
  intro H.
  assert (Eq : (fun _ : InstanceId => None) = checkedRecognizers (fun _ => None))
    by reflexivity.
  rewrite Eq in H.
  pose proof (assembleFlops_sound d (fun _ => None) n i old m H) as [T _].
  assert (Es : checkedStates (fun _ => None) = emptyEtrs) by reflexivity.
  rewrite Es in T. now apply TreeFitsEtrs_empty in T.
Qed.

Lemma assembleMaskedFlops_no_external_sound d n i old m :
  assembleMaskedFlops d (fun _ => None) n i old = Done m ->
  TreeFits d i m.
Proof.
  intro H.
  assert (Eq : (fun _ : InstanceId => None) = checkedRecognizers (fun _ => None))
    by reflexivity.
  rewrite Eq in H.
  pose proof (assembleMaskedFlops_sound d (fun _ => None) n i old m H) as [T _].
  assert (Es : checkedStates (fun _ => None) = emptyEtrs) by reflexivity.
  rewrite Es in T. now apply TreeFitsEtrs_empty in T.
Qed.

Lemma stateMatches_initial_key d owner s v vs l m1 :
  conforms l v = true ->
  conforms l vs = true ->
  canonicalize d owner s vs = v ->
  (flopsKeyb d owner s = true ->
    forall bit, (bit < valueWidth v)%N -> N.testbit m1 bit = true) ->
  (flopsKeyb d owner s = false ->
    forall bit, (bit < valueWidth v)%N ->
      N.testbit m1 bit = N.testbit (persistentMask d owner s) bit) ->
  ValueLaneLe v m1 vs (fullMask vs).
Proof.
  intros Cv Cvs Canon Hpure Hmix.
  apply (valueLaneLe_of_conforms_observations l v vs m1 (fullMask vs) Cv Cvs).
  intros bit Bit Hm1.
  assert (Wvs : valueWidth v = valueWidth vs).
  { rewrite (valueWidth_eq_linearWidth v), (valueWidth_eq_linearWidth vs),
      (linearWidth_conforms l v Cv), (linearWidth_conforms l vs Cvs).
    reflexivity. }
  split.
  - unfold fullMask. apply N.ones_spec_low. rewrite <- Wvs. exact Bit.
  - unfold canonicalize in Canon.
    destruct (flopsKeyb d owner s) eqn:Fk.
    + subst v. reflexivity.
    + rewrite <- Canon. rewrite linearValue_maskValue_bit by (rewrite <- Wvs; exact Bit).
      rewrite (Hmix eq_refl bit Bit) in Hm1. rewrite Hm1.
      rewrite Bool.andb_true_r. reflexivity.
Qed.

Theorem stateMatches_initial d clocks i r0 start s :
  WF d ->
  initialMaskedCycle d clocks (fun _ => None) i r0 = Done start ->
  EventStateFit d s ->
  FlopsMatch d s r0 ->
  InputsMatch d clocks s i ->
  StateMatches d start s.
Proof.
  intros W Init Fit [SkR Fmatch] Imatch.
  unfold initialMaskedCycle in Init.
  destruct (routeAEligibleb d (fun _ => None) (List.length (instance_table d)) (rootInstance d))
    eqn:RouteA.
  - cbn [next] in Init.
    destruct (initialCycle d clocks (fun _ => None) i r0) as [state| | | |] eqn:Ic;
      cbn [next] in Init; try discriminate.
    injection Init as <-.
    pose proof (initialCycle_checks d clocks (fun _ => None) i r0 state Ic)
      as [_ [Iok [Noc [Disj [asm [Hasm Hstate]]]]]].
    pose proof (assembleFlops_no_external_sound _ _ _ _ _ Hasm) as Tasm.
    assert (SkS : sameSkeleton state s).
    { subst state. eapply sameSkeleton_trans;
        [intro p; symmetry; apply save_skeleton | exact (treeFits_sameSkeleton _ _ _ _ Tasm Fit)]. }
    split; [exact Fit|]. split; [exact SkS|].
    intro path. pose proof (SkS path) as SkP. unfold pathExists in SkP.
    rewrite partialNode_fullOf.
    destruct (descend path state) as [nst|] eqn:Dst;
    destruct (descend path s) as [ns|] eqn:Ds.
    + assert (Pnst : partialNode path (mkPartialHMap state emptyTree) =
        Done (fullEnv (enter nst))) by (change (partialNode path (fullOf state) = Done (fullEnv (enter nst))); rewrite partialNode_fullOf, Dst; reflexivity).
      rewrite Pnst.
      destruct (eventStateFit_descend_owner d s path ns Fit Ds) as [owner [Own EnvS]].
      destruct (envFits_keysDeclared_fullEnv d owner (enter ns) W EnvS) as [KdS WtS].
      split; [exact KdS|].
      apply layoutExtension_of_wellTyped; [exact WtS|].
      intro k. destruct k as [sym|sym];
        [|cbn [lookup partialData fullEnv enter]; rewrite PositiveMap.gempty; exact I].
      cbn [lookup partialData fullEnv enter own].
      destruct (PositiveMap.find (symbolKey sym) (variables nst)) as [v|] eqn:Fv; [|exact I].
      pose proof Fv as Fv0.
      assert (Dcase : path = [] \/ path <> [])
        by (destruct path; [left; reflexivity | right; discriminate]).
      destruct Dcase as [-> | Ne].
      * cbn [descend] in Dst, Ds. injection Dst as <-. injection Ds as <-.
        subst state.
        replace (variables (save asm (Build_Env (overlayValues (variables asm) (variables i))
          (PositiveMap.empty Value)))) with (overlayValues (variables asm) (variables i)) in Fv
          by (destruct asm; reflexivity).
        rewrite overlayValues_find in Fv.
        destruct (PositiveMap.find (symbolKey sym) (variables i)) as [vi|] eqn:Fi.
        -- injection Fv as <-. rewrite (Imatch (symbolKey sym) vi Fi).
           rewrite (fullEnv_mask (enter _) (InstanceSlot sym) vi Fv0).
           rewrite (fullEnv_mask (enter s) (InstanceSlot sym) vi (Imatch (symbolKey sym) vi Fi)).
           apply valueLaneLe_refl.
        -- assert (owner = rootInstance d) by (inversion Own; reflexivity). subst owner.
           pose proof (assembleFlops_descend_props d _ _ _ _ Hasm [] (rootInstance d) asm
             (Here d _) eq_refl) as [Vroot Lroot].
           cbn [descend] in Vroot.
           rewrite Vroot in Fv.
           destruct (Fmatch [] (rootInstance d) r0 s Own eq_refl eq_refl (symbolKey sym) v Fv)
             as [vs [Fvs Canon]].
           rewrite Fvs.
           destruct (localCheck_present d (rootInstance d) _ asm (symbolKey sym) v Lroot
             ltac:(now rewrite Vroot)) as [Fkey _].
           rewrite symbolOfKey_symbolKey in Fkey, Canon.
           rewrite (canonicalize_pure d (rootInstance d) sym vs Fkey) in Canon.
           subst vs.
           rewrite (fullEnv_mask (enter _) (InstanceSlot sym) v Fv0).
           rewrite (fullEnv_mask (enter s) (InstanceSlot sym) v Fvs).
           apply valueLaneLe_refl.
      * assert (Dasm : descend path asm = Some nst).
        { subst state. destruct path as [|j rest]; [contradiction|].
          rewrite save_nonempty_path in Dst. exact Dst. }
        pose proof (assembleFlops_descend_props d _ _ _ _ Hasm path owner nst Own Dasm)
          as [Vnode Lnode].
        destruct (descend path r0) as [nr|] eqn:Dr.
        -- rewrite Vnode in Fv.
           destruct (Fmatch path owner nr ns Own Dr Ds (symbolKey sym) v Fv)
             as [vs [Fvs Canon]].
           rewrite Fvs.
           destruct (localCheck_present d owner _ nst (symbolKey sym) v Lnode
             ltac:(now rewrite Vnode)) as [Fkey _].
           rewrite symbolOfKey_symbolKey in Fkey, Canon.
           rewrite (canonicalize_pure d owner sym vs Fkey) in Canon.
           subst vs.
           rewrite (fullEnv_mask (enter nst) (InstanceSlot sym) v Fv0).
           rewrite (fullEnv_mask (enter ns) (InstanceSlot sym) v Fvs).
           apply valueLaneLe_refl.
        -- rewrite Vnode, PositiveMap.gempty in Fv. discriminate.
    + exfalso. destruct (proj1 SkP (ex_intro _ nst eq_refl)); discriminate.
    + exfalso. destruct (proj2 SkP (ex_intro _ ns eq_refl)); discriminate.
    + unfold partialNode. cbn [treeData treeMasks]. rewrite Dst. reflexivity.
  - destruct (localCheck d (rootInstance d) (inputKeyb d clocks (rootInstance d)) i &&
              noChildren i && disjointValues i r0) eqn:Chk; [|discriminate].
    apply andb_true_iff in Chk as [Chk Disj].
    apply andb_true_iff in Chk as [Iok Noc].
    destruct (assembleMaskedFlops d (fun _ => None) (List.length (instance_table d))
      (rootInstance d) r0) as [asm| | | |] eqn:Hasm; cbn [next] in Init; try discriminate.
    injection Init as <-.
    pose proof (assembleMaskedFlops_no_external_sound _ _ _ _ _ Hasm) as Tasm.
    set (state := save asm (Build_Env (overlayValues (variables asm) (variables i))
      (PositiveMap.empty Value))).
    set (ms := masksTree d (fun _ => None) (List.length (instance_table d)) (rootInstance d) asm).
    assert (SkS : sameSkeleton state s).
    { unfold state. eapply sameSkeleton_trans;
        [intro p; symmetry; apply save_skeleton | exact (treeFits_sameSkeleton _ _ _ _ Tasm Fit)]. }
    split; [exact Fit|]. split; [exact SkS|].
    intro path. pose proof (SkS path) as SkP. unfold pathExists in SkP.
    rewrite partialNode_fullOf.
    destruct (descend path state) as [nst|] eqn:Dst;
    destruct (descend path s) as [ns|] eqn:Ds.
    + assert (Pnst : partialNode path (mkPartialHMap state ms) =
        Done (mkPartialEnv (enter nst)
          (PositiveMap.map linearValue
            (match descend path ms with Some n => variables n | None => PositiveMap.empty Value end))
          (PositiveMap.empty N))) by (unfold partialNode; cbn [treeData treeMasks]; now rewrite Dst).
      rewrite Pnst.
      destruct (eventStateFit_descend_owner d s path ns Fit Ds) as [owner [Own EnvS]].
      destruct (envFits_keysDeclared_fullEnv d owner (enter ns) W EnvS) as [KdS WtS].
      split; [exact KdS|].
      apply layoutExtension_of_wellTyped; [exact WtS|].
      intro k. destruct k as [sym|sym];
        [|cbn [lookup partialData fullEnv enter]; rewrite PositiveMap.gempty; exact I].
      cbn [lookup partialData fullEnv enter own].
      destruct (PositiveMap.find (symbolKey sym) (variables nst)) as [v|] eqn:Fv; [|exact I].
      assert (Dcase : path = [] \/ path <> [])
        by (destruct path; [left; reflexivity | right; discriminate]).
      destruct Dcase as [-> | Ne].
      * cbn [descend] in Dst, Ds. injection Dst as <-. injection Ds as <-.
        assert (owner = rootInstance d) by (inversion Own; reflexivity). subst owner.
        replace (variables state) with (overlayValues (variables asm) (variables i)) in Fv
          by (unfold state; destruct asm; reflexivity).
        rewrite overlayValues_find in Fv.
        pose proof (assembleMaskedFlops_descend_props d _ _ _ _ Hasm [] (rootInstance d) asm
          Own eq_refl) as [Vroot [Lroot Hmask]].
        fold ms in Hmask.
        destruct (descend [] ms) as [nm|] eqn:Dm; [|cbn [descend] in Dm; discriminate].
        destruct (PositiveMap.find (symbolKey sym) (variables i)) as [vi|] eqn:Fi.
        -- injection Fv as <-. rewrite (Imatch (symbolKey sym) vi Fi).
           assert (Hdisj : PositiveMap.find (symbolKey sym) (variables r0) = None).
           { exact (proj1 (disjointValues_exact i r0) Disj (symbolKey sym) vi Fi). }
           assert (Habs : PositiveMap.find (symbolKey sym) (variables asm) = None)
             by (cbn [descend] in Vroot; now rewrite Vroot).
           rewrite (fullEnv_mask (enter s) (InstanceSlot sym) vi (Imatch (symbolKey sym) vi Fi)).
           unfold maskAt, maskEntry. cbn [lookup partialData enter own partialMasks].
           replace (variables state) with (overlayValues (variables asm) (variables i))
             by (unfold state; destruct asm; reflexivity).
           rewrite overlayValues_find, Fi.
           unfold PositiveMap.map. rewrite PositiveMap.gmapi, Hmask.
           rewrite (nodeLocalMasks_absent d (rootInstance d) (variables asm) (symbolKey sym) Habs).
           cbn [option_map].
           apply valueLaneLe_refl.
        -- cbn [descend] in Vroot.
           assert (Fr0 : PositiveMap.find (symbolKey sym) (variables r0) = Some v)
             by (rewrite <- Vroot; exact Fv).
           destruct (Fmatch [] (rootInstance d) r0 s Own eq_refl eq_refl (symbolKey sym) v Fr0)
             as [vs [Fvs Canon]].
           rewrite Fvs. rewrite symbolOfKey_symbolKey in Canon.
           destruct (localCanonicalCheck_sound d (rootInstance d) asm Lroot (symbolKey sym) v
             ltac:(now rewrite Vroot)) as [Mkey _].
           rewrite symbolOfKey_symbolKey in Mkey.
           assert (Lchk : localCheck d (rootInstance d) (maskedFlopsKeyb d (rootInstance d)) asm = true)
             by (unfold localCanonicalCheck in Lroot; now apply andb_true_iff in Lroot as [? _]).
           destruct (localCheck_present d (rootInstance d) _ asm (symbolKey sym) v Lchk
             ltac:(now rewrite Vroot)) as [_ [decl [l [Td [AtL Vf]]]]].
           rewrite symbolOfKey_symbolKey in Td.
           pose proof (shape_complete d (symbol_type decl) l W AtL) as Sh.
           pose proof (proj2 (conforms_exact l v) Vf) as Cv.
           pose proof (envFits_lookup_layout d (rootInstance d) (enter s) sym vs decl l W EnvS Fvs Td Sh) as Cvs.
           rewrite (fullEnv_mask (enter s) (InstanceSlot sym) vs Fvs).
           eapply stateMatches_initial_key; [exact Cv|exact Cvs|exact Canon| |].
           ++ intros Fk bit Bit.
              destruct (legacy_maskedFlopsKeyb d (rootInstance d) sym Fk) as [_ CombF].
              unfold maskAt, maskEntry. cbn [lookup partialData enter own partialMasks].
              replace (variables state) with (overlayValues (variables asm) (variables i))
                by (unfold state; destruct asm; reflexivity).
              rewrite overlayValues_find, Fi, Fv.
              unfold PositiveMap.map. rewrite PositiveMap.gmapi, Hmask.
              rewrite nodeLocalMasks_non_mixed by (rewrite symbolOfKey_symbolKey, CombF; reflexivity).
              cbn [option_map]. unfold fullMask. apply N.ones_spec_low. exact Bit.
           ++ intros Fk bit Bit.
              assert (CombT : writtenb (combWrittenMap d) sym = true).
              { destruct (writtenb (combWrittenMap d) sym) eqn:CW; [reflexivity|].
                exfalso.
                assert (HeqF : flopsKeyb d (rootInstance d) sym = true).
                { unfold flopsKeyb, flopsKeybWith, maskedFlopsKeyb, flopsKeybIndexed in *.
                  rewrite CW.
                  replace (negb false) with (negb (writtenb (PositiveMap.empty unit) sym))
                    by (unfold writtenb; now rewrite PositiveMap.gempty).
                  exact Mkey. }
                congruence. }
              unfold maskAt, maskEntry. cbn [lookup partialData enter own partialMasks].
              replace (variables state) with (overlayValues (variables asm) (variables i))
                by (unfold state; destruct asm; reflexivity).
              rewrite overlayValues_find, Fi, Fv.
              unfold PositiveMap.map. rewrite PositiveMap.gmapi, Hmask.
              rewrite (nodeLocalMasks_present d (rootInstance d) (variables asm) (symbolKey sym) v
                ltac:(now rewrite Vroot)
                ltac:(now rewrite symbolOfKey_symbolKey)
                ltac:(now rewrite symbolOfKey_symbolKey)).
              cbn [option_map]. rewrite symbolOfKey_symbolKey.
              apply buildMaskValue_linearValue_bit.
              rewrite linearWidth_eq_valueWidth. exact Bit.
      * assert (Dasm : descend path asm = Some nst).
        { unfold state in Dst. destruct path as [|j rest]; [contradiction|].
          rewrite save_nonempty_path in Dst. exact Dst. }
        pose proof (assembleMaskedFlops_descend_props d _ _ _ _ Hasm path owner nst Own Dasm)
          as [Vnode [Lnode Hmask]].
        fold ms in Hmask.
        destruct (descend path ms) as [nm|] eqn:Dm; [|exact (False_rect _ Hmask)].
        destruct (descend path r0) as [nr|] eqn:Dr; [|rewrite Vnode, PositiveMap.gempty in Fv; discriminate].
        rewrite Vnode in Fv.
        destruct (Fmatch path owner nr ns Own Dr Ds (symbolKey sym) v Fv) as [vs [Fvs Canon]].
        rewrite Fvs. rewrite symbolOfKey_symbolKey in Canon.
        destruct (localCanonicalCheck_sound d owner nst Lnode (symbolKey sym) v
          ltac:(now rewrite Vnode)) as [Mkey _].
        rewrite symbolOfKey_symbolKey in Mkey.
        assert (Lchk : localCheck d owner (maskedFlopsKeyb d owner) nst = true)
          by (unfold localCanonicalCheck in Lnode; now apply andb_true_iff in Lnode as [? _]).
        destruct (localCheck_present d owner _ nst (symbolKey sym) v Lchk
          ltac:(now rewrite Vnode)) as [_ [decl [l [Td [AtL Vf]]]]].
        rewrite symbolOfKey_symbolKey in Td.
        pose proof (shape_complete d (symbol_type decl) l W AtL) as Sh.
        pose proof (proj2 (conforms_exact l v) Vf) as Cv.
        pose proof (envFits_lookup_layout d owner (enter ns) sym vs decl l W EnvS Fvs Td Sh) as Cvs.
        rewrite (fullEnv_mask (enter ns) (InstanceSlot sym) vs Fvs).
        eapply stateMatches_initial_key; [exact Cv|exact Cvs|exact Canon| |].
        -- intros Fk bit Bit.
           destruct (legacy_maskedFlopsKeyb d owner sym Fk) as [_ CombF].
           unfold maskAt, maskEntry. cbn [lookup partialData enter own partialMasks].
           rewrite Vnode, Fv. unfold PositiveMap.map. rewrite PositiveMap.gmapi, Hmask.
           rewrite nodeLocalMasks_non_mixed by (rewrite symbolOfKey_symbolKey, CombF; reflexivity).
           cbn [option_map]. unfold fullMask. apply N.ones_spec_low. exact Bit.
        -- intros Fk bit Bit.
           assert (CombT : writtenb (combWrittenMap d) sym = true).
           { destruct (writtenb (combWrittenMap d) sym) eqn:CW; [reflexivity|].
             exfalso.
             assert (HeqF : flopsKeyb d owner sym = true).
             { unfold flopsKeyb, flopsKeybWith, maskedFlopsKeyb, flopsKeybIndexed in *.
               rewrite CW.
               replace (negb false) with (negb (writtenb (PositiveMap.empty unit) sym))
                 by (unfold writtenb; now rewrite PositiveMap.gempty).
               exact Mkey. }
             congruence. }
           unfold maskAt, maskEntry. cbn [lookup partialData enter own partialMasks].
           rewrite Vnode, Fv. unfold PositiveMap.map. rewrite PositiveMap.gmapi, Hmask.
           rewrite (nodeLocalMasks_present d owner (variables nst) (symbolKey sym) v
             ltac:(now rewrite Vnode)
             ltac:(now rewrite symbolOfKey_symbolKey)
             ltac:(now rewrite symbolOfKey_symbolKey)).
           cbn [option_map]. rewrite symbolOfKey_symbolKey.
           apply buildMaskValue_linearValue_bit.
           rewrite linearWidth_eq_valueWidth. exact Bit.
    + exfalso. destruct (proj1 SkP (ex_intro _ nst eq_refl)); discriminate.
    + exfalso. destruct (proj2 SkP (ex_intro _ ns eq_refl)); discriminate.
    + unfold partialNode. cbn [treeData treeMasks]. rewrite Dst. reflexivity.
Qed.

(* ========================================================================= *)
(* 9. Output Extraction from StateMatches                                    *)
(* ========================================================================= *)

Lemma valueLaneLe_full_eq v1 m1 v2 :
  ValueLaneLe v1 m1 v2 (fullMask v2) ->
  N.land m1 (fullMask v1) = fullMask v1 ->
  v2 = v1.
Proof.
  intros Hle Hfull.
  assert (Hfk : fullyKnown (mkPartialValue v1 m1) = true).
  { unfold fullyKnown; cbn [knownMask partialPayload]. now apply N.eqb_eq. }
  exact (eq_sym (proj2 (valueLaneLe_fullyKnown v1 m1 v2 (fullMask v2) Hle Hfk))).
Qed.

Theorem extractOutputs_of_stateMatches d ports settled s o :
  StateMatches d settled s ->
  extractPartialOutputs ports settled = Done o ->
  extractOutputs ports s = Done o.
Proof.
  intros [_ [Sk Ext]] Hext.
  apply extractPartialOutputs_complete in Hext as [values [Hf ->]].
  pose proof (Ext []) as E0.
  rewrite partialNode_fullOf in E0. cbn [descend] in E0.
  unfold partialNode in E0. cbn [descend require next] in E0.
  destruct E0 as [_ Lext].
  unfold extractOutputs.
  assert (Hagg : aggregate (map (fun p => extractOutput p s) ports) = Done values).
  { clear -Hf Lext.
    induction Hf as [|p v ps vs [Lk [Hmask Cf]] _ IH]; cbn [map aggregate]; [reflexivity|].
    set (k := InstanceSlot (port_desc_symbol p)).
    pose proof (Lext k) as Skext. unfold SlotExtension in Skext.
    set (e1 := mkPartialEnv (enter (treeData settled))
      (PositiveMap.map linearValue (variables (treeMasks settled)))
      (PositiveMap.empty N)) in *.
    assert (Lk1 : lookup (partialData e1) k = Some v) by exact Lk.
    rewrite Lk1 in Skext.
    destruct (lookup (partialData (fullEnv (enter s))) k) as [vs0|] eqn:Lk2; [|contradiction].
    assert (Hmask1 : N.land (maskAt e1 k) (fullMask v) = fullMask v).
    { unfold maskAt, maskEntry in Hmask |- *.
      rewrite Lk1.
      rewrite Lk in Hmask.
      unfold e1, k. cbn [partialMasks partialEnter] in Hmask |- *.
      unfold PositiveMap.map. rewrite PositiveMap.gmapi. rewrite PositiveMap.gmapi in Hmask. exact Hmask. }
    assert (Hfull2 : maskAt (fullEnv (enter s)) k = fullMask vs0)
      by exact (fullEnv_mask (enter s) k vs0 Lk2).
    rewrite Hfull2 in Skext.
    assert (Hfk : fullyKnown (mkPartialValue v (maskAt e1 k)) = true)
      by (unfold fullyKnown; cbn [knownMask partialPayload]; now apply N.eqb_eq).
    pose proof (proj2 (valueLaneLe_fullyKnown _ _ _ _ Skext Hfk)) as Heq.
    subst vs0.
    assert (Hout : extractOutput p s = Done v).
    { unfold extractOutput. cbn [variables].
      unfold k in Lk2. cbn [lookup partialData fullEnv enter own] in Lk2.
      rewrite Lk2. cbn [fetch next].
      unfold checked. rewrite Cf. reflexivity. }
    rewrite Hout, IH. reflexivity. }
  rewrite Hagg. reflexivity.
Qed.

(* ========================================================================= *)
(* 10. Frame, Fit, AllDeclaredPresent, Init, Inputs, and EventStateEq        *)
(* ========================================================================= *)

Lemma updateAt_descend_same path f tree node node' :
  updateAt path (fun n => Done (f n)) tree = Done node' ->
  descend path tree = Some node ->
  exists out, f node = out /\ descend path node' = Some out.
Proof.
  revert tree node'. induction path as [|j rest IH]; intros tree node' U D.
  - cbn [updateAt descend] in U, D. injection U as <-. injection D as <-.
    eauto.
  - cbn [updateAt descend] in U, D.
    destruct (child tree j) as [sub|] eqn:C; cbn [require next] in U; [|discriminate].
    destruct (updateAt rest (fun n => Done (f n)) sub) as [sub'| | | |] eqn:Us;
      cbn [next] in U; try discriminate.
    injection U as <-. cbn [descend]. rewrite child_install_same.
    exact (IH sub sub' Us D).
Qed.

Lemma updateAt_descend_other_vars path f tree tree' q n n' :
  updateAt path (fun m => Done (save m (f m))) tree = Done tree' ->
  q <> path ->
  descend q tree = Some n ->
  descend q tree' = Some n' ->
  variables n' = variables n.
Proof.
  revert tree tree' q n n'.
  induction path as [|j rest IH]; intros tree tree' q n n' U Ne D D'.
  - cbn [updateAt] in U. injection U as <-.
    destruct q as [|j0 rest0]; [contradiction|].
    rewrite save_nonempty_path in D'. congruence.
  - cbn [updateAt] in U.
    destruct (child tree j) as [sub|] eqn:C; cbn [require next] in U; [|discriminate].
    destruct (updateAt rest (fun m => Done (save m (f m))) sub) as [sub'| | | |] eqn:Us;
      cbn [next] in U; try discriminate.
    injection U as <-.
    destruct q as [|j0 rest0].
    + cbn [descend] in D, D'. injection D as <-. injection D' as <-.
      destruct tree; reflexivity.
    + cbn [descend] in D, D'.
      destruct (instance_id_eq_dec j j0) as [->|Dj].
      * rewrite C in D. rewrite child_install_same in D'.
        apply (IH sub sub' rest0 n n' Us); [|exact D|exact D'].
        intro E. apply Ne. now subst rest0.
      * rewrite child_install_other in D' by exact Dj. congruence.
Qed.

Lemma updateAt_save_preserves_treeFits d root path e tree tree' owner node :
  TreeFits d root tree ->
  descend path tree = Some node ->
  Selected d root path owner ->
  EnvFits d owner e ->
  updateAt path (fun m => Done (save m e)) tree = Done tree' ->
  TreeFits d root tree'.
Proof.
  revert root tree tree' node.
  induction path as [|j rest IH]; intros root tree tree' node Fit D Sel Env U.
  - inversion Sel; subst. cbn [updateAt descend] in U, D.
    injection U as <-. injection D as <-.
    inversion Fit as [ent E _ Ch Sub]; subst.
    eapply FitsNode; [exact E| | |].
    + rewrite enter_save. intros [s|s] v Lv;
        [exact (Env (InstanceSlot s) v Lv)
        |cbn [lookup freshFrame] in Lv; rewrite PositiveMap.gempty in Lv; discriminate].
    + intro k. setoid_rewrite child_save. exact (Ch k).
    + intros k t T. rewrite child_save in T. exact (Sub k t T).
  - inversion Sel as [|r ent0 j0 rest0 k0 Er Jin Sel']; subst.
    cbn [updateAt descend] in U, D.
    destruct (child tree j) as [sub|] eqn:C; cbn [require next] in U; [|discriminate].
    destruct (updateAt rest (fun m => Done (save m e)) sub) as [sub'| | | |] eqn:Us;
      cbn [next] in U; try discriminate.
    injection U as <-.
    inversion Fit as [ent E Env0 Ch Sub]; subst.
    assert (ent0 = ent) by congruence. subst ent0.
    eapply FitsNode; [exact E|rewrite enter_install; exact Env0| |].
    + intro k. destruct (instance_id_eq_dec j k) as [<-|Dj].
      * rewrite child_install_same. split; [intro; eauto|intro; exact Jin].
      * rewrite child_install_other by exact Dj. exact (Ch k).
    + intros k t T. destruct (instance_id_eq_dec j k) as [<-|Dj].
      * rewrite child_install_same in T. injection T as <-.
        exact (IH j sub sub' node (Sub j sub C) D Sel' Env Us).
      * rewrite child_install_other in T by exact Dj. exact (Sub k t T).
Qed.

Lemma allocateSlot_preserves_envFits d owner e k se :
  EnvFits d owner (partialData e) ->
  (forall decl l,
    table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d) = Some decl ->
    shapeOf d (symbol_type decl) = Some l ->
    SlotLayout d owner k l) ->
  allocateSlot d e k = Done se ->
  EnvFits d owner (partialData se).
Proof.
  intros Env SL A. unfold allocateSlot in A.
  destruct (lookup (partialData e) k); cbn [next] in A; [injection A as <-; exact Env|].
  destruct (table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d)) as [decl|] eqn:Td;
    cbn [require next] in A; [|discriminate].
  destruct (shapeOf d (symbol_type decl)) as [l|] eqn:Sh;
    cbn [require next] in A; [|discriminate].
  injection A as <-. intros a v Lk.
  rewrite bindPartial_data in Lk.
  destruct (lane_slot_dec k a) as [<-|Ne].
  - rewrite lookup_bind in Lk. injection Lk as <-.
    exists l. split; [exact (SL decl l eq_refl Sh) | exact (zeroValue_valueFits l)].
  - rewrite lookup_other in Lk by exact Ne. exact (Env a v Lk).
Qed.

Lemma canonicalValue_conforms l v m :
  conforms l v = true -> conforms l (canonicalValue v m) = true.
Proof.
  revert v m. induction l as [p|r el IH]; intros [x|xs] m C; cbn in C |- *; try discriminate.
  - exact C.
  - apply andb_true_iff in C as [Len All]. apply andb_true_iff. split.
    + clear -Len. apply N.eqb_eq in Len. apply N.eqb_eq.
      assert (Hlen : forall ys o,
        List.length ((fix go (zs : list Value) (offset : N) : list Value :=
          match zs with [] => []
          | x0 :: rest => canonicalValue x0 (N.shiftr m offset) :: go rest (offset + valueWidth x0)%N
          end) ys o) = List.length ys).
      { induction ys as [|y ys IHy]; intro o; cbn; auto. }
      rewrite Hlen. exact Len.
    + clear -IH All.
      assert (Hall : forall ys o,
        forallb (conforms el) ys = true ->
        forallb (conforms el) ((fix go (zs : list Value) (offset : N) : list Value :=
          match zs with [] => []
          | x0 :: rest => canonicalValue x0 (N.shiftr m offset) :: go rest (offset + valueWidth x0)%N
          end) ys o) = true).
      { induction ys as [|y ys IHy]; intros o H; cbn in H |- *; [reflexivity|].
        apply andb_true_iff in H as [Hy Ht].
        apply andb_true_iff. exact (conj (IH y (N.shiftr m o) Hy) (IHy _ Ht)). }
      exact (Hall xs 0%N All).
Qed.

Lemma replaceLeaf_conforms l path y v v' :
  conforms l v = true ->
  replaceLeaf path y v = Some v' ->
  conforms l v' = true.
Proof.
  revert l v v'. induction path as [|j rest IH]; intros [p|r el] [x|xs] v' C R;
    cbn [conforms replaceLeaf] in C, R; try discriminate.
  - destruct (Pos.eq_dec (szWidth x) (szWidth y)) as [E|]; [|discriminate].
    injection R as <-. apply Pos.eqb_eq in C. cbn [conforms]. apply Pos.eqb_eq. congruence.
  - apply andb_true_iff in C as [Len All].
    destruct (nth_error xs j) as [u|] eqn:U; [|discriminate].
    destruct (replaceLeaf rest y u) as [u'|] eqn:Ru; [|discriminate].
    injection R as <-. cbn [conforms]. apply andb_true_iff. split.
    + assert (Hlen : List.length (setNth j u' xs) = List.length xs).
      { clear -U. revert j U. induction xs as [|x xs IHxs]; intros [|j] U; cbn in *;
          try discriminate; auto. }
      now rewrite Hlen.
    + apply forallb_forall. intros z Hz.
      clear -U Ru All Hz IH.
      revert j U All Hz. induction xs as [|x xs IHxs]; intros [|j] U All Hz;
        cbn in U, All, Hz; try discriminate.
      * apply andb_true_iff in All as [Hx Ht].
        injection U as <-. destruct Hz as [<-|Hz].
        -- exact (IH el x u' Hx Ru).
        -- rewrite forallb_forall in Ht. exact (Ht z Hz).
      * apply andb_true_iff in All as [Hx Ht].
        destruct Hz as [<-|Hz]; [exact Hx | exact (IHxs j U Ht Hz)].
Qed.

Lemma depositOne_preserves_envFits d owner e w pe :
  EnvFits d owner (partialData e) ->
  (exists l, SlotLayout d owner (slot (leaf (region w))) l) ->
  depositOne d e w = Done pe ->
  EnvFits d owner (partialData pe).
Proof.
  intros Env [lw SLw] D.
  apply depositOne_lane_exact in D as (st & old & off & raw & v & A & O & P & Dep & Vr & Eff & E).
  cbn zeta in E. subst pe.
  assert (EnvSt : EnvFits d owner (partialData st)).
  { eapply allocateSlot_preserves_envFits; [exact Env| |exact A].
    intros decl l Td Sh.
    destruct SLw as [sym [decl0 [Td0 [So _]]]].
    rewrite (slotOf_slotSymbol owner sym decl0 _ So) in Td.
    assert (decl0 = decl) by congruence. subst decl0.
    exists sym, decl. split; [exact Td0|]. split; [exact So|].
    exists (List.length (type_table d)). exact (layoutOf_sound d _ _ _ Sh). }
  intros a val Lk.
  rewrite bindPartial_data in Lk.
  destruct (lane_slot_dec (slot (leaf (region w))) a) as [<-|Ne].
  - rewrite lookup_bind in Lk. injection Lk as <-.
    destruct (EnvSt (slot (leaf (region w))) old O) as [l [SL Vf]].
    exists l. split; [exact SL|].
    pose proof (proj1 (deposited _ _ _) Dep) as [x [X [W [B [U R]]]]].
    unfold writeLeaf in R. rewrite O in R.
    destruct (replaceLeaf (positions (leaf (region w)))
      (insertBits x (startBit (region w)) (payload w)) old) as [nw|] eqn:Rep;
      cbn [option_map] in R; [|discriminate].
    injection R as <-. rewrite lookup_bind in Vr. injection Vr as <-.
    apply conforms_exact, canonicalValue_conforms.
    eapply replaceLeaf_conforms; [exact (proj2 (conforms_exact l old) Vf) | exact Rep].
  - rewrite lookup_other in Lk by exact Ne. exact (EnvSt a val Lk).
Qed.

Lemma deposit_preserves_envFits d owner e ws pe :
  EnvFits d owner (partialData e) ->
  (forall w, In w ws -> exists l, SlotLayout d owner (slot (leaf (region w))) l) ->
  deposit d e ws = Done pe ->
  EnvFits d owner (partialData pe).
Proof.
  revert e. induction ws as [|w ws IH]; intros e Env Hws D; cbn [deposit] in D.
  - injection D as <-. exact Env.
  - destruct (depositOne d e w) as [mid| | | |] eqn:D1; cbn [next] in D; try discriminate.
    apply (IH mid (depositOne_preserves_envFits d owner e w mid Env (Hws w (or_introl eq_refl)) D1)
      (fun u Hu => Hws u (or_intror Hu)) D).
Qed.

Lemma store_preserves_envFits d owner e a v pe :
  EnvFits d owner (partialData e) ->
  WriteTargetsFit d owner a v ->
  store d e a v = Done pe ->
  EnvFits d owner (partialData pe).
Proof.
  intros Env Wtf S. destruct a as [l k|l b u|l bs]; cbn [store] in S.
  - destruct (checked l v) as [x| | | |] eqn:C; cbn [next] in S; try discriminate.
    apply checked_done in C as [-> Vf]. injection S as <-.
    intros a val Lk. unfold bindFull in Lk. rewrite bindPartial_data in Lk.
    destruct (lane_slot_dec k a) as [<-|Ne].
    + rewrite lookup_bind in Lk. injection Lk as <-. exists l. exact (conj Wtf Vf).
    + rewrite lookup_other in Lk by exact Ne. exact (Env a val Lk).
  - destruct (prepare (Within l b u) v) as [pieces| | | |] eqn:P;
      cbn [next] in S; try discriminate.
    exact (deposit_preserves_envFits d owner e pieces pe Env (Wtf pieces P) S).
  - destruct (prepare (Joined l bs) v) as [pieces| | | |] eqn:P;
      cbn [next] in S; try discriminate.
    exact (deposit_preserves_envFits d owner e pieces pe Env (Wtf pieces P) S).
Qed.

Lemma commitWrites_preserves_envFits d owner e ws pe :
  EnvFits d owner (partialData e) ->
  (forall a v, In (a, v) ws -> WriteTargetsFit d owner a v) ->
  commitWrites d e ws = Done pe ->
  EnvFits d owner (partialData pe).
Proof.
  revert e. induction ws as [|[a v] ws IH]; intros e Env Hws C; cbn [commitWrites] in C.
  - injection C as <-. exact Env.
  - destruct (store d e a v) as [mid| | | |] eqn:S; cbn [next] in C; try discriminate.
    apply (IH mid (store_preserves_envFits d owner e a v mid Env (Hws a v (or_introl eq_refl)) S)
      (fun b x Hbx => Hws b x (or_intror Hbx)) C).
Qed.

Theorem applyWriteEvent_preserves_fit d s w s' :
  EventStateFit d s ->
  (forall owner, PathOwner d (write_path w) owner ->
    WriteTargetsFit d owner (write_address w) (write_value w)) ->
  applyWriteEvent d s w = Done s' ->
  EventStateFit d s'.
Proof.
  intros Fit Wtf H. unfold applyWriteEvent in H.
  destruct (descend (write_path w) s) as [node|] eqn:Dn; cbn [require next] in H; [|discriminate].
  destruct (store d (fullEnv (enter node)) (write_address w) (write_value w))
    as [after| | | |] eqn:St; cbn [next] in H; try discriminate.
  destruct (eventStateFit_descend_owner d s (write_path w) node Fit Dn) as [owner [Own Env]].
  exact (updateAt_save_preserves_treeFits d (rootInstance d) (write_path w) (partialData after)
    s s' owner node Fit Dn Own
    (store_preserves_envFits d owner (fullEnv (enter node)) (write_address w) (write_value w)
      after Env (Wtf owner Own) St) H).
Qed.

Theorem applyEffectEvent_preserves_fit d s eff s' :
  EventStateFit d s ->
  (forall w owner, In w eff -> PathOwner d (write_path w) owner ->
    WriteTargetsFit d owner (write_address w) (write_value w)) ->
  applyEffectEvent d s eff = Done s' ->
  EventStateFit d s'.
Proof.
  revert s. induction eff as [|w rest IH]; intros s Fit Wtf H; cbn [applyEffectEvent] in H.
  - injection H as <-. exact Fit.
  - apply next_done in H as [mid [W R]].
    exact (IH mid
      (applyWriteEvent_preserves_fit d s w mid Fit (fun o Ho => Wtf w o (or_introl eq_refl) Ho) W)
      (fun u o Hu Ho => Wtf u o (or_intror Hu) Ho) R).
Qed.

Theorem applyWritesAtPath_preserves_fit d path s ws s' :
  EventStateFit d s ->
  (forall owner a v, PathOwner d path owner -> In (a, v) ws -> WriteTargetsFit d owner a v) ->
  applyWritesAtPath d path s ws = Done s' ->
  EventStateFit d s'.
Proof.
  intros Fit Wtf H. unfold applyWritesAtPath in H.
  destruct (descend path s) as [node|] eqn:Dn; cbn [require next] in H; [|discriminate].
  destruct (commitWrites d (fullEnv (enter node)) ws) as [after| | | |] eqn:Cw;
    cbn [next] in H; try discriminate.
  destruct (eventStateFit_descend_owner d s path node Fit Dn) as [owner [Own Env]].
  exact (updateAt_save_preserves_treeFits d (rootInstance d) path (partialData after)
    s s' owner node Fit Dn Own
    (commitWrites_preserves_envFits d owner (fullEnv (enter node)) ws after Env
      (fun a v Hav => Wtf owner a v Own Hav) Cw) H).
Qed.

Lemma applyWriteEvent_skeleton d s w s' :
  applyWriteEvent d s w = Done s' -> sameSkeleton s s'.
Proof.
  rewrite applyWriteEvent_eq_applyWrite.
  intro H. apply next_done in H as [p [Aw [= <-]]].
  exact (applyWrite_skeleton d (fullOf s) w p Aw).
Qed.

Lemma applyEffectEvent_skeleton d s eff s' :
  applyEffectEvent d s eff = Done s' -> sameSkeleton s s'.
Proof.
  revert s. induction eff as [|w rest IH]; intros s H; cbn [applyEffectEvent] in H.
  - injection H as <-. apply sameSkeleton_refl.
  - apply next_done in H as [mid [W R]].
    eapply sameSkeleton_trans; [exact (applyWriteEvent_skeleton d s w mid W) | exact (IH mid R)].
Qed.

Lemma applyWritesAtPath_skeleton d path s ws s' :
  applyWritesAtPath d path s ws = Done s' -> sameSkeleton s s'.
Proof.
  unfold applyWritesAtPath.
  destruct (descend path s); cbn [require next]; [|discriminate].
  destruct (commitWrites d _ ws); cbn [next]; try discriminate.
  intro U. exact (updateAt_save_skeleton path s _ s' U).
Qed.

Lemma applyWriteEvent_other_vars d s w s' q n n' :
  applyWriteEvent d s w = Done s' ->
  q <> write_path w ->
  descend q s = Some n ->
  descend q s' = Some n' ->
  variables n' = variables n.
Proof.
  unfold applyWriteEvent.
  destruct (descend (write_path w) s); cbn [require next]; [|discriminate].
  destruct (store d _ _ _) as [after| | | |]; cbn [next]; try discriminate.
  intros U Ne D D'.
  exact (updateAt_descend_other_vars _ _ s s' q n n' U Ne D D').
Qed.

Lemma applyWritesAtPath_other_vars d path s ws s' q n n' :
  applyWritesAtPath d path s ws = Done s' ->
  q <> path ->
  descend q s = Some n ->
  descend q s' = Some n' ->
  variables n' = variables n.
Proof.
  unfold applyWritesAtPath.
  destruct (descend path s); cbn [require next]; [|discriminate].
  destruct (commitWrites d _ ws) as [after| | | |]; cbn [next]; try discriminate.
  intros U Ne D D'.
  exact (updateAt_descend_other_vars _ _ s s' q n n' U Ne D D').
Qed.

Lemma descend_applyWriteEvent_other d s w s' q :
  applyWriteEvent d s w = Done s' ->
  ~ pathPrefix q (write_path w) ->
  descend q s' = descend q s.
Proof.
  unfold applyWriteEvent.
  destruct (descend (write_path w) s); cbn [require next]; [|discriminate].
  destruct (store d _ _ _) as [after| | | |]; cbn [next]; try discriminate.
  intros U Out.
  exact (updateAt_save_outside _ s _ s' q U Out).
Qed.

Lemma store_preserves_present d e a v pe k val :
  store d e a v = Done pe ->
  lookup (partialData e) k = Some val ->
  exists val', lookup (partialData pe) k = Some val'.
Proof.
  intros S Lk.
  assert (DepOne : forall e0 w e1 x,
    depositOne d e0 w = Done e1 ->
    lookup (partialData e0) k = Some x ->
    exists x', lookup (partialData e1) k = Some x').
  { intros e0 w e1 x D0 L0.
    apply depositOne_lane_exact in D0 as (st & old & off & raw & v0 & A0 & O0 & P0 & Dep & Vr & Eff & E1).
    cbn zeta in E1. subst e1.
    assert (Lst : exists xs, lookup (partialData st) k = Some xs).
    { unfold allocateSlot in A0. destruct (lookup (partialData e0) _); cbn [next] in A0.
      - injection A0 as <-. eauto.
      - destruct (table_lookup _ _ _); cbn [require next] in A0; [|discriminate].
        destruct (shapeOf _ _); cbn [require next] in A0; [|discriminate].
        injection A0 as <-. rewrite bindPartial_data.
        destruct (lane_slot_dec (slot (leaf (region w))) k) as [<-|Ne].
        + rewrite lookup_bind. eauto.
        + rewrite lookup_other by exact Ne. eauto. }
    destruct Lst as [xs Lxs].
    rewrite bindPartial_data.
    destruct (lane_slot_dec (slot (leaf (region w))) k) as [<-|Ne].
    + rewrite lookup_bind. eauto.
    + rewrite lookup_other by exact Ne. eauto. }
  assert (Dep : forall ws e0 e1 x,
    deposit d e0 ws = Done e1 ->
    lookup (partialData e0) k = Some x ->
    exists x', lookup (partialData e1) k = Some x').
  { induction ws as [|w ws IH]; intros e0 e1 x D0 L0; cbn [deposit] in D0.
    - injection D0 as <-. eauto.
    - destruct (depositOne d e0 w) as [mid| | | |] eqn:D1; cbn [next] in D0; try discriminate.
      destruct (DepOne e0 w mid x D1 L0) as [xm Lxm].
      exact (IH mid e1 xm D0 Lxm). }
  destruct a as [l k0|l b u|l bs]; cbn [store] in S.
  - destruct (checked l v); cbn [next] in S; try discriminate.
    injection S as <-. unfold bindFull. rewrite bindPartial_data.
    destruct (lane_slot_dec k0 k) as [<-|Ne].
    + rewrite lookup_bind. eauto.
    + rewrite lookup_other by exact Ne. eauto.
  - destruct (prepare (Within l b u) v); cbn [next] in S; try discriminate.
    exact (Dep _ e pe val S Lk).
  - destruct (prepare (Joined l bs) v); cbn [next] in S; try discriminate.
    exact (Dep _ e pe val S Lk).
Qed.

Lemma commitWrites_preserves_present d e ws pe k val :
  commitWrites d e ws = Done pe ->
  lookup (partialData e) k = Some val ->
  exists val', lookup (partialData pe) k = Some val'.
Proof.
  revert e val. induction ws as [|[a v] ws IH]; intros e val C Lk; cbn [commitWrites] in C.
  - injection C as <-. eauto.
  - destruct (store d e a v) as [mid| | | |] eqn:S; cbn [next] in C; try discriminate.
    destruct (store_preserves_present d e a v mid k val S Lk) as [vm Lvm].
    exact (IH mid vm C Lvm).
Qed.

Lemma applyWriteEvent_preserves_allDeclared d s w s' :
  AllDeclaredPresent d s ->
  applyWriteEvent d s w = Done s' ->
  AllDeclaredPresent d s'.
Proof.
  intros Decl H path owner ns' sym decl l Own Ds' DsSym Sh.
  pose proof (applyWriteEvent_skeleton d s w s' H) as Sk.
  destruct (proj2 (Sk path) (ex_intro _ ns' Ds')) as [ns Ds].
  destruct (Decl path owner ns sym decl l Own Ds DsSym Sh) as [v Fv].
  destruct (list_eq_dec instance_id_eq_dec path (write_path w)) as [->|Ne].
  - unfold applyWriteEvent in H. rewrite Ds in H. cbn [require next] in H.
    destruct (store d (fullEnv (enter ns)) (write_address w) (write_value w))
      as [after| | | |] eqn:St; cbn [next] in H; try discriminate.
    destruct (updateAt_descend_same (write_path w) (fun n => save n (partialData after))
      s ns s' H Ds) as [out [<- Dout]].
    rewrite Ds' in Dout. injection Dout as E. subst ns'.
    destruct (store_preserves_present d (fullEnv (enter ns)) (write_address w) (write_value w)
      after (InstanceSlot sym) v St Fv) as [v' Fv'].
    exists v'. destruct ns; exact Fv'.
  - rewrite (applyWriteEvent_other_vars d s w s' path ns ns' H Ne Ds Ds'). eauto.
Qed.

Lemma applyEffectEvent_preserves_allDeclared d s eff s' :
  AllDeclaredPresent d s ->
  applyEffectEvent d s eff = Done s' ->
  AllDeclaredPresent d s'.
Proof.
  revert s. induction eff as [|w rest IH]; intros s Decl H; cbn [applyEffectEvent] in H.
  - injection H as <-. exact Decl.
  - apply next_done in H as [mid [W R]].
    exact (IH mid (applyWriteEvent_preserves_allDeclared d s w mid Decl W) R).
Qed.

Lemma applyWritesAtPath_preserves_allDeclared d path0 s ws s' :
  AllDeclaredPresent d s ->
  applyWritesAtPath d path0 s ws = Done s' ->
  AllDeclaredPresent d s'.
Proof.
  intros Decl H path owner ns' sym decl l Own Ds' DsSym Sh.
  pose proof (applyWritesAtPath_skeleton d path0 s ws s' H) as Sk.
  destruct (proj2 (Sk path) (ex_intro _ ns' Ds')) as [ns Ds].
  destruct (Decl path owner ns sym decl l Own Ds DsSym Sh) as [v Fv].
  destruct (list_eq_dec instance_id_eq_dec path path0) as [->|Ne].
  - unfold applyWritesAtPath in H. rewrite Ds in H. cbn [require next] in H.
    destruct (commitWrites d (fullEnv (enter ns)) ws) as [after| | | |] eqn:Cw;
      cbn [next] in H; try discriminate.
    destruct (updateAt_descend_same path0 (fun n => save n (partialData after))
      s ns s' H Ds) as [out [<- Dout]].
    rewrite Ds' in Dout. injection Dout as E. subst ns'.
    destruct (commitWrites_preserves_present d (fullEnv (enter ns)) ws after
      (InstanceSlot sym) v Cw Fv) as [v' Fv'].
    exists v'. destruct ns; exact Fv'.
  - rewrite (applyWritesAtPath_other_vars d path0 s ws s' path ns ns' H Ne Ds Ds'). eauto.
Qed.

(* Clean initEventTree correctness *)

Lemma initEventTree_spec d owner r s :
  initEventTree d owner r = Done s ->
  exists e,
    entry d owner = Some e /\
    variables s = overlayValues (declaredZeroMap d owner) (variables r) /\
    (forall j, In j (selected_children e) <-> exists t, child s j = Some t) /\
    (forall j t, child s j = Some t ->
      exists sub, child r j = Some sub /\ initEventTree d j sub = Done t).
Proof.
  intro H. destruct r as [rv rc].
  unfold initEventTree in H.
  destruct (entry d owner) as [e|] eqn:E; [|discriminate].
  fold initEventTree in H.
  match type of H with
  | context [?mt instanceOfKey rc] =>
      set (map_tree := mt) in H
  end.
  assert (Hmt : forall (p : positive -> InstanceId) (t t' : PositiveMap.tree HMap),
    map_tree p t = Done t' ->
    (forall k, (exists sub, PositiveMap.find k t = Some sub) <->
               (exists sub', PositiveMap.find k t' = Some sub')) /\
    (forall k sub', PositiveMap.find k t' = Some sub' ->
      exists sub, PositiveMap.find k t = Some sub /\
        initEventTree d (p k) sub = Done sub')).
  { intros p t. revert p.
    induction t as [|l IHl v r0 IHr]; intros p t' Hm;
      cbn [map_tree] in Hm.
    - injection Hm as <-. split.
      + intro k. rewrite PositiveMap.gempty. tauto.
      + intros k sub'. rewrite PositiveMap.gempty. discriminate.
    - destruct (map_tree (fun q => p (xO q)) l) as [l'| | | |] eqn:Hl;
        cbn [next] in Hm; try discriminate.
      destruct (match v with
        | None => Done None
        | Some sub => take sub' <- initEventTree d (p xH) sub; Done (Some sub')
        end) as [v'| | | |] eqn:Hv; cbn [next] in Hm; try discriminate.
      destruct (map_tree (fun q => p (xI q)) r0) as [r'| | | |] eqn:Hr;
        cbn [next] in Hm; try discriminate.
      injection Hm as <-.
      destruct (IHl _ l' Hl) as [DomL SubL].
      destruct (IHr _ r' Hr) as [DomR SubR].
      split.
      + intro k. destruct k as [q|q|]; cbn [PositiveMap.find].
        * exact (DomR q).
        * exact (DomL q).
        * destruct v as [sub|]; cbn [next] in Hv; [|injection Hv as <-; tauto].
          destruct (initEventTree d (p xH) sub) as [sub'| | | |] eqn:Hs;
            cbn [next] in Hv; try discriminate.
          injection Hv as <-. split; intro; eauto.
      + intros k sub' Fk. destruct k as [q|q|]; cbn [PositiveMap.find] in Fk.
        * exact (SubR q sub' Fk).
        * exact (SubL q sub' Fk).
        * destruct v as [sub|]; cbn [next] in Hv; [|congruence].
          destruct (initEventTree d (p xH) sub) as [sub0| | | |] eqn:Hs;
            cbn [next] in Hv; try discriminate.
          assert (sub0 = sub') by congruence. subst sub0. exists sub. exact (conj eq_refl Hs). }
  destruct (map_tree instanceOfKey rc) as [cs| | | |] eqn:Hcs;
    cbn [next] in H; try discriminate.
  destruct (_ && _) eqn:Chk; [|discriminate].
  apply andb_true_iff in Chk as [Cov InSel].
  injection H as <-.
  destruct (Hmt instanceOfKey rc cs Hcs) as [Dom Sub].
  exists e. split; [reflexivity|]. split; [reflexivity|]. split.
  - intro j. split.
    + intro Jin. rewrite forallb_forall in Cov.
      specialize (Cov j Jin). unfold child.
      destruct (PositiveMap.find (instanceKey j) cs) as [t|] eqn:Ft; [eauto|discriminate].
    + intros [t Ft]. unfold child in Ft.
      destruct (proj2 (Dom (instanceKey j)) (ex_intro _ t Ft)) as [sub Fsub].
      rewrite forallb_forall in InSel.
      specialize (InSel (instanceKey j, sub) (PositiveMap.elements_correct rc (instanceKey j) Fsub)).
      cbn [fst] in InSel. rewrite instanceOfKey_instanceKey in InSel.
      now apply memberb_exact in InSel.
  - intros j t Ft. unfold child in Ft |- *.
    destruct (Sub (instanceKey j) t Ft) as [sub [Fsub InitJ]].
    rewrite instanceOfKey_instanceKey in InitJ. eauto.
Qed.

Lemma declaredZeroMap_envFits d owner :
  EnvFits d owner (Build_Env (declaredZeroMap d owner) (PositiveMap.empty Value)).
Proof.
  intros [sym|sym] v Lk;
    [|cbn [lookup] in Lk; rewrite PositiveMap.gempty in Lk; discriminate].
  change (PositiveMap.find (symbolKey sym) (declaredZeroMap d owner) = Some v) in Lk.
  unfold declaredZeroMap in Lk.
  set (tbl := symbol_table d) in Lk at 1.
  change (PositiveMap.find (symbolKey sym) (fold_right (fun row m =>
    let s0 := fst row in
    match table_lookup symbol_id_eq_dec s0 (symbol_table d) with
    | Some decl =>
        match symbol_lifetime decl, static_value decl, slotOf owner s0 decl with
        | StaticLifetime, None, Some (InstanceSlot _) =>
            match shapeOf d (symbol_type decl) with
            | Some l => PositiveMap.add (symbolKey s0) (zeroValue l) m
            | None => m
            end
        | _, _, _ => m
        end
    | None => m
    end) (PositiveMap.empty Value) tbl) = Some v) in Lk.
  clearbody tbl. revert Lk.
  induction tbl as [|[s0 d0] rows IH]; intro Lk; cbn [fold_right fst] in Lk.
  - rewrite PositiveMap.gempty in Lk. discriminate.
  - destruct (table_lookup symbol_id_eq_dec s0 (symbol_table d)) as [decl|] eqn:Td; [|exact (IH Lk)].
    destruct (symbol_lifetime decl) eqn:Lt; [|exact (IH Lk)].
    destruct (static_value decl) eqn:Sv; [exact (IH Lk)|].
    destruct (slotOf owner s0 decl) as [[isym|lsym]|] eqn:So; try exact (IH Lk).
    destruct (shapeOf d (symbol_type decl)) as [l|] eqn:Sh; [|exact (IH Lk)].
    destruct (symbol_id_eq_dec sym s0) as [->|Ne].
    + rewrite PositiveMap.gss in Lk. injection Lk as <-.
      pose proof (slotOf_instance_slot owner s0 decl isym So) as ->.
      exists l. split.
      * exists s0, decl. split; [exact Td|]. split; [exact So|].
        exists (List.length (type_table d)). exact (layoutOf_sound d _ _ _ Sh).
      * exact (zeroValue_valueFits l).
    + rewrite PositiveMap.gso in Lk by (intro E; apply Ne; now apply symbolKey_inj).
      exact (IH Lk).
Qed.

Lemma declaredZeroMap_complete d owner sym decl l :
  DeclaredStaticSymbol d owner sym decl ->
  shapeOf d (symbol_type decl) = Some l ->
  PositiveMap.find (symbolKey sym) (declaredZeroMap d owner) = Some (zeroValue l).
Proof.
  intros [Td [Lt [Sv So]]] Sh.
  pose proof (table_lookup_in symbol_id_eq_dec sym (symbol_table d) decl Td) as Hin.
  unfold declaredZeroMap.
  assert (Go : forall rows,
    In (sym, decl) rows ->
    PositiveMap.find (symbolKey sym) (fold_right (fun row m =>
      let s0 := fst row in
      match table_lookup symbol_id_eq_dec s0 (symbol_table d) with
      | Some dc =>
          match symbol_lifetime dc, static_value dc, slotOf owner s0 dc with
          | StaticLifetime, None, Some (InstanceSlot _) =>
              match shapeOf d (symbol_type dc) with
              | Some l0 => PositiveMap.add (symbolKey s0) (zeroValue l0) m
              | None => m
              end
          | _, _, _ => m
          end
      | None => m
      end) (PositiveMap.empty Value) rows) = Some (zeroValue l)).
  { induction rows as [|[s0 d0] rows IH]; intro H; [contradiction|].
    cbn [fold_right fst].
    destruct (symbol_id_eq_dec sym s0) as [->|Ne].
    - rewrite Td, Lt, Sv, So, Sh. apply PositiveMap.gss.
    - destruct H as [Eq|H]; [injection Eq as ->; contradiction|].
      destruct (table_lookup symbol_id_eq_dec s0 (symbol_table d)) as [dc|];
        [destruct (symbol_lifetime dc); [destruct (static_value dc);
          [|destruct (slotOf owner s0 dc) as [[?|?]|];
            [destruct (shapeOf d (symbol_type dc));
              [rewrite PositiveMap.gso by (intro E; apply Ne; now apply symbolKey_inj)|]| |]]|]|];
        exact (IH H). }
  exact (Go (symbol_table d) Hin).
Qed.

Theorem initEventState_exists d r0 :
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  exists s0, initEventState d r0 = Done s0.
Proof.
  intros [Tree _]. unfold initEventState.
  apply TreeFitsEtrs_empty in Tree.
  induction Tree as [owner r e E Env Ch Sub IH].
  destruct r as [rv rc]. unfold initEventTree. rewrite E. fold initEventTree.
  match goal with
  | |- context [?mt instanceOfKey rc] =>
      set (map_tree := mt)
  end.
  assert (Hex : forall (p : positive -> InstanceId) (t : PositiveMap.tree HMap),
    (forall k sub, PositiveMap.find k t = Some sub ->
      exists sub', initEventTree d (p k) sub = Done sub') ->
    exists t', map_tree p t = Done t' /\
      (forall k, (exists sub, PositiveMap.find k t = Some sub) <->
                 (exists sub', PositiveMap.find k t' = Some sub'))).
  { intros p t. revert p.
    induction t as [|l IHl v r0 IHr]; intros p Hsub; cbn [map_tree].
    - exists (PositiveMap.Leaf HMap). split; [reflexivity|intro; tauto].
    - destruct (IHl (fun q => p (xO q))
        (fun k sub F => Hsub (xO k) sub F)) as [l' [Hl DomL]].
      destruct (IHr (fun q => p (xI q))
        (fun k sub F => Hsub (xI k) sub F)) as [r' [Hr DomR]].
      destruct v as [sub|].
      + destruct (Hsub xH sub eq_refl) as [sub' Hsub'].
        exists (PositiveMap.Node l' (Some sub') r').
        rewrite Hl, Hsub', Hr. split; [reflexivity|].
        intro k. destruct k as [q|q|]; cbn [PositiveMap.find].
        * exact (DomR q).
        * exact (DomL q).
        * split; intro; eauto.
      + exists (PositiveMap.Node l' None r').
        rewrite Hl, Hr. split; [reflexivity|].
        intro k. destruct k as [q|q|]; cbn [PositiveMap.find].
        * exact (DomR q).
        * exact (DomL q).
        * tauto. }
  destruct (Hex instanceOfKey rc
    (fun k sub F =>
      let j := instanceOfKey k in
      let Fj : child (Node rv rc) j = Some sub :=
        eq_rect _ (fun p => PositiveMap.find p rc = Some sub) F _ (eq_sym (instanceKey_inverse k)) in
      IH j sub Fj)) as [cs [Hcs Dom]].
  rewrite Hcs. cbn [next].
  assert (Cov : forallb (fun j => match PositiveMap.find (instanceKey j) cs with
    | Some _ => true | None => false end) (selected_children e) = true).
  { apply forallb_forall. intros j Jin.
    destruct (proj1 (Ch j) Jin) as [sub Fsub].
    destruct (proj1 (Dom (instanceKey j)) (ex_intro _ sub Fsub)) as [sub' Fsub'].
    now rewrite Fsub'. }
  assert (InSel : forallb (fun kv => memberb instance_id_eq_dec (instanceOfKey (fst kv))
    (selected_children e)) (PositiveMap.elements rc) = true).
  { apply forallb_forall. intros [k sub] Hin. cbn [fst].
    apply PositiveMap.elements_complete in Hin.
    apply memberb_exact, (proj2 (Ch (instanceOfKey k))).
    exists sub. unfold child. now rewrite instanceKey_inverse. }
  rewrite Cov, InSel. cbn [andb]. eauto.
Qed.

Theorem initEventState_sound d r0 s0 :
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  initEventState d r0 = Done s0 ->
  EventStateFit d s0 /\ AllDeclaredPresent d s0 /\ FlopsMatch d s0 r0.
Proof.
  intros [Tree Keys] Hinit.
  apply TreeFitsEtrs_empty in Tree.
  unfold EventStateFit, AllDeclaredPresent, FlopsMatch.
  assert (Gen : forall owner r,
    TreeFits d owner r ->
    forall s,
    PatchFits.FlopsKeys d emptyEtrs owner r ->
    initEventTree d owner r = Done s ->
    TreeFits d owner s /\
    sameSkeleton s r /\
    (forall path subowner ns sym decl l,
      Selected d owner path subowner ->
      descend path s = Some ns ->
      DeclaredStaticSymbol d subowner sym decl ->
      shapeOf d (symbol_type decl) = Some l ->
      exists v, PositiveMap.find (symbolKey sym) (variables ns) = Some v) /\
    (forall path subowner nr ns,
      Selected d owner path subowner ->
      descend path r = Some nr ->
      descend path s = Some ns ->
      forall k v, PositiveMap.find k (variables nr) = Some v ->
      exists vs, PositiveMap.find k (variables ns) = Some vs /\
        canonicalize d subowner (symbolOfKey k) vs = v)).
  { intros owner r Tr.
    induction Tr as [owner r e' E' EnvR ChR SubR IH]; intros s Kys Hi.
    destruct (initEventTree_spec d owner r s Hi) as [e [E [Vars [Ch Sub]]]].
    assert (e' = e) by congruence. subst e'.
    inversion Kys as [? B | _ Loc ChK]; subst; [discriminate|].
    assert (Rec : forall j t, child s j = Some t ->
      exists sub, child r j = Some sub /\
        TreeFits d j t /\ sameSkeleton t sub /\
        (forall path subowner ns sym decl l,
          Selected d j path subowner ->
          descend path t = Some ns ->
          DeclaredStaticSymbol d subowner sym decl ->
          shapeOf d (symbol_type decl) = Some l ->
          exists v, PositiveMap.find (symbolKey sym) (variables ns) = Some v) /\
        (forall path subowner nr ns,
          Selected d j path subowner ->
          descend path sub = Some nr ->
          descend path t = Some ns ->
          forall k v, PositiveMap.find k (variables nr) = Some v ->
          exists vs, PositiveMap.find k (variables ns) = Some vs /\
            canonicalize d subowner (symbolOfKey k) vs = v)).
    { intros j t Ft. destruct (Sub j t Ft) as [sub [Fsub Hsub]].
      pose proof (proj2 (ChK j sub Fsub)) as KysSub.
      exists sub. split; [exact Fsub|]. exact (IH j sub Fsub t KysSub Hsub). }
    assert (FitS : TreeFits d owner s).
    { eapply FitsNode; [exact E| |exact Ch|].
      - unfold enter. rewrite Vars.
        apply overlay_env_fits with (a := Node (declaredZeroMap d owner) (PositiveMap.empty HMap))
          (inputs := r).
        + exact (declaredZeroMap_envFits d owner).
        + exact EnvR.
      - intros j t Ft. destruct (Rec j t Ft) as [_ [_ [Ft' _]]]. exact Ft'. }
    split; [exact FitS|].
    split; [exact (treeFits_sameSkeleton d owner s r FitS
      (FitsNode d owner r e E EnvR ChR SubR))|].
    split.
    - intros path subowner ns sym decl l Sel Ds DsSym Sh.
      inversion Sel as [i | i e0 j rest k Ei Jin Sel']; subst.
      + cbn [descend] in Ds. injection Ds as <-.
        rewrite Vars, overlayValues_find.
        destruct (PositiveMap.find (symbolKey sym) (variables r)) as [vr|]; [eauto|].
        rewrite (declaredZeroMap_complete d subowner sym decl l DsSym Sh). eauto.
      + cbn [descend] in Ds.
        destruct (child s j) as [t|] eqn:Ft; [|discriminate].
        destruct (Rec j t Ft) as [_ [_ [_ [_ [DeclSub _]]]]].
        exact (DeclSub rest subowner ns sym decl l Sel' Ds DsSym Sh).
    - intros path subowner nr ns Sel Dr Ds k v Fv.
      inversion Sel as [i | i e0 j rest k0 Ei Jin Sel']; subst.
      + cbn [descend] in Dr, Ds. injection Dr as <-. injection Ds as <-.
        rewrite Vars, overlayValues_find, Fv.
        exists v. split; [reflexivity|].
        exact (canonicalize_identity d subowner (symbolOfKey k) v (proj2 (Loc k v Fv))).
      + cbn [descend] in Dr, Ds.
        destruct (child s j) as [t|] eqn:Ft; [|discriminate].
        destruct (child r j) as [sub0|] eqn:Fsub0; [|discriminate].
        destruct (Rec j t Ft) as [sub [Fsub [_ [_ [_ FmSub]]]]].
        rewrite Fsub0 in Fsub. injection Fsub as <-.
        exact (FmSub rest subowner nr ns Sel' Dr Ds k v Fv). }
  destruct (Gen (rootInstance d) r0 Tree s0 Keys Hinit) as [F [Sk [Decl Fm]]].
  exact (conj F (conj Decl (conj Sk Fm))).
Qed.

Theorem zeroInputs_fit d clocks :
  InputsFit d clocks (zeroInputs d clocks).
Proof.
  assert (Chk : localCheck d (rootInstance d) (inputKeyb d clocks (rootInstance d))
    (zeroInputs d clocks) = true).
  { unfold localCheck. apply forallb_forall. intros [k v] Hin.
    apply PositiveMap.elements_complete in Hin.
    cbn [fst snd variables zeroInputs] in Hin.
    revert k v Hin. induction (port_table d) as [|[pid p] rows IH]; intros k v Hin;
      cbn [fold_right snd] in Hin.
    - rewrite PositiveMap.gempty in Hin. discriminate.
    - destruct (inputKeyb d clocks (rootInstance d) (port_internal p)) eqn:Ik;
        [|exact (IH k v Hin)].
      destruct (table_lookup symbol_id_eq_dec (port_internal p) (symbol_table d))
        as [decl|] eqn:Td; [|exact (IH k v Hin)].
      destruct (shapeOf d (symbol_type decl)) as [l|] eqn:Sh;
        [|exact (IH k v Hin)].
      destruct (Pos.eq_dec k (symbolKey (port_internal p))) as [->|Ne].
      + rewrite PositiveMap.gss in Hin. injection Hin as <-.
        cbn [fst snd]. rewrite symbolOfKey_symbolKey, Ik, Td.
        unfold shapeOf in Sh. rewrite Sh. cbn [andb].
        exact (zeroValue_conforms l).
      + rewrite PositiveMap.gso in Hin by exact Ne. exact (IH k v Hin). }
  apply (checked_inputs_fit d clocks (zeroInputs d clocks) Chk).
  reflexivity.
Qed.

Theorem writeRootInputs_sound d clocks s i s' :
  EventStateFit d s ->
  writeRootInputs d clocks s i = Done s' ->
  EventStateFit d s' /\
  InputsMatch d clocks s' i /\
  InputsFit d clocks i /\
  sameSkeleton s s' /\
  (forall k, PositiveMap.find k (variables i) = None ->
    PositiveMap.find k (variables s') = PositiveMap.find k (variables s)) /\
  (forall path n n' k, path <> [] ->
    descend path s = Some n -> descend path s' = Some n' ->
    PositiveMap.find k (variables n') = PositiveMap.find k (variables n)).
Proof.
  intros Fit Hw. unfold writeRootInputs in Hw.
  destruct (localCheck d (rootInstance d) (inputKeyb d clocks (rootInstance d)) i &&
            noChildren i) eqn:Chk; [|discriminate].
  apply andb_true_iff in Chk as [Iok Noc].
  injection Hw as <-.
  pose proof (checked_inputs_fit d clocks i Iok Noc) as IFit.
  inversion Fit as [e E EnvS Ch Sub]; subst.
  split.
  - eapply FitsNode; [exact E| | |].
    + rewrite enter_save. exact (overlay_env_fits d (rootInstance d) s i EnvS (proj1 IFit)).
    + intro j. rewrite child_save. exact (Ch j).
    + intros j t T. rewrite child_save in T. exact (Sub j t T).
  - split.
    + intros k v Fv. destruct s as [vs cs]. cbn [save variables own].
      rewrite overlayValues_find, Fv. reflexivity.
    + split; [exact IFit|].
      split; [apply save_skeleton|].
      split.
      * intros k Fn. destruct s as [vs cs]. cbn [save variables own].
        now rewrite overlayValues_find, Fn.
      * intros [|j rest] n n' k Ne D D'; [contradiction|].
        rewrite save_nonempty_path in D'. congruence.
Qed.

Lemma writeRootInputs_preserves_allDeclared d clocks s i s' :
  AllDeclaredPresent d s ->
  writeRootInputs d clocks s i = Done s' ->
  AllDeclaredPresent d s'.
Proof.
  intros Decl Hw path owner ns' sym decl l Own Ds' DsSym Sh.
  unfold writeRootInputs in Hw.
  destruct (_ && _); [|discriminate]. injection Hw as <-.
  destruct path as [|j rest].
  - cbn [descend] in Ds'. injection Ds' as <-.
    destruct (Decl [] owner s sym decl l Own eq_refl DsSym Sh) as [v Fv].
    destruct s as [vs cs]. cbn [variables save own].
    rewrite overlayValues_find.
    destruct (PositiveMap.find (symbolKey sym) (variables i)) as [vi|]; eauto.
  - rewrite save_nonempty_path in Ds'.
    exact (Decl (j :: rest) owner ns' sym decl l Own Ds' DsSym Sh).
Qed.

Lemma writeRootInputs_preserves_flopsMatch d clocks s i r s' :
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r ->
  FlopsMatch d s r ->
  writeRootInputs d clocks s i = Done s' ->
  FlopsMatch d s' r.
Proof.
  intros [_ Keys] [Sk Fm] Hw.
  unfold writeRootInputs in Hw.
  destruct (localCheck d (rootInstance d) (inputKeyb d clocks (rootInstance d)) i &&
            noChildren i) eqn:Chk; [|discriminate].
  apply andb_true_iff in Chk as [Iok Noc].
  injection Hw as <-.
  pose proof (checked_inputs_fit d clocks i Iok Noc) as IFit.
  split; [eapply sameSkeleton_trans; [intro p; symmetry; apply save_skeleton | exact Sk]|].
  intros path owner nr ns' Own Dr Ds' k v Fv.
  destruct path as [|j rest].
  - cbn [descend] in Dr, Ds'. injection Dr as <-. injection Ds' as <-.
    assert (owner = rootInstance d) by (inversion Own; reflexivity). subst owner.
    inversion Keys as [? B | _ Loc _]; subst; [discriminate|].
    destruct (Fm [] (rootInstance d) r s Own eq_refl eq_refl k v Fv) as [vs [Fvs Canon]].
    destruct s as [vs0 cs0]. cbn [save variables own]. rewrite overlayValues_find.
    destruct (PositiveMap.find k (variables i)) as [vi|] eqn:Fi.
    + exfalso.
      destruct (proj1 (proj2 IFit) k vi Fi) as [si [Ki Si]].
      destruct (Loc k v Fv) as [Mi _].
      rewrite Ki, symbolOfKey_symbolKey in Mi.
      unfold maskedFlopsKeyb, flopsKeybIndexed in Mi. rewrite symbolMap_lookup in Mi.
      destruct Si as [_ [_ [p [_ [_ [_ [_ [inDecl [Lin [_ Rin]]]]]]]]]].
      rewrite Lin in Mi.
      destruct (symbol_owner inDecl), (symbol_lifetime inDecl);
        try rewrite Rin in Mi; cbn in Mi; rewrite ?Bool.andb_false_r in Mi; discriminate.
    + exists vs. exact (conj Fvs Canon).
  - rewrite save_nonempty_path in Ds'.
    exact (Fm (j :: rest) owner nr ns' Own Dr Ds' k v Fv).
Qed.

Theorem initEventStateAt_exists d clocks i0 r0 :
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  localCheck d (rootInstance d) (inputKeyb d clocks (rootInstance d)) i0 = true ->
  noChildren i0 = true ->
  exists s0, initEventStateAt d clocks i0 r0 = Done s0.
Proof.
  intros FlopsFit0 Iok Noc.
  destruct (initEventState_exists d r0 FlopsFit0) as [s_mid Hinit].
  unfold initEventStateAt. rewrite Hinit. cbn [next].
  unfold writeRootInputs. rewrite Iok, Noc. cbn [andb]. eauto.
Qed.

Lemma initEventStateAt_inputsFit d clocks i0 r0 s0 :
  initEventStateAt d clocks i0 r0 = Done s0 ->
  InputsFit d clocks i0.
Proof.
  unfold initEventStateAt. intro H.
  apply next_done in H as [mid [_ Hw]].
  unfold writeRootInputs in Hw.
  destruct (localCheck d (rootInstance d) (inputKeyb d clocks (rootInstance d)) i0 &&
            noChildren i0) eqn:Chk; [|discriminate].
  apply andb_true_iff in Chk as [Iok Noc].
  exact (checked_inputs_fit d clocks i0 Iok Noc).
Qed.

Lemma initEventStateAt_preserves_fit d clocks i0 r0 s0 :
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  initEventStateAt d clocks i0 r0 = Done s0 ->
  EventStateFit d s0.
Proof.
  intros FlopsFit0 H. unfold initEventStateAt in H.
  apply next_done in H as [mid [Hinit Hw]].
  destruct (initEventState_sound d r0 mid FlopsFit0 Hinit) as [FitMid _].
  exact (proj1 (writeRootInputs_sound d clocks mid i0 s0 FitMid Hw)).
Qed.

Lemma initEventStateAt_all_present d clocks i0 r0 s0 :
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  initEventStateAt d clocks i0 r0 = Done s0 ->
  AllDeclaredPresent d s0.
Proof.
  intros FlopsFit0 H. unfold initEventStateAt in H.
  apply next_done in H as [mid [Hinit Hw]].
  destruct (initEventState_sound d r0 mid FlopsFit0 Hinit) as [_ [DeclMid _]].
  exact (writeRootInputs_preserves_allDeclared d clocks mid i0 s0 DeclMid Hw).
Qed.

Lemma initEventStateAt_flopsMatch d clocks i0 r0 s0 :
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  initEventStateAt d clocks i0 r0 = Done s0 ->
  FlopsMatch d s0 r0.
Proof.
  intros FlopsFit0 H. unfold initEventStateAt in H.
  apply next_done in H as [mid [Hinit Hw]].
  destruct (initEventState_sound d r0 mid FlopsFit0 Hinit) as [_ [_ FmMid]].
  exact (writeRootInputs_preserves_flopsMatch d clocks mid i0 r0 s0 FlopsFit0 FmMid Hw).
Qed.

Lemma initEventStateAt_inputsMatch d clocks i0 r0 s0 :
  initEventStateAt d clocks i0 r0 = Done s0 ->
  InputsMatch d clocks s0 i0.
Proof.
  intro H. unfold initEventStateAt in H.
  apply next_done in H as [mid [_ Hw]].
  unfold writeRootInputs in Hw.
  destruct (_ && _); [|discriminate].
  injection Hw as <-.
  intros k v Fv. destruct mid as [vs cs]. cbn [save variables own].
  rewrite overlayValues_find, Fv. reflexivity.
Qed.

Theorem initEventStateAt_sound d clocks i0 r0 s0 :
  PatchFits.FlopsFit d emptyEtrs (rootInstance d) r0 ->
  initEventStateAt d clocks i0 r0 = Done s0 ->
  EventStateFit d s0 /\
  AllDeclaredPresent d s0 /\
  FlopsMatch d s0 r0 /\
  InputsMatch d clocks s0 i0 /\
  InputsFit d clocks i0.
Proof.
  intros FlopsFit0 H.
  pose proof (initEventStateAt_inputsFit d clocks i0 r0 s0 H) as Ifit.
  exact (conj (initEventStateAt_preserves_fit d clocks i0 r0 s0 FlopsFit0 H)
        (conj (initEventStateAt_all_present d clocks i0 r0 s0 FlopsFit0 H)
        (conj (initEventStateAt_flopsMatch d clocks i0 r0 s0 FlopsFit0 H)
        (conj (initEventStateAt_inputsMatch d clocks i0 r0 s0 H) Ifit)))).
Qed.

Lemma eventStateEq_of_all_known d p s1 s2 :
  WF d ->
  StateMatches d p s1 ->
  StateMatches d p s2 ->
  (forall path n1 n2 k,
    descend path s1 = Some n1 -> descend path s2 = Some n2 ->
    (PositiveMap.find k (variables n1) = None <->
     PositiveMap.find k (variables n2) = None)) ->
  (forall path n1 k v1,
    descend path s1 = Some n1 ->
    PositiveMap.find k (variables n1) = Some v1 ->
    forall bit, (bit < valueWidth v1)%N ->
      exists b, laneObservation p path k bit = Some b) ->
  EventStateEq s1 s2.
Proof.
  intros W M1 M2 SameDom Known.
  pose proof (stateMatches_refines d p s1 M1) as R1.
  pose proof (stateMatches_refines d p s2 M2) as R2.
  destruct M1 as [Fit1 [Sk1 _]]. destruct M2 as [Fit2 [Sk2 _]].
  split; [exact (eventStateFit_sameSkeleton d s1 s2 Fit1 Fit2)|].
  intros path n1 n2 k D1 D2.
  destruct (PositiveMap.find k (variables n1)) as [v1|] eqn:F1;
  destruct (PositiveMap.find k (variables n2)) as [v2|] eqn:F2;
    try reflexivity.
  - f_equal.
    destruct (eventStateFit_descend_owner d s1 path n1 Fit1 D1) as [o1 [Own1 Env1]].
    destruct (eventStateFit_descend_owner d s2 path n2 Fit2 D2) as [o2 [Own2 Env2]].
    assert (o1 = o2) by exact (pathOwner_det d path o1 o2 Own1 Own2). subst o2.
    destruct (Env1 (InstanceSlot (symbolOfKey k)) v1
      ltac:(cbn [lookup enter own]; now rewrite symbolOfKey_inverse, F1))
      as [l1 [SL1 Vf1]].
    destruct (Env2 (InstanceSlot (symbolOfKey k)) v2
      ltac:(cbn [lookup enter own]; now rewrite symbolOfKey_inverse, F2))
      as [l2 [SL2 Vf2]].
    destruct SL1 as [sym1 [decl1 [Td1 [So1 At1]]]].
    destruct SL2 as [sym2 [decl2 [Td2 [So2 At2]]]].
    pose proof (slotOf_instance_slot o1 sym1 decl1 (symbolOfKey k) So1) as <-.
    pose proof (slotOf_instance_slot o1 sym2 decl2 (symbolOfKey k) So2) as <-.
    assert (decl1 = decl2) by congruence. subst decl2.
    destruct W as [[TU [FU _]] _].
    destruct At1 as [h1 H1]. destruct At2 as [h2 H2].
    assert (l1 = l2) by exact (layout_unique d TU FU _ _ _ _ _ H1 H2). subst l2.
    pose proof (proj2 (conforms_exact l1 v1) Vf1) as Cf1.
    pose proof (proj2 (conforms_exact l1 v2) Vf2) as Cf2.
    assert (W12 : linearWidth v1 = linearWidth v2)
      by (rewrite (linearWidth_conforms l1 v1 Cf1), (linearWidth_conforms l1 v2 Cf2); reflexivity).
    assert (Hobs : forall bit, (bit < valueWidth v1)%N ->
      N.testbit (linearValue v1) bit = N.testbit (linearValue v2) bit).
    { intros bit Bit.
      destruct (Known path n1 k v1 D1 F1 bit Bit) as [b ObsP].
      pose proof (R1 path k bit b ObsP) as O1.
      pose proof (R2 path k bit b ObsP) as O2.
      rewrite (laneObservation_fullOf_present s1 path k bit n1 v1 D1 F1
        ltac:(rewrite linearWidth_eq_valueWidth; exact Bit)) in O1.
      rewrite (laneObservation_fullOf_present s2 path k bit n2 v2 D2 F2
        ltac:(rewrite <- W12, linearWidth_eq_valueWidth; exact Bit)) in O2.
      congruence. }
    assert (H12 : ValueLaneLe v1 (fullMask v1) v2 (fullMask v2)).
    { apply (valueLaneLe_of_conforms_observations l1 v1 v2 _ _ Cf1 Cf2).
      intros bit Bit _. split.
      - unfold fullMask. apply N.ones_spec_low.
        rewrite (valueWidth_eq_linearWidth v2), <- W12, <- (valueWidth_eq_linearWidth v1).
        exact Bit.
      - exact (Hobs bit Bit). }
    assert (H21 : ValueLaneLe v2 (fullMask v2) v1 (fullMask v1)).
    { apply (valueLaneLe_of_conforms_observations l1 v2 v1 _ _ Cf2 Cf1).
      intros bit Bit _.
      assert (Bit1 : (bit < valueWidth v1)%N)
        by (rewrite valueWidth_eq_linearWidth, W12, <- valueWidth_eq_linearWidth; exact Bit).
      split.
      - unfold fullMask. apply N.ones_spec_low. exact Bit1.
      - symmetry. exact (Hobs bit Bit1). }
    pose proof (valueLaneLe_canonical_eq v1 (fullMask v1) v2 (fullMask v2) H12 H21) as Hceq.
    rewrite (canonicalValue_known v1 (fullMask v1) (proj2 (coversWidth_iff _ _) (N.land_diag _))) in Hceq.
    rewrite (canonicalValue_known v2 (fullMask v2) (proj2 (coversWidth_iff _ _) (N.land_diag _))) in Hceq.
    exact Hceq.
  - exfalso. pose proof (proj2 (SameDom path n1 n2 k D1 D2) F2). congruence.
  - exfalso. pose proof (proj1 (SameDom path n1 n2 k D1 D2) F1). congruence.
Qed.
