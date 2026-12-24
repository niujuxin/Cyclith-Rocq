Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap Cyclith.Activation.Exec.Conversion.
Require Import Cyclith.Activation.Spec.Rules Cyclith.Activation.Spec.Bits Cyclith.Activation.Spec.Storage.
Require Import Cyclith.Activation.Spec.Operands Cyclith.Activation.Spec.Operators Cyclith.Activation.Spec.Eval.
Require Import Cyclith.Activation.Exec.Operands Cyclith.Activation.Exec.Operators Cyclith.Activation.Exec.Eval.
Require Import Cyclith.Activation.Spec.Address.
Require Import Cyclith.Activation.Exec.Address.
Require Import Cyclith.Activation.Spec.Deposit.
Require Import Cyclith.Activation.Exec.Deposit.
Require Import Cyclith.Activation.Spec.Assignment.
Require Import Cyclith.Activation.Exec.Assignment.
Require Import Cyclith.Activation.Spec.Output.
Require Import Cyclith.Activation.Exec.Output.
Require Import Cyclith.Activation.Spec.Control Cyclith.Activation.Spec.Statement.
Require Import Cyclith.Activation.Exec.Control.
Require Import Cyclith.Activation.Exec.Statement.
Local Open Scope Z_scope.

(* Packed observations: widths, interpretation, order and bounds. *)

Definition WidthExact : Prop := forall w v x,
  atWidth w v = Some x <-> v = Build_SzBits w x.

Definition ToLSBUnsigned : Prop := forall n (x : bits n) (Hn : 0 <= n),
  unsignedDigits (toLSB x) = Zmod.unsigned x.

Definition ToLSBSigned : Prop := forall n (x : bits n) (Hn : 0 < n),
  signedDigits (toLSB x) = Zmod.signed x.

Definition ToLSBCat : Prop := forall h l (hi : bits (Z.pos h)) (lo : bits (Z.pos l)),
  toLSB (catBits hi lo) = List.app (toLSB lo) (toLSB hi).

Definition SliceExact : Prop := forall n start w (x : bits n) y,
  sliceBits start w x = Some y <->
  0 <= start /\ start + Z.pos w <= n /\
  forall i, 0 <= i < Z.pos w -> lane y i = lane x (start + i).

(* Declared indices and already resolved storage addresses. *)

Definition PositionSpec : Prop := forall r i n,
  position r i = Some n <->
  (n < extent r)%N /\ i = indexAt r n.

Definition PackedOffsetSpec : Prop := forall r stride i off,
  packedOffset r stride i = Some off <->
  exists n, (n < extent r)%N /\ i = indexAt r n /\
    off = (Z.of_N (extent r - 1 - n) * Z.pos stride)%Z.

Definition ReadWidthExact : Prop := forall e a w x,
  readWidth e a w = ReadBits x <->
  readLeaf e a = Some (Build_SzBits w x).

Definition ReadWidthPresent : Prop := forall e a v l p,
  lookup e (slot a) = Some v -> ValueFits l v ->
  layoutAt (positions a) l = Some (Packed p) ->
  exists x, readWidth e a (packed_width p) = ReadBits x.

Definition WriteLeafDomain : Prop := forall e a y,
  (exists e', writeLeaf e a y = Some e') <->
  exists x, readLeaf e a = Some x /\ szWidth x = szWidth y.

Definition WriteLeafSame : Prop := forall e a y e',
  writeLeaf e a y = Some e' -> readLeaf e' a = Some y.

Definition WriteLeafOther : Prop := forall e a b y e',
  writeLeaf e a y = Some e' -> a <> b ->
  readLeaf e' b = readLeaf e b.

(* Only selected children form state paths. Initialization builds the shape. *)

Definition SelectedPath : Prop := forall d i m path k,
  TreeFits d i m -> Selected d i path k ->
  exists t, descend path m = Some t /\ TreeFits d k t.

Definition DescendSelected : Prop := forall d i m path t,
  TreeFits d i m -> descend path m = Some t ->
  exists k, Selected d i path k /\ TreeFits d k t.

Definition InitialTreeRoot : Prop := forall d i,
  WF d -> In i (roots d) ->
  exists m, initialTree d i = Some m /\ TreeFits d i m.

(* Local arithmetic and two captured writes. *)

Definition DivRemExact : Prop := forall a b q r,
  DivRem a b q r <->
  b <> 0 /\ a = b * q + r /\ Z.abs r < Z.abs b /\
  (r = 0 \/ Z.sgn r = Z.sgn a).

Definition ResizeBinding : Prop := forall w m (x : bits w) sign i, 0 < w -> 0 <= i < m ->
  lane (resizeBits m sign x) i = Resize w i sign (lane x).

Definition WriteBinding : Prop := forall w (x m a k b : bits w) i, 0 <= i < w ->
  lane (patch (patch x m a) k b) i =
  LastWrite (lane x i) (lane m i) (lane a i) (lane k i) (lane b i).

(* One ordinary packed conversion. The two type lookups are premises. *)

Definition ConvertExact : Prop := forall k p q x y,
  convertPacked k p q x = Some y <-> Converted k p q x y.

Definition ConversionBinding : Prop := forall d a cv e p q x y,
  WFExpr d (EConvert a cv e) (Packed q) ->
  packedAtb d (exprType e) = Some p -> packedAtb d (result_type a) = Some q ->
  (runConversion d cv x = Some y <-> Converted (conversion_kind cv) p q x y).

Definition ConversionProgress : Prop := forall d a cv e p q x,
  WFExpr d (EConvert a cv e) (Packed q) ->
  packedAtb d (exprType e) = Some p -> packedAtb d (result_type a) = Some q ->
  szWidth x = packed_width p -> exists y, runConversion d cv x = Some y.

(* materialization and reads. *)
Definition ConstantExact : Prop := forall l c v,
  materialize l c = Done v <-> Represents l c v.
Definition ConstantDomain : Prop := forall l c,
  (exists v, materialize l c = Done v) <-> Fits l c /\ Known l c.
Definition ConstantLayout : Prop := forall l c v,
  Represents l c v -> ValueFits l v.
Definition ReadExact : Prop := forall d owner env i l v,
  runRead d owner env i l = Done v <-> Reads d owner env i l v.
Definition ReadVisible : Prop := forall d owner env i l v site o s a,
  UniqueKeys (symbol_table d) -> Visible d o (Ref site i) ->
  table_lookup symbol_id_eq_dec i (symbol_table d) = Some s -> static_value s = None ->
  slotOf owner i s = Some a ->
  (runRead d owner env i l = Done v <->
   symbol_owner s = o /\ AtSite d site (symbol_scope s) /\ lookup env a = Some v /\ ValueFits l v).

(* local observations and demanded operands. *)
Definition DivisionPair : Prop := forall p x y q r,
  DivRem (integer p x) (integer p y) q r ->
  binary BDiv p x y = Some (atInput x q) /\ binary BMod p x y = Some (atInput x r).
Definition ShiftLanes : Prop := forall left arith x y i, 0 <= i < Z.pos (szWidth x) ->
  lane (szValue (shift left arith x y)) i =
  let j := if left then i - raw y else i + raw y in
  if (0 <=? j) && (j <? Z.pos (szWidth x)) then lane (szValue x) j
  else if negb left && arith then lane (szValue x) (Z.pos (szWidth x)-1) else false.
Definition BoundsExact : Prop := forall r w i j,
  bounds r w = Done (i,j) <-> Bounds r w i j.
Definition SelectionExact : Prop := forall d t a w v,
  selectValue d t a w = Done v <-> SelectedValue d t a w v.
Definition MemberExact : Prop := forall d f x v,
  memberValue d f x = Done v <-> Member d f x v.
Definition ConcatOrder : Prop := forall xs z,
  concatenate (map VBits xs) = Some z ->
  toLSB (szValue z) = flat_map (fun x => toLSB (szValue x)) (rev xs).

(* the body relation and runner are supplied by the statement layer. *)
Definition FrameBinding : Prop := forall fs vs n f v,
  NoDup (map formal_symbol fs) -> nth_error fs n = Some f -> nth_error vs n = Some v ->
  lookup (frame fs vs) (LocalSlot (formal_symbol f)) = Some v.
Definition FramePrivate : Prop := forall fs vs i,
  lookup (frame fs vs) (InstanceSlot i) = None /\
  (~ In i (map formal_symbol fs) -> lookup (frame fs vs) (LocalSlot i) = None).
Definition InvocationExact : Prop := forall d (R : Body) (run : Runner) fn vs v,
  (forall f e out, run f e = Done out <-> R f e out) ->
  (invoke d run fn vs = Done v <-> Invoked d R fn vs v).
Definition ExpressionExact : Prop := forall d owner (R : Body) (run : Runner) env x v,
  (forall f e out, run f e = Done out <-> R f e out) ->
  (runExpr d owner run env x = Done v <-> Eval d owner R env x v).
Definition ExpressionLayout : Prop := forall d owner R env x v,
  Eval d owner R env x v -> exists l, shapeOf d (exprType x) = Some l /\ ValueFits l v.
Definition ExpressionLocal : Prop := forall d owner run e f x,
  Agrees d owner e f (refs None x) -> runExpr d owner run e x = runExpr d owner run f x.
Definition ExpressionEquiv : Prop := forall d owner run e f x,
  EnvEquiv e f -> runExpr d owner run e x = runExpr d owner run f x.

Definition ExpressionDeterministic : Prop := forall d owner (R : Body) (run : Runner) env x v w,
  (forall f e out, run f e = Done out <-> R f e out) ->
  Eval d owner R env x v -> Eval d owner R env x w -> v = w.
Definition DepthStable : Prop := forall d owner n m env x, (n <= m)%nat ->
  evaluate d owner n env x <> Exhausted -> evaluate d owner n env x = evaluate d owner m env x.
Definition FiniteExact : Prop := forall d owner env x v,
  FiniteEval d owner env x v <-> exists n, forall m, (n <= m)%nat -> evaluate d owner m env x = Done v.
Definition FiniteDeterministic : Prop := forall d owner env x v w,
  FiniteEval d owner env x v -> FiniteEval d owner env x w -> v = w.

Definition TypedResult : Prop := forall d owner run env x v l,
  UniqueKeys (type_table d) -> WFExpr d x l ->
  runExpr d owner run env x = Done v -> ValueFits l v.
Definition LogicalDemand : Prop := forall d owner R env a x y p q b,
  shapeOf d (result_type a) = Some (Packed q) -> packed_width q = 1%positive ->
  packedAtb d (exprType x) = Some p ->
  (Eval d owner R env (EBinary a BLogicalAnd x y) (VBits (flag b)) <->
    LogicalAnd (fun t => exists u, Eval d owner R env x (VBits u) /\ nonzero u = t)
               (fun t => exists u, Eval d owner R env y (VBits u) /\ nonzero u = t) b).
Definition BinaryDomain : Prop := forall op p x y,
  (exists z, binary op p x y = Some z) <->
  ((op = BDiv \/ op = BMod) -> integer p y <> 0).

(* resolve demanded indices once, independently of old storage. *)
Definition RegionExact : Prop := forall d t l w u,
  locate d t l w = Done u <-> Located d t l w u.
Definition TargetExact : Prop := forall d owner (R : Body) (run : Runner) env x a,
  (forall f e out, run f e = Done out <-> R f e out) ->
  (resolveTarget d owner run env x = Done a <-> Resolves d owner R env x a).
Definition TargetObservation : Prop := forall d owner run env x a,
  resolveTarget d owner run env x = Done a ->
  readAddress env a = runExpr d owner run env (targetView x).
Definition TargetLayout : Prop := forall d owner run env x a v l o,
  UniqueKeys (type_table d) -> WFTarget d o x l ->
  resolveTarget d owner run env x = Done a -> readAddress env a = Done v -> ValueFits l v.

Definition TraceExact : Prop := forall a path lo n s,
  traceSegment a path lo n = Some s <-> Traces a path lo n s.
Definition SeparateExact : Prop := forall ss, separateb ss = true <-> Separate ss.
Definition PackedPlanExact : Prop := forall a ss,
  packedPlan a = Done ss <-> Segments a ss /\ Separate ss.

(* converted data and the physical effects of a single assignment. *)
Definition SplitExact : Prop := forall x ss top ws,
  splitPacked x ss top = Done ws <-> SplitAt x ss top ws.
Definition PlacementExact : Prop := forall a v ws,
  prepare a v = Done ws <-> Placement a v ws.
Definition InsertLanes : Prop := forall x lo y i,
  0 <= lo -> lo + Z.pos (szWidth y) <= Z.pos (szWidth x) -> 0 <= i < Z.pos (szWidth x) ->
  lane (szValue (insertBits x lo y)) i =
    if (lo <=? i) && (i <? lo + Z.pos (szWidth y))
    then lane (szValue y) (i-lo) else lane (szValue x) i.
Definition DepositDomain : Prop := forall e ws,
  (exists e', deposit e ws = Done e') <-> Forall (Ready e) ws.
Definition DepositEffect : Prop := forall e ws e',
  Separate (map region ws) -> deposit e ws = Done e' -> Effect e ws e'.
Definition DepositFits : Prop := forall d owner e ws e',
  EnvFits d owner e -> deposit e ws = Done e' -> EnvFits d owner e'.
Definition StoreEffect : Prop := forall e a v e', store e a v = Done e' ->
  Stored e a v e'.

(* one resolved destination and its converted data, before scheduling. *)
Definition RhsObservation : Prop := forall d owner run env a addr,
  RhsForm a -> resolveTarget d owner run env (assignment_target a) = Done addr ->
  runRhs d owner run env addr (assignment_rhs a) = runExpr d owner run env (rhsView a).
Definition UpdateExact : Prop := forall env addr op v,
  runUpdate env addr op = Done v <-> exists x y,
    readAddress env addr = Done (VBits x) /\ StepsByOne op x y /\ v = VBits y.
Definition CaptureExact : Prop := forall d owner (R : Body) (run : Runner) env o k stmt addr v,
  (forall f e out, run f e = Done out <-> R f e out) -> WFStmt d o k stmt ->
  (captureWrite d owner run env stmt = Done (addr,v) <-> Captures d owner R env stmt addr v).
Definition CaptureLayout : Prop := forall d owner run env o k stmt addr v,
  UniqueKeys (type_table d) -> WFStmt d o k stmt ->
  captureWrite d owner run env stmt = Done (addr,v) -> ValueFits (addressLayout addr) v.
Definition CaptureEffect : Prop := forall d owner (R : Body) (run : Runner) env o k stmt addr v after,
  (forall f e out, run f e = Done out <-> R f e out) -> WFStmt d o k stmt ->
  captureWrite d owner run env stmt = Done (addr,v) -> store env addr v = Done after ->
  Captures d owner R env stmt addr v /\ Stored env addr v after.

(* complete child values and directed parent-side output connections. *)
Definition OutputExact : Prop := forall d childValue ctx v,
  runOutput d childValue ctx = Done v <-> OutputEval d childValue ctx v.
Definition OutputProgress : Prop := forall d i ctx l childValue,
  outputb d i ctx = true -> shapeOf d i = Some l -> ValueFits l childValue ->
  exists v, runOutput d childValue ctx = Done v.
Definition OutputLayout : Prop := forall d parent run env port binding childValue a v,
  UniqueKeys (type_table d) -> BindingOK d parent port binding ->
  captureOutput d parent run env binding childValue = Done (Some (a,v)) ->
  ValueFits (addressLayout a) v.
Definition TransferExact : Prop := forall d parent (R : Body) (run : Runner) env binding childValue write,
  (forall f e out, run f e = Done out <-> R f e out) ->
  (captureOutput d parent run env binding childValue = Done write <->
    OutputTransfer d parent R env binding childValue write).
Definition TransferEffect : Prop := forall d parent (R : Body) (run : Runner) env binding childValue write after,
  (forall f e out, run f e = Done out <-> R f e out) ->
  captureOutput d parent run env binding childValue = Done write -> storeOutput env write = Done after ->
  OutputTransfer d parent R env binding childValue write /\ OutputEffect env write after.

(* sequential activations and ordered issue. *)
Definition StoreExact : Prop := forall e a v after,
  store e a v = Done after <-> Stores e a v after.
Definition LocalFresh : Prop := forall e i,
  lookup (forgetLocal e i) (LocalSlot i) = None /\
  forall a, a <> LocalSlot i -> lookup (forgetLocal e i) a = lookup e a.
Definition ChoiceExact : Prop := forall d owner (R : Body) (run : Runner) e sel q cs fallback found result,
  (forall f env out, run f env = Done out <-> R f env out) ->
  (choose d owner run e sel q cs fallback found = Done result <->
   Selects d owner R e sel q cs fallback found result).
Definition StatementExact : Prop := forall d owner h s e out ws,
  runStmt d owner h s e = Done (out,ws) <-> Derives d owner h s e out ws.
Definition SequenceExact : Prop := forall d owner h xs e out ws,
  runSeq (runStmt d owner h) xs e = Done (out,ws) <-> ExecutesSeq (Derives d owner h) xs e out ws.
Definition FunctionExact : Prop := forall d owner h f e out,
  statementBody (runStmt d owner h) f e = Done out <-> FunctionStep (Derives d owner h) f e out.
Definition ExecutionStable : Prop := forall d owner n m s e, (n <= m)%nat ->
  runStmt d owner n s e <> Exhausted -> runStmt d owner n s e = runStmt d owner m s e.
Definition ExecutionExact : Prop := forall d owner s e out ws,
  FiniteExecution d owner s e out ws <-> exists n, forall m, (n <= m)%nat ->
    runStmt d owner m s e = Done (out,ws).
Definition ExecutionDeterministic : Prop := forall d owner s e x xs y ys,
  FiniteExecution d owner s e x xs -> FiniteExecution d owner s e y ys -> x = y /\ xs = ys.
Definition CommitExact : Prop := forall e ws after,
  commitWrites e ws = Done after <-> Commits e ws after.
Definition CommitAppend : Prop := forall e first rest,
  commitWrites e (first ++ rest) = next (commitWrites e first) (fun mid => commitWrites mid rest).
Definition CommitLast : Prop := forall e ws after key i,
  commitWrites e ws = Done after -> forall b,
    LastLane ws key i (readLane e key i) b <-> b = readLane after key i.
Definition CommitFits : Prop := forall d owner e ws after,
  EnvFits d owner e -> Forall (WritableLayout d owner) ws ->
  commitWrites e ws = Done after -> EnvFits d owner after.
Definition CommitEquiv : Prop := forall e f ws after,
  EnvEquiv e f -> commitWrites e ws = Done after ->
  exists other, commitWrites f ws = Done other /\ EnvEquiv after other.
Definition StatementEquiv : Prop := forall d owner h s e f out ws,
  EnvEquiv e f -> runStmt d owner h s e = Done (out,ws) ->
  exists other, runStmt d owner h s f = Done (other,ws) /\ ExitEquiv out other.
