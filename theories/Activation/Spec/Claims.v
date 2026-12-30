Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap Cyclith.Activation.Exec.Operands.
Require Import Cyclith.Activation.Spec.Bits Cyclith.Activation.Spec.Storage Cyclith.Activation.Spec.Operands.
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

(* Materialization, reads, and local call frames. *)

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

Definition FrameBinding : Prop := forall fs vs n f v,
  NoDup (map formal_symbol fs) -> nth_error fs n = Some f -> nth_error vs n = Some v ->
  lookup (frame fs vs) (LocalSlot (formal_symbol f)) = Some v.

Definition FramePrivate : Prop := forall fs vs i,
  lookup (frame fs vs) (InstanceSlot i) = None /\
  (~ In i (map formal_symbol fs) -> lookup (frame fs vs) (LocalSlot i) = None).
