Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Spec.Storage Cyclith.Activation.Spec.Operators Cyclith.Activation.Spec.Eval.
Import ListNotations.

(* IEEE §§4.9.4, 7.4, 11.5. Only coordinates survive capture. Packed
   offsets count from the LSB, array positions from the declared left.
   A one-element slice is not an element. *)
Inductive Region := Lanes : Z -> positive -> Region
  | ElementAt : nat -> Region | ArrayPart : nat -> nat -> Region.
Inductive Address := RootAt : Layout -> Slot -> Address
  | Within : Layout -> Address -> Region -> Address
  | Joined : Layout -> Addresses -> Address
with Addresses := NoMore | More : Address -> Addresses -> Addresses.
Definition addressLayout a := match a with
  | RootAt l _ | Within l _ _ | Joined l _ => l end.
Definition targetType x := exprType (targetView x).

Definition Located d t l w u := match l with
  | Packed p => exists r stride i j,
      dimension d (List.length (type_table d)) t = Some (r,stride) /\ Bounds r w i j /\
      u = Lanes (Z.of_N (extent r - 1 - j) * Z.pos stride)%Z (N.succ_pos (j-i) * stride)%positive
  | Unpacked r _ => exists i j, Bounds r w i j /\
      u = match w with
          | Single _ => ElementAt (N.to_nat i)
          | _ => ArrayPart (N.to_nat i) (S (N.to_nat (j-i))) end end.
Definition FieldRegion d fi u := exists f p,
  table_lookup field_id_eq_dec fi (field_table d) = Some f /\
  packedAtb d (field_type f) = Some p /\
  u = Lanes (Z.of_N (packed_lsb_offset f)) (packed_width p).
Definition Destination d owner i k := exists s,
  table_lookup symbol_id_eq_dec i (symbol_table d) = Some s /\
  static_value s = None /\ Writable (value_role s) /\ slotOf owner i s = Some k.

(* Resolution does not require a previous binding. Permissions and typing
   come from WFTarget, UsesOK and the enclosing driver. Disjointness is
   a separate condition on physical destinations. *)
Section Capture.
Context (d : TypedDesign) (owner : InstanceId) (body : Body) (env : Env).
Fixpoint Resolves (x : LValue) (a : Address) : Prop :=
  exists l, shapeOf d (targetType x) = Some l /\
  match x with
  | LSymbol _ i => exists k, Destination d owner i k /\ a = RootAt l k
  | LSelect _ y s => exists b, Resolves y b /\ exists w, WindowEval d owner body env s w /\
      exists u, Located d (targetType y) (addressLayout b) w u /\ a = Within l b u
  | LMember _ y fi => exists b, Resolves y b /\ exists u, FieldRegion d fi u /\ a = Within l b u
  | LConcat _ ys => exists bs, ResolveAll ys bs /\ a = Joined l bs end
with ResolveAll (xs : LValueSeq) (aa : Addresses) : Prop := match xs with
  | LNil => aa = NoMore
  | LCons x rest => exists a, Resolves x a /\ exists tail, ResolveAll rest tail /\ aa = More a tail end.
End Capture.

(* A packed destination decomposes into high-to-low segments. For a
   selected array element, rebase through any enclosing unpacked slice.
   IEEE A.8.5 admits a concatenation of lvalues, not a select on a
   concatenation. Nested concatenations still keep their source order. *)
Record Segment := { leaf : LeafAddr; startBit : Z; spanWidth : positive }.
Definition bitLimit s := (startBit s + Z.pos (spanWidth s))%Z.
Definition Covers s a i := leaf s = a /\ (startBit s <= i < bitLimit s)%Z.
Definition Apart s t := forall a i, Covers s a i -> ~ Covers t a i.
Fixpoint Separate (ss : list Segment) : Prop := match ss with
  | [] => True | h :: t => Forall (Apart h) t /\ Separate t end.

(* Trace a packed interval backwards through the captured coordinates.
   The path is in declaration order and the interval is LSB-relative. *)
Fixpoint Traces (a : Address) path (lo : Z) (n : positive) s : Prop := match a with
  | RootAt _ k => s = Build_Segment (Build_LeafAddr k path) lo n
  | Within _ b (Lanes i _) => Traces b path (i + lo)%Z n s
  | Within _ b (ElementAt i) => Traces b (i :: path) lo n s
  | Within _ b (ArrayPart i count) => exists j rest,
      path = j :: rest /\ (j < count)%nat /\ Traces b ((i+j)%nat :: rest) lo n s
  | Joined _ _ => False end.
Fixpoint Segments (a : Address) (ss : list Segment) : Prop := match a with
  | Joined _ aa => SegmentsAll aa ss
  | _ => exists p s, addressLayout a = Packed p /\
      Traces a [] 0%Z (packed_width p) s /\ ss = [s] end
with SegmentsAll (aa : Addresses) (ss : list Segment) : Prop := match aa with
  | NoMore => ss = []
  | More a tail => exists hs, Segments a hs /\ exists ts, SegmentsAll tail ts /\ ss = List.app hs ts end.
