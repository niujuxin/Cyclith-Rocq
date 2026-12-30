From Stdlib Require Import FMapPositive Lia.
Require Export Cyclith.IR.IR Cyclith.Check.Core.Layout Cyclith.Check.Core.CoreWF.
Require Export Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap Cyclith.Activation.Exec.Operands Cyclith.Activation.Exec.Operators.
Require Export Cyclith.Activation.Exec.Region Cyclith.Activation.Exec.Prepare Cyclith.Activation.Exec.Invoke.
Require Export Cyclith.Activation.Spec.Storage Cyclith.Activation.Spec.Operands Cyclith.Activation.Spec.Operators Cyclith.Activation.Spec.Address Cyclith.Activation.Spec.Deposit Cyclith.Activation.Spec.Control.
Import ListNotations.

Definition KnownMask := N.
Record PartialValue := mkPartialValue { partialPayload : Value; knownMask : KnownMask }.
Record PartialEnv := mkPartialEnv {
  partialData : Env;
  partialMasks : PositiveMap.t N;
  localMasks : PositiveMap.t N
}.
Fixpoint valueWidth (v : Value) : N := match v with
| VBits x => N.pos (szWidth x)
| VArray xs => fold_right (fun x n => (valueWidth x + n)%N) 0%N xs end.
Definition fullMask v := N.ones (valueWidth v).
Definition fullValue v := mkPartialValue v (fullMask v).
Definition fullEnv e := mkPartialEnv e (PositiveMap.empty N) (PositiveMap.empty N).
Definition maskEntry e k := match k with
| InstanceSlot s => PositiveMap.find (symbolKey s) (partialMasks e)
| LocalSlot s => PositiveMap.find (symbolKey s) (localMasks e) end.
(* Absence of DATA dominates even a stale nonzero mask entry. *)
Definition maskAt e k := match lookup (partialData e) k with
| None => 0%N
| Some v => match maskEntry e k with Some m => m | None => fullMask v end end.
Definition partialLookup e k := option_map (fun v => mkPartialValue v (maskAt e k))
  (lookup (partialData e) k).
Definition fullyKnown p := N.eqb (N.land (knownMask p) (fullMask (partialPayload p)))
  (fullMask (partialPayload p)).
Definition demand p : Result Value := if fullyKnown p then Done (partialPayload p) else Missing.
Definition bindPartial e k v m := match k with
| InstanceSlot s => mkPartialEnv (bind (partialData e) k v)
    (PositiveMap.add (symbolKey s) m (partialMasks e)) (localMasks e)
| LocalSlot s => mkPartialEnv (bind (partialData e) k v)
    (partialMasks e) (PositiveMap.add (symbolKey s) m (localMasks e)) end.
Definition bindFull e k v := bindPartial e k v (fullMask v).
Definition freshPartial e := mkPartialEnv (freshFrame (partialData e))
  (partialMasks e) (PositiveMap.empty N).
Definition forgetPartial e i := mkPartialEnv (forgetLocal (partialData e) i)
  (partialMasks e) (PositiveMap.remove (symbolKey i) (localMasks e)).
Definition projectMap (vs : ValueMap) (ms : PositiveMap.t N) : ValueMap :=
 PositiveMap.fold (fun k v acc =>
   let m := match PositiveMap.find k ms with Some m => m | None => fullMask v end in
   if N.eqb (N.land m (fullMask v)) (fullMask v) then PositiveMap.add k v acc else acc)
   vs (PositiveMap.empty Value).
Definition fullProjection e := Build_Env
  (projectMap (own (partialData e)) (partialMasks e))
  (projectMap (locals (partialData e)) (localMasks e)).
Fixpoint zeroValue l := match l with
| Packed p => VBits (Build_SzBits (packed_width p) (bits.of_Z (Z.pos (packed_width p)) 0))
| Unpacked r el => VArray (repeat (zeroValue el) (N.to_nat (extent r))) end.
Fixpoint canonicalValue v m := match v with
| VBits x => VBits (Build_SzBits (szWidth x)
    (bits.of_Z (Z.pos (szWidth x)) (Z.land (Zmod.unsigned (szValue x)) (Z.of_N m))))
| VArray xs => VArray ((fix go xs offset := match xs with
    | [] => [] | x::rest => canonicalValue x (N.shiftr m offset) :: go rest (offset + valueWidth x)%N end) xs 0%N) end.
Definition readPartial e k := take p <- fetch (partialLookup e k); demand p.
Fixpoint pathOffset path v : option N := match path,v with
| [],_ => Some 0%N
| i::tail,VArray xs => match nth_error xs i with
  | Some x => option_map (fun n => (fold_right (fun v n => (valueWidth v+n)%N) 0%N (firstn i xs)+n)%N) (pathOffset tail x)
  | None => None end
| _,_ => None end.
Definition partialProject p u :=
 take v <- project (partialPayload p) u;
 let off := match u, partialPayload p with
 | Lanes i _,_ => Z.to_N i
 | ElementAt i,VArray xs | ArrayPart i _,VArray xs =>
   fold_right (fun v n => (valueWidth v+n)%N) 0%N (firstn i xs)
 | _,_ => 0%N end in
 Done (mkPartialValue v (N.land (N.shiftr (knownMask p) off) (fullMask v))).
Fixpoint readAddressPartial e a : Result PartialValue :=
 take p <- match a with
 | RootAt _ k => fetch (partialLookup e k)
 | Within _ b u => take p <- readAddressPartial e b; partialProject p u
 | Joined _ bs => take vs <- readAddressesPartial e bs;
     take z <- require (concatenate vs); Done (fullValue (VBits z)) end;
 take v <- checked (addressLayout a) (partialPayload p);
 Done (mkPartialValue v (knownMask p))
with readAddressesPartial e bs : Result (list Value) := match bs with
| NoMore => Done []
| More a tail => take p <- readAddressPartial e a; take v <- demand p;
    take vs <- readAddressesPartial e tail; Done (v::vs) end.
Definition readAddress e a := take p <- readAddressPartial e a; demand p.
Definition slotSymbol k := match k with InstanceSlot s | LocalSlot s => s end.
Definition allocateSlot d e k := match lookup (partialData e) k with
| Some _ => Done e
| None => take s <- require (table_lookup symbol_id_eq_dec (slotSymbol k) (symbol_table d));
    take l <- require (shapeOf d (symbol_type s));
    Done (bindPartial e k (zeroValue l) 0%N) end.
Definition depositOne d e w :=
 let s := region w in let k := slot (leaf s) in
 take start <- allocateSlot d e k;
 take old <- fetch (lookup (partialData start) k);
 take offset <- require (pathOffset (positions (leaf s)) old);
 take after <- Prepare.depositOne (partialData start) w;
 take v <- fetch (lookup after k);
 let written := N.shiftl (N.ones (N.pos (spanWidth s))) (offset + Z.to_N (startBit s))%N in
 let m := N.lor (maskAt start k) written in
 Done (bindPartial start k (canonicalValue v m) m).
Fixpoint deposit d e ws := match ws with
| [] => Done e
| w::rest => take mid <- depositOne d e w; deposit d mid rest end.
Definition store d e a v := match a with
| RootAt l k => take x <- checked l v; Done (bindFull e k x)
| _ => take ws <- prepare a v; deposit d e ws end.
Fixpoint commitWrites d e (ws : Writes) := match ws with
| [] => Done e
| (a,v)::rest => take mid <- store d e a v; commitWrites d mid rest end.

Lemma absent_data_unknown e k : lookup (partialData e) k = None -> maskAt e k = 0%N.
Proof. intro H; unfold maskAt; now rewrite H. Qed.
Lemma absent_mask_full e k v : lookup (partialData e) k = Some v ->
 maskEntry e k = None -> maskAt e k = fullMask v.
Proof. intros H M; unfold maskAt; now rewrite H,M. Qed.
Lemma fullEnv_data e : partialData (fullEnv e) = e.
Proof. reflexivity. Qed.
Lemma fullEnv_mask e k v : lookup e k = Some v -> maskAt (fullEnv e) k = fullMask v.
Proof. intro H; unfold maskAt; cbn; rewrite H; destruct k; unfold maskEntry, fullEnv; cbn; rewrite PositiveMap.gempty; reflexivity. Qed.
Lemma demand_sound p v : demand p = Done v -> fullyKnown p = true /\ v = partialPayload p.
Proof. unfold demand; destruct (fullyKnown p); intro H; inversion H; auto. Qed.
Lemma mask_extension old written i : N.testbit old i = true ->
 N.testbit (N.lor old written) i = true.
Proof. rewrite N.lor_spec; intros ->; reflexivity. Qed.
Lemma written_known old written i : N.testbit written i = true ->
 N.testbit (N.lor old written) i = true.
Proof. rewrite N.lor_spec; intros ->; now rewrite Bool.orb_true_r. Qed.
Print Assumptions absent_data_unknown.
Print Assumptions demand_sound.
Print Assumptions mask_extension.
