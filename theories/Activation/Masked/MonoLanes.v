From Stdlib Require Import FMapPositive.
Require Export Cyclith.Activation.Masked.MonoFlow.
Import ListNotations.
Lemma observe_fresh_instance e s path i :
 observePartial (freshPartial e) (Build_LeafAddr (InstanceSlot s) path) i =
 observePartial e (Build_LeafAddr (InstanceSlot s) path) i.
Proof. reflexivity. Qed.
Lemma observe_fresh_local e s path i :
 observePartial (freshPartial e) (Build_LeafAddr (LocalSlot s) path) i = None.
Proof. unfold observePartial; cbn [slot positions freshPartial partialData freshFrame lookup locals].
 rewrite PositiveMap.gempty; reflexivity. Qed.
Theorem freshPartial_information_mono e f : InformationLe e f ->
 InformationLe (freshPartial e) (freshPartial f).
Proof.
 intros H [k path] i b O; destruct k.
 - rewrite observe_fresh_instance in O |- *; apply H; exact O.
 - rewrite observe_fresh_local in O; discriminate.
Qed.
Corollary activate_lane_success design height proc :
 (forall n, MonoPrimitives InformationLe design (process_owner proc)
   (statementBody (runStmtPartial design (process_owner proc) n))) ->
 forall e f after bs ns, InformationLe e f ->
 activate design height proc e = Done (after,bs,ns) ->
 exists after', activate design height proc f = Done (after',bs,ns) /\
   InformationLe after after'.
Proof. apply activate_information_success; exact freshPartial_information_mono. Qed.

(* Lane observations alone do not constrain object shape or presence. A
   zero-element object has no observable packed lane, although demanding
   its fully known value succeeds. Thus the primitive premises above cannot
   be dropped on arbitrary environments. *)
Definition emptyArrayEnv := fullEnv
 (bind emptyEnv (InstanceSlot (SymId 0)) (VArray [])).
Definition absentArrayEnv := fullEnv emptyEnv.
Lemma emptyArray_no_observations a i : observePartial emptyArrayEnv a i = None.
Proof.
 destruct a as [[s|s] path]; unfold observePartial, emptyArrayEnv;
 cbn [slot positions fullEnv partialData bind lookup own locals emptyEnv enter emptyTree variables].
 - destruct (Pos.eq_dec (symbolKey (SymId 0)) (symbolKey s)) as [H|H].
   + rewrite <- H, PositiveMap.gss.
     destruct path as [|j tail]; [reflexivity|destruct j; reflexivity].
   + rewrite PositiveMap.gso by congruence. rewrite PositiveMap.gempty; reflexivity.
 - rewrite PositiveMap.gempty; reflexivity.
Qed.
Theorem emptyArray_information_absent : InformationLe emptyArrayEnv absentArrayEnv.
Proof. intros a i b H; rewrite emptyArray_no_observations in H; discriminate. Qed.
Lemma emptyArray_read_success :
 readPartial emptyArrayEnv (InstanceSlot (SymId 0)) = Done (VArray []).
Proof.
 unfold emptyArrayEnv; rewrite readPartial_full_agreement.
 unfold lookup, bind; reflexivity.
Qed.
Lemma absentArray_read_missing :
 readPartial absentArrayEnv (InstanceSlot (SymId 0)) = Missing.
Proof.
 unfold absentArrayEnv; rewrite readPartial_full_agreement.
 unfold lookup, emptyEnv, enter, emptyTree, variables; cbn.
 reflexivity.
Qed.
Theorem readPartial_not_information_monotone :
 ~ (forall e f k, InformationLe e f ->
 SuccessLe eq (readPartial e k) (readPartial f k)).
Proof.
 intro H; destruct (H emptyArrayEnv absentArrayEnv (InstanceSlot (SymId 0))
 emptyArray_information_absent (VArray []) emptyArray_read_success) as [y [Y _]].
 rewrite absentArray_read_missing in Y; discriminate.
Qed.
Print Assumptions activate_lane_success.
Print Assumptions readPartial_not_information_monotone.

(* Presence and recursive packed widths, including empty unpacked objects,
   supplement the observational lane order. *)
Fixpoint valueShape (v : Value) : Value := match v with
 | VBits x => VBits (Build_SzBits (szWidth x) (bits.of_Z (Z.pos (szWidth x)) 0))
 | VArray xs => VArray (map valueShape xs)
 end.
Definition ShapePresenceExtension e f :=
 InformationLe e f /\ forall k v, lookup (partialData e) k = Some v ->
 exists w, lookup (partialData f) k = Some w /\ valueShape v = valueShape w.
Lemma shapePresence_refl e : ShapePresenceExtension e e.
Proof.
 split; [intros a i b H; exact H|].
 intros k v H; exists v; auto.
Qed.
Print Assumptions shapePresence_refl.
