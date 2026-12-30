From Stdlib Require Import FMapPositive RelationClasses.
Require Export Cyclith.Activation.Masked.Statement.
Import ListNotations.

Lemma demand_full v : demand (fullValue v) = Done v.
Proof. unfold demand, fullyKnown, fullValue; cbn; rewrite N.land_diag, N.eqb_refl; reflexivity. Qed.
Lemma partialLookup_full e k : partialLookup (fullEnv e) k = option_map fullValue (lookup e k).
Proof.
 unfold partialLookup; cbn; destruct (lookup e k) as [v|] eqn:H; cbn; auto.
 now rewrite (fullEnv_mask e k v H).
Qed.
Theorem readPartial_full_agreement e k : readPartial (fullEnv e) k = fetch (lookup e k).
Proof.
 unfold readPartial; rewrite partialLookup_full; destruct (lookup e k); cbn; auto using demand_full.
Qed.
Theorem store_root_full_agreement d e l k v :
 store d (fullEnv e) (RootAt l k) v =
 (take x <- checked l v; Done (bindFull (fullEnv e) k x)).
Proof. reflexivity. Qed.

(* Logical observations use the same flat lane order as deposits. Unpacked
   prefixes precede suffixes; packed leaves count from their LSB. *)
Definition observePartial e a i : option bool :=
 match lookup (partialData e) (slot a) with
 | None => None
 | Some v => match pathOffset (positions a) v, leafAt (positions a) v with
   | Some offset,Some x =>
      if Z.leb 0 i && Z.ltb i (Z.pos (szWidth x)) &&
         N.testbit (maskAt e (slot a)) (offset + Z.to_N i)%N
      then Some (lane (szValue x) i) else None
   | _,_ => None end end.
Definition InformationLe e f := forall a i b,
 observePartial e a i = Some b -> observePartial f a i = Some b.
Global Instance information_preorder : PreOrder InformationLe.
Proof. split; unfold Reflexive, Transitive, InformationLe; eauto. Qed.
Definition LaneAgreement e f := forall a i, observePartial e a i = observePartial f a i.
Lemma information_antisym e f : InformationLe e f -> InformationLe f e -> LaneAgreement e f.
Proof.
 intros H K a i. destruct (observePartial e a i) eqn:E, (observePartial f a i) eqn:F; auto.
 - specialize (H a i b E); congruence.
 - specialize (H a i b E); congruence.
 - specialize (K a i b F); congruence.
Qed.
Lemma known_outside_write old written i : N.testbit written i = false ->
 N.testbit (N.lor old written) i = N.testbit old i.
Proof. rewrite N.lor_spec; intros ->; apply Bool.orb_false_r. Qed.
Lemma packed_path_origin x : pathOffset [] (VBits x) = Some 0%N.
Proof. reflexivity. Qed.
Lemma array_path_declaration_order i tail xs x : nth_error xs i = Some x ->
 pathOffset (i::tail) (VArray xs) =
 option_map (fun n => (fold_right (fun v n => (valueWidth v+n)%N) 0%N (firstn i xs)+n)%N)
 (pathOffset tail x).
Proof. intro H; cbn; now rewrite H. Qed.
Print Assumptions readPartial_full_agreement.
Print Assumptions information_antisym.
Print Assumptions array_path_declaration_order.
