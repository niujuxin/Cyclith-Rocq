From Stdlib Require Import List String FMapPositive NArith.
Require Import Cyclith.Runtime.Cycle.MTrs.
Require Import Cyclith.Runtime.Comb.ExternalComb.
Require Import Cyclith.Runtime.Composition.PortWiring.
Require Import Cyclith.Activation.Exec.HMap.
Import ListNotations.

Lemma find_port_name_nodup ports p :
  NoDup (map port_desc_name ports) -> In p ports ->
  find (fun q => String.eqb (port_desc_name q) (port_desc_name p)) ports = Some p.
Proof.
  induction ports as [|q ports IH]; intros Unique Member; [contradiction|].
  inversion Unique as [|? ? NotIn Tail]; subst.
  destruct Member as [Same|Member].
  - subst q. cbn. rewrite String.eqb_refl. reflexivity.
  - assert (Different : port_desc_name q <> port_desc_name p).
    { intro E. apply NotIn. apply in_map with (f := port_desc_name) in Member.
      rewrite <- E in Member. exact Member. }
    destruct (String.eqb (port_desc_name q) (port_desc_name p)) eqn:Eq.
    + apply String.eqb_eq in Eq. contradiction.
    + cbn. rewrite Eq. now apply IH.
Qed.

Lemma symbolKey_injective a b : symbolKey a = symbolKey b -> a = b.
Proof.
  destruct a as [x], b as [y]. cbn. intro E.
  destruct x as [|x]; destruct y as [|y]; cbn in E.
  - reflexivity.
  - exfalso. destruct y; discriminate.
  - exfalso. destruct x; discriminate.
  - apply Pos.succ_inj in E. subst y. reflexivity.
Qed.

Lemma nodup_map_equal {A B} (f : A -> B) xs x y :
  NoDup (map f xs) -> In x xs -> In y xs -> f x = f y -> x = y.
Proof.
  revert x y. induction xs as [|z xs IH]; intros x y Unique X Y Same; [contradiction|].
  inversion Unique as [|? ? Fresh Tail]; subst.
  destruct X as [XHead|X], Y as [YHead|Y].
  - subst. reflexivity.
  - subst x. exfalso. apply Fresh. apply in_map_iff.
    exists y. split; [symmetry; exact Same|exact Y].
  - subst y. exfalso. apply Fresh. apply in_map_iff.
    exists x. split; [exact Same|exact X].
  - eapply IH; eauto.
Qed.

Lemma rekeyInputs_member_lookup from to i p v :
  NoDup (map port_desc_name from) ->
  NoDup (map port_desc_symbol to) ->
  (exists r, In r from /\ port_desc_name r = port_desc_name p /\
    port_desc_layout r = port_desc_layout p /\
    PositiveMap.find (symbolKey (port_desc_symbol r)) (variables i) = Some v) ->
  In p to ->
  PositiveMap.find (symbolKey (port_desc_symbol p))
    (variables (rekeyInputs from to i)) = Some v.
Proof.
  intros FromNames. revert p.
  induction to as [|q to IH]; intros p Symbols Source Member; [contradiction|].
  inversion Symbols as [|? ? SymbolFresh SymbolsTail]; subst.
  destruct Member as [Same|Member].
  - subst p. cbn [rekeyInputs].
    destruct Source as [r [RIn [RName [RLayout Read]]]].
    assert (Found : find (fun s => String.eqb (port_desc_name s) (port_desc_name q)) from = Some r).
    { rewrite <- RName. apply find_port_name_nodup; assumption. }
    rewrite Found. cbn.
    rewrite Read. cbn. apply PositiveMap.find_1. apply PositiveMap.add_1. reflexivity.
  - cbn [rekeyInputs].
    destruct (find (fun r => String.eqb (port_desc_name r) (port_desc_name q)) from)
      as [r|] eqn:Found.
    + destruct (PositiveMap.find (symbolKey (port_desc_symbol r)) (variables i)) as [w|]
        eqn:Read.
       * destruct (Pos.eq_dec (symbolKey (port_desc_symbol q))
           (symbolKey (port_desc_symbol p))) as [KeyEq|KeyNeq].
         -- apply symbolKey_injective in KeyEq.
            exfalso. apply SymbolFresh. apply in_map_iff.
            exists p. split; [symmetry; exact KeyEq|exact Member].
         -- apply PositiveMap.find_1. apply PositiveMap.add_2.
            ++ intro EqKey. apply KeyNeq. exact EqKey.
            ++ apply PositiveMap.find_2. apply IH; [exact SymbolsTail|exact Source|exact Member].
      * apply IH; [exact SymbolsTail|exact Source|exact Member].
    + apply IH; [exact SymbolsTail|exact Source|exact Member].
Qed.

Theorem rekeyInputs_ports_equal from to i :
  PortNamesMatch from to ->
  NoDup (map port_desc_symbol to) ->
  (forall p, In p from ->
    exists v, PositiveMap.find (symbolKey (port_desc_symbol p)) (variables i) = Some v) ->
  PortsEqual from to i (rekeyInputs from to i).
Proof.
  intros Names Symbols Present. split; [exact Names|].
  intros p q PIn QIn SameName.
  destruct Names as [FromNames [ToNames Match]].
  destruct (proj2 (Match (port_desc_name q) (port_desc_layout q)))
    as [r [RIn [RName RLayout]]].
  { exists q. repeat split; auto. }
  assert (r = p) as RP.
  { symmetry. apply (nodup_map_equal port_desc_name from p r FromNames PIn RIn).
    congruence. }
  subst r.
  destruct (Present p PIn) as [v Read].
  pose proof (rekeyInputs_member_lookup from to i q v
    FromNames Symbols
    (ex_intro _ p (conj PIn (conj SameName (conj RLayout Read)))) QIn) as Written.
  rewrite Written. exact Read.
Qed.

Theorem rekeyInputs_same_ports_equal ports i :
  NoDup (map port_desc_name ports) ->
  NoDup (map port_desc_symbol ports) ->
  (forall p, In p ports ->
    exists v, PositiveMap.find (symbolKey (port_desc_symbol p)) (variables i) = Some v) ->
  PortsEqual ports ports i (rekeyInputs ports ports i).
Proof.
  intros Names Symbols Present. apply rekeyInputs_ports_equal.
  - split; [exact Names|]. split; [exact Names|].
    intros nm ly. split; intros [p [Pin [Name Layout]]];
      exists p; repeat split; assumption.
  - exact Symbols.
  - exact Present.
Qed.
