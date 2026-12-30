From Stdlib Require Import List Bool NArith ZArith Lia.
From Cyclith.Runtime Require Export Composition.SubIso.
From Cyclith Require Import Activation.Masked.StorageLaws
  Activation.Proofs.Operands Check.Access.

Theorem TableIso_flopsKeyb ds dp r i s a :
  TableIso ds dp r i -> In (s,a) (symbol_table ds) ->
  maskedFlopsKeyb ds i s = maskedFlopsKeyb dp (rename_instance r i) (rename_symbol r s).
Proof.
  intros T A. inversion T; subst.
  eapply persistentRowb_sound. eauto.
Qed.

Theorem TableIso_persistentMask ds dp r i s a :
  TableIso ds dp r i -> In (s,a) (symbol_table ds) ->
  persistentMask ds i s = persistentMask dp (rename_instance r i) (rename_symbol r s).
Proof. intros T A. exact (TableIso_masks ds dp r i T s a A). Qed.

Lemma canonicalValueb_covered m v : CoversWidth m (valueBits v) ->
  canonicalValueb m v = true.
Proof.
  revert v m. fix IH 1. intros [x|xs] m H.
  - cbn [canonicalValueb]. apply Z.eqb_eq. rewrite bits.unsigned_and.
    assert (E : Z.land (Zmod.unsigned (szValue x)) (Z.of_N m) = Zmod.unsigned (szValue x)).
    { apply Z.bits_inj; intro i. rewrite Z.land_spec.
      destruct (Z_lt_ge_dec i 0) as [L|L].
      - rewrite Z.testbit_neg_r by exact L. reflexivity.
      - destruct (Z_lt_ge_dec i (Z.pos (szWidth x))) as [B|B].
        + rewrite Z.testbit_of_N' by lia. rewrite H; [apply Bool.andb_true_r|cbn [valueBits]; lia].
        + assert (F : Z.testbit (Zmod.unsigned (szValue x)) i = false).
          { pose proof (bits.unsigned_range (szValue x) ltac:(lia)) as R.
            apply Z.bits_above_log2; [lia|].
            assert (Z.log2 (Zmod.unsigned (szValue x)) < Z.pos (szWidth x))%Z.
            { destruct (Z.eq_dec (Zmod.unsigned (szValue x)) 0) as [->|D];
                [cbn; lia|apply Z.log2_lt_pow2; lia]. } lia. }
          now rewrite F. }
    rewrite bits.unsigned_of_Z. apply Z.bits_inj; intro k.
    rewrite Z.land_spec. destruct (Z_lt_ge_dec k 0) as [Neg|Nonneg].
    + rewrite Z.testbit_neg_r by exact Neg. reflexivity.
    + destruct (Z_lt_ge_dec k (Z.pos (szWidth x))) as [Low|High].
      * rewrite Z.mod_pow2_bits_low by lia.
        rewrite Z.testbit_of_N' by lia. rewrite H; [symmetry; apply Bool.andb_true_r|cbn [valueBits]; lia].
      * assert (F : Z.testbit (Zmod.unsigned (szValue x)) k = false).
        { pose proof (bits.unsigned_range (szValue x) ltac:(lia)) as R.
          apply Z.bits_above_log2; [lia|].
          destruct (Z.eq_dec (Zmod.unsigned (szValue x)) 0) as [Zero|NZ].
          - rewrite Zero. cbn. lia.
          - assert (Z.log2 (Zmod.unsigned (szValue x)) < Z.pos (szWidth x))%Z
              by (apply Z.log2_lt_pow2; lia). lia. }
        now rewrite F.
  - cbn [canonicalValueb]. revert m H.
    induction xs as [|x xs Tail]; intros m H; cbn; [reflexivity|].
    rewrite IH.
    + apply Tail. intros k K. rewrite N.shiftr_spec'. apply H.
      change (k + valueBits x < valueBits x + valueBits (VArray xs))%N. lia.
    + intros k K. apply H.
      change (k < valueBits x + valueBits (VArray xs))%N. lia.
Qed.

Lemma conforms_valueBits l v : conforms l v = true -> valueBits v = sizeOf l.
Proof.
  revert v. induction l as [p|r l IH]; intros [x|xs] C; try discriminate.
  - cbn in C. apply Pos.eqb_eq in C. cbn [valueBits sizeOf width]. now rewrite C.
  - cbn [conforms] in C. apply andb_true_iff in C as [Len All].
    apply N.eqb_eq in Len. cbn [valueBits sizeOf]. rewrite <- Len. clear Len.
    induction xs as [|x xs Tail]; cbn [fold_right forallb] in *; [reflexivity|].
    apply andb_true_iff in All as [X Xs]. rewrite (IH x X), (Tail Xs).
    change (sizeOf l + N.of_nat (List.length xs) * sizeOf l = N.of_nat (S (List.length xs)) * sizeOf l)%N.
    rewrite Nat2N.inj_succ. nia.
Qed.

Lemma canonicalValueb_full_declared d s a l v :
  table_lookup symbol_id_eq_dec s (symbol_table d) = Some a ->
  shapeOf d (symbol_type a) = Some l -> conforms l v = true ->
  canonicalValueb (symbolFullMask d s) v = true.
Proof.
  intros A L V. unfold symbolFullMask, bitsIn. rewrite A,L.
  apply canonicalValueb_covered. rewrite (conforms_valueBits l v V).
  intros k K. now apply N.ones_spec_low.
Qed.

Theorem TableIso_canonicalMaskb ds dp r i s a b ls lp v :
  TableIso ds dp r i -> In (s,a) (symbol_table ds) ->
  table_lookup symbol_id_eq_dec s (symbol_table ds) = Some a ->
  table_lookup symbol_id_eq_dec (rename_symbol r s) (symbol_table dp) = Some b ->
  shapeOf ds (symbol_type a) = Some ls -> shapeOf dp (symbol_type b) = Some lp ->
  conforms ls v = true -> conforms lp v = true ->
  canonicalMaskb ds i s v = canonicalMaskb dp (rename_instance r i) (rename_symbol r s) v.
Proof.
  intros T InA A B LS LP VS VP.
  pose proof (TableIso_persistentMask ds dp r i s a T InA) as M.
  unfold canonicalMaskb.
  destruct (flopsKeyb ds i s) eqn:KS;
    destruct (flopsKeyb dp (rename_instance r i) (rename_symbol r s)) eqn:KP; auto.
  - rewrite <- M, (persistentMask_pure ds i s KS).
    symmetry. exact (canonicalValueb_full_declared ds s a ls v A LS VS).
  - rewrite M, (persistentMask_pure dp (rename_instance r i) (rename_symbol r s) KP).
    exact (canonicalValueb_full_declared dp (rename_symbol r s) b lp v B LP VP).
  - now rewrite M.
Qed.
