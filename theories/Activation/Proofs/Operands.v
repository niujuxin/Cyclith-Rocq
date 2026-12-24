From Stdlib Require Import Lia.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap Cyclith.Activation.Exec.Operands.
Require Import Cyclith.Activation.Spec.Storage Cyclith.Activation.Spec.Bits Cyclith.Activation.Spec.Operands Cyclith.Activation.Spec.Claims.
Require Import Cyclith.Activation.Proofs.BitLaws Cyclith.Activation.Proofs.StorageLaws.
Import ListNotations.

Lemma ex_iff_morphism {A} (P Q : A -> Prop) :
  (forall x, P x <-> Q x) -> ((exists x, P x) <-> exists x, Q x).
Proof. firstorder. Qed.
Lemma same_left (P Q R : Prop) : (Q <-> R) -> (P /\ Q <-> P /\ R).
Proof. tauto. Qed.
Lemma next_done {A B} (r : Result A) (k : A -> Result B) b :
  next r k = Done b <-> exists a, r = Done a /\ k a = Done b.
Proof. destruct r; cbn [next]; split; try discriminate; try solve [intro; eauto]; intros [x [H K]]; congruence. Qed.
Lemma require_done {A} (o : option A) a : require o = Done a <-> o = Some a.
Proof. destruct o; cbn [require safe fetch]; split; congruence. Qed.
Lemma safe_done {A} (o : option A) a : safe o = Done a <-> o = Some a.
Proof. destruct o; cbn [require safe fetch]; split; congruence. Qed.
Lemma fetch_done {A} (o : option A) a : fetch o = Done a <-> o = Some a.
Proof. destruct o; cbn [require safe fetch]; split; congruence. Qed.
Lemma done_eq {A} (a b : A) : Done a = Done b <-> b = a.
Proof. split; congruence. Qed.
Lemma conforms_exact l v : conforms l v = true <-> ValueFits l v.
Proof.
  revert v. induction l as [p|r el IH]; intros [x|xs]; cbn [conforms ValueFits];
    try solve [split; [discriminate|contradiction]].
  - apply Pos.eqb_eq.
  - rewrite andb_true_iff, N.eqb_eq, forallb_forall, Forall_forall.
    split; intros [E H]; split; auto; intros y M; apply IH, H, M.
Qed.
Lemma checked_done l x v : checked l x = Done v <-> x = v /\ ValueFits l v.
Proof.
  unfold checked. rewrite <- conforms_exact. destruct (conforms l x) eqn:H;
    split; try discriminate; try now intros [-> _].
  - intros [= <-]. auto.
  - intros [<- F]. congruence.
Qed.
Lemma collect_exact {A B} (f : A -> Result B) xs ys :
  collect f xs = Done ys <-> Forall2 (fun a b => f a = Done b) xs ys.
Proof.
  revert ys. induction xs as [|x xs IH]; intros ys; cbn [collect].
  - split; intro H; inversion H; constructor.
  - rewrite next_done. split.
    + intros [y [E H]]. apply next_done in H. destruct H as [tail [T [= <-]]]. now constructor; [|apply IH].
    + intro H. inversion H; subst. eexists. split; [eassumption|]. rewrite next_done. eexists.
      split; [apply IH; eassumption|reflexivity].
Qed.
Lemma decode_exact bs ds : collect decodeBit bs = Done ds <-> bs = map tag ds.
Proof.
  rewrite collect_exact. split.
  - induction 1; [reflexivity|]. rewrite IHForall2. destruct x,y; try discriminate; reflexivity.
  - intros ->. induction ds as [|b ds IH]; constructor; auto. now destruct b.
Qed.
Lemma collect_domain {A B} (f : A -> Result B) xs :
  (exists ys, collect f xs = Done ys) <-> Forall (fun x => exists y, f x = Done y) xs.
Proof.
  split.
  - intros [ys H]. apply collect_exact in H. induction H; constructor; eauto.
  - induction 1 as [|x xs [y E] _ [ys F]]; [exists []; reflexivity|].
    exists (y::ys). cbn [collect]. now rewrite E,F.
Qed.

Theorem constant_exact : ConstantExact.
Proof.
  unfold ConstantExact. induction l as [p|r el IH]; intros [bs|xs] v; cbn [materialize];
    try solve [destruct v; cbn [Represents]; split; solve [discriminate|contradiction]].
  - destruct (N.eqb_spec (N.of_nat (List.length bs)) (width p)) as [L|L].
    + rewrite next_done. split.
      * intros [ds [E [= <-]]]. apply decode_exact in E. subst bs.
        rewrite length_map in L. unfold width in L. cbn [Represents szWidth szValue].
        split; [reflexivity|]. now rewrite toLSB_of_digits by lia.
      * destruct v as [[w x]|xs]; [|contradiction]. intros [W E]. cbn [szWidth szValue] in *. subst w bs.
        exists (toLSB x). split; [apply decode_exact; reflexivity|].
        rewrite (toLSB_unsigned _ x ltac:(lia)). f_equal. f_equal. apply sz_ext; [reflexivity|].
        cbn [szValue]. rewrite bits.unsigned_of_Z. apply Z.mod_small.
        pose proof (digits_range (toLSB x)) as R.
        rewrite toLSB_length, (toLSB_unsigned _ x ltac:(lia)) in R. now rewrite Z2Nat.id in R by lia.
    + split; [discriminate|]. destruct v as [x|]; [|contradiction]. intros [W E]. exfalso. apply L.
      rewrite E,length_map,toLSB_length,W. unfold width. lia.
  - destruct (N.eqb_spec (N.of_nat (List.length xs)) (extent r)) as [L|L].
    + rewrite next_done. split.
      * intros [vs [H [= <-]]]. apply collect_exact in H. split; [exact L|].
        clear L. induction H; constructor; auto. now apply IH.
      * destruct v as [|vs]; [contradiction|]. intros [_ H]. exists vs. split; [|reflexivity].
        apply collect_exact. clear L. induction H; constructor; auto. now apply IH.
    + split; [discriminate|]. destruct v; [contradiction|]. intros [H _]. contradiction.
Qed.

Theorem constant_domain : ConstantDomain.
Proof.
  unfold ConstantDomain. induction l as [p|r el IH]; intros [bs|xs]; cbn [Fits Known materialize];
    try solve [split; [intros [? H]; discriminate|tauto]].
  - assert (K : (exists ds, collect decodeBit bs = Done ds) <->
      Forall (fun b => b = Bit0 \/ b = Bit1) bs).
    { rewrite collect_domain, !Forall_forall. split; intros H x M; specialize (H x M).
      - destruct H as [y E]. destruct x; try discriminate; auto.
      - destruct H as [->| ->]; [exists false|exists true]; reflexivity. }
    destruct (N.eqb_spec (N.of_nat (List.length bs)) (width p)); [|split; [intros [? H]; discriminate|tauto]].
    rewrite <- K. destruct (collect decodeBit bs); cbn [next].
    1: split; intro; [split; [assumption|eexists; reflexivity]|eexists; reflexivity].
    all: split; [intros [? H]; discriminate|intros [_ [? H]]; discriminate].
  - destruct (N.eqb_spec (N.of_nat (List.length xs)) (extent r)); [|split; [intros [? H]; discriminate|tauto]].
    split.
    + intros [v H]. apply next_done in H. destruct H as [vs [H _]].
      assert (A : exists vs, collect (materialize el) xs = Done vs) by eauto.
      rewrite collect_domain, Forall_forall in A. rewrite !Forall_forall.
      split; [split; [assumption|]|]; intros x M; apply A in M; apply IH in M; tauto.
    + intros [[_ F] K]. assert (A : exists vs, collect (materialize el) xs = Done vs).
      { rewrite collect_domain, Forall_forall. rewrite Forall_forall in F,K. intros x M. apply IH. auto. }
      destruct A as [vs E]. rewrite E. exists (VArray vs). reflexivity.
Qed.
Theorem constant_layout : ConstantLayout.
Proof.
  unfold ConstantLayout. induction l as [p|r el IH]; intros [bs|xs] [x|vs]; cbn [Represents] in *; try solve [intro H; contradiction].
  - intros [E _]. exact E.
  - intros [E H]. split.
    + rewrite <- E. clear E. induction H; cbn [List.length]; lia.
    + clear E. induction H; constructor; eauto.
Qed.

Theorem read_exact : ReadExact.
Proof.
  unfold ReadExact, runRead, Reads. intros d owner env i l v. rewrite next_done. apply ex_iff_morphism. intro s.
  rewrite require_done. destruct (static_value s).
  - now rewrite (constant_exact _ _ _).
  - rewrite next_done. apply same_left. apply ex_iff_morphism. intro a.
    rewrite require_done, next_done. split.
    + intros [E [x [H V]]]. apply checked_done in V. destruct V as [-> V]. apply fetch_done in H. auto.
    + intros [E [H V]]. split; [exact E|]. exists v. now rewrite fetch_done, checked_done.
Qed.
Theorem read_visible : ReadVisible.
Proof.
  unfold ReadVisible. intros d owner env i l v site o s a U [t [M H]] T N A.
  apply (lookup_spec symbol_id_eq_dec _ _ _ U) in M. rewrite T in M. injection M as <-.
  destruct H as [[O S]|[_ [[c E] _]]]; [|congruence].
  rewrite (read_exact _ _ _ _ _ _). unfold Reads. split.
  - intros [t [E V]]. rewrite T in E. injection E as <-. rewrite N in V.
    destruct V as [b [B F]]. rewrite A in B. injection B as <-. tauto.
  - intros [_ [_ F]]. exists s. rewrite N. eauto.
Qed.

Theorem frame_binding : FrameBinding.
Proof.
  unfold FrameBinding. induction fs as [|a fs IH]; intros [|x vs] [|n] f v D F V; try discriminate.
  - injection F as <-. injection V as <-. apply lookup_bind.
  - inversion D as [|? ? N U]; subst. cbn [frame combine fold_right fst snd].
    rewrite lookup_other; [now apply (IH vs n)|]. intros [= E]. apply N. rewrite E.
    apply in_map. eapply nth_error_In; exact F.
Qed.
Theorem frame_private : FramePrivate.
Proof.
  unfold FramePrivate. induction fs as [|a fs IH]; intros [|x vs] i;
    try solve [split; intros; apply lookup_empty].
  destruct (IH vs i) as [I L]. cbn [frame combine fold_right fst snd map In]. split.
  - rewrite lookup_other by discriminate. exact I.
  - intro H. rewrite lookup_other; [apply L; tauto|]. intros [= E]. tauto.
Qed.
