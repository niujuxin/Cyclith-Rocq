From Stdlib Require Import List ListDec String FMapPositive.
Require Import Cyclith.Runtime.Cycle.MTrs.
Require Import Cyclith.Runtime.Comb.ExternalComb.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Activation.Exec.HMap.
Import ListNotations.

(* Canonicalize a packed input map onto destination symbols by port name. *)
Fixpoint rekeyInputs (from to : list PortDescriptor) (i : HMap) : HMap :=
  match to with
  | [] => emptyTree
  | p :: ps =>
      let tail := rekeyInputs from ps i in
      match find (fun q => String.eqb (port_desc_name q) (port_desc_name p)) from with
      | None => tail
      | Some q =>
          match PositiveMap.find (symbolKey (port_desc_symbol q)) (variables i) with
          | None => tail
          | Some v =>
              Node (PositiveMap.add (symbolKey (port_desc_symbol p)) v
                (variables tail)) (PositiveMap.empty HMap)
          end
      end
  end.

Lemma rekeyInputs_nil from i : rekeyInputs from [] i = emptyTree.
Proof. reflexivity. Qed.

Theorem matchPorts_names d expected supplied :
  matchPorts d expected supplied = true ->
  NoDup (map (fun row => port_name (snd row)) expected) /\
  NoDup (map comb_port_name supplied).
Proof.
  unfold matchPorts. rewrite !Bool.andb_true_iff.
  intros [[[[Names Supplied] _] _] _]. split;
    now apply uniqueNames_spec.
Qed.

Lemma namedPort_some_in ports name q :
  namedPort ports name = Some q -> In q ports.
Proof.
  unfold namedPort. intro E. apply find_some in E. exact (proj1 E).
Qed.

Lemma namedPort_some_name ports name q :
  namedPort ports name = Some q -> comb_port_name q = name.
Proof.
  unfold namedPort. intro E. apply find_some in E.
  apply String.eqb_eq. exact (proj2 E).
Qed.

Lemma namedPort_none_notin ports name :
  namedPort ports name = None -> forall q, In q ports -> comb_port_name q <> name.
Proof.
  unfold namedPort. intros E q InQ Eq. subst name.
  pose proof (find_none _ _ E q InQ) as N.
  change (String.eqb (comb_port_name q) (comb_port_name q) = false) in N.
  pose proof (String.eqb_refl (comb_port_name q)) as T.
  rewrite T in N. discriminate.
Qed.

Lemma NoDup_map_same {A B} (f : A -> B) (xs : list A) x y :
  NoDup (map f xs) -> In x xs -> In y xs -> f x = f y -> x = y.
Proof.
  revert x y. induction xs as [|a xs IH]; intros x y N HX HY Eq.
  - inversion HX.
  - inversion N as [|? ? Fresh Tail]; subst.
    destruct HX as [HX|HX], HY as [HY|HY].
    + subst. reflexivity.
    + subst x. exfalso. apply Fresh. apply in_map with (f:=f) in HY.
      rewrite <- Eq in HY. exact HY.
    + subst y. exfalso. apply Fresh. apply in_map with (f:=f) in HX.
      rewrite Eq in HX. exact HX.
    + eapply IH; eauto.
Qed.

Lemma uniqueNamedPort ports p q :
  NoDup (map comb_port_name ports) -> In p ports -> In q ports ->
  comb_port_name p = comb_port_name q -> p = q.
Proof. apply NoDup_map_same. Qed.

Lemma namedPort_map_some xs name p :
  NoDup (map port_desc_name xs) -> In p xs -> port_desc_name p = name ->
  namedPort (map combPortOf xs) name = Some (combPortOf p).
Proof.
  induction xs as [|q xs IH]; intros N Pin Name; [contradiction|].
  inversion N as [|head tail Fresh TailN].
  subst tail.
  destruct Pin as [Same|Pin].
  - inversion Same; subst. cbn. rewrite String.eqb_refl. reflexivity.
  - assert (Diff : port_desc_name q <> name).
    { intro E. apply Fresh. apply in_map_iff. exists p. split.
      - congruence.
      - exact Pin. }
    cbn. destruct (String.eqb (port_desc_name q) name) eqn:B; [|].
    + apply String.eqb_eq in B. contradiction.
    + apply IH; assumption.
Qed.

Lemma namedPort_member_descriptor xs name q :
  namedPort (map combPortOf xs) name = Some q ->
  exists p, In p xs /\ combPortOf p = q /\ port_desc_name p = name.
Proof.
  unfold namedPort. intro E. apply find_some in E as [Hin Hit].
  apply in_map_iff in Hin as [p [Eq Pin]]. subst q.
  exists p. repeat split; auto. apply String.eqb_eq. exact Hit.
Qed.

Theorem externalOutput_ports_equal d parent h path node e xs ys o y rows :
  PortsEqual xs ys o y ->
  map (externalOutput d parent h path node e (map combPortOf xs) o) rows =
  map (externalOutput d parent h path node e (map combPortOf ys) y) rows.
Proof.
  intros [Names Values]. destruct Names as [Nx [Ny Match]].
  apply map_ext. intro row. unfold externalOutput.
  destruct (namedPort (map combPortOf xs) (port_name (snd row))) as [px|] eqn:Px.
  - destruct (namedPort_member_descriptor xs _ _ Px) as [p [PIn [<- Name]]].
    destruct (proj1 (Match _ (port_desc_layout p))
      (ex_intro _ p (conj PIn (conj Name eq_refl)))) as [q [QIn [Q L]]].
    rewrite (namedPort_map_some _ _ q Ny QIn Q).
    cbn [require next combPortOf comb_port_layout comb_port_symbol lookup enter own].
    now rewrite L,(Values p q PIn QIn ltac:(congruence)).
  - destruct (namedPort (map combPortOf ys) (port_name (snd row))) as [py|] eqn:Py;
      [|reflexivity].
    destruct (namedPort_member_descriptor ys _ _ Py) as [q [QIn [_ Name]]].
    destruct (proj2 (Match _ (port_desc_layout q))
      (ex_intro _ q (conj QIn (conj Name eq_refl)))) as [p [PIn [P _]]].
    rewrite (namedPort_map_some _ _ p Nx PIn P) in Px. discriminate.
Qed.
