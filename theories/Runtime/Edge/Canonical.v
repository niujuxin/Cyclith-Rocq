From Stdlib Require Import List Bool Sorting.Permutation.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Exec.Value.
Require Import Cyclith.Activation.Exec.Invoke.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Runtime.Comb.EffectTypes.
Require Import Cyclith.Runtime.Comb.CombCanonical.
Import ListNotations.

Definition encodeEdgeLog path (ws : Writes) : CombEffect :=
  map (fun w => scoped path (fst w) (snd w)) ws.
Definition encodeEdgeEffect (e : Writes * Writes) : CombEffect :=
  encodeEdgeLog [] (fst e) ++ encodeEdgeLog [InstId 0] (snd e).
Definition decodeEdgeEffect (e : CombEffect) : Writes * Writes :=
  (map (fun w => (write_address w, write_value w))
     (filter (fun w => match write_path w with [] => true | _ => false end) e),
   map (fun w => (write_address w, write_value w))
     (filter (fun w => match write_path w with [] => false | _ => true end) e)).
Definition canonicalEdgeEffects es :=
  map decodeEdgeEffect (canonicalEffects (map encodeEdgeEffect es)).

Lemma decode_encodeEdgeEffect e : decodeEdgeEffect (encodeEdgeEffect e) = e.
Proof.
  destruct e as [bs ns]. unfold decodeEdgeEffect, encodeEdgeEffect.
  cbn [fst snd]. rewrite !filter_app, !map_app.
  assert (B :
    filter (fun w => match write_path w with [] => true | _ => false end)
      (encodeEdgeLog [] bs) = encodeEdgeLog [] bs /\
    filter (fun w => match write_path w with [] => false | _ => true end)
      (encodeEdgeLog [] bs) = []).
  { unfold encodeEdgeLog. induction bs as [|[a v] bs IH]; cbn in *; intuition congruence. }
  assert (N :
    filter (fun w => match write_path w with [] => true | _ => false end)
      (encodeEdgeLog [InstId 0] ns) = [] /\
    filter (fun w => match write_path w with [] => false | _ => true end)
      (encodeEdgeLog [InstId 0] ns) = encodeEdgeLog [InstId 0] ns).
  { unfold encodeEdgeLog. induction ns as [|[a v] ns IH]; cbn in *; intuition congruence. }
  destruct B as [B B'], N as [N N']. rewrite B,B',N,N'. cbn.
  rewrite app_nil_r. f_equal.
  - unfold encodeEdgeLog. rewrite map_map.
    transitivity (map (fun x : Address.Address * Value => x) bs).
    + apply map_ext. intros [a v]. reflexivity.
    + apply map_id.
  - unfold encodeEdgeLog. rewrite map_map.
    transitivity (map (fun x : Address.Address * Value => x) ns).
    + apply map_ext. intros [a v]. reflexivity.
    + apply map_id.
Qed.

Theorem canonicalEdgeEffects_perm es fs : Permutation es fs ->
  canonicalEdgeEffects es = canonicalEdgeEffects fs.
Proof.
  intro P. unfold canonicalEdgeEffects.
  now rewrite (canonicalEffects_perm _ _ (Permutation_map encodeEdgeEffect P)).
Qed.

Theorem canonicalEdgeEffects_permutation es :
  Permutation es (canonicalEdgeEffects es).
Proof.
  unfold canonicalEdgeEffects.
  pose proof (Permutation_map decodeEdgeEffect
    (canonicalEffects_permutation (map encodeEdgeEffect es))) as P.
  rewrite map_map in P.
  replace (map (fun x => decodeEdgeEffect (encodeEdgeEffect x)) es) with es in P.
  - exact P.
  - symmetry. transitivity (map (fun x : Writes * Writes => x) es).
    + apply map_ext. apply decode_encodeEdgeEffect.
    + apply map_id.
Qed.
