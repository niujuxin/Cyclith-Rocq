From Stdlib Require Import List Lia.
From Cyclith.Runtime Require Import Composition.EdgeAssembly.
From Cyclith.Runtime Require Export Composition.CutEdge.
Import ListNotations.

Theorem edgeTree_fuel_upward d ext n m h j t u : n <= m ->
  edgeTree d ext n h j t = Done u ->
  edgeTree d ext m h j t = Done u.
Proof.
  revert m j t u. induction n as [|n IH]; intros m j t u L Run.
  - cbn [edgeTree] in Run. destruct (ext j) eqn:X; [|discriminate].
    destruct m; cbn [edgeTree]; now rewrite X.
  - destruct m as [|m]; [lia|].
    destruct (ext j) eqn:X.
    + cbn [edgeTree] in Run |- *. now rewrite X in Run |- *.
    + destruct (entry d j) as [e|] eqn:E.
      2: { cbn [edgeTree] in Run. rewrite X,E in Run. discriminate. }
      apply (proj1 (edge_assembly d ext n h j t e u X E)) in Run
        as [here [pairs [Local [Gather ->]]]].
      apply (proj2 (edge_assembly d ext m h j t e _ X E)).
      exists here,pairs. split; [exact Local|]. split; [|reflexivity].
      unfold gather in *. revert pairs Gather.
      induction (selected_children e) as [|k ks Tail]; intros pairs G.
      * destruct pairs; [reflexivity|discriminate].
      * destruct pairs as [|[key v] pairs]; [discriminate|].
        cbn [map] in G |- *.
        unfold edgeChild in *.
        destruct (partialChild t k) as [sub| | | |] eqn:C; cbn [next] in G |- *;
          try discriminate.
        destruct (edgeTree d ext n h k sub) as [w| | | |] eqn:W;
          cbn [next] in G; try discriminate.
        injection G as <- <- T.
        rewrite (IH m k sub w ltac:(lia) W). cbn [next].
        f_equal. now apply Tail.
Qed.

Theorem edgeTree_fuel_deterministic d ext n m h j t u v :
  edgeTree d ext n h j t = Done u ->
  edgeTree d ext m h j t = Done v -> u = v.
Proof.
  intros A B.
  pose proof (edgeTree_fuel_upward d ext n (n+m) h j t u ltac:(lia) A).
  pose proof (edgeTree_fuel_upward d ext m (n+m) h j t v ltac:(lia) B).
  congruence.
Qed.
