Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Proofs.BitLaws Cyclith.Activation.Proofs.StorageLaws Cyclith.Activation.Proofs.InstanceState.
Require Import Cyclith.Activation.Spec.Storage.
Require CyclithTests.Check.Hierarchy.
Module Fixture := CyclithTests.Check.Hierarchy.
Require Import Cyclith.Check.Core.Layout Cyclith.Check.Core.Expr.
Require Import CyclithTests.IR.Structure.
Import ListNotations.
Local Open Scope N_scope.

Definition octet (z : Z) := Build_SzBits 8 (bits.of_Z 8 z).
Definition byteRow a b := VArray [VBits (octet a); VBits (octet b)].
Definition matrix := VArray [byteRow 1 2; byteRow 3 4].
Definition outer := Build_DeclRange (-1) 0.
Definition inner := Build_DeclRange 2 1.
Definition matrixLayout := Unpacked outer (Unpacked inner (Packed (packed 8))).

Example rectangular_shape : ValueFits matrixLayout matrix /\
  ~ ValueFits matrixLayout (VArray [byteRow 1 2; VArray [VBits (octet 3)]]).
Proof.
  split; [repeat constructor|].
  intros [_ A]. rewrite Forall_forall in A.
  specialize (A _ (or_intror (or_introl eq_refl))). destruct A as [L _]. discriminate.
Qed.

(* logic [7:0] a [-1:0][2:1]; a[0][2] is the first element of row two. *)
Definition root := InstanceSlot (SymId 0).
Definition cell := Build_LeafAddr root [1%nat; 0%nat].
Definition sample := bind emptyEnv root matrix.
Example array_directions :
  (position outer 0, position inner 2, position outer (-2), position inner 3) =
  (Some 1, Some 0, None, None) /\
  (packedOffset outer 8 0, packedOffset inner 8 2, packedOffset outer 8 (-2)) =
  (Some 0%Z, Some 8%Z, None).
Proof. vm_compute. split; reflexivity. Qed.

Example nested_update :
  match writeLeaf sample cell (octet 129) with
  | Some e => lookup e root = Some (VArray [byteRow 1 2; byteRow 129 4]) /\
      (readLane e cell (-1), readLane e cell 0, readLane e cell 6,
       readLane e cell 7, readLane e cell 8) = (None, Some true, Some false, Some true, None)
  | None => False end.
Proof. vm_compute. split; reflexivity. Qed.

Example width_and_missing :
  readWidth sample cell 8 = ReadBits (bits.of_Z 8 3) /\
  readWidth sample cell 4 = WrongWidth 8 /\
  readWidth sample (Build_LeafAddr root [2%nat]) 8 = MissingLeaf /\
  writeLeaf sample cell (Build_SzBits 4 (bits.of_Z 4 3)) = None /\
  writeLeaf sample (Build_LeafAddr root [0%nat]) (octet 0) = None /\
  writeLeaf sample (Build_LeafAddr root [0%nat; 2%nat]) (octet 0) = None.
Proof. vm_compute. repeat split. Qed.

Example frame_isolation :
  let local := LocalSlot (SymId 0) in
  let caller := bind sample local (VBits (octet 8)) in
  let callee := bind (freshFrame caller) local (VBits (octet 9)) in
  (lookup (freshFrame caller) local, lookup caller local, lookup callee local,
    lookup (enter (save emptyTree callee)) local, readLeaf callee cell) =
  (None, Some (VBits (octet 8)), Some (VBits (octet 9)), None, Some (octet 3)).
Proof. vm_compute. reflexivity. Qed.

Example pass_input_layout :
  EnvFits pass_core pass_owner (bind emptyEnv root (VBits (Build_SzBits 1 (bits.of_Z 1 1)))).
Proof.
  apply (bind_fits _ _ _ _ _ (Packed (packed 1))); [apply empty_fits| |reflexivity].
  exists (SymId 0), (pass_symbol "a"%string InputStorage (DefId 1)).
  split; [reflexivity|]. split; [reflexivity|].
  exists 1%nat. apply layoutOf_sound. reflexivity.
Qed.

Example foreign_owner :
  slotOf (InstId 1) (SymId 0) (pass_symbol "a"%string InputStorage (DefId 1)) = None.
Proof. reflexivity. Qed.

(* Reuse one module definition at four occurrences. The grandchild can
   only be reached through the selected direct child, never by a shortcut. *)
Definition branched := Fixture.tree
  [Fixture.node 0 None [InstId 1; InstId 2];
   Fixture.node 1 (Some (InstId 0)) [InstId 3];
   Fixture.node 2 (Some (InstId 0)) [];
   Fixture.node 3 (Some (InstId 1)) []]
  (List.map (fun n => Fixture.region n n None []) [0;1;2;3]).
Definition leftTree := install emptyTree (InstId 3) emptyTree.
Definition fullTree := install (install emptyTree (InstId 2) emptyTree) (InstId 1) leftTree.
Example selected_skeleton :
  WFHierarchy branched /\ initialTree branched (InstId 0) = Some fullTree /\
  descend [InstId 1; InstId 3] fullTree = Some emptyTree /\
  descend [InstId 3] fullTree = None /\ descend [InstId 2; InstId 3] fullTree = None.
Proof. split; [apply checkHierarchy_sound; reflexivity|]. vm_compute. repeat split. Qed.

Example exact_tree : TreeFits branched (InstId 0) fullTree.
Proof. apply (skeleton_sound branched 4). reflexivity. Qed.
Example extra_child_rejected : ~ TreeFits branched (InstId 0) (install fullTree (InstId 3) emptyTree).
Proof.
  intros [e E _ C _]. specialize (C (InstId 3)).
  assert (B : In (InstId 3) (selected_children e)) by (apply C; exists emptyTree; apply child_install).
  vm_compute in E. injection E as <-. cbn in B. intuition discriminate.
Qed.
Example missing_grandchild_rejected :
  ~ TreeFits branched (InstId 0) (install fullTree (InstId 1) emptyTree).
Proof.
  intro F. pose proof (child_fits _ _ _ _ _ F (child_install _ _ _)) as [e E _ C _].
  vm_compute in E. injection E as <-. specialize (C (InstId 3)).
  destruct (proj1 C (or_introl eq_refl)) as [t T]. rewrite child_empty in T. discriminate.
Qed.
Example isolate_nested_write :
  let m := install fullTree (InstId 1) (install leftTree (InstId 3) (save emptyTree sample)) in
  option_map (fun t => readLeaf (enter t) cell) (descend [InstId 1; InstId 3] m) = Some (Some (octet 3)) /\
  child m (InstId 2) = Some emptyTree /\ lookup (enter m) root = None.
Proof. vm_compute. repeat split. Qed.
