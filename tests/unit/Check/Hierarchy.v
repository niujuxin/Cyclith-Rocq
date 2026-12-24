Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.Hierarchy.
Require Import CyclithTests.IR.Structure.
Import ListNotations.
Local Open Scope N_scope.

Example pass_hierarchy : WFHierarchy pass_core.
Proof. apply checkHierarchy_sound. reflexivity. Qed.

Definition node n parent children := (InstId n, Build_InstanceEntry (DefId 0) parent (ScId n)
  (instance_origin pass_instance) "m"%string [] [] [] [] [] children []).
Definition region n owner parent ds := (ScId n, Build_Scope ModuleScope (InstanceOwner (InstId owner))
  parent None ds None (scope_origin pass_scope_entry)).
Definition tree nodes scopes := Build_TypedDesign [] [] [] scopes (definition_table pass_core)
  [] [] [] [] nodes (design_roots pass_core).
Definition pairScopes := [region 0 0 None []; region 1 1 None []].
Definition child := node 1 (Some (InstId 0)) [].
Definition parentNode := node 0 None [InstId 1].
Example two_instances : WFHierarchy (tree [parentNode; child] pairScopes).
Proof. apply checkHierarchy_sound. reflexivity. Qed.
Example unlisted_child : checkHierarchy (tree [node 0 None []; child] pairScopes) = false.
Proof. reflexivity. Qed.
Example disconnected_cycle : checkHierarchy (tree
  [node 0 None []; node 1 (Some (InstId 2)) [InstId 2]; node 2 (Some (InstId 1)) [InstId 1]]
  (region 2 2 None [] :: pairScopes)) = false.
Proof. reflexivity. Qed.
Example foreign_parent : scopeOKb (tree [parentNode; child] pairScopes) (ScId 0)
  (snd (region 0 0 (Some (ScId 1)) [])) = false.
Proof. reflexivity. Qed.
Example undeclared_symbol : symbolOKb pass_core (SymId 2)
  (pass_symbol "x"%string MutableVariable (DefId 1)) = false.
Proof. reflexivity. Qed.

Example cyclic_scopes : checkHierarchy (tree [node 0 None []]
  [region 0 0 None []; region 1 0 (Some (ScId 2)) []; region 2 0 (Some (ScId 1)) []]) = false.
Proof. reflexivity. Qed.
Example extra_root : checkHierarchy (tree [node 0 None []; node 1 None []] pairScopes) = false.
Proof. reflexivity. Qed.
