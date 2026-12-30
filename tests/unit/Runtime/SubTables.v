From Stdlib Require Import List ZArith.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.SzBits.
Require Import Cyclith.Runtime.Composition.SubTablesBase Cyclith.Runtime.Cycle.MTrsBase.
Require Import Cyclith.Runtime.Composition.SubTables.
Require Import CyclithTests.IR.Structure CyclithTests.Check.StaticCheck.
Import ListNotations.
Local Open Scope N_scope.

Definition source := design [edge 0 writeSlice] [drive (slice 1)].
Definition rename := swapRenaming (InstId 0) (InstId 9) (SymId 5) (SymId 15).
Definition targetSlice n := LSelect (ea 0 bitT)
  (LSymbol (ea 0 vecT) (SymId 15)) (FixedPart (Build_DeclRange n n)).
Definition target n := Build_TypedDesign types []
  (map (fun row => let a := snd row in
    (rename_symbol rename (fst row),
      Build_Symbol (symbol_name a) (symbol_type a) (ScId 9)
        (InstanceOwner (InstId 9)) (symbol_definition a) (value_role a)
        (net_kind a) (symbol_lifetime a) (static_value a) (symbol_origin a))) vars)
  [] (definition_table pass_core) [] []
  [proc 9 0 AlwaysFF (trigger 0 Rising)
    (assign Blocking (targetSlice n) (readBit 1))] []
  [inst 9 None [] [] [] [drive (targetSlice (1 - n))] []]
  (Build_NonEmpty _ (InstId 9) []).

Example mixed_mask_low : persistentMask source (InstId 0) (SymId 5) = 1.
Proof. vm_compute. reflexivity. Qed.
Example renamed_mask_low : persistentMask (target 0) (InstId 9) (SymId 15) = 1.
Proof. vm_compute. reflexivity. Qed.
Example renamed_mask_high : persistentMask (target 1) (InstId 9) (SymId 15) = 2.
Proof. vm_compute. reflexivity. Qed.
Example matching_masks_accepted :
  checkTableIso source (target 0) rename 1 (InstId 0) = true.
Proof. vm_compute. reflexivity. Qed.
Example differing_masks_rejected :
  checkTableIso source (target 1) rename 1 (InstId 0) = false.
Proof. vm_compute. reflexivity. Qed.
Example matching_tables_certified : TableIso source (target 0) rename (InstId 0).
Proof. apply (checkTableIso_sound _ _ _ 1). exact matching_masks_accepted. Qed.

Definition value (w : positive) (z : Z) := VBits (Build_SzBits w (bits.of_Z (Z.pos w) z)).
Example mixed_canonicalization :
  canonicalize source (InstId 0) (SymId 5) (value 2 3) = value 2 1.
Proof. vm_compute. reflexivity. Qed.
Example noncanonical_rejected :
  canonicalMaskb source (InstId 0) (SymId 5) (value 2 3) = false.
Proof. vm_compute. reflexivity. Qed.
Example canonical_accepted :
  canonicalMaskb source (InstId 0) (SymId 5) (value 2 1) = true.
Proof. vm_compute. reflexivity. Qed.
Example pure_edge_full : persistentMask (design [edge 0 writeSlice] []) (InstId 0) (SymId 5) = 3.
Proof. vm_compute. reflexivity. Qed.
Example pure_edge_identity :
  canonicalize (design [edge 0 writeSlice] []) (InstId 0) (SymId 5) (value 2 3) = value 2 3.
Proof. vm_compute. reflexivity. Qed.
Example pure_comb_zero : persistentMask (design [] [drive (slice 1)]) (InstId 0) (SymId 5) = 0.
Proof. vm_compute. reflexivity. Qed.
Example wrong_owner_zero : persistentMask source (InstId 9) (SymId 5) = 0.
Proof. vm_compute. reflexivity. Qed.
Example recursive_declaration_order :
  maskValue 5 (VArray [value 2 3; VArray [value 1 1; value 1 1]]) =
    VArray [value 2 1; VArray [value 1 1; value 1 0]].
Proof. vm_compute. reflexivity. Qed.
Print Assumptions matching_tables_certified.
Print Assumptions canonicalize_sound.
