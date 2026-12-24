Require Import Cyclith.Check.Core.Tables.
Require Import Cyclith.IR.IR.
Require Import CyclithTests.IR.Structure.
Import ListNotations.

Example pass_tables : WFTables pass_core.
Proof. apply checkTables_sound. vm_compute. reflexivity. Qed.

Example shadowed_instance :
  uniqueKeysb instance_id_eq_dec [(InstId 1%N, true); (InstId 3%N, false);
                                  (InstId 1%N, false)] = false.
Proof. reflexivity. Qed.

Example missing_root :
  resolvesb instance_id_eq_dec (instance_table pass_core) (InstId 999%N) = false.
Proof. reflexivity. Qed.

Example dangling_definition :
  checkSymbolRefs pass_core (pass_symbol "a"%string InputStorage (DefId 999%N)) = false.
Proof. reflexivity. Qed.
