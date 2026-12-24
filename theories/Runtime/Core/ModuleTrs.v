From Stdlib Require Import FMapPositive.
Require Export Cyclith.Runtime.Core.Patch.
Require Import Cyclith.Activation.Exec.SzBits.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Activation.Proofs.StorageLaws.

Definition CycleFunction := InputsState -> FlopsState -> (FlopsUpdate * OutputsState).

(* Parameterized packaging lets the native MTrs layer supply its descriptor
   and certificate record without making the state layer depend on it. *)
Record ModulePkg (M : Type) := {
  mpkg_mtrs : M;
  mpkg_rst_vid : SymbolId;
  mpkg_rst_neg : bool
}.
Arguments mpkg_mtrs {M} _.
Arguments mpkg_rst_vid {M} _.
Arguments mpkg_rst_neg {M} _.

Definition buildPreReset {M} (pkg : ModulePkg M) : InputsState :=
  Node (PositiveMap.add (symbolKey (mpkg_rst_vid pkg))
    (VBits (Build_SzBits 1%positive (bits.of_Z 1
      (if mpkg_rst_neg pkg then 0 else 1))))
    (PositiveMap.empty Value)) (PositiveMap.empty HMap).

Definition buildReset {M} (run : M -> CycleFunction) (pkg : ModulePkg M)
    (empty_inputs : InputsState) (initial_flops : FlopsState) : FlopsState :=
  trsT initial_flops (fst (run (mpkg_mtrs pkg)
    (trsT empty_inputs (buildPreReset pkg)) initial_flops)).

Theorem buildReset_child {M} run (pkg : ModulePkg M) inputs flops i :
  child (fst (run (mpkg_mtrs pkg) (trsT inputs (buildPreReset pkg)) flops)) i = None ->
  child (buildReset run pkg inputs flops) i = child flops i.
Proof. unfold buildReset. apply trsT_missing_child. Qed.

Theorem buildPreReset_value {M} (pkg : ModulePkg M) :
  PositiveMap.find (symbolKey (mpkg_rst_vid pkg)) (variables (buildPreReset pkg)) =
    Some (VBits (Build_SzBits 1%positive
      (bits.of_Z 1 (if mpkg_rst_neg pkg then 0 else 1)))).
Proof. apply PositiveMap.gss. Qed.

Theorem buildPreReset_other {M} (pkg : ModulePkg M) s : s <> mpkg_rst_vid pkg ->
  PositiveMap.find (symbolKey s) (variables (buildPreReset pkg)) = None.
Proof.
  intro D. unfold buildPreReset, variables. rewrite PositiveMap.gso.
  - apply PositiveMap.gempty.
  - intro E. apply Cyclith.Activation.Proofs.StorageLaws.symbolKey_inj in E.
    congruence.
Qed.

Theorem buildPreReset_no_children {M} (pkg : ModulePkg M) i :
  child (buildPreReset pkg) i = None.
Proof. apply PositiveMap.gempty. Qed.

Theorem buildReset_preserves {M} run (pkg : ModulePkg M) inputs flops
    (P : FlopsState -> Prop) (U : FlopsUpdate -> Prop) :
  (forall old upd, P old -> U upd -> P (trsT old upd)) ->
  P flops -> U (fst (run (mpkg_mtrs pkg)
    (trsT inputs (buildPreReset pkg)) flops)) ->
  P (buildReset run pkg inputs flops).
Proof. unfold buildReset. auto. Qed.
