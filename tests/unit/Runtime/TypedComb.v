From Stdlib Require Import List String FMapPositive.
Require Import Cyclith.Check.Core.Layout.
Require Import Cyclith.Check.Diagnostic.
Require Import Cyclith.Runtime.Comb.ConcreteComb.
Require Import Cyclith.Runtime.Comb.CombSettling.
Require Import Cyclith.Runtime.Comb.ExternalComb.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Exec.Operands.
Require Import Cyclith.Activation.Exec.Value.
Require Import Cyclith.Activation.Exec.SzBits.
Require Import CyclithTests.IR.Structure.
Require Import Cyclith.Activation.Spec.Operands.
Require Import CyclithTests.Check.StaticCheck.
Import ListNotations.
Local Open Scope nat_scope.
Local Open Scope string_scope.

Definition noExternal : CombExternals := fun _ => None.
Definition network := design [comb 0 (put 4 (readBit 2))]
  [cont (dest 2) (lit Bit1)].
Example enumerate_process_and_continuous :
  List.length (enumerateDrivers network [] (selectedExternal noExternal)) = 2.
Proof. vm_compute. reflexivity. Qed.

Example typed_runtime_uses_sparse_effects :
  singleRound (typedDesignRuntime network [] noExternal (Done emptyTree)) 10 emptyTree =
  concreteRound network [] (selectedExternal noExternal)
    (externalDriver network [] noExternal) 10 emptyTree.
Proof. reflexivity. Qed.

Example typed_runtime_settles :
  match settle (typedDesignRuntime network [] noExternal (Done emptyTree)) 3 10 with
  | Done tree => lookup (enter tree) (InstanceSlot (SymId 4)) <> None
  | _ => False end.
Proof. vm_compute. discriminate. Qed.

(* Extensional map comparison cannot supply the Runtime equality contract. *)
Definition emptyNode := Node
  (PositiveMap.Node (PositiveMap.Leaf _) None (PositiveMap.Leaf _))
  (PositiveMap.empty HMap).
Example extensional_equality_is_not_structural :
  snapshotEqual emptyTree emptyNode = true /\
  snapshotIdentical emptyTree emptyNode = false /\ emptyTree <> emptyNode.
Proof. vm_compute. repeat split; discriminate. Qed.

(* Both processes start from 00. Exporting whole saved vectors would lose a bit. *)
Definition vectorZero := VBits (Build_SzBits 2 (bits.of_Z 2 0)).
Example partial_before_repeated_whole :
  normalizedSpans network [BitsOf (SymId 5) 1 2; BitsOf (SymId 5) 0 2;
    BitsOf (SymId 5) 0 1; BitsOf (SymId 5) 0 2] = [BitsOf (SymId 5) 0 2].
Proof. vm_compute. reflexivity. Qed.
Definition sparseStart := save emptyTree
  (bind emptyEnv (InstanceSlot (SymId 5)) vectorZero).
Definition sparseNetwork := design
  [comb 0 (assign Blocking (slice 0) (lit Bit1));
   comb 1 (assign Blocking (slice 1) (lit Bit1))]
  [cont (dest 4) (lit Bit1)].
Example process_sparse_lanes_merge :
  match runTypedDesign sparseNetwork [] noExternal 3 10 (Done sparseStart) with
  | Done tree => lookup (enter tree) (InstanceSlot (SymId 5)) =
      Some (VBits (Build_SzBits 2 (bits.of_Z 2 3)))
  | _ => False end.
Proof. vm_compute. reflexivity. Qed.
Example process_effect_contains_only_owned_lane :
  match runDriver sparseNetwork 10 (externalDriver sparseNetwork [] noExternal)
    {| driver_path := []; driver_body := CombSettling.ProcessDriver (ProcId 0) |}
    sparseStart with
  | Done [w] => write_path w = [] /\
      write_value w = VBits (Build_SzBits 1 (bits.of_Z 1 1))
  | _ => False end.
Proof. vm_compute. split; reflexivity. Qed.

Definition externalBitLayout := Layout.Packed (packed 1).
Definition identityBox := Build_CombExternal
  [Build_CombPort "p" externalBitLayout (SymId 70)]
  [Build_CombPort "p" externalBitLayout (SymId 71)]
  (fun inputs flops => (emptyTree,
    match lookup (enter inputs) (InstanceSlot (SymId 70)) with
    | None => emptyTree
    | Some v => save emptyTree (bind emptyEnv (InstanceSlot (SymId 71)) v) end)).
Definition identityExternal i :=
  if instance_id_eq_dec i (InstId 2) then Some identityBox else None.

Definition hierarchy := family rawClock 1 4.
Definition hierarchyBottom := install (install
  (save emptyTree (bind (bind emptyEnv (InstanceSlot (SymId 3))
    (VBits (Build_SzBits 1 (bits.of_Z 1 0)))) (InstanceSlot (SymId 1))
    (VBits (Build_SzBits 1 (bits.of_Z 1 1))))) (InstId 1) emptyTree)
  (InstId 2) emptyTree.
Example hierarchical_port_roundtrip :
  match runTypedDesign hierarchy [SymId 0;SymId 8] noExternal 6 10 (Done hierarchyBottom) with
  | Done tree => lookup (enter tree) (InstanceSlot (SymId 4)) =
      Some (VBits (Build_SzBits 1 (bits.of_Z 1 1)))
  | _ => False end.
Proof. vm_compute. reflexivity. Qed.
Example external_child_suppresses_internal_continuous :
  List.length (enumerateDrivers hierarchy [SymId 0;SymId 8]
    (fun i => if instance_id_eq_dec i (InstId 2) then true else false)) = 2.
Proof. vm_compute. reflexivity. Qed.
Example external_port_roundtrip :
  match runTypedDesign hierarchy [SymId 0;SymId 8] identityExternal 6 10 (Done hierarchyBottom) with
  | Done tree => lookup (enter tree) (InstanceSlot (SymId 4)) =
      Some (VBits (Build_SzBits 1 (bits.of_Z 1 1)))
  | _ => False end.
Proof. vm_compute. reflexivity. Qed.
Example external_outputs_do_not_install_child_update :
  match externalCall hierarchy [SymId 0;SymId 8] identityExternal 10
    (InstId 0) (InstId 2) [] hierarchyBottom with
  | Done (upd,ws) => upd = emptyTree /\ List.length ws = 1
  | _ => False end.
Proof. vm_compute. split; reflexivity. Qed.
Example jacobi_dependency_settles :
  match runTypedDesign network [] noExternal 3 10 (Done emptyTree) with
  | Done tree => lookup (enter tree) (InstanceSlot (SymId 4)) <>
      None
  | _ => False end.
Proof. vm_compute. discriminate. Qed.
Example jacobi_two_rounds_insufficient :
  runTypedDesign network [] noExternal 2 10 (Done emptyTree) = Exhausted.
Proof. vm_compute. reflexivity. Qed.
Example activation_budget_is_independent :
  runTypedDesign network [] noExternal 20 0 (Done emptyTree) = Exhausted.
Proof. vm_compute. reflexivity. Qed.
Definition missingNetwork := design [comb 0 (put 4 (readBit 1))] [].
Example missing_fixed_point_stops :
  runTypedDesign missingNetwork [] noExternal 20 10 (Done emptyTree) = Missing.
Proof. vm_compute. reflexivity. Qed.
Definition hardNetwork := design [comb 0 (put 4 (readBit 1));
  comb 1 (SReturn (ann 0) None)] [].
Example missing_cannot_hide_hard_failure :
  runTypedDesign hardNetwork [] noExternal 20 10 (Done emptyTree) = Invalid.
Proof. vm_compute. reflexivity. Qed.
Definition repeatedProcess := design [comb 0
  (block (put 4 (lit Bit0)) (put 4 (lit Bit1)))] [].
Example process_order_is_preserved :
  match runTypedDesign repeatedProcess [] noExternal 3 10 (Done emptyTree) with
  | Done tree => lookup (enter tree) (InstanceSlot (SymId 4)) =
      Some (VBits (Build_SzBits 1 (bits.of_Z 1 1)))
  | _ => False end.
Proof. vm_compute. reflexivity. Qed.

Definition inputAssociation := Build_PortAssociation (PtId 0) Positional
  (InputValue (readBit 1)) (ann 0).
Example clock_input_is_not_data :
  associationDriver network [SymId 0] (InstId 0) inputAssociation = [].
Proof. vm_compute. reflexivity. Qed.
Example ordinary_input_is_data :
  List.length (associationDriver network [] (InstId 0) inputAssociation) = 1.
Proof. vm_compute. reflexivity. Qed.
Example active_port_binding_detects_input :
  activePortBinding network inputAssociation = true.
Proof. vm_compute. reflexivity. Qed.
Definition inlineDefault := {| driver_path := [];
  driver_body := CombSettling.InputDriver (InstId 0) (InstId 0) (PtId 0)
    (InputDefault (lit Bit1)) |}.
Example constant_default_evaluates :
  match runDriver network 10 (externalDriver network [] noExternal) inlineDefault
    (install emptyTree (InstId 0) emptyTree) with
  | Done [w] => write_value w = VBits (Build_SzBits 1 (bits.of_Z 1 1))
  | _ => False end.
Proof. vm_compute. reflexivity. Qed.
