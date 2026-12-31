Require Import Cyclith.Check.Core.CoreWF.
Require Import CyclithTests.IR.Structure.
Require Import CyclithTests.Check.Layout CyclithTests.Check.Expr CyclithTests.Check.Target CyclithTests.Check.Assignment.
Import ListNotations.
Local Open Scope N_scope.

Example closed_design : WF pass_core.
Proof. apply checkWF_sound. reflexivity. Qed.
Print Assumptions checkWF_sound.

Definition withPorts ps := Build_TypedDesign (type_table pass_core) [] (symbol_table pass_core)
  (scope_table pass_core) (definition_table pass_core) [] [] [] ps (instance_table pass_core) (design_roots pass_core).
Example missing_port : checkWF (withPorts (tl (port_table pass_core))) = false.
Proof. reflexivity. Qed.
Example reversed_port : checkWF (withPorts [(PtId 0,pass_port "a"%string PortOutput (SymId 0));
  (PtId 1,pass_port "y"%string PortOutput (SymId 1))]) = false.
Proof. reflexivity. Qed.
Definition outPort := pass_port "y"%string PortOutput (SymId 1).
Example output_hole : BindingOK pass_core pass_owner outPort
  (OutputValue (dest 1 0) (ChildResult pass_type)).
Proof. apply bindingb_sound. reflexivity. Qed.
Example input_open : bindingb pass_core pass_owner (pass_port "a"%string PortInput (SymId 0))
  (OpenOutput OmittedAssociation) = false.
Proof. reflexivity. Qed.
Definition chain mid := OutputConvert (castStep mid 0) (OutputConvert (castStep 0 1) (ChildResult pass_type)).
Example converted_output : OutputOK arithmetic pass_type (chain 1).
Proof. apply outputb_sound. reflexivity. Qed.
Example broken_middle : outputb arithmetic pass_type (chain 0) = false.
Proof. reflexivity. Qed.
Example foreign_output : bindingb pass_core (InstId 1) outPort
  (OutputValue (dest 1 0) (ChildResult pass_type)) = false.
Proof. reflexivity. Qed.
Example foreign_read : usesb pass_core (InstanceOwner (InstId 1)) (refs None inputBit) = false.
Proof. reflexivity. Qed.
Example process_capture : visibleb pass_core (FunctionOwner (FnId 0)) (Ref (Some pass_scope) (SymId 0)) = false.
Proof. reflexivity. Qed.
Definition sc k := Build_Scope BlockScope here (Some pass_scope) None k None written.
Definition siblings := Build_TypedDesign (type_table pass_core) []
  [(SymId 1,storage 1); (SymId 0,Build_Symbol "local"%string pass_type (ScId 1) here (DefId 1) LocalAutomatic NoNet AutomaticLifetime None written)]
  [(pass_scope,pass_scope_entry);(ScId 1,sc [SymId 0]);(ScId 2,sc [])] [] [] [] [] [] [] (design_roots pass_core).
Example local_index : usesb siblings here (refs (Some (ScId 1)) (targetView (atIndex inputBit))) = true.
Proof. reflexivity. Qed.
Example sibling_index : usesb siblings here (refs (Some (ScId 2)) (targetView (atIndex inputBit))) = false.
Proof. reflexivity. Qed.
Example sibling_read : visibleb siblings here (Ref (Some (ScId 2)) (SymId 0)) = false.
Proof. reflexivity. Qed.
Example local_read : visibleb siblings here (Ref (Some (ScId 1)) (SymId 0)) = true.
Proof. reflexivity. Qed.
Definition eventList i := ExplicitEvents {| ne_head := Build_EdgeEvent (SymId i) Rising written; ne_tail := [] |}.
Definition proc key tr := Build_Process pass_owner pass_scope key tr (SNull (ann 0)) (ann 1).
Example edge_scalar : TriggerOK pass_core (proc AlwaysFF (eventList 0)).
Proof. apply triggerb_sound. reflexivity. Qed.
Example edge_vector : triggerb targets (proc AlwaysFF (eventList 1)) = false.
Proof. reflexivity. Qed.
Example wrong_trigger : triggerb pass_core (proc AlwaysComb (eventList 0)) = false.
Proof. reflexivity. Qed.
Example orphan_process : checkProcess pass_core (ProcId 0) (proc AlwaysComb CombinationalTrigger) = false.
Proof. reflexivity. Qed.
Example net_init : itemb pass_core pass_owner (DeclarationInitItem
  (Build_DeclarationInitialization (SymId 1) inputBit (ann 2))) = false.
Proof. reflexivity. Qed.
Definition pkg imports := Build_Package (DefId 7) (ScId 7) [] [] [] imports.
Definition globals := Build_TypedDesign [] [] []
  [(ScId 7,Build_Scope PackageScope (PackageOwner (PkgId 0)) None None [] None written)]
  [(DefId 7,pass_def "pkg"%string PackageDefinition)] [] [(PkgId 0,pkg [])] [] [] [] (design_roots pass_core).
Example package_scope_ok : WFPackage globals (PkgId 0) (pkg []).
Proof. apply checkPackage_sound. reflexivity. Qed.
Example absent_import : checkPackage globals (PkgId 0)
  (pkg [Build_PackageImport (PkgId 9) true [] written]) = false.
Proof. reflexivity. Qed.

(* P1-8 regression: continuous driver targeting a ModuleScope LocalAutomatic
   (AutomaticLifetime) symbol is rejected by driverb / checkWF. *)
Definition autoLocalSym := Build_Symbol "auto_v"%string pass_type pass_scope here
  (DefId 1) LocalAutomatic NoNet AutomaticLifetime None written.
Definition autoCont := Build_Continuous (dest 2 0) inputBit (ann 30).
Definition autoTargetInst := Build_InstanceEntry (DefId 0) None pass_scope written "top"%string
  [] [PtId 0; PtId 1] [] [SymId 0; SymId 1; SymId 2]
  [ContinuousItem (Build_Continuous (dest 1 0) inputBit (ann 31));
   ContinuousItem autoCont] [] [].
Definition autoTargetDesign := Build_TypedDesign
  (type_table pass_core) []
  ((SymId 2, autoLocalSym) :: symbol_table pass_core)
  [(pass_scope, Build_Scope ModuleScope here None None [SymId 0; SymId 1; SymId 2] None written)]
  (definition_table pass_core) [] [] []
  (port_table pass_core)
  [(pass_owner, autoTargetInst)]
  (design_roots pass_core).
Example continuous_local_auto_driver_rejected :
  driverb autoTargetDesign here (dest 2 0) pass_type = false.
Proof. reflexivity. Qed.
Example continuous_local_auto_wf_rejected :
  checkWF autoTargetDesign = false.
Proof. reflexivity. Qed.

(* P1-9 regression: two distinct PortInput ports on one instance sharing
   the same port_internal symbol are rejected by checkInstance / checkWF. *)
Definition dupPortInst := Build_InstanceEntry (DefId 0) None pass_scope written "top"%string
  [] [PtId 0; PtId 1; PtId 2] [] [SymId 0; SymId 1]
  [ContinuousItem (Build_Continuous (dest 1 0) inputBit (ann 32))] [] [].
Definition dupPortDesign := Build_TypedDesign
  (type_table pass_core) []
  (symbol_table pass_core)
  (scope_table pass_core)
  (definition_table pass_core) [] [] []
  ((PtId 2, pass_port "a2"%string PortInput (SymId 0)) :: port_table pass_core)
  [(pass_owner, dupPortInst)]
  (design_roots pass_core).
Example duplicate_port_internal_instance_rejected :
  checkInstance dupPortDesign pass_owner dupPortInst = false.
Proof. reflexivity. Qed.
Example duplicate_port_internal_wf_rejected :
  checkWF dupPortDesign = false.
Proof. reflexivity. Qed.
Print Assumptions continuous_local_auto_driver_rejected.
Print Assumptions duplicate_port_internal_instance_rejected.
