Require Export Cyclith.IR.IR.
From Cyclith.Check.Core Require Export Tables Layout Hierarchy Expr Target Assignment Case Stmt
  Visibility Bodies Declarations Connections.
Local Infix "&&:" := andb (at level 79, right associativity).

(* Well-formedness is on a configured core.
   No driver, termination or path-safety hypothesis is hidden in WF. *)
Definition WF (d : TypedDesign) :=
  WFTables d /\ WFLayouts d /\ WFHierarchy d /\
  Forall (fun r => TypeRefs d (fst r) (snd r)) (type_table d) /\
  Forall (fun r => FieldRefs d (fst r) (snd r)) (field_table d) /\
  Forall (fun r => GenerateLink d (fst r) (snd r)) (scope_table d) /\
  Forall (fun r => Declared d (fst r) (snd r)) (symbol_table d) /\
  Forall (fun r => WFFunction d (fst r) (snd r)) (function_table d) /\
  Forall (fun r => WFPackage d (fst r) (snd r)) (package_table d) /\
  Forall (fun r => WFProcess d (fst r) (snd r)) (process_table d) /\
  Forall (fun r => WFPort d (fst r) (snd r)) (port_table d) /\
  Forall (fun r => ConfigOK d (fst r) (snd r)) (instance_table d) /\
  Forall (fun r => WFInstance d (fst r) (snd r)) (instance_table d).
Definition checkWF (d : TypedDesign) :=
  checkTables d &&: checkLayouts d &&: checkHierarchy d &&:
  forallb (fun r => typeRefsb d (fst r) (snd r)) (type_table d) &&:
  forallb (fun r => fieldRefsb d (fst r) (snd r)) (field_table d) &&:
  forallb (fun r => generateLinkb d (fst r) (snd r)) (scope_table d) &&:
  forallb (fun r => declaredb d (fst r) (snd r)) (symbol_table d) &&:
  forallb (fun r => checkFunction d (fst r) (snd r)) (function_table d) &&:
  forallb (fun r => checkPackage d (fst r) (snd r)) (package_table d) &&:
  forallb (fun r => checkProcess d (fst r) (snd r)) (process_table d) &&:
  forallb (fun r => checkPort d (fst r) (snd r)) (port_table d) &&:
  forallb (fun r => configb d (fst r) (snd r)) (instance_table d) &&:
  forallb (fun r => checkInstance d (fst r) (snd r)) (instance_table d).
Theorem checkWF_sound d : checkWF d = true -> WF d.
Proof.
  unfold checkWF, WF. intro H. wf_parts H.
  all: auto using checkTables_sound, checkLayouts_sound, checkHierarchy_sound,
    typeRefsb_sound, fieldRefsb_sound, generateLinkb_sound,
    declaredb_sound, checkFunction_sound, checkPackage_sound,
    checkProcess_sound, checkPort_sound, configb_sound,
    checkInstance_sound.
Qed.
