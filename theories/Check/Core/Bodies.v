Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.Tables Cyclith.Check.Core.Hierarchy Cyclith.Check.Core.Layout Cyclith.Check.Core.Expr Cyclith.Check.Core.Target Cyclith.Check.Core.Assignment Cyclith.Check.Core.Stmt Cyclith.Check.Core.Visibility.
Import ListNotations.

Definition option_eq_dec {A} (dec : forall x y : A, {x=y}+{x<>y}) : forall x y : option A, {x=y}+{x<>y}.
Proof. decide equality. Defined.
Definition kind_dec : forall x y : DefinitionKind, {x=y}+{x<>y}.
Proof. decide equality. Defined.
Definition role_dec : forall x y : ValueRole, {x=y}+{x<>y}.
Proof. decide equality. Defined.
Definition scope_dec : forall x y : ScopeKind, {x=y}+{x<>y}.
Proof. decide equality. Defined.
Definition life_dec : forall x y : Lifetime, {x=y}+{x<>y}.
Proof. decide equality. Defined.
Definition net_dec : forall x y : NetKind, {x=y}+{x<>y}.
Proof. decide equality. Defined.

(* Decompose parallel conjunctions and table/list witnesses without
   reducing the recursive checkers inside a row. *)
Ltac wf_parts H :=
  cbn beta in H;
  lazymatch type of H with
  | (?a && ?b) = true => let L := fresh in let R := fresh in
      apply andb_prop in H; destruct H as [L R]; split; [wf_parts L|wf_parts R]
  | forallb _ _ = true => let x := fresh in let M := fresh in
      eapply all_sound; [|exact H]; intros x M; wf_parts M
  | rowb _ _ _ _ = true => let x := fresh in let M := fresh in
      eapply rowb_sound; [|exact H]; intros x M; wf_parts M
  | equalb _ _ _ = true => apply equal_sound in H; exact H
  | distinctb _ _ = true => apply distinct_sound in H; exact H
  | memberb _ _ _ = true => apply member_sound in H; exact H
  | resolvesb _ _ _ = true => apply resolvesb_sound in H; exact H
  | _ => idtac
  end.

Section Bodies.
Context (d : TypedDesign).
Definition DefinedAs i kind := HasRow (definition_table d) i (fun def => definition_kind def = kind).
Definition definedAsb i kind := rowb definition_id_eq_dec (definition_table d) i
  (fun def => equalb kind_dec (definition_kind def) kind).
Lemma definedAsb_sound i kind : definedAsb i kind = true -> DefinedAs i kind.
Proof. unfold definedAsb, DefinedAs. intro H. wf_parts H. Qed.

(* functions.cpp exports automatic functions, including the implicit
   result and the exact set of captured nonlocal constants (§13.4). *)
Definition SignatureSlot fn f i role := HasRow (symbol_table d) i (fun s =>
  symbol_owner s = FunctionOwner fn /\ symbol_scope s = lexical_scope f /\ value_role s = role).
Definition slotb fn f i role := rowb symbol_id_eq_dec (symbol_table d) i (fun s =>
  equalb owner_dec (symbol_owner s) (FunctionOwner fn) &&
  (equalb scope_id_eq_dec (symbol_scope s) (lexical_scope f) && equalb role_dec (value_role s) role)).
Lemma slotb_sound fn f i role : slotb fn f i role = true -> SignatureSlot fn f i role.
Proof. unfold slotb, SignatureSlot. intro H. wf_parts H. Qed.
Definition functionUses f := stmtUses (lexical_scope f) (function_body f).
Definition mentions i u := match u with Ref _ j => equalb symbol_id_eq_dec i j | _ => false end.
Definition Capture fn f i := HasRow (symbol_table d) i (fun s =>
  symbol_owner s <> FunctionOwner fn /\ Static s) /\ exists k, In (Ref k i) (functionUses f).
Definition captureb fn f i := rowb symbol_id_eq_dec (symbol_table d) i (fun s =>
  if owner_dec (symbol_owner s) (FunctionOwner fn) then false else staticb s) &&
  existsb (mentions i) (functionUses f).
Lemma captureb_sound fn f i : captureb fn f i = true -> Capture fn f i.
Proof.
  unfold captureb, Capture. rewrite andb_true_iff, existsb_exists. intros [S [u [M U]]]. split.
  - eapply rowb_sound; [|exact S]. intros s H. cbn beta in H.
    destruct (owner_dec (symbol_owner s) (FunctionOwner fn)); [discriminate|].
    split; [assumption|now apply staticb_sound].
  - destruct u; try discriminate. cbn [mentions] in U. apply equal_sound in U. subst. eauto.
Qed.
Definition WFFunction fn f :=
  DefinedAs (function_definition f) FunctionDefinition /\
  function_lifetime f = AutomaticLifetime /\
  HasRow (scope_table d) (lexical_scope f) (fun sc => scope_owner sc = FunctionOwner fn /\
    scope_kind sc = FunctionScope /\ scope_parent sc = None) /\
  NoDup (map formal_symbol (formals f)) /\
  Forall (fun a => SignatureSlot fn f (formal_symbol a) FormalInput) (formals f) /\
  SignatureSlot fn f (result_symbol f) FunctionResult /\
  HasRow (symbol_table d) (result_symbol f) (fun s => SameLayout d (symbol_type s) (return_type f)) /\
  NoDup (local_symbols f) /\ Forall (fun i => HasRow (symbol_table d) i
    (fun s => symbol_owner s = FunctionOwner fn)) (local_symbols f) /\
  NoDup (resolved_static_environment f) /\ Forall (Capture fn f) (resolved_static_environment f) /\
  UsesOK d (FunctionOwner fn) (functionUses f) /\
  WFStmt d (FunctionOwner fn) (lexical_scope f) (function_body f).
Local Infix "&&:" := andb (at level 79, right associativity).
Definition checkFunction fn f :=
  definedAsb (function_definition f) FunctionDefinition &&:
  equalb life_dec (function_lifetime f) AutomaticLifetime &&:
  rowb scope_id_eq_dec (scope_table d) (lexical_scope f) (fun sc =>
    equalb owner_dec (scope_owner sc) (FunctionOwner fn) &&:
    equalb scope_dec (scope_kind sc) FunctionScope &&:
    equalb (option_eq_dec scope_id_eq_dec) (scope_parent sc) None) &&:
  distinctb symbol_id_eq_dec (map formal_symbol (formals f)) &&:
  forallb (fun a => slotb fn f (formal_symbol a) FormalInput) (formals f) &&:
  slotb fn f (result_symbol f) FunctionResult &&:
  rowb symbol_id_eq_dec (symbol_table d) (result_symbol f) (fun s => sameLayoutb d (symbol_type s) (return_type f)) &&:
  distinctb symbol_id_eq_dec (local_symbols f) &&:
  forallb (fun i => rowb symbol_id_eq_dec (symbol_table d) i
    (fun s => equalb owner_dec (symbol_owner s) (FunctionOwner fn))) (local_symbols f) &&:
  distinctb symbol_id_eq_dec (resolved_static_environment f) &&:
  forallb (captureb fn f) (resolved_static_environment f) &&:
  usesb d (FunctionOwner fn) (functionUses f) &&:
  checkStmt d (FunctionOwner fn) (lexical_scope f) (function_body f).
Theorem checkFunction_sound fn f : checkFunction fn f = true -> WFFunction fn f.
Proof.
  unfold checkFunction, WFFunction. intro H. wf_parts H.
  all: auto using definedAsb_sound, slotb_sound, sameLayoutb_sound, captureb_sound, usesb_sound, checkStmt_sound.
Qed.

(* §§9.2, 9.4: processes.cpp admits scalar named edges only. Identifying
   a single clock and ruling out initial actions are admission obligations. *)
Definition EventOK p ev := HasRow (symbol_table d) (event_symbol ev) (fun s =>
  symbol_owner s = InstanceOwner (process_owner p) /\
  Encloses d (symbol_scope s) (process_scope p) /\
  exists q, PackedAt d (symbol_type s) q /\ width q = 1%N).
Definition eventb p ev := rowb symbol_id_eq_dec (symbol_table d) (event_symbol ev) (fun s =>
  equalb owner_dec (symbol_owner s) (InstanceOwner (process_owner p)) &&
  (enclosesb d (List.length (scope_table d)) (symbol_scope s) (process_scope p) &&
  match packedAtb d (symbol_type s) with Some q => N.eqb (width q) 1 | None => false end)).
Lemma eventb_sound p ev : eventb p ev = true -> EventOK p ev.
Proof.
  unfold eventb, EventOK. intro H. eapply rowb_sound; [|exact H]. intros s M. cbn beta in M.
  rewrite !andb_true_iff in M. destruct M as [O [K P]]. apply equal_sound in O.
  split; [exact O|]. split; [now apply enclosesb_sound in K|].
  destruct (packedAtb d (symbol_type s)) as [q|] eqn:E; [|discriminate].
  exists q. split; [now apply packedAtb_sound|now apply N.eqb_eq].
Qed.
Definition TriggerOK p : Prop := match process_keyword p,process_trigger p with
  | (AlwaysComb | AlwaysImplicitStar | AlwaysImplicitParenStar),CombinationalTrigger
  | InitialProcess,InitialTrigger => True
  | (AlwaysFF | AlwaysEdge),ExplicitEvents es => Forall (EventOK p) (items es)
  | _,_ => False end.
Definition triggerb p := match process_keyword p,process_trigger p with
  | (AlwaysComb | AlwaysImplicitStar | AlwaysImplicitParenStar),CombinationalTrigger
  | InitialProcess,InitialTrigger => true
  | (AlwaysFF | AlwaysEdge),ExplicitEvents es => forallb (eventb p) (items es)
  | _,_ => false end.
Lemma triggerb_sound p : triggerb p = true -> TriggerOK p.
Proof.
  unfold triggerb, TriggerOK. destruct (process_keyword p),(process_trigger p);
    try discriminate; try solve [auto]; apply all_sound, eventb_sound.
Qed.
Definition WFProcess id p := let o := InstanceOwner (process_owner p) in
  HasRow (instance_table d) (process_owner p) (fun e => In (ProcessItem id) (instance_items e)) /\
  OwnedScope d o (process_scope p) /\ AtSite d None (process_scope p) /\ TriggerOK p /\
  UsesOK d o (stmtUses (process_scope p) (process_body p)) /\ WFStmt d o (process_scope p) (process_body p).
Definition processIds e := flat_map (fun item => match item with ProcessItem i => [i] | _ => [] end) (instance_items e).
Lemma processIds_in e id : In id (processIds e) -> In (ProcessItem id) (instance_items e).
Proof.
  unfold processIds. rewrite in_flat_map. intros [item [M H]]. destruct item; simpl in H; try contradiction.
  destruct H as [E|[]]. now subst.
Qed.
Definition checkProcess id p := let o := InstanceOwner (process_owner p) in
  rowb instance_id_eq_dec (instance_table d) (process_owner p) (fun e => memberb process_id_eq_dec id (processIds e)) &&
  ownedScopeb d o (process_scope p) && siteb d None (process_scope p) && triggerb p &&
  usesb d o (stmtUses (process_scope p) (process_body p)) && checkStmt d o (process_scope p) (process_body p).
Theorem checkProcess_sound id p : checkProcess id p = true -> WFProcess id p.
Proof.
  unfold checkProcess, WFProcess. cbn zeta. rewrite !andb_true_iff. intros [[[[[R O] S] T] U] B].
  split; [eapply rowb_sound; [|exact R]; intros e M; apply processIds_in; now apply member_sound in M|].
  split; [now apply ownedScopeb_sound|]. split; [now apply siteb_sound|].
  split; [now apply triggerb_sound|]. split; [now apply usesb_sound|now apply checkStmt_sound].
Qed.
End Bodies.
