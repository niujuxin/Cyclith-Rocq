Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.Tables Cyclith.Check.Core.Hierarchy Cyclith.Check.Core.Layout Cyclith.Check.Core.Expr Cyclith.Check.Core.Target Cyclith.Check.Core.Assignment Cyclith.Check.Core.Stmt Cyclith.Check.Core.Visibility Cyclith.Check.Core.Bodies.
Import ListNotations.
Local Infix "&&:" := andb (at level 79, right associativity).
Section Connections.
Context (d : TypedDesign).

(* §23.3: hierarchy.cpp binds a child input in the parent, but evaluates
   an omitted input's default in the child. Output conversions run from
   the child hole outwards, never in the reverse direction. *)
Definition outputType (c : OutputContext) := match c with
  | ChildResult i => i | OutputConvert cv _ => conversion_to cv end.
Definition PackedType i := exists p, PackedAt d i p.
Definition packedTypeb i := match packedAtb d i with Some _ => true | None => false end.
Lemma packedTypeb_sound i : packedTypeb i = true -> PackedType i.
Proof.
  unfold packedTypeb. destruct (packedAtb d i) as [p|] eqn:E; [|discriminate].
  intro. exists p. now apply packedAtb_sound.
Qed.
Fixpoint OutputOK i (c : OutputContext) : Prop := match c with
  | ChildResult j => SameLayout d i j
  | OutputConvert cv inner => OutputOK i inner /\ conversion_kind cv <> CBitstream /\
      conversion_from cv = outputType inner /\ PackedType (conversion_from cv) /\ PackedType (conversion_to cv) end.
Fixpoint outputb i (c : OutputContext) := match c with
  | ChildResult j => sameLayoutb d i j
  | OutputConvert cv inner => outputb i inner &&: ordinary cv &&:
      equalb type_id_eq_dec (conversion_from cv) (outputType inner) &&:
      packedTypeb (conversion_from cv) &&: packedTypeb (conversion_to cv) end.
Lemma outputb_sound i c : outputb i c = true -> OutputOK i c.
Proof.
  induction c as [j|cv inner IH]; cbn [outputb OutputOK]; [apply sameLayoutb_sound|].
  intro H. wf_parts H; auto using packedTypeb_sound.
  unfold ordinary in *. destruct (conversion_kind cv); congruence.
Qed.
Definition Driver o l i := (exists q, WFTarget d o l q) /\
  SameLayout d (exprType (targetView l)) i /\ UsesOK d o (refs None (targetView l)) /\
  Forall (fun sym => HasRow (symbol_table d) sym (fun s => symbol_lifetime s = StaticLifetime)) (destinations l).
Definition driverb o l i :=
  (match inferTarget d o l with Some _ => true | None => false end) &&:
  sameLayoutb d (exprType (targetView l)) i &&: usesb d o (refs None (targetView l)) &&:
  forallb (fun sym => rowb symbol_id_eq_dec (symbol_table d) sym
    (fun s => equalb life_dec (symbol_lifetime s) StaticLifetime)) (destinations l).
Lemma driverb_sound o l i : driverb o l i = true -> Driver o l i.
Proof.
  unfold driverb, Driver. rewrite !andb_true_iff. intros [T [L [U S]]].
  split; [destruct (inferTarget d o l) as [q|] eqn:E; [exists q; now apply inferTarget_sound|discriminate]|].
  split; [now apply sameLayoutb_sound|].
  split; [now apply usesb_sound|].
  wf_parts S.
Qed.
Definition InputOK id i x := TypedValue d i x /\ UsesOK d (InstanceOwner id) (refs None x).
Definition inputb id i x := typedValueb d i x && usesb d (InstanceOwner id) (refs None x).
Lemma inputb_sound id i x : inputb id i x = true -> InputOK id i x.
Proof. unfold inputb, InputOK. intro H. wf_parts H; auto using typedValueb_sound, usesb_sound. Qed.
Definition ClockPin i := exists q, PackedAt d i q /\ width q = 1%N.
Definition clockPinb i := match packedAtb d i with
  | Some q => N.eqb (width q) 1 | None => false end.
Lemma clockPinb_sound i : clockPinb i = true -> ClockPin i.
Proof.
  unfold clockPinb. destruct (packedAtb d i) as [q|] eqn:E; [|discriminate].
  intro H. exists q. split; [now apply packedAtb_sound|now apply N.eqb_eq].
Qed.
(* A route is a reference at a parent module item, not a data conversion.
   Its domain and edge are checked globally, not in the local typing rule. *)
Definition RouteOK parent i x := ClockPin i /\ HasRow (symbol_table d) x (fun s =>
  symbol_owner s = InstanceOwner parent /\ AtSite d None (symbol_scope s) /\
  ClockPin (symbol_type s) /\ SameLayout d i (symbol_type s)).
Definition routeb parent i x := clockPinb i &&: rowb symbol_id_eq_dec (symbol_table d) x
  (fun s => equalb owner_dec (symbol_owner s) (InstanceOwner parent) &&:
    siteb d None (symbol_scope s) &&: clockPinb (symbol_type s) &&: sameLayoutb d i (symbol_type s)).
Lemma routeb_sound parent i x : routeb parent i x = true -> RouteOK parent i x.
Proof.
  unfold routeb, RouteOK. intro H. wf_parts H; auto using siteb_sound, clockPinb_sound, sameLayoutb_sound.
Qed.
Definition BindingOK parent p b : Prop := match port_direction p,b with
  | PortInput,RoutedClock x _ => RouteOK parent (port_type p) x
  | PortInput,InputValue x => InputOK parent (port_type p) x
  | PortInput,InputDefault x => InputOK (port_owner p) (port_type p) x
  | PortOutput,OutputValue l c => OutputOK (port_type p) c /\ Driver (InstanceOwner parent) l (outputType c)
  | PortOutput,OpenOutput _ => True | _,_ => False end.
Definition bindingb parent p b := match port_direction p,b with
  | PortInput,RoutedClock x _ => routeb parent (port_type p) x
  | PortInput,InputValue x => inputb parent (port_type p) x
  | PortInput,InputDefault x => inputb (port_owner p) (port_type p) x
  | PortOutput,OutputValue l c => outputb (port_type p) c && driverb (InstanceOwner parent) l (outputType c)
  | PortOutput,OpenOutput _ => true | _,_ => false end.
Lemma bindingb_sound parent p b : bindingb parent p b = true -> BindingOK parent p b.
Proof.
  unfold bindingb, BindingOK. destruct (port_direction p),b; try discriminate; auto using inputb_sound, routeb_sound.
  intro H. wf_parts H; auto using outputb_sound, driverb_sound.
Qed.
Definition WFPort id p := HasRow (instance_table d) (port_owner p) (fun e => In id (instance_ports e)) /\
  HasRow (symbol_table d) (port_internal p) (fun s => symbol_owner s = InstanceOwner (port_owner p) /\
    value_role s = match port_direction p with PortInput => InputStorage | PortOutput => OutputStorage end /\
    SameLayout d (port_type p) (symbol_type s)).
Definition checkPort id p := rowb instance_id_eq_dec (instance_table d) (port_owner p)
  (fun e => memberb port_id_eq_dec id (instance_ports e)) &&:
  rowb symbol_id_eq_dec (symbol_table d) (port_internal p) (fun s =>
    equalb owner_dec (symbol_owner s) (InstanceOwner (port_owner p)) &&:
    equalb role_dec (value_role s) (match port_direction p with PortInput => InputStorage | PortOutput => OutputStorage end) &&:
    sameLayoutb d (port_type p) (symbol_type s)).
Lemma checkPort_sound id p : checkPort id p = true -> WFPort id p.
Proof. unfold checkPort, WFPort. intro H. wf_parts H. now apply sameLayoutb_sound. Qed.
Definition Wiring e : Prop := match instance_parent e with
  | None => associations e = []
  | Some parent => map associated_port (associations e) = instance_ports e /\
    Forall (fun a => HasRow (port_table d) (associated_port a) (fun p =>
      BindingOK parent p (association_binding a))) (associations e) end.
Definition wiringb e := match instance_parent e with
  | None => match associations e with [] => true | _ => false end
  | Some parent => equalb (list_eq_dec port_id_eq_dec) (map associated_port (associations e)) (instance_ports e) &&
    forallb (fun a => rowb port_id_eq_dec (port_table d) (associated_port a) (fun p =>
      bindingb parent p (association_binding a))) (associations e) end.
Lemma wiringb_sound e : wiringb e = true -> Wiring e.
Proof.
  unfold wiringb, Wiring. destruct (instance_parent e); [intro H; wf_parts H; now apply bindingb_sound|].
  destruct (associations e); congruence.
Qed.

(* §§6.21, 10.3: declaration initialization is a one-time action on
   static storage, distinct from a continuous driver. *)
Definition ItemOK id item : Prop := match item with
  | ProcessItem p => HasRow (process_table d) p (fun proc => process_owner proc = id)
  | ContinuousItem c => Driver (InstanceOwner id) (continuous_target c) (exprType (continuous_value c)) /\
      ArrayExpr d (continuous_value c) /\ UsesOK d (InstanceOwner id) (refs None (continuous_value c))
  | DeclarationInitItem a => HasRow (symbol_table d) (initialized_symbol a) (fun s =>
      symbol_owner s = InstanceOwner id /\ symbol_lifetime s = StaticLifetime /\ net_kind s = NoNet /\
      (value_role s = MutableVariable \/ value_role s = OutputStorage) /\
      TypedValue d (symbol_type s) (initialization_value a) /\
      UsesOK d (InstanceOwner id) (refs (Some (symbol_scope s)) (initialization_value a))) end.
Definition itemb id item := match item with
  | ProcessItem p => rowb process_id_eq_dec (process_table d) p (fun proc => equalb instance_id_eq_dec (process_owner proc) id)
  | ContinuousItem c => driverb (InstanceOwner id) (continuous_target c) (exprType (continuous_value c)) &&:
      arrayExprb d (continuous_value c) &&: usesb d (InstanceOwner id) (refs None (continuous_value c))
  | DeclarationInitItem a => rowb symbol_id_eq_dec (symbol_table d) (initialized_symbol a) (fun s =>
      equalb owner_dec (symbol_owner s) (InstanceOwner id) &&: equalb life_dec (symbol_lifetime s) StaticLifetime &&:
      equalb net_dec (net_kind s) NoNet &&: (match value_role s with MutableVariable | OutputStorage => true | _ => false end) &&:
      typedValueb d (symbol_type s) (initialization_value a) &&:
      usesb d (InstanceOwner id) (refs (Some (symbol_scope s)) (initialization_value a))) end.
Lemma itemb_sound id item : itemb id item = true -> ItemOK id item.
Proof.
  destruct item; cbn [itemb ItemOK]; intro H; wf_parts H;
    auto using driverb_sound, arrayExprb_sound, usesb_sound, typedValueb_sound.
  match goal with |- value_role ?s = _ \/ _ => destruct (value_role s); auto; discriminate end.
Qed.
Definition portInternals (e : InstanceEntry) : list SymbolId :=
  flat_map (fun i => match table_lookup port_id_eq_dec i (port_table d) with
    | Some p => [port_internal p] | None => [] end) (instance_ports e).
Definition WFInstance id e :=
  (DefinedAs d (instance_definition e) ModuleDefinition /\ NoDup (portInternals e)) /\
  NoDup (instance_ports e) /\ Forall (fun i => HasRow (port_table d) i (fun p => port_owner p = id)) (instance_ports e) /\
  Wiring e /\ NoDup (generated_scopes e) /\ NoDup (processIds e) /\ Forall (ItemOK id) (instance_items e).
Definition checkInstance id e :=
  (definedAsb d (instance_definition e) ModuleDefinition &&: distinctb symbol_id_eq_dec (portInternals e)) &&:
  distinctb port_id_eq_dec (instance_ports e) &&: forallb (fun i => rowb port_id_eq_dec (port_table d) i
    (fun p => equalb instance_id_eq_dec (port_owner p) id)) (instance_ports e) &&:
  wiringb e &&: distinctb scope_id_eq_dec (generated_scopes e) &&: distinctb process_id_eq_dec (processIds e) &&:
  forallb (itemb id) (instance_items e).
Theorem checkInstance_sound id e : checkInstance id e = true -> WFInstance id e.
Proof. unfold checkInstance, WFInstance. intro H. wf_parts H; auto using definedAsb_sound, wiringb_sound, itemb_sound. Qed.
End Connections.
