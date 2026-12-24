Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.Tables Cyclith.Check.Core.Hierarchy Cyclith.Check.Core.Layout Cyclith.Check.Core.Expr Cyclith.Check.Core.Visibility Cyclith.Check.Core.Bodies.
Import ListNotations.
Local Infix "&&:" := andb (at level 79, right associativity).
Definition bit_dec : forall x y : StaticBit, {x=y}+{x<>y}.
Proof. decide equality. Defined.
Fixpoint value_dec (x y : StaticValue) : {x=y}+{x<>y}.
Proof. decide equality; apply list_eq_dec; auto using bit_dec. Defined.
Definition constant_dec : forall x y : TypedConstant, {x=y}+{x<>y}.
Proof. decide equality; auto using value_dec, type_id_eq_dec. Defined.
Definition configId (v : ConfigValue) := match v with ConcreteParameter i _ => i end.
Definition configConstant (v : ConfigValue) := match v with ConcreteParameter _ c => c end.

Section Declarations.
Context (d : TypedDesign).
(* §§6.19–6.20. Check both representations of an enum value or parameter;
   a matching width alone would permit stale elaboration data. *)
Definition EnumOK i m := HasRow (symbol_table d) (enum_symbol m) (fun s =>
  value_role s = ConstantSymbol /\ symbol_type s = i /\ symbol_name s = enum_name m /\
  exists c, static_value s = Some c /\ constant_payload c = StaticBits (enum_bits m)).
Definition enumb i m := rowb symbol_id_eq_dec (symbol_table d) (enum_symbol m) (fun s =>
  equalb role_dec (value_role s) ConstantSymbol &&: equalb type_id_eq_dec (symbol_type s) i &&:
  equalb string_dec (symbol_name s) (enum_name m) &&:
  match static_value s with Some c => equalb value_dec (constant_payload c) (StaticBits (enum_bits m))
  | None => false end).
Lemma enumb_sound i m : enumb i m = true -> EnumOK i m.
Proof.
  unfold enumb, EnumOK. intro H. wf_parts H.
  match goal with |- exists c, static_value ?s = _ /\ _ => destruct (static_value s) as [c|]; [exists c|discriminate] end.
  split; [reflexivity|]. match goal with M : equalb _ _ _ = true |- _ => now apply equal_sound in M end.
Qed.
Definition TypeRefs i t : Prop := match type_desc t with
  | TyAlias def _ | TyPackedStruct def _ _ => DefinedAs d def TypeDefinition
  | TyEnum def _ _ ms => DefinedAs d def TypeDefinition /\ NoDup (map enum_symbol (items ms)) /\
      Forall (EnumOK i) (items ms)
  | _ => True end.
Definition typeRefsb i t := match type_desc t with
  | TyAlias def _ | TyPackedStruct def _ _ => definedAsb d def TypeDefinition
  | TyEnum def _ _ ms => definedAsb d def TypeDefinition &&: distinctb symbol_id_eq_dec (map enum_symbol (items ms)) &&:
      forallb (enumb i) (items ms)
  | _ => true end.
Lemma typeRefsb_sound i t : typeRefsb i t = true -> TypeRefs i t.
Proof.
  unfold typeRefsb, TypeRefs. destruct (type_desc t); try solve [auto using definedAsb_sound].
  intro H. wf_parts H; auto using definedAsb_sound, enumb_sound.
Qed.
Definition FieldRefs i f := HasRow (type_table d) (field_owner f) (fun t => match type_desc t with
  | TyPackedStruct _ fs _ => In i (items fs) | _ => False end).
Definition fieldRefsb i f := rowb type_id_eq_dec (type_table d) (field_owner f) (fun t => match type_desc t with
  | TyPackedStruct _ fs _ => memberb field_id_eq_dec i (items fs) | _ => false end).
Lemma fieldRefsb_sound i f : fieldRefsb i f = true -> FieldRefs i f.
Proof.
  unfold fieldRefsb, FieldRefs. intro H. eapply rowb_sound; [|exact H]. intros t M. cbn beta in M.
  destruct (type_desc t); try discriminate. now apply member_sound in M.
Qed.
Definition ConfigOK id e := NoDup (map configId (configuration e)) /\
  Forall (fun v => HasRow (symbol_table d) (configId v) (fun s =>
    symbol_owner s = InstanceOwner id /\ value_role s = ParameterSymbol /\
    static_value s = Some (configConstant v))) (configuration e).
Definition configb id e := distinctb symbol_id_eq_dec (map configId (configuration e)) &&:
  forallb (fun v => rowb symbol_id_eq_dec (symbol_table d) (configId v) (fun s =>
    equalb owner_dec (symbol_owner s) (InstanceOwner id) &&: equalb role_dec (value_role s) ParameterSymbol &&:
    equalb (option_eq_dec constant_dec) (static_value s) (Some (configConstant v)))) (configuration e).
Lemma configb_sound id e : configb id e = true -> ConfigOK id e.
Proof. unfold configb, ConfigOK. intro H. wf_parts H. Qed.
Definition Storage s : Prop := match value_role s with
  | ConstantSymbol | ParameterSymbol => net_kind s = NoNet /\ symbol_lifetime s = StaticLifetime /\
      exists c, static_value s = Some c /\ ConstantOK d (symbol_type s) c
  | InputStorage | OutputStorage => static_value s = None /\ symbol_lifetime s = StaticLifetime
  | InternalNet => static_value s = None /\ net_kind s = WireNet /\ symbol_lifetime s = StaticLifetime
  | MutableVariable => static_value s = None /\ net_kind s = NoNet /\ symbol_lifetime s = StaticLifetime
  | LocalAutomatic | FunctionResult | FormalInput => static_value s = None /\ net_kind s = NoNet /\
      symbol_lifetime s = AutomaticLifetime
  | _ => False end.
Definition storageb s := match value_role s with
  | ConstantSymbol | ParameterSymbol => equalb net_dec (net_kind s) NoNet &&: equalb life_dec (symbol_lifetime s) StaticLifetime &&:
      match static_value s with Some c => constantOKb d (symbol_type s) c | None => false end
  | InputStorage | OutputStorage => equalb (option_eq_dec constant_dec) (static_value s) None &&: equalb life_dec (symbol_lifetime s) StaticLifetime
  | InternalNet => equalb (option_eq_dec constant_dec) (static_value s) None &&: equalb net_dec (net_kind s) WireNet &&: equalb life_dec (symbol_lifetime s) StaticLifetime
  | MutableVariable => equalb (option_eq_dec constant_dec) (static_value s) None &&: equalb net_dec (net_kind s) NoNet &&: equalb life_dec (symbol_lifetime s) StaticLifetime
  | LocalAutomatic | FunctionResult | FormalInput => equalb (option_eq_dec constant_dec) (static_value s) None &&: equalb net_dec (net_kind s) NoNet &&:
      equalb life_dec (symbol_lifetime s) AutomaticLifetime
  | _ => false end.
Lemma storageb_sound s : storageb s = true -> Storage s.
Proof.
  unfold storageb, Storage. destruct (value_role s); try discriminate; intro H; wf_parts H.
  all: destruct (static_value s) as [c|]; [exists c; split; [reflexivity|now apply constantOKb_sound]|discriminate].
Qed.
Definition Declared i s := DefinedAs d (symbol_definition s) ValueDeclarationDefinition /\ Storage s /\
  match symbol_owner s with
  | PackageOwner _ | UnitOwner _ => Static s
  | FunctionOwner fn => HasRow (function_table d) fn (fun f => In i (local_symbols f) /\
      match value_role s with FormalInput => In i (map formal_symbol (formals f))
      | FunctionResult => i = result_symbol f | ConstantSymbol | ParameterSymbol | LocalAutomatic => True
      | _ => False end)
  | InstanceOwner id => match value_role s with
      | ParameterSymbol => HasRow (instance_table d) id (fun e => In i (map configId (configuration e)))
      | FormalInput | FunctionResult => False | _ => True end end.
Definition declaredb i s := definedAsb d (symbol_definition s) ValueDeclarationDefinition &&: storageb s &&:
  match symbol_owner s with
  | PackageOwner _ | UnitOwner _ => staticb s
  | FunctionOwner fn => rowb function_id_eq_dec (function_table d) fn (fun f => memberb symbol_id_eq_dec i (local_symbols f) &&:
      match value_role s with FormalInput => memberb symbol_id_eq_dec i (map formal_symbol (formals f))
      | FunctionResult => equalb symbol_id_eq_dec i (result_symbol f) | ConstantSymbol | ParameterSymbol | LocalAutomatic => true
      | _ => false end)
  | InstanceOwner id => match value_role s with
      | ParameterSymbol => rowb instance_id_eq_dec (instance_table d) id (fun e => memberb symbol_id_eq_dec i (map configId (configuration e)))
      | FormalInput | FunctionResult => false | _ => true end end.
Lemma declaredb_sound i s : declaredb i s = true -> Declared i s.
Proof.
  unfold declaredb, Declared. rewrite !andb_true_iff. intros [D [S H]].
  split; [now apply definedAsb_sound|]. split; [now apply storageb_sound|].
  destruct (symbol_owner s); try solve [now apply staticb_sound].
  - destruct (value_role s); try discriminate; auto; wf_parts H.
  - destruct (value_role s); wf_parts H; auto; discriminate.
Qed.

(* §26.3: explicit import identities must belong to the named package. *)
Definition exported p := map symbol_definition (flat_map (fun i =>
  match table_lookup symbol_id_eq_dec i (symbol_table d) with Some s => [s] | None => [] end) (package_constants p)) ++
  flat_map (fun i => match table_lookup type_id_eq_dec i (type_table d) with
    | Some t => match type_desc t with TyAlias def _ => [def] | _ => [] end | None => [] end) (package_types p) ++
  flat_map (fun i => match table_lookup function_id_eq_dec i (function_table d) with
    | Some f => [function_definition f] | None => [] end) (package_functions p).
Definition WFPackage id p := DefinedAs d (package_definition p) PackageDefinition /\
  HasRow (scope_table d) (package_scope p) (fun sc => scope_owner sc = PackageOwner id /\
    scope_kind sc = PackageScope /\ scope_declarations sc = package_constants p) /\
  Forall (Resolves (type_table d)) (package_types p) /\ Forall (Resolves (function_table d)) (package_functions p) /\
  Forall (fun imp => HasRow (package_table d) (imported_package imp) (fun src =>
    Forall (fun name => In name (exported src)) (imported_names imp))) (package_imports p).
Definition checkPackage id p := definedAsb d (package_definition p) PackageDefinition &&:
  rowb scope_id_eq_dec (scope_table d) (package_scope p) (fun sc => equalb owner_dec (scope_owner sc) (PackageOwner id) &&:
    equalb scope_dec (scope_kind sc) PackageScope &&: equalb (list_eq_dec symbol_id_eq_dec) (scope_declarations sc) (package_constants p)) &&:
  forallb (resolvesb type_id_eq_dec (type_table d)) (package_types p) &&: forallb (resolvesb function_id_eq_dec (function_table d)) (package_functions p) &&:
  forallb (fun imp => rowb package_id_eq_dec (package_table d) (imported_package imp) (fun src =>
    forallb (fun name => memberb definition_id_eq_dec name (exported src)) (imported_names imp))) (package_imports p).
Lemma checkPackage_sound id p : checkPackage id p = true -> WFPackage id p.
Proof. unfold checkPackage, WFPackage. intro H. wf_parts H. now apply definedAsb_sound. Qed.
Definition GenerateLink k sc : Prop := match scope_kind sc,scope_owner sc with
  | GenerateScope,InstanceOwner id => HasRow (instance_table d) id (fun e => In k (generated_scopes e))
  | GenerateScope,_ => False | _,_ => True end.
Definition generateLinkb k sc := match scope_kind sc,scope_owner sc with
  | GenerateScope,InstanceOwner id => rowb instance_id_eq_dec (instance_table d) id (fun e => memberb scope_id_eq_dec k (generated_scopes e))
  | GenerateScope,_ => false | _,_ => true end.
Lemma generateLinkb_sound k sc : generateLinkb k sc = true -> GenerateLink k sc.
Proof. unfold generateLinkb, GenerateLink. destruct (scope_kind sc),(scope_owner sc); try discriminate; auto. intro H. wf_parts H. Qed.
End Declarations.
