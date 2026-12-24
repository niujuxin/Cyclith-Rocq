From Stdlib Require Import List ListDec String FMapPositive.
Require Import Cyclith.Runtime.Comb.ConcreteComb.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Check.Core.Layout.
Require Import Cyclith.Check.Core.Tables.
Require Import Cyclith.Check.Clock.
Require Import Cyclith.Activation.Exec.Value.
Require Import Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Exec.Operands.
Require Import Cyclith.Activation.Exec.Eval.
Require Import Cyclith.Activation.Exec.Output.
Require Import Cyclith.Activation.Exec.Deposit.
Require Import Cyclith.Activation.Spec.Operands.
Require Import Cyclith.Activation.Spec.Address.
Import ListNotations.

(* Neutral adapters for the concurrently developed native MTrs records.
   No child internal SymbolId is interpreted in the parent design. *)
Record CombPort := {
  comb_port_name : string;
  comb_port_layout : Layout;
  comb_port_symbol : SymbolId
}.
Record CombExternal := {
  comb_inputs : list CombPort;
  comb_outputs : list CombPort;
  comb_step : HMap -> HMap -> HMap * HMap
}.
Definition CombExternals := InstanceId -> option CombExternal.
Definition selectedExternal (etrs : CombExternals) i :=
  match etrs i with Some _ => true | None => false end.

Definition layoutDecision (a b : Layout) : {a=b}+{a<>b}.
Proof. decide equality; decide equality; try apply Pos.eq_dec; try apply Z.eq_dec; decide equality. Defined.
Definition layoutSame (a b : Layout) := if layoutDecision a b then true else false.

Definition namedPort (ports : list CombPort) name :=
  find (fun p => String.eqb (comb_port_name p) name) ports.
Definition dataInputs d clocks child := filter (fun row => let p := snd row in
  if instance_id_eq_dec (port_owner p) child then
    match port_direction p with
    | PortInput => negb (memberb symbol_id_eq_dec (port_internal p) clocks)
    | _ => false end else false) (port_table d).
Definition dataOutputs d child := filter (fun row => let p := snd row in
  if instance_id_eq_dec (port_owner p) child then
    match port_direction p with PortOutput => true | _ => false end
  else false) (port_table d).
Fixpoint uniqueNames (names : list string) := match names with
  | [] => true
  | name :: rest => negb (existsb (String.eqb name) rest) && uniqueNames rest end.
Definition matchPorts d (expected : list (PortId * PortDecl)) supplied :=
  uniqueNames (map (fun r => port_name (snd r)) expected) &&
  uniqueNames (map comb_port_name supplied) &&
  distinctSymbols (map comb_port_symbol supplied) &&
  Nat.eqb (List.length expected) (List.length supplied) &&
  forallb (fun row => let p := snd row in
    match namedPort supplied (port_name p), shapeOf d (port_type p) with
    | Some q,Some l => layoutSame l (comb_port_layout q)
    | _,_ => false end) expected.
Definition externalInterface d clocks child blackbox :=
  matchPorts d (dataInputs d clocks child) (comb_inputs blackbox) &&
  matchPorts d (dataOutputs d child) (comb_outputs blackbox).

Lemma layoutSame_spec a b : layoutSame a b = true <-> a = b.
Proof. unfold layoutSame. destruct (layoutDecision a b); intuition discriminate. Qed.
Lemma uniqueNames_spec xs : uniqueNames xs = true <-> NoDup xs.
Proof.
  induction xs as [|x xs IH]; cbn [uniqueNames]; [split; constructor|].
  rewrite Bool.andb_true_iff, Bool.negb_true_iff, IH.
  assert (E : existsb (String.eqb x) xs = false <-> ~ In x xs).
  { rewrite <- Bool.not_true_iff_false, existsb_exists. split.
    - intros H M. apply H. exists x. split; [exact M|apply String.eqb_refl].
    - intros H [y [M Q]]. apply String.eqb_eq in Q. subst. contradiction. }
  rewrite E. split; [intros [H N]; now constructor|intro H; now inversion H].
Qed.

Definition bindingFor e id :=
  option_map association_binding
    (find (fun a => if port_id_eq_dec (associated_port a) id then true else false)
      (associations e)).
Definition externalInput d parent child height parentNode e supplied row :=
  let p := snd row in
  take q <- require (namedPort supplied (port_name p));
  take binding <- require (bindingFor e (fst row));
  take v <- match binding with
    | InputValue x => runExpr d parent (expressionRunner d parent height) (enter parentNode) x
    | InputDefault x => runExpr d child (expressionRunner d child height) emptyEnv x
    | _ => Invalid end;
  take value <- checked (comb_port_layout q) v;
  Done (comb_port_symbol q,value).
Definition packInputs xs := Node
  (fold_right (fun kv m => PositiveMap.add (symbolKey (fst kv)) (snd kv) m)
    (PositiveMap.empty Value) xs) (PositiveMap.empty HMap).
Definition externalOutput d parent height path parentNode e supplied outputs row :=
  let p := snd row in
  take q <- require (namedPort supplied (port_name p));
  take v <- fetch (lookup (enter outputs) (InstanceSlot (comb_port_symbol q)));
  take value <- checked (comb_port_layout q) v;
  take binding <- require (bindingFor e (fst row));
  take w <- captureOutput d parent (expressionRunner d parent height) (enter parentNode) binding value;
  match w with
  | None => Done []
  | Some (a,v) => take ignored <- store (enter parentNode) a v;
      Done [scoped path a v] end.

(* Keep the sparse child update for EdgePhase. Comb consumes only snd.
   Inputs are evaluated together so Missing cannot hide a hard error. *)
Definition finishIndependent {A} (rs : list (Result A)) :=
  match CombSettling.hardErrors rs with
  | O => collect (fun r => r) rs
  | rank => CombSettling.raiseHard rank end.
Definition externalCall d clocks etrs height parent child path snapshot
    : Result (HMap * CombEffect) :=
  take blackbox <- require (etrs child);
  if externalInterface d clocks child blackbox then
    take parentNode <- require (descend path snapshot);
    take opaque <- require (HMap.child parentNode child);
    take e <- require (entry d child);
    take inputs <- finishIndependent (map
      (externalInput d parent child height parentNode e (comb_inputs blackbox))
      (dataInputs d clocks child));
    let result := comb_step blackbox (packInputs inputs) opaque in
    take writes <- finishIndependent (map
      (externalOutput d parent height path parentNode e (comb_outputs blackbox) (snd result))
      (dataOutputs d child));
    Done (fst result,concat writes)
  else Invalid.
Definition externalDriver d clocks etrs height parent child path snapshot :=
  take result <- externalCall d clocks etrs height parent child path snapshot;
  Done (snd result).
Definition runTypedDesign d clocks etrs n height initial :=
  runConcrete d clocks (selectedExternal etrs) (externalDriver d clocks etrs) n height initial.

Definition typedDesignRuntime d clocks etrs initial :=
  concreteRuntime d clocks (selectedExternal etrs) (externalDriver d clocks etrs)
    (fun child => option_map comb_step (etrs child)) initial.

Lemma external_bad_interface d clocks etrs height parent child path snapshot blackbox :
  etrs child = Some blackbox -> externalInterface d clocks child blackbox = false ->
  externalCall d clocks etrs height parent child path snapshot = Invalid.
Proof. intros E B. unfold externalCall. now rewrite E; cbn; rewrite B. Qed.
