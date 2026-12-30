From Stdlib Require Import List Bool FMapPositive NArith.
Require Export Cyclith.Runtime.Core.InitialBase.
Require Export Cyclith.Runtime.Core.Persistence.
Require Import Cyclith.Check.Clock.
Require Import Cyclith.Activation.Proofs.Operands.
Require Import Cyclith.Activation.Proofs.StorageLaws.
Require Import Cyclith.IR.IR.
Require Import Cyclith.Activation.Exec.SzBits.
Import ListNotations.

Record PartialHMap := mkPartialHMap { treeData : HMap; treeMasks : HMap }.

Fixpoint linearWidth (v : Value) : N :=
  match v with
  | VBits b => N.pos (szWidth b)
  | VArray xs => fold_right (fun x n => linearWidth x + n)%N 0%N xs
  end.
Fixpoint linearValue (v : Value) : N :=
  match v with
  | VBits b => Z.to_N (Zmod.unsigned (szValue b))
  | VArray xs => fold_right (fun x n => N.lor (linearValue x)
      (N.shiftl n (linearWidth x))) 0%N xs
  end.
Fixpoint buildMaskValue (v : Value) (mask : N) : Value :=
  match v with
  | VBits b => VBits {| szWidth := szWidth b;
      szValue := bits.of_Z (Z.pos (szWidth b)) (Z.of_N mask) |}
  | VArray xs => VArray ((fix go xs m := match xs with
      | [] => []
      | x :: rest => buildMaskValue x m :: go rest (N.shiftr m (linearWidth x))
      end) xs mask)
  end.

Definition localCanonicalb d i m := forallb (fun kv =>
  canonicalMaskb d i (symbolOfKey (fst kv)) (snd kv))
  (PositiveMap.elements (variables m)).
Definition localCanonicalCheck d i m :=
  localCheck d i (maskedFlopsKeyb d i) m && localCanonicalb d i m.

Definition assembleMaskedFlopsWith d (external : InstanceId -> option (HMap -> bool)) :=
  fix go fuel i (old : HMap) : Result HMap :=
  match external i with
  | Some valid => if valid old then Done old else Invalid
  | None => match fuel with
    | O => Invalid
    | S n => match entry d i with
      | None => Invalid
      | Some e =>
        if localCanonicalCheck d i old &&
           forallb (fun kv => memberb instance_id_eq_dec (instanceOfKey (fst kv))
             (selected_children e))
             (let 'Node _ cs := old in PositiveMap.elements cs)
        then
          take children <- collect (fun j =>
            take t <- match external j, child old j with
            | Some _, None => Invalid
            | _, existing =>
                go n j
                  (match existing with Some t => t | None => emptyTree end)
            end; Done (j,t)) (selected_children e);
          Done (fold_right (fun jt m => install m (fst jt) (snd jt))
            (Node (variables old) (PositiveMap.empty HMap)) children)
        else Invalid
      end
    end
  end.

Definition assembleMaskedFlops d := assembleMaskedFlopsWith d.

(* Only mixed keys have explicit masks. Omitted data never gets a mask. *)
Definition nodeLocalMasks d i (vs : ValueMap) : ValueMap :=
  fold_right (fun kv masks =>
    let s := symbolOfKey (fst kv) in
    if writtenb (combWrittenMap d) s && maskedFlopsKeyb d i s then
      PositiveMap.add (fst kv) (buildMaskValue (snd kv) (persistentMask d i s)) masks
    else masks) (PositiveMap.empty Value) (PositiveMap.elements vs).
Fixpoint masksTree d (external : InstanceId -> option (HMap -> bool)) fuel i (m : HMap) : HMap :=
  match external i with
  | Some _ => emptyTree
  | None => match fuel with
    | O => emptyTree
    | S n => let 'Node vs cs := m in
      Node (nodeLocalMasks d i vs)
        (PositiveMap.mapi (fun k t => masksTree d external n (instanceOfKey k) t) cs)
    end
  end.

Definition initialMaskedCycle d clocks external (inputs : InputsState) (flops : FlopsState)
    : Result PartialHMap :=
  if routeAEligibleb d external (List.length (instance_table d)) (rootInstance d) then
    take state <- initialCycle d clocks external inputs flops;
    Done (mkPartialHMap state emptyTree)
  else match external (rootInstance d) with
  | Some _ => Invalid
  | None =>
    if localCheck d (rootInstance d) (inputKeyb d clocks (rootInstance d)) inputs &&
       noChildren inputs && disjointValues inputs flops
    then take state <- assembleMaskedFlops d external (List.length (instance_table d)) (rootInstance d) flops;
      Done (mkPartialHMap
        (save state (Build_Env (overlayValues (variables state) (variables inputs))
          (PositiveMap.empty Value)))
        (masksTree d external (List.length (instance_table d)) (rootInstance d) state))
    else Invalid
  end.

Theorem initialMaskedCycle_routeA_checked d clocks external inputs flops :
  routeAEligibleb d external (List.length (instance_table d)) (rootInstance d) = true ->
  initialMaskedCycle d clocks external inputs flops =
    (take state <- initialCycle d clocks external inputs flops;
      Done (mkPartialHMap state emptyTree)).
Proof. intro H. unfold initialMaskedCycle. now rewrite H. Qed.

Theorem initialMaskedCycle_routeA_success d clocks external inputs flops state :
  initialCycle d clocks external inputs flops = Done state ->
  initialMaskedCycle d clocks external inputs flops = Done (mkPartialHMap state emptyTree).
Proof.
  intro H. assert (E : routeAEligibleb d external (List.length (instance_table d))
    (rootInstance d) = true).
  { unfold initialCycle in H; cbn zeta in H.
    fold (routeAEligibleb d external) in H.
    destruct (routeAEligibleb _ _ _ _) eqn:E; [reflexivity|discriminate]. }
  rewrite initialMaskedCycle_routeA_checked by exact E. now rewrite H.
Qed.

(* Equality includes failures and omitted map keys, rather than only
   observations of supplied/full-known values. *)
Theorem initialMaskedCycle_routeA_agreement d clocks external inputs flops :
  routeAEligibleb d external (List.length (instance_table d)) (rootInstance d) = true ->
  initialMaskedCycle d clocks external inputs flops =
    (take state <- initialCycle d clocks external inputs flops;
      Done (mkPartialHMap state emptyTree)).
Proof. apply initialMaskedCycle_routeA_checked. Qed.

Theorem nodeLocalMasks_absent d i vs k :
  PositiveMap.find k vs = None ->
  PositiveMap.find k (nodeLocalMasks d i vs) = None.
Proof.
  intro Absent. unfold nodeLocalMasks.
  assert (NotIn : forall v, ~ In (k,v) (PositiveMap.elements vs)).
  { intros v H. apply PositiveMap.elements_complete in H. congruence. }
  revert NotIn. induction (PositiveMap.elements vs) as [|[j v] xs IH]; intro NotIn; cbn.
  - apply PositiveMap.gempty.
  - assert (D : k <> j).
    { intro E. subst j. apply (NotIn v). now left. }
    destruct (_ && _); [rewrite PositiveMap.gso by congruence|];
      apply IH; intros w H; apply (NotIn w); now right.
Qed.
