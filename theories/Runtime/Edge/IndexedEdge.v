From Cyclith.IR Require Import IR.
From Stdlib Require Import List FMapPositive.
From Cyclith.Activation.Exec Require Import Statement.
From Cyclith.Activation.Spec Require Import Statement Operands.
From Cyclith.Runtime.Core Require Import DesignIndex IndexedExec StripOrigin FastInitial.
From Cyclith.Runtime.Edge Require Import EdgePhase.
Import ListNotations.

(* Keep executeProcesses' failure rollback and aggregate's error priority.
   Only the activation and the static schedule differ from EdgePhase. *)
Definition indexedIssue ix height p settled : Result (Env * Writes) :=
  take result <- indexedActivate ix height p settled;
  match fst result with
  | FellThrough after => Done (after, snd result)
  | Returned _ => Invalid end.

Lemma indexedIssue_eq d h p e :
  indexedIssue (indexDesign d) h (stripProcess p) e = runEdgeProcess d h e p.
Proof. unfold indexedIssue. now rewrite indexedActivate_eq, activate_strip. Qed.

Lemma indexedIssue_list d h ps e :
  executeProcesses (indexedIssue (indexDesign d) h) e (map stripProcess ps) =
  activateProcesses d h e ps.
Proof.
  unfold activateProcesses. revert e. induction ps as [|p ps IH]; intro e; [reflexivity|].
  cbn [map executeProcesses]. rewrite indexedIssue_eq, IH. reflexivity.
Qed.

Definition compileEdgeLocal ix owner height :=
  let ps := map stripProcess (idx_edge_rows ix owner) in
  let allowed := flopsKeybIndexed (idx_symbols ix) (idx_comb ix) (idx_edge ix owner) owner in
  fun snapshot =>
    take runs <- (let '(after, results) := executeProcesses (indexedIssue ix height)
      (enter snapshot) ps in take logs <- aggregate results; Done (after, logs));
    take after <- commitEdges (freshFrame (fst runs)) (snd runs);
    let update := projectValues allowed after in
    if indexedLocalCheck ix owner allowed update then Done update else Invalid.

Lemma compileEdgeLocal_eq d owner h t :
  compileEdgeLocal (indexDesign d) owner h t = edgeLocal d owner h t.
Proof.
  unfold compileEdgeLocal, edgeLocal, activateEdges. cbv zeta.
  rewrite idx_edge_rows_eq, idx_edge_eq, indexedIssue_list.
  fold (localEdges d owner).
  destruct (activateProcesses d h (enter t) (localEdges d owner)) as [after labels].
  destruct (aggregate labels); cbn [next]; [|reflexivity..].
  destruct (commitEdges _ _); cbn [next]; [|reflexivity..].
  rewrite indexedLocalCheck_eq. reflexivity.
Qed.

Definition EdgeHook := InstanceId -> option (Result FlopsUpdate).

(* Specialize on the bounded, ordered occurrence tree before stepping. The
   hook still receives the settled snapshot through its closure. In particular
   a cut at an unknown or out-of-fuel node takes priority over Invalid. *)
Fixpoint compileEdgeTree ix fuel height owner : EdgeHook -> HMap -> Result FlopsUpdate :=
  let inline := match fuel with
    | O => fun (_ : EdgeHook) (_ : HMap) => Invalid
    | S n => match ixInstance ix owner with
      | None => fun _ _ => Invalid
      | Some occurrence =>
          let here := compileEdgeLocal ix owner height in
          let below := map (fun j => (j,compileEdgeTree ix n height j))
            (selected_children occurrence) in
          fun external settled =>
          let hereResult := here settled in
          let children := map (fun pair =>
            take snapshot <- fetch (child settled (fst pair));
            take update <- snd pair external snapshot;
            Done (fst pair,update)) below in
          take updates <- aggregate ((take u <- hereResult; Done (owner,u)) :: children);
          match updates with
          | [] => Invalid
          | (_,local) :: more => Done (fold_right
              (fun pair tree => install tree (fst pair) (snd pair)) local more)
          end
      end
    end in
  fun external settled => match external owner with
    | Some update => update | None => inline external settled end.

Lemma compileEdgeTree_eq d fuel h owner external settled :
  compileEdgeTree (indexDesign d) fuel h owner external settled =
  edgeTree d external fuel h owner settled.
Proof.
  revert owner settled. induction fuel as [|n IH]; intros owner settled; [reflexivity|].
  cbn [compileEdgeTree edgeTree]. destruct (external owner); [reflexivity|].
  rewrite ixInstance_eq. unfold entry. destruct (table_lookup _ owner _) as [occ|];
    [|reflexivity]. cbv zeta. rewrite compileEdgeLocal_eq, map_map.
  generalize (selected_children occ). intro ids.
  assert (E : map (fun j => take snapshot <- fetch (child settled j);
           take update <- compileEdgeTree (indexDesign d) n h j external snapshot;
           Done (j,update)) ids =
         map (fun j => take snapshot <- fetch (child settled j);
           take update <- edgeTree d external n h j snapshot; Done (j,update)) ids).
  { apply map_ext. intro j. destruct (fetch (child settled j)); cbn [next];
      try reflexivity. now rewrite IH. }
  cbn [fst snd]. now rewrite E.
Qed.

Definition indexedEdgePhase ix height :=
  let d := idx_source ix in
  let root := rootInstance d in
  let tree := compileEdgeTree ix (List.length (instance_table d)) height root in
  fun (external : EdgeHook) ports settled => match external root with
  | Some _ => Invalid
  | None => take both <- aggregate [tree external settled; extractOutputs ports settled];
      match both with [u;o] => Done (u,o) | _ => Invalid end
  end.

Theorem indexedEdgePhase_eq d h ext ports t :
  indexedEdgePhase (indexDesign d) h ext ports t = EdgePhase d ext h ports t.
Proof.
  unfold indexedEdgePhase, EdgePhase. cbv zeta. rewrite compileEdgeTree_eq. reflexivity.
Qed.
