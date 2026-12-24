Require Export Cyclith.Check.Access.
Import ListNotations.
Local Open Scope string_scope.
Definition BlockingOnly s := forall l, ~ In (Store Nonblocking l) (sites s).
Definition noNBA tag s := inspect (fun a => match a with
  | Store Nonblocking _ => Err (SyncBoundaryError "Nonblocking" tag) | _ => Ok end) (sites s).
Lemma noNBA_sound tag s : noNBA tag s = Ok -> BlockingOnly s.
Proof. intros H l M. discriminate (inspect_sound _ _ H _ M). Qed.
Definition Synchronous p := process_keyword p <> InitialProcess /\
  process_trigger p <> InitialTrigger /\ (edgeProcess p = false -> BlockingOnly (process_body p)).
Definition syncProc (r : ProcessId * Process) := let p := snd r in
  match process_keyword p, process_trigger p with
  | InitialProcess,_ | _,InitialTrigger => Err (SyncBoundaryError "InitialProcess" (ProcRow (fst r)))
  | _,_ => if edgeProcess p then Ok else noNBA (ProcRow (fst r)) (process_body p) end.
Lemma syncProc_sound r : syncProc r = Ok -> Synchronous (snd r).
Proof.
  unfold syncProc, Synchronous, edgeProcess. cbn zeta.
  destruct (process_keyword (snd r)), (process_trigger (snd r)); try discriminate;
    intro H; repeat split; try discriminate; intros; try discriminate; eapply noNBA_sound; eassumption.
Qed.
Definition allItems d := flat_map (fun r => instance_items (snd r)) (instance_table d).
Definition SyncBoundary d := ne_tail (design_roots d) = [] /\
  (forall a, ~ In (DeclarationInitItem a) (allItems d)) /\
  Forall (fun r => Synchronous (snd r)) (process_table d) /\
  Forall (fun r => BlockingOnly (function_body (snd r))) (function_table d).
Definition checkSync d := match ne_tail (design_roots d) with
  | i :: _ => Err (SyncBoundaryError "MultipleRoots" (InstRow i))
  | [] => inspect (fun x => match x with DeclarationInitItem a =>
        Err (SyncBoundaryError "DeclarationInitItem" (SymRow (initialized_symbol a))) | _ => Ok end) (allItems d) ;;
      inspect syncProc (process_table d) ;;
      inspect (fun r => noNBA (FnRow (fst r)) (function_body (snd r))) (function_table d) end.
Lemma sequence_ok x y : (x ;; y) = Ok -> x = Ok /\ y = Ok.
Proof. destruct x; intuition discriminate. Qed.
Theorem checkSync_sound d : checkSync d = Ok -> SyncBoundary d.
Proof.
  unfold checkSync, SyncBoundary. destruct (ne_tail (design_roots d)); [|discriminate].
  intros [I [P F]%sequence_ok]%sequence_ok. repeat split; auto.
  - intros a M. discriminate (inspect_sound _ _ I _ M).
  - apply Forall_forall. intros r M. apply syncProc_sound. exact (inspect_sound _ _ P r M).
  - apply Forall_forall. intros r M. eapply noNBA_sound. exact (inspect_sound _ _ F r M).
Qed.

(* Eliminate sinks in rounds. Check the resulting rank on every occurrence,
   including invocations in indices, case labels and loop headers. *)
Definition calls f := flat_map (fun u => match u with Invoke i => [i] | _ => [] end) (functionUses f).
Definition AcyclicCalls d := exists rank : FunctionId -> nat,
  forall i f j, In (i,f) (function_table d) -> In j (calls f) -> (rank j < rank i)%nat.
Definition callGraph d := map (fun r => (fst r,calls (snd r))) (function_table d).
Definition ranked rs := resolvesb function_id_eq_dec (rs : FiniteTable FunctionId nat).
Definition level rs i := match table_lookup function_id_eq_dec i rs with Some n => n | None => 0%nat end.
Fixpoint numberCalls n graph rs := match n with
  | O => rs
  | S m => let ready := filter (fun r => negb (ranked rs (fst r)) &&
      forallb (ranked rs) (snd r)) graph in
    match ready with [] => rs | _ => numberCalls m graph
      (List.app (map (fun r => (fst r,S (List.length rs))) ready) rs) end end.
Fixpoint cycleTrace (fuel : nat) graph rs i path :=
  if memberb function_id_eq_dec i path then
    rev (i :: path)
  else match fuel,table_lookup function_id_eq_dec i graph with
    | S n,Some js => match find (fun j => negb (ranked rs j)) js with
        | Some j => cycleTrace n graph rs j (i :: path) | _ => rev (i :: path) end
    | _,_ => rev (i :: path) end.
Definition validateRank graph rs := inspect (fun r => inspect (fun j =>
  if Nat.ltb (level rs j) (level rs (fst r)) then Ok
  else Err (CallRecursionError (cycleTrace (List.length graph) graph rs (fst r) []))) (snd r)) graph.
Definition checkCalls d := let g := callGraph d in validateRank g (numberCalls (List.length g) g []).
Theorem checkCalls_sound d : checkCalls d = Ok -> AcyclicCalls d.
Proof.
  unfold checkCalls. cbn zeta. generalize (numberCalls (List.length (callGraph d)) (callGraph d) []).
  intros rs H. exists (level rs). intros i f j M J.
  assert (R : In (i,calls f) (callGraph d)) by (unfold callGraph; apply in_map_iff; exists (i,f); auto).
  pose proof (inspect_sound _ _ H _ R) as K. cbn beta iota in K.
  pose proof (inspect_sound _ _ K j J) as B. cbn [fst] in B.
  destruct (Nat.ltb (level rs j) (level rs i)) eqn:E; [now apply Nat.ltb_lt|discriminate].
Qed.
