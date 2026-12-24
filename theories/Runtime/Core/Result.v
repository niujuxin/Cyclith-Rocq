From Stdlib Require Import List Sorting.Permutation.
Require Export Cyclith.Activation.Exec.Operands.
Import ListNotations.

(* Reuse the activation result, including its distinction between absent
   dependencies and malformed/unsafe computations. *)
Inductive RuntimeError := ErrMissing | ErrExhausted | ErrUnsafe | ErrInvalid.

Definition joinError (a b : RuntimeError) : RuntimeError :=
  match a, b with
  | ErrInvalid, _ | _, ErrInvalid => ErrInvalid
  | ErrUnsafe, _ | _, ErrUnsafe => ErrUnsafe
  | ErrExhausted, _ | _, ErrExhausted => ErrExhausted
  | _, _ => ErrMissing end.

Definition joinFailure (a b : option RuntimeError) :=
  match a, b with
  | None, x | x, None => x
  | Some x, Some y => Some (joinError x y) end.

Definition failure {A} (r : Result A) : option RuntimeError :=
  match r with
  | Done _ => None | Missing => Some ErrMissing
  | Exhausted => Some ErrExhausted | Unsafe => Some ErrUnsafe
  | Invalid => Some ErrInvalid end.

Definition raiseError {A} (e : RuntimeError) : Result A :=
  match e with ErrMissing => Missing | ErrExhausted => Exhausted
  | ErrUnsafe => Unsafe | ErrInvalid => Invalid end.

(* Unlike collect, this visits every independent result. On any error no
   partial payload escapes. Each producer remains individually atomic. *)
Fixpoint aggregate {A} (rs : list (Result A)) : Result (list A) :=
  match rs with
  | [] => Done []
  | r :: tail =>
      let rest := aggregate tail in
      match joinFailure (failure r) (failure rest) with
      | Some e => raiseError e
      | None => match r, rest with Done x, Done xs => Done (x :: xs)
                | _, _ => Invalid end
      end
  end.

Definition hardFailure {A} (r : Result A) :=
  match r with Missing => None | _ => failure r end.

Definition errors {A} (rs : list (Result A)) :=
  fold_right (fun r acc => joinFailure (failure r) acc) None rs.

Definition hardErrors {A} (rs : list (Result A)) :=
  fold_right (fun r acc => joinFailure (hardFailure r) acc) None rs.

Lemma joinFailure_comm a b : joinFailure a b = joinFailure b a.
Proof. destruct a as [[]|], b as [[]|]; reflexivity. Qed.
Lemma joinFailure_assoc a b c :
  joinFailure a (joinFailure b c) = joinFailure (joinFailure a b) c.
Proof. destruct a as [[]|], b as [[]|], c as [[]|]; reflexivity. Qed.

Lemma fold_failures_permutation {A} (f : A -> option RuntimeError) xs ys :
  Permutation xs ys ->
  fold_right (fun r acc => joinFailure (f r) acc) None xs =
  fold_right (fun r acc => joinFailure (f r) acc) None ys.
Proof.
  induction 1; cbn; auto.
  - now rewrite IHPermutation.
  - rewrite !joinFailure_assoc, (joinFailure_comm (f y) (f x)). reflexivity.
  - congruence.
Qed.

Theorem errors_permutation {A} (xs ys : list (Result A)) :
  Permutation xs ys -> errors xs = errors ys.
Proof. apply fold_failures_permutation. Qed.
Theorem hardErrors_permutation {A} (xs ys : list (Result A)) :
  Permutation xs ys -> hardErrors xs = hardErrors ys.
Proof. apply fold_failures_permutation. Qed.

Lemma aggregate_failure {A} (rs : list (Result A)) :
  failure (aggregate rs) = errors rs.
Proof.
  induction rs as [|r rs IH]; [reflexivity|].
  change (failure (let rest := aggregate rs in
    match joinFailure (failure r) (failure rest) with
    | Some e => raiseError e
    | None => match r, rest with Done x, Done xs => Done (x :: xs)
              | _, _ => Invalid end end) = joinFailure (failure r) (errors rs)).
  rewrite <- IH.
  destruct r, (aggregate rs); reflexivity.
Qed.

Theorem aggregate_error_permutation {A} (xs ys : list (Result A)) :
  Permutation xs ys -> failure (aggregate xs) = failure (aggregate ys).
Proof. rewrite !aggregate_failure. apply errors_permutation. Qed.

Lemma aggregate_done {A} (xs : list A) : aggregate (map Done xs) = Done xs.
Proof. induction xs; cbn; [reflexivity|now rewrite IHxs]. Qed.
