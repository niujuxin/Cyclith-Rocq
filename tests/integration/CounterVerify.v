From Stdlib Require Import List ZArith.
Require Import CounterMTrs.
Import ListNotations.
Open Scope Z_scope.

(* Initializing through buildReset exercises the declared active-low reset. *)
Definition enabled : CounterMTrs.Inputs :=
  {| in_rst_n := bits.of_Z 1 1; in_enable := bits.of_Z 1 1 |}.
Definition initialState :=
  buildReset mtrs_func CounterMTrs.pkg (encodeState enabled)
    (encodeState {| reg_state := bits.of_Z 4 7 |}).

Example reset_commits_zero : @decodeState CounterMTrs.Flops _ initialState = Some CounterMTrs.zeroFlops.
Proof. vm_compute. reflexivity. Qed.

Definition observed n : CounterMTrs.Outputs := {| out_q := bits.of_Z 4 n |}.

(* A synchronous reset commits zero on its edge, while q observes the
   pre-edge state. Each subsequent output likewise lags its next state. *)
Example enable_hold_enable :
  let hold := {| in_rst_n := bits.of_Z 1 1; in_enable := bits.of_Z 1 0 |} in
  let inputs := map encodeState [enabled; hold; enabled] in
  let '(final, outs) := mtrsRun CounterMTrs.mtrs inputs initialState in
  map CounterMTrs.decodeOutputs outs = [Some (observed 0); Some (observed 1); Some (observed 1)] /\
  @decodeState CounterMTrs.Flops _ final = Some {| reg_state := bits.of_Z 4 2 |}.
Proof.
  vm_compute. split; reflexivity.
Qed.

Print Assumptions reset_commits_zero.
Print Assumptions enable_hold_enable.
