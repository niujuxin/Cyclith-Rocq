From Stdlib Require Import List Bool NArith ZArith.
Require Import Cyclith.Check.Check.
From Cyclith.Activation.Exec Require Import
  HMap Value Operands Region Prepare Invoke.
From Cyclith.Activation.Masked Require Import
  Storage Statement.
Require Import Cyclith.Runtime.Trace.DriverRegions.
Require Export Cyclith.Runtime.Trace.WriteCoverage.
Require Import Cyclith.Runtime.Trace.Footprints.
Require Import Cyclith.Runtime.Comb.SettlingBridge.
Import ListNotations.

Theorem activate_logs_checked d id height p pe after bs ns :
  StaticValid d ->
  In (id, p) (process_table d) ->
  Masked.Statement.activate d height p pe = Done ((after, bs), ns) ->
  (forall a v, In (a, v) bs -> allSharedAddr a = true) ->
  (forall a v, In (a, v) bs -> match a with RootAt _ _ => True | _ => exists ps, prepare a v = Done ps end) ->
  (forall a v, In (a, v) ns -> match a with RootAt _ _ => True | _ => exists ps, prepare a v = Done ps end) ->
  activationLogsCheck d p bs ns = true /\
  activateFootprintChecked d height p pe = Done ((after, bs), ns).
Proof.
  intros Valid Mem Act Hshared HprepB HprepN.
  destruct (masked_activate_write_footprints d id height p pe after bs ns
    (proj1 Valid) Mem Act Hshared) as [CovB CovN].
  pose proof (activationLogsCheck_complete d p bs ns CovB CovN HprepB HprepN) as Check.
  split; [exact Check|].
  exact (activateFootprintChecked_of_activate d height p pe after bs ns Act Check).
Qed.
