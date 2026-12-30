From Stdlib Require Import List Bool.
From Cyclith Require Import IR.IR.
From Cyclith.Runtime Require Export Cycle.DesignCertificateBase Comb.CombSettling Comb.ConcreteCombBase
  Comb.ExternalComb.
Import ListNotations.

Definition cutMask rt := selectedExternal (importedComb (concrete_imports rt)).

Definition Interfaces rt := forall j c, concrete_imports rt j = Some c ->
  externalInterface (concrete_design rt) (concrete_clocks rt) j
    (combExternalOf (imported_mtrs c)) = true.

Definition inlineVersion rt :=
  {| concrete_design := concrete_design rt;
     concrete_static_valid := concrete_static_valid rt;
     concrete_clocks := concrete_clocks rt;
     concrete_clock_domain := concrete_clock_domain rt;
     concrete_imports := fun _ => None |}.
