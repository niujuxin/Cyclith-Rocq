From Stdlib Require Import FMapPositive.
Require Export Cyclith.Activation.Masked.Statement.
Require Import Cyclith.Activation.Masked.StorageLaws.
Import ListNotations.
Local Open Scope string_scope.
Module MaskedTests.
Definition origin := NoSourceOrigin RootEnvironmentOrigin.
Definition ann := Build_NodeAnn (OccId 0) origin.
Definition ea n := Build_ExprAnn ann (TyId n).
Definition pi w := Build_PackedInfo w Unsigned DeclaredTwoState.
Definition bitType := Build_TypeEntry (TyIntegral (Build_AtomicIntegralInfo AtomBit (pi 1))) origin.
Definition vectorType := Build_TypeEntry (TyPackedArray (Build_DeclRange 1 0) (TyId 0) (pi 2)) origin.
Definition arrayType := Build_TypeEntry (TyUnpackedArray (Build_DeclRange 3 2) (TyId 1)) origin.
Definition sym ty := Build_Symbol "x" (TyId ty) (ScId 0) (InstanceOwner (InstId 0))
 (DefId 0) MutableVariable NoNet StaticLifetime None origin.
Definition d := Build_TypedDesign [(TyId 0,bitType);(TyId 1,vectorType);(TyId 2,arrayType)] []
 [(SymId 0,sym 1);(SymId 1,sym 2)] [] [] [] [] [] [] [] (Build_NonEmpty _ (InstId 0) []).
Definition k := InstanceSlot (SymId 0).
Definition bit n := VBits (Build_SzBits 1 (bits.of_Z 1 n)).
Definition vector n := VBits (Build_SzBits 2 (bits.of_Z 2 n)).
Definition root := RootAt (Packed (pi 2)) k.
Definition dest i := Within (Packed (pi 1)) root (Lanes i 1).
Definition bottom := fullEnv emptyEnv.
Definition first := store d bottom (dest 0) (bit 1).
Example missing_sibling_write :
 match first with Done e => maskAt e k = 1%N /\ readAddress e (dest 0) = Done (bit 1) /\
 readAddress e root = Missing | _ => False end.
Proof. vm_compute; repeat split; reflexivity. Qed.
Example absent_value_stale_mask :
 maskAt (mkPartialEnv emptyEnv (PositiveMap.add (symbolKey (SymId 0)) 3%N (PositiveMap.empty N)) (PositiveMap.empty N)) k = 0%N.
Proof. reflexivity. Qed.
Example second_sibling_completes :
 (take e <- first; take after <- store d e (dest 1) (bit 1); readAddress after root) = Done (vector 3).
Proof. vm_compute; reflexivity. Qed.
Example sequential_override :
 (take e <- first; take after <- store d e (dest 0) (bit 0); readAddress after (dest 0)) = Done (bit 0).
Proof. vm_compute; reflexivity. Qed.
Example ordered_NBA :
 (take after <- commitWrites d bottom [(dest 0,bit 1);(dest 0,bit 0)]; readAddress after (dest 0)) = Done (bit 0).
Proof. vm_compute; reflexivity. Qed.
Definition lit b := EConstant (ea 0) (Build_TypedConstant (TyId 0) (StaticBits [b])).
Definition read := ERead (ea 1) (SymId 0).
Definition select i := ESelect (ea 0) read (FixedPart (Build_DeclRange i i)).
Example slice_read : (take e <- first; runExpr d (InstId 0) 10 e (select 0)) = Done (bit 1).
Proof. vm_compute; reflexivity. Qed.
Example unknown_slice_read : (take e <- first; runExpr d (InstId 0) 10 e (select 1)) = Missing.
Proof. vm_compute; reflexivity. Qed.
Example ordinary_expression_strict :
 (take e <- first; runExpr d (InstId 0) 10 e
   (ESelect (ea 0) (EUnary (ea 1) UBitNot read) (FixedPart (Build_DeclRange 0 0)))) = Missing.
Proof. vm_compute; reflexivity. Qed.
Example conditional_untaken : runExpr d (InstId 0) 10 bottom
 (EConditional (ea 0) (lit Bit1) (lit Bit0) (select 0)) = Done (bit 0).
Proof. vm_compute; reflexivity. Qed.
Example short_circuit : runExpr d (InstId 0) 10 bottom
 (EBinary (ea 0) BLogicalAnd (lit Bit0) (select 0)) = Done (bit 0).
Proof. vm_compute; reflexivity. Qed.
Example out_of_bounds : (take e <- first; runExpr d (InstId 0) 10 e (select 3)) = Unsafe.
Proof. vm_compute; reflexivity. Qed.
Definition arrRoot := RootAt (Unpacked (Build_DeclRange 3 2) (Packed (pi 2))) (InstanceSlot (SymId 1)).
Definition arrBit j i := Within (Packed (pi 1)) (Within (Packed (pi 2)) arrRoot (ElementAt j)) (Lanes i 1).
Example declaration_order_mask :
 match store d bottom (arrBit 1 0) (bit 1) with
 | Done e => maskAt e (InstanceSlot (SymId 1)) = 4%N /\
   readAddress e (arrBit 1 0) = Done (bit 1) /\ readAddress e (arrBit 0 0) = Missing
 | _ => False end.
Proof. vm_compute; repeat split; reflexivity. Qed.
Example fullProjection_hides_partial :
 match first with Done e => lookup (fullProjection e) k = None | _ => False end.
Proof. vm_compute; reflexivity. Qed.
Example fullProjection_keeps_full :
 fullProjection (fullEnv (bind emptyEnv k (vector 3))) = bind emptyEnv k (vector 3).
Proof. vm_compute; reflexivity. Qed.
Definition target i := LSelect (ea 0) (LSymbol (ea 1) (SymId 0))
 (FixedPart (Build_DeclRange i i)).
Definition put kind i rhs := SAssign (Build_Assignment ann kind (target i) (DirectRhs rhs)).
Definition block xs := SBlock ann (ScId 0) UnnamedBlock xs.
Definition proc body := Build_Process (InstId 0) (ScId 0) AlwaysComb CombinationalTrigger body ann.
Example activation_neighbor :
 match activate d 10 (proc (block (SCons (put Blocking 0 (lit Bit1))
   (SCons (put Blocking 1 (select 0)) SNil)))) bottom with
 | Done ((e,ws),ns) => readAddress e root = Done (vector 3) /\ List.length ws = 2%nat /\ ns = []
 | _ => False end.
Proof. vm_compute; repeat split; reflexivity. Qed.
Example activation_failure_atomic :
 activate d 10 (proc (block (SCons (put Blocking 0 (lit Bit1))
   (SCons (put Blocking 1 (select 1)) SNil)))) bottom = Missing.
Proof. vm_compute; reflexivity. Qed.
Example captured_NBA_order :
 match activate d 10 (proc (block (SCons (put Nonblocking 0 (lit Bit1))
   (SCons (put Nonblocking 0 (lit Bit0)) SNil)))) bottom with
 | Done ((e,ws),ns) => ws = [] /\
   (take after <- commitWrites d e ns; readAddress after (dest 0)) = Done (bit 0)
 | _ => False end.
Proof. vm_compute; repeat split; reflexivity. Qed.
Example repeated_loop :
 match activate d 10 (proc (SRepeat ann (lit Bit1) (put Blocking 0 (lit Bit1)))) bottom with
 | Done ((e,_),_) => readAddress e (dest 0) = Done (bit 1)
 | _ => False end.
Proof. vm_compute; reflexivity. Qed.
Example budget_exhaustion : activate d 0 (proc (SNull ann)) bottom = Exhausted.
Proof. reflexivity. Qed.

(* Pure StorageLaws checks retained from deleted Masked*AgreementTests.v. *)
Example high_mask_bits_allowed :
  FullKnownEnv (bindPartial (fullEnv emptyEnv) (LocalSlot (SymId 0)) (bit 1) 15%N).
Proof.
  apply fullCoverage_fullKnown, fullKnown_bind; [apply fullKnown_fullEnv|].
  apply coversWidth_iff; reflexivity.
Qed.
Example fresh_local_preserves_coverage :
  FullKnownEnv (forgetPartial (bindFull (fullEnv emptyEnv) (LocalSlot (SymId 0)) (vector 0)) (SymId 0)).
Proof.
  apply fullKnown_forgetPartial, fullKnown_bindFull_preserved, fullEnv_fullKnown.
Qed.
Example empty_commit_id : commitWrites d (fullEnv emptyEnv) [] = Done (fullEnv emptyEnv).
Proof. reflexivity. Qed.

Print Assumptions missing_sibling_write.
Print Assumptions declaration_order_mask.
Print Assumptions conditional_untaken.
Print Assumptions high_mask_bits_allowed.
Print Assumptions fresh_local_preserves_coverage.
End MaskedTests.
