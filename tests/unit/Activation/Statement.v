Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Masked.Statement.
Require Import CyclithTests.IR.Structure.
Require Import CyclithTests.Check.Layout CyclithTests.Check.Expr CyclithTests.Check.Target CyclithTests.Check.Assignment CyclithTests.Check.Case CyclithTests.Check.Stmt.
Require Import CyclithTests.Activation.Address CyclithTests.Activation.Assignment.
Import ListNotations.

Definition run h s e := runStmtPartial control pass_owner h s (fullEnv e).
Definition executeBlock xs := SBlock (ann 0) pass_scope UnnamedBlock xs.
Definition localRead := targetView tmp.
Definition stale := bind (wordEnv 1 6) (LocalSlot (SymId 4)) (val 1 0).
Definition bare := SDeclare (ann 1) (SymId 4) None.
Example new_lifetime :
  run 2 (executeBlock (SCons bare (SCons (ret localRead) SNil))) stale = Missing /\
  run 1 (decl localRead) stale = Missing /\
  (take r <- run 2 (executeBlock (SCons (decl inputBit) (SCons (ret localRead) SNil))) stale;
   Done r) = Done (PReturned (val 1 1),([],[])) /\
  (take r <- run 1 (SDeclare (ann 2) (SymId 1) None) stale;
   match fst r with PFellThrough e => Done (partialData e, snd r) | PReturned _ => Invalid end) =
    Done (stale,([],[])) /\
  run 1 (SDeclare (ann 2) (SymId 1) (Some (widen 1))) stale = Invalid.
Proof. vm_compute. repeat split. Qed.

Definition stopNow := ret inputBit.
Definition fail := compound BDiv.
Definition exitLoop := SFor (ann 3) pass_scope SNil None (SCons fail SNil)
  (executeBlock (SCons stopNow (SCons fail SNil))).
Example propagation :
  run 3 exitLoop (wordEnv 0 5) = Done (PReturned (val 1 0),([],[])) /\
  run 2 exitLoop (wordEnv 0 5) = Exhausted /\
  run 4 (SFor (ann 3) pass_scope SNil None SNil skipStmt) emptyEnv = Exhausted /\
  run 4 (executeBlock (SCons fail (SCons stopNow SNil))) (wordEnv 0 5) = Unsafe /\
  run 1 (SReturn (ann 2) None) emptyEnv = Invalid.
Proof. vm_compute. repeat split. Qed.

Definition cond q x y no := SIf (ann 7) q x y no.
Definition chain q x := cond q inputBit stopNow (Some (cond NoQualifier x skipStmt None)).
Example demand :
  run 2 (chain Priority localRead) (indexEnv 1) = Done (PReturned (val 1 1),([],[])) /\
  run 2 (chain Unique localRead) (indexEnv 1) = Missing /\
  run 2 (chain Unique inputBit) (indexEnv 1) = Unsafe /\
  (take r <- run 2 (chain UniqueZero inputBit) (indexEnv 0);
   match fst r with PFellThrough e => Done (partialData e, snd r) | PReturned _ => Invalid end) =
    Done (indexEnv 0,([],[])) /\
  run 2 (chain Priority inputBit) (indexEnv 0) = Unsafe /\
  run 2 (cond Unique inputBit stopNow (Some (executeBlock (SCons (chain Unique inputBit) SNil))))
    (indexEnv 1) = Done (PReturned (val 1 1),([],[])).
Proof. vm_compute. repeat split. Qed.

Definition labels := @Build_NonEmpty CaseLabel (ValueLabel inputBit) [ValueLabel inputBit].
Definition hit := CACons (ann 2) labels stopNow.
Definition selectCase q arms := SCase (ann 2) ExactCase q inputBit (CADefault (ann 3) fail arms).
Definition wildcardCase := SCase (ann 4) StaticCaseZ Priority (targetView wordTarget)
  (arm (mask BitZ care values) CANil).
Example uniqueness_counts_items :
  run 2 (selectCase Unique (hit CANil)) (indexEnv 0) = Done (PReturned (val 1 0),([],[])) /\
  run 2 (selectCase UniqueZero (hit (hit CANil))) (indexEnv 0) = Unsafe /\
  run 2 (selectCase Priority (hit (hit CANil))) (indexEnv 1) = Done (PReturned (val 1 1),([],[])) /\
  (take r <- run 2 wildcardCase (wordEnv 0 11);
   match fst r with PFellThrough e => Done (partialData e, snd r) | PReturned _ => Invalid end) =
    Done (wordEnv 0 11,([],[])) /\
  run 2 wildcardCase (wordEnv 0 8) = Unsafe.
Proof. vm_compute. repeat split. Qed.

Definition decWord := change Decrement PostfixWritten.
Definition countWord := targetView wordTarget.
Definition counter := SRepeat (ann 1) countWord decWord.
Example sampled_once :
  (take r <- run 4 counter (wordEnv 0 3);
   match fst r with PFellThrough e => Done (partialData e, snd r) | PReturned _ => Invalid end) =
    Done (wordEnv 0 0,([(wordAddress,val 4 2);(wordAddress,val 4 1);(wordAddress,val 4 0)],[])) /\
  run 3 counter (wordEnv 0 3) = Exhausted /\
  (take r <- run 1 counter (wordEnv 0 0);
   match fst r with PFellThrough e => Done (partialData e, snd r) | PReturned _ => Invalid end) =
    Done (wordEnv 0 0,([],[])).
Proof. vm_compute. repeat split. Qed.

Definition schedule := SAssign (stmt Nonblocking wordTarget (DirectRhs (widen 1))).
Definition pending := executeBlock (SCons schedule (SCons delayed (SCons (ret countWord) SNil))).
Example visibility : run 2 pending (wordEnv 1 9) =
  Done (PReturned (val 4 9),([],[(wordAddress,val 4 1);(Within (Packed (info 1)) wordAddress (Lanes 0 1),val 1 1)])) /\
  (take e <- commitWrites control (fullEnv (wordEnv 0 12)) [(wordAddress,val 4 9);(bitAddress,val 1 1)];
   Done (partialData e)) = Done (wordEnv 0 11) /\
  (take e <- commitWrites control (fullEnv (wordEnv 0 12)) [(bitAddress,val 1 1);(wordAddress,val 4 9)];
   Done (partialData e)) = Done (wordEnv 0 9) /\
  (take e <- commitWrites control (fullEnv emptyEnv) [(bitAddress,val 1 1)];
   Done (maskAt e (key 1), readAddress e bitAddress, readAddress e wordAddress)) =
    Done (2%N, Done (val 1 1), Missing).
Proof. vm_compute. repeat split. Qed.

(* The middle dimension has no iterator. It must neither multiply the
   number of visits nor consume a digit of the visit number. *)
Definition iterator i := (SymId i, Build_Symbol "idx"%string (TyId 1) pass_scope here (DefId 1)
  LocalAutomatic NoNet AutomaticLifetime None written).
Definition indices := Build_TypedDesign (type_table targets) (field_table targets)
  [iterator 6;iterator 7] [] (definition_table targets) [] [] [] [] [] (design_roots targets).
Definition dims := [Build_ForeachDim (Build_DeclRange 1%Z 0%Z) (Some (SymId 6)) (TyId 1);
  Build_ForeachDim ascending None (TyId 1);
  Build_ForeachDim (Build_DeclRange (-1)%Z 1%Z) (Some (SymId 7)) (TyId 1)].
Definition atVisit j := match visitPartial indices dims j (fullEnv emptyEnv) with
  | Some e => (lookup (partialData e) (LocalSlot (SymId 6)),lookup (partialData e) (LocalSlot (SymId 7)))
  | None => (None,None) end.
Example declared_order : visits dims = 6%N /\
  atVisit 0 = (Some (val 4 1),Some (val 4 15)) /\
  atVisit 2 = (Some (val 4 1),Some (val 4 1)) /\
  atVisit 3 = (Some (val 4 0),Some (val 4 15)) /\
  atVisit 5 = (Some (val 4 0),Some (val 4 1)).
Proof. vm_compute. repeat split. Qed.

(* An NBA inside a loop records a new pair on each visit. The decrement
   is visible to the next capture (and recorded in the blocking log);
   the scheduled NBA value is not visible until commit. *)
Definition saved := SAssign (stmt Nonblocking wordTarget (DirectRhs countWord)).
Definition recordLoop := SRepeat (ann 1) countWord
  (executeBlock (SCons saved (SCons decWord SNil))).
Example dynamic_order :
  (take r <- run 4 recordLoop (wordEnv 0 3);
   match fst r with PFellThrough e => Done (partialData e, snd r) | PReturned _ => Invalid end) =
  Done (wordEnv 0 0,
    ([(wordAddress,val 4 2);(wordAddress,val 4 1);(wordAddress,val 4 0)],
     [(wordAddress,val 4 3);(wordAddress,val 4 2);(wordAddress,val 4 1)])).
Proof. vm_compute. reflexivity. Qed.

(* Masked blocking/NBA log assertions migrated from tests/Activation/Trace.v. *)
Example return_discards_continuation_log :
  run 3 exitLoop (wordEnv 0 5) = Done (PReturned (val 1 0),([],[])) /\
  run 2 exitLoop (wordEnv 0 5) = Exhausted.
Proof. vm_compute. split; reflexivity. Qed.
