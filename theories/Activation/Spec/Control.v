Require Import Cyclith.Check.Core.CoreWF.
Require Import Cyclith.Activation.Exec.SzBits Cyclith.Activation.Exec.Value Cyclith.Activation.Exec.HMap.
Require Import Cyclith.Activation.Spec.Bits Cyclith.Activation.Spec.Operators.
Import ListNotations.

(* §§12.4–5. Keep the actual statement as payload. Only unqualified
   else-if continues the same chain; a block is a lexical boundary. *)
Inductive Test := Guard : Expr -> Test | Labels : NonEmpty CaseLabel -> Test.
Definition Choices := (list (Test * Stmt) * option Stmt)%type.
Definition prependTest t s (cs : Choices) : Choices := ((t,s)::fst cs,snd cs).
Fixpoint alternatives s : Choices := match s with
  | SIf _ NoQualifier x y no => prependTest (Guard x) y
      (match no with Some z => alternatives z | None => ([],None) end)
  | _ => ([],Some s) end.
Definition branches x y no := prependTest (Guard x) y
  (match no with Some z => alternatives z | None => ([],None) end).
Fixpoint cases xs : Choices := match xs with
  | CANil => ([],None)
  | CADefault _ s tail => (fst (cases tail),Some s)
  | CACons _ ls s tail => prependTest (Labels ls) s (cases tail) end.
Definition exclusive q := match q with Unique | UniqueZero => true | _ => false end.
Definition totalChoice q := match q with Unique | Priority => true | _ => false end.

(* Static casez masks and the selector are LSB first. WFLabel excludes X
   and checks lengths. Wildcard lanes impose no condition on the selector. *)
Fixpoint masked (bs care values : list bool) := match bs,care,values with
  | [],[],[] => true
  | b::bs',c::cs,v::vs => (negb c || Bool.eqb b v) && masked bs' cs vs
  | _,_,_ => false end.
(* §12.7.3. Fixed ranges need no array read. Decode a zero-based visit
   number with the innermost varying dimension as least significant.
   An omitted iterator contributes neither a binding nor a factor. *)
Fixpoint visits dims : N := match dims with
  | [] => 1%N
  | dim::tail => match iterator_symbol dim with
      | None => visits tail | Some _ => (extent (foreach_range dim) * visits tail)%N end end.
Fixpoint visit d dims (j : N) e : option Env := match dims with
  | [] => Some e
  | dim::tail => match iterator_symbol dim with
      | None => visit d tail j e
      | Some i => match table_lookup symbol_id_eq_dec i (symbol_table d) with
        | None => None
        | Some s => match packedAtb d (symbol_type s) with
          | None => None
          | Some p => let n := visits tail in
              let z := indexAt (foreach_range dim) (N.div j n) in
              visit d tail (N.modulo j n) (bind e (LocalSlot i) (VBits (number (packed_width p) z))) end end end end.
