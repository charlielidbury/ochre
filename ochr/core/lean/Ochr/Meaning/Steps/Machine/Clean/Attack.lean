import Ochr.Meaning.Steps.CleanAttack
import Ochr.Meaning.Steps.MachineClean

/-!
# Attacks on `MachineClean`'s fields before each is proved (mc1, 2026-11-30)

Each section attacks one field of `Master.MachineClean` on the real checker: at a recorded state of a small program
chosen to break it, or at a hand-built clean state. A guard that the field FAILS is a finding (docs/31); a guard that
it holds where it was most likely to fail is the attack's record.
-/

open Ochr.Test in
#guard_msgs (drop warning) in
ochr MC1Hole {
  def Pick (n : Nat) (x : &Nat) (y : &Nat) : &Nat := match n { Z => x, S _ => y }
  def E (n : Nat) (b : Nat) : Unit := (let a = 0; let q = Pick(n, &a, &b); ())
}

namespace Ochr.Meaning.Steps.CleanAtk.MC1

open Ochr Ochr.Meaning Ochr.Test
open Ochr.Meaning.Steps.CleanAtk (fails tyC loanFree)
open Ochr.Meaning.Regress.GenNeutralContent (isOk outSt outVal)

/-- Every recorded state of a block, with whether it is an exit and the value in flight there. -/
def recordedF (b : Surface.Block) : List (Bool × Option (Value × Option Value) × MState) :=
  let r := Ochr.Test.runWith (some Prelude) "B" b { recordStates := true, recordDeep := true, recordDeepPrivate := true }
    (located := true)
  r.rows.flatMap fun row => row.trace.toList.filterMap fun e => match e with
    | .state _ ex fl st => some (ex, fl, st)
    | .deep ex fl st => some (ex, fl, st)
    | _ => none

/-! ## (i) `evalType`: FALSE as stated until main's D156 (docs/31 D326, D327); these guards are its regression

The field asks: from a clean state, at a clean term, `evalType` returns a clean TYPE (no loan). At the exit of the
call `Pick(n, &a, &b)` in `E` (the state `eval`'s own postcondition produces: clean, the returned borrow `borrow_2 …` in
flight, not in Ω), `a`'s content is the call's fill `⌈…; *r := loan_2; c1⌉`, whose hole `loan_2` is DEAD (its borrow is
the value in flight, so `liveLoan` is false). The type `Eq(Nat, a, 0)` evaluated there reads `a` on a private copy: the
access ends only LIVE loans (`accessPath`, `accessInside`), `readPlace`'s D111 assertion looks only outside sealed
programs (`outerLoans`), so the fill is read as it is and the type returned holds `loan_2`. -/

/-- The type `Eq(Nat, x_i, 0)`. -/
def tyA (i : Nat) : Term := .eq .nat (.place (.var i)) .zero

/-- At `st` (clean), `evalType` of `Eq(Nat, x_i, 0)` succeeds for some `i < 4` and returns a value that is not a clean
type. -/
def evalTypeUnclean (st : MState) : Bool :=
  (fails st).isEmpty && (List.range 4).any fun i =>
    isOk (Ochr.evalType 1000 (tyA i)) st 100000 &&
      !tyC st.absTy.size (outVal (Ochr.evalType 1000 (tyA i)) st 100000)

-- the counterexample: exactly one recorded state, the exit of the call with the borrow in flight
#guard ((recordedF MC1Hole).filter fun (_, _, st) => evalTypeUnclean st).length == 1
#guard (recordedF MC1Hole).any fun (ex, fl, st) =>
  evalTypeUnclean st && ex && (fl.any fun (v, _) => v matches .borrow 2 _)
-- the type returned holds the dead hole `loan_2`, and the state after it is still clean (only the result is unclean)
#guard (recordedF MC1Hole).any fun (_, _, st) =>
  evalTypeUnclean st && isOk (Ochr.evalType 1000 (tyA 0)) st 100000 &&
    (outVal (Ochr.evalType 1000 (tyA 0)) st 100000).hasLoan 2 && !liveLoan st.env 2 &&
    (fails (outSt (Ochr.evalType 1000 (tyA 0)) st 100000)).isEmpty


end Ochr.Meaning.Steps.CleanAtk.MC1

open Ochr.Test in
#guard_msgs (drop warning) in
ochr MC1Doors {
  def Pick (n : Nat) (x : &Nat) (y : &Nat) : &Nat := match n { Z => x, S _ => y }
  def G (n : Nat) (x : &Nat) : Nat := match n { Z => 0, S _ => 1 }
  inductive DP (n : Nat) := MkDP(z : Nat)
  def E (n : Nat) (b : Nat) : Unit := (let a = 0; let q = Pick(n, &a, &b); ())
}

namespace Ochr.Meaning.Steps.CleanAtk.MC1

open Ochr Ochr.Meaning Ochr.Test
open Ochr.Meaning.Steps.CleanAtk (fails tyC loanFree)
open Ochr.Meaning.Regress.GenNeutralContent (isOk outSt outVal)

/-! ## (i), the doors (docs/31 D327): where a value enters a type without `readPlace`

At the same state (`MC1Doors`' copy of the call's exit: `a` is variable 0 and holds the fill over the dead `loan_2`; `n` is
moved), `evalType` returns a type holding the dead hole through three more doors, each bypassing `readPlace`'s read:
a Π-type's CAPTURE (`capture` reads `content p` after its own access), a BORROW in a type sealed into a stuck call's
program (`borrowPlace`'s content, embedded by [Close]), and an EMBEDDED value of the term (`.val`, here a mark). And
`eval`'s own field fails too: a constructor whose written parameter reads `a` returns the TYPE `DP(⌈…loan_2…⌉)` (the
parameter is evaluated by `inStatement (eval …)`, so this one goes through `readPlace`). -/

/-- The clean state of `MC1Doors` at which the type `Eq(Nat, a, 0)` returns the hole. -/
def doorSt : MState := ((recordedF MC1Doors).find? fun (_, _, st) => evalTypeUnclean st).get!.2.2

/-- `evalType t` at `doorSt` succeeds and returns a value that is not a clean type. -/
def tyBad (t : Term) : Bool :=
  isOk (Ochr.evalType 1000 t) doorSt 100000 && !tyC doorSt.absTy.size (outVal (Ochr.evalType 1000 t) doorSt 100000)

#guard (fails doorSt).isEmpty && !liveLoan doorSt.env 2
-- a Π-type capturing `a` (in its domain, in its codomain)
#guard tyBad (.pi [⟨"y"⟩] [.eq .nat (.place (.var 0)) .zero] .nat)
#guard tyBad (.pi [⟨"y"⟩] [.nat] (.eq .nat (.place (.var 1)) .zero))
-- a stuck call in a type, `&a` its argument: the program seals `a`'s content
#guard tyBad (.eq .nat (.call (.const "G") [.val (.abs 0), .borrow (.var 0)] false) .zero)
-- an embedded value holding a mark (no state needed: the term alone)
#guard tyBad (.eq .nat (.val (.gloan 7 .zero)) .zero)
-- an inductive type at a value parameter read from `a` (through `readPlace`)
#guard tyBad (.tind "DP" [.place (.var 0)])
-- `eval`'s field: the TYPE returned for a constructor with a written parameter reading `a` is not clean
#guard isOk (Ochr.eval 1000 true (.ctor "DP" 0 ⟨"MkDP"⟩ [.place (.var 0)] [.zero])) doorSt 100000 &&
  !((outVal (Ochr.eval 1000 true (.ctor "DP" 0 ⟨"MkDP"⟩ [.place (.var 0)] [.zero])) doorSt 100000).2.all
    (tyC doorSt.absTy.size))

/-! A RECORD door (docs/31 D327): a stuck match on `a` (in a type, or anywhere) generalises the fill, and the
generalisation record `neutrals` (asked to be a clean TYPE, as WF11 asks it loan-free) keeps the dead hole; the copy's
exit keeps the records, so `evalType`'s END state is unclean, and `generalizeNeutral`'s field is FALSE at the fill. -/
#guard isOk (Ochr.evalType 1000 (.eq .nat (.matchNat (.var 0) .zero (.succ .zero)) .zero)) doorSt 100000 &&
  (fails (outSt (Ochr.evalType 1000 (.eq .nat (.matchNat (.var 0) .zero (.succ .zero)) .zero)) doorSt 100000)).contains
    "neutrals"
#guard isOk (Ochr.generalizeNeutral 1000 (.var 0) doorSt.env.back!.binds.back!.val) doorSt 100000 &&
  (fails (outSt (Ochr.generalizeNeutral 1000 (.var 0) doorSt.env.back!.binds.back!.val) doorSt 100000)).contains
    "neutrals"

-- `MachineClean.evalErased` (`EvalErasedFree`), FALSE until D156: an erased read of `a` returns the fill with its hole
#guard isOk (Ochr.eval 1000 true (.place (.var 0))) { doorSt with erasedDepth := 1 } 100000 &&
  ((outVal (Ochr.eval 1000 true (.place (.var 0))) { doorSt with erasedDepth := 1 } 100000).1.anyAtom
    Ochr.Meaning.Steps.Form.Master.loanAtom)

end Ochr.Meaning.Steps.CleanAtk.MC1
