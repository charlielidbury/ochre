import Ochr.Meaning.Steps.CleanAttack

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

/-! ## (i) `evalType`: FALSE as stated (docs/31 D326)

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
