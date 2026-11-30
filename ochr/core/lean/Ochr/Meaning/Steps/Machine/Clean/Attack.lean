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

namespace Ochr.Meaning.Steps.CleanAtk.MC1

open Ochr Ochr.Meaning Ochr.Test
open Ochr.Meaning.Steps.CleanAtk (fails tyC loanFree)
open Ochr.Meaning.Steps.TabInvAtk (recorded block)
open Ochr.Meaning.Regress.GenNeutralContent (isOk outSt outVal)

/-! ## (ii) substitution: the side condition `r.isRefV = false` cannot be supplied at [End] (docs/31 D329)

`MachineClean.substEnv` asks the replacement not to be a borrow type; [End] (`endBorrow`: `substEnv (.loan l) c false`)
substitutes a borrow's CONTENT `c`, which "clean" does not keep from being a type value `&Nat`, for the loan, which
"clean" does not keep from sitting under `Eq`. At the clean state `a ↦ Eq(Nat, loan_1, 0)`, `r ↦ borrow_1 (&Nat)`,
ending borrow 1 leaves `Eq(Nat, &Nat, 0)`: a misplaced `&`. So every function that can end a borrow is FALSE as stated
at such a state, `MachineClean.dropValue` among the 28 fields (at `a` alone, dropping the clean value `borrow_1 (&Nat)`).
Unreachable (`&` of a type is rejected, D66; loans under `Eq` come only from erased evaluations, which D156 makes
loan-free), but not excluded by "clean". -/

/-- A binding at a stored type. -/
def bindOf (n : String) (T : Value) (v : Value) : Binding := { hint := ⟨n⟩, ty := some T, val := v }
/-- `a ↦ Eq(Nat, loan_1, 0)`, `r ↦ borrow_1 (&Nat)`: clean. -/
def stE : MState := { env := #[{ binds := #[bindOf "a" (.sort 0) (.tEq .tNat (.loan 1) .zero),
  bindOf "r" (.tRef (.sort 1)) (.borrow 1 (.tRef .tNat))] }], nextLoan := 2 }
/-- `a ↦ Eq(Nat, loan_1, 0)` alone: clean. -/
def stD : MState := { env := #[{ binds := #[bindOf "a" (.sort 0) (.tEq .tNat (.loan 1) .zero)] }], nextLoan := 2 }

/-- Ω's values at a state have no misplaced `&` (the OLD second clause of "clean"). -/
def refsOk (st : MState) : Bool :=
  (st.env.toList.flatMap (·.binds.toList)).all (fun b => !b.val.refMisplaced) &&
    (st.env.toList.flatMap (·.temps.toList)).all (fun v => !v.refMisplaced)

-- the regression against the OLD form: both states were clean (names, `&` in place) and are not clean now (the third
-- clause: a loan under `Eq`); ending the borrow breaks the old form
#guard refsOk stE && refsOk stD && (fails stE) == ["omega.vals"] && (fails stD) == ["omega.vals"]
#guard (Value.tEq .tNat (.loan 1) .zero).loanMisplaced && !(Value.tEq .tNat (.abs 1) .zero).loanMisplaced
#guard isOk (Ochr.endBorrow 1000 1) stE 100000 && !refsOk (outSt (Ochr.endBorrow 1000 1) stE 100000)
#guard isOk (Ochr.accessInside 1000 (.var 1)) stE 100000 && !refsOk (outSt (Ochr.accessInside 1000 (.var 1)) stE 100000)
-- `MachineClean.dropValue` as first stated, at a clean value and no type, from a state clean in the old form: ends with
-- a misplaced `&`
#guard isOk (Ochr.dropValue 1000 (.borrow 1 (.tRef .tNat)) none) stD 100000 &&
  !refsOk (outSt (Ochr.dropValue 1000 (.borrow 1 (.tRef .tNat)) none) stD 100000)

-- the third clause at every recorded state of the probes (`CleanAttack` checks it, through `valC`, at the 47 blocks' and
-- its own probes' states)
#guard (recordedF MC1Hole).all (fun (_, _, st) => (fails st).isEmpty) &&
  (recordedF MC1Doors).all (fun (_, _, st) => (fails st).isEmpty)

end Ochr.Meaning.Steps.CleanAtk.MC1

namespace Ochr.Meaning.Steps.CleanAtk.MC1

open Ochr Ochr.Meaning Ochr.Test
open Ochr.Meaning.Steps.CleanAtk (fails tyC)
open Ochr.Meaning.Regress.GenNeutralContent (isOk outSt outVal)

/-! ## (v) `freshAbsR`: FALSE as first stated at a clean state whose counter is not the number of typed unknowns (docs/31
D330; the ruling: `StClean` gains `CounterAligned`, the one definition shared with `TabInv`)

"Clean" reads the counter as `absTy.size`; the checker names a new unknown by `nextAbs`. Nothing in `StClean` or
`OnAnchorC` aligns them (that is the shape fact's `TabOk`, proved kept by every function: `Machine.machineKeeps`). At
the clean state with `nextAbs = 5` and no typed unknown, `freshAbsR` at the clean type `Nat` returns `σ5` with one typed
unknown: the postcondition `σ < absTy.size` fails, and `absOf` returns the value `σ5`, not clean at the end. -/

def stMis : MState := { nextAbs := 5 }

-- the regression against the old form: clean but for the alignment (now a clause of `StClean`, `CounterAligned`)
#guard (fails stMis) == ["aligned"]
#guard isOk (Ochr.freshAbsR 1000 .tNat) stMis 100000 && outVal (Ochr.freshAbsR 1000 .tNat) stMis 100000 == 5 &&
  (outSt (Ochr.freshAbsR 1000 .tNat) stMis 100000).absTy.size == 1
#guard isOk (Ochr.absOf 1000 .tNat) stMis 100000 &&
  !Ochr.Meaning.Steps.CleanAtk.valC (outSt (Ochr.absOf 1000 .tNat) stMis 100000).absTy.size
    (outVal (Ochr.absOf 1000 .tNat) stMis 100000)
-- the control: aligned (`nextAbs = absTy.size`), the new unknown is below the counter
#guard isOk (Ochr.freshAbsR 1000 .tNat) {} 100000 && outVal (Ochr.freshAbsR 1000 .tNat) {} 100000 == 0 &&
  (fails (outSt (Ochr.freshAbsR 1000 .tNat) {} 100000)).isEmpty

end Ochr.Meaning.Steps.CleanAtk.MC1

open Ochr.Test in
#guard_msgs (drop warning) in
ochr MC1Dep {
  inductive Box (n : Nat) := MkBox(c : Nat)
  inductive W := MkW(n : Nat, b : Box(n))
  def T1 (w : W) : Unit := ()
}

namespace Ochr.Meaning.Steps.CleanAtk.MC1

open Ochr Ochr.Meaning Ochr.Test
open Ochr.Meaning.Steps.CleanAtk (fails tyC valC)
open Ochr.Meaning.Regress.GenNeutralContent (isOk outSt outVal)

/-! ## (iii), (vi), (viii), (x): attacked, STANDING (docs/31 D331) -/

/-- A sealed fill over the dead hole `loan_7`. -/
def fillDead : Value := .sealed (.seq (.assign (.deref (.var 0)) (.val (.loan 7))) .zero)

-- (viii) a pure reader at a dependent field whose earlier field holds the dead fill: the declared type `Box(fill)` is
-- not returned (the content `MkBox[0](0)` does not fit it; to fit, the hole would sit at a parameter, which the third
-- clause excludes); the content's own type is, clean
def depSt0 : MState := (((recordedF MC1Dep).map (·.2.2)).filter fun st =>
  st.inds.any (·.name == "W") && (fails st).isEmpty).getLast!
def wVal : Value := .ind "W" 0 ⟨"MkW"⟩ [] [fillDead, .ind "Box" 0 ⟨"MkBox"⟩ [.zero] [.zero]]
def depSt : MState := { depSt0 with env := #[{ binds := #[bindOf "w" (.tInd "W" []) wVal] }] }
#guard (fails depSt).isEmpty && isOk (Ochr.placeType? 1000 (.field ⟨"W", 0, 1, "b"⟩ (.var 0))) depSt 100000 &&
  (outVal (Ochr.placeType? 1000 (.field ⟨"W", 0, 1, "b"⟩ (.var 0))) depSt 100000).all (tyC depSt.absTy.size) &&
  (fails (outSt (Ochr.placeType? 1000 (.field ⟨"W", 0, 1, "b"⟩ (.var 0))) depSt 100000)).isEmpty

-- (iii) the conversion, at the dead-hole state: of two clean types; and of two Π-types clean as VALUES only (a capture
-- holds the dead hole: not clean types): both end clean (the side condition is not shown necessary by these)
def piCap (k : Term) : Value := outVal (Ochr.evalType 1000 (.pi [⟨"y"⟩] [.eq .nat (.place (.var 0)) k] .nat)) doorSt 100000
def piA : Value := outVal (Ochr.evalType 1000 (.pi [⟨"y"⟩] [.nat] (.eq .nat (.place (.var 0)) .zero))) doorSt 100000
def piB : Value := outVal (Ochr.evalType 1000 (.pi [⟨"y"⟩] [.nat] (.eq .nat .zero (.place (.var 0))))) doorSt 100000
#guard valC doorSt.absTy.size (piCap .zero) && !tyC doorSt.absTy.size (piCap .zero) &&
  isOk (Ochr.conv 1000 (piCap .zero) (piCap (.succ .zero))) doorSt 100000 &&
  (fails (outSt (Ochr.conv 1000 (piCap .zero) (piCap (.succ .zero))) doorSt 100000)).isEmpty
#guard tyC doorSt.absTy.size piA && isOk (Ochr.conv 1000 piA piB) doorSt 100000 &&
  (fails (outSt (Ochr.conv 1000 piA piB) doorSt 100000)).isEmpty

-- (vi) a write of Ω: the old content a borrow whose content is a TYPE value, its loan at the top of another binding; the
-- drop ends it and [End] puts `&Nat` where the loan was (the third clause's point): clean
def fW : Frame := { binds := #[bindOf "a" (.sort 1) (.loan 1), bindOf "r" (.tRef (.sort 1)) (.borrow 1 (.tRef .tNat))], temps := #[.zero] }
def stW : MState := { env := #[fW], nextLoan := 2 }
#guard (fails stW).isEmpty && isOk (Ochr.assignPlace 1000 (.var 0)) stW 100000 &&
  (fails (outSt (Ochr.assignPlace 1000 (.var 0)) stW 100000)).isEmpty

-- (x) `popBody` with a start environment (an erased body's), at a clean value and type: clean
def stP : MState := { env := #[{ binds := #[bindOf "a" .tNat .zero] }, { binds := #[bindOf "x" .tNat (.succ .zero)] }] }
def env0 : Env := #[{ binds := #[bindOf "a" .tNat .zero] }, { binds := #[bindOf "y" .tNat .zero] }]
#guard (fails stP).isEmpty && isOk (Ochr.popBody 1000 (some env0) (.succ .zero) (some .tNat) "t") stP 100000 &&
  (fails (outSt (Ochr.popBody 1000 (some env0) (.succ .zero) (some .tNat) "t") stP 100000)).isEmpty

end Ochr.Meaning.Steps.CleanAtk.MC1
