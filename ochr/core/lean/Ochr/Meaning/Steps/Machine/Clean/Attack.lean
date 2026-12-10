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

/-! ## (i) `evalType`: FALSE as stated until main's D156 (docs/31 D326, D327); D156 is merged (mc2): REJECTED

The field asks: from a clean state, at a clean term, `evalType` returns a clean TYPE (no loan). At the exit of the
call `Pick(n, &a, &b)` in `E` (the state `eval`'s own postcondition produces: clean, the returned borrow `borrow_2 …` in
flight, not in Ω), `a`'s content is the call's fill `⌈…; *r := loan_2; c1⌉`, whose hole `loan_2` is DEAD (its borrow is
the value in flight, so `liveLoan` is false). Before D156 the type `Eq(Nat, a, 0)` evaluated there read `a` on a private
copy (the access ended only LIVE loans, `readPlace`'s D111 assertion looked only outside sealed programs) and returned
the dead hole. SINCE D156 (merged into the proof line by mc2, 2026-11-30): the erased access's exit finds the content's
loan list non-empty and rejects the evaluation with D156's internal error. The guards below were the counterexample;
each is flipped to "rejected by D156". -/

/-- The message of a failed run (`""` when it succeeds, is stuck or runs out of fuel). -/
def errOf {α : Type} (f : M α) (st : MState) : String :=
  match (runMachine f st 100000).1 with
  | .fail (.error m _) => m
  | _ => ""

/-- The run is rejected by one of main's D156 tests: since main's D175 (merged by mc11) the access's test runs in every position and names D175
in its message (the `.val` arm's message names both). -/
def byD156 {α : Type} (f : M α) (st : MState) : Bool :=
  ((errOf f st).splitOn "D156").length > 1 || ((errOf f st).splitOn "D175").length > 1

/-- The type `Eq(Nat, x_i, 0)`. -/
def tyA (i : Nat) : Term := .eq .nat (.place (.var i)) .zero

/-- At `st` (clean), `evalType` of `Eq(Nat, x_i, 0)` succeeds for some `i < 4` and returns a value that is not a clean
type. -/
def evalTypeUnclean (st : MState) : Bool :=
  (fails st).isEmpty && (List.range 4).any fun i =>
    isOk (Ochr.evalType 1000 (tyA i)) st 100000 &&
      !tyC st.absTy.size (outVal (Ochr.evalType 1000 (tyA i)) st 100000)

/-- The call's exit with `borrow_2` in flight and `loan_2` dead, as the check records it. -/
def exitOf (b : Surface.Block) : MState := ((recordedF b).find? fun (ex, fl, st) =>
  ex && (fl.any fun (v, _) => v matches .borrow 2 _) && !liveLoan st.env 2).get!.2.2

-- the counterexample is gone: at no recorded state does `evalType` return an unclean type
#guard (recordedF MC1Hole).all fun (_, _, st) => !evalTypeUnclean st
-- at the call's exit (clean; `a`, variable 0, holds the fill over the dead `loan_2`) the type is rejected by D156
#guard (fails (exitOf MC1Hole)).isEmpty && !liveLoan (exitOf MC1Hole).env 2 &&
  (exitOf MC1Hole).env.back!.binds.back!.val.hasLoan 2 &&
  byD156 (Ochr.evalType 1000 (tyA 0)) (exitOf MC1Hole)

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

/-! ## (i), the doors (docs/31 D327): where a value enters a type without `readPlace`; each REJECTED by D156 (mc2)

At the same state (`MC1Doors`' copy of the call's exit: `a` is variable 0 and holds the fill over the dead `loan_2`; `n` is
moved), `evalType` returned, before main's D156, a type holding the dead hole through three more doors, each bypassing
`readPlace`'s read: a Π-type's CAPTURE (`capture` reads `content p` after its own access), a BORROW in a type sealed
into a stuck call's program (`borrowPlace`'s content, embedded by [Close]), and an EMBEDDED value of the term (`.val`,
here a mark). And `eval`'s own field failed too: a constructor whose written parameter reads `a` returned the TYPE
`DP(⌈…loan_2…⌉)`. Since D156 (merged by mc2) every one of them is rejected by D156's internal error: the first three and
the constructor at `accessInside`'s erased exit, the embedded mark at `evalCore`'s `.val`. -/

/-- The clean state of `MC1Doors` at the call's exit (`a` holds the fill over the dead `loan_2`). -/
def doorSt : MState := exitOf MC1Doors

/-- `evalType t` at `doorSt` is rejected by D156 (before D156 it returned a value that is not a clean type). -/
def tyBad (t : Term) : Bool := byD156 (Ochr.evalType 1000 t) doorSt

#guard (fails doorSt).isEmpty && !liveLoan doorSt.env 2 && doorSt.env.back!.binds.back!.val.hasLoan 2
-- a Π-type capturing `a` (in its domain, in its codomain)
#guard tyBad (.pi [⟨"y"⟩] [.eq .nat (.place (.var 0)) .zero] .nat)
#guard tyBad (.pi [⟨"y"⟩] [.nat] (.eq .nat (.place (.var 1)) .zero))
-- a stuck call in a type, `&a` its argument: the program seals `a`'s content
#guard tyBad (.eq .nat (.call (.const "G") [.val (.abs 0), .borrow (.var 0)] false) .zero)
-- an embedded value holding a mark (no state needed: the term alone)
#guard tyBad (.eq .nat (.val (.gloan 7 .zero)) .zero)
-- an inductive type at a value parameter read from `a` (through `readPlace`)
#guard tyBad (.tind "DP" [.place (.var 0)])
-- `eval`'s field: a constructor with a written parameter reading `a` (evaluated erased) is rejected
#guard byD156 (Ochr.eval 1000 true (.ctor "DP" 0 ⟨"MkDP"⟩ [.place (.var 0)] [.zero])) doorSt
-- the controls: a type not reading `a` evaluates, clean
-- RECORD (main's D175, merged by mc11): the runtime read of `a` (the fill over the dead `loan_2`) RETURNED the fill, holding `loan_2`;
-- since D175 it is the access's test (`INTERNAL [Access]`), as the erased read always was
#guard byD156 (Ochr.eval 1000 true (.place (.var 0))) doorSt
#guard isOk (Ochr.evalType 1000 (.eq .nat .zero .zero)) doorSt 100000 &&
  tyC doorSt.absTy.size (outVal (Ochr.evalType 1000 (.eq .nat .zero .zero)) doorSt 100000)

/-! A RECORD door (docs/31 D327): a stuck match on `a` (in a type, or anywhere) generalised the fill, and the
generalisation record `neutrals` (asked to be a clean TYPE, as WF11 asks it loan-free) kept the dead hole; the copy's
exit keeps the records, so `evalType`'s END state was unclean, and `generalizeNeutral`'s field was FALSE at the fill.
Since D156 (merged by mc2) `generalizeNeutral` rejects a neutral holding a loan or a mark, in every mode. -/
#guard byD156 (Ochr.evalType 1000 (.eq .nat (.matchNat (.var 0) .zero (.succ .zero)) .zero)) doorSt
#guard byD156 (Ochr.generalizeNeutral 1000 (.var 0) doorSt.env.back!.binds.back!.val) doorSt
-- in a runtime position too (a record is a type's in every mode)
#guard byD156 (Ochr.eval 1000 true (.matchNat (.var 0) .zero (.succ .zero))) doorSt

-- `MachineClean.evalErased` (`EvalErasedFree`), FALSE until D156: an erased read of `a` returned the fill with its hole;
-- since D156 it is rejected
#guard byD156 (Ochr.eval 1000 true (.place (.var 0))) { doorSt with erasedDepth := 1 }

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
/-- The run stops at `mkEqM`'s D163 door (its INTERNAL `[Eq]` error). -/
def eqDoorAt {α : Type} (x : M α) (st : MState) : Bool :=
  match (runMachine x st 100000).1 with
  | .fail (.error m _) => m.startsWith "INTERNAL [Eq]"
  | _ => false

-- RECORD: before D163 (main 6d77d98ad) `endBorrow`, `accessInside` (at `stE`) and `MachineClean.dropValue` as first
-- stated (at `stD`, a clean value, no type) succeeded and left `Eq(Nat, &Nat, 0)`, a misplaced `&` (`!refsOk`); since
-- D163 (main 6eba343f5, merged by mc4) each stops at `mkEqM`'s door when the substitution rebuilds the equation
#guard eqDoorAt (Ochr.endBorrow 1000 1) stE && eqDoorAt (Ochr.accessInside 1000 (.var 1)) stE
#guard eqDoorAt (Ochr.dropValue 1000 (.borrow 1 (.tRef .tNat)) none) stD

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

-- (viii) a pure reader at a dependent field whose earlier field holds the dead fill. Before main's D156 the declared
-- type `Box(fill)` was not returned (the content `MkBox[0](0)` did not fit it) and the content's own type was, clean.
-- Since D156 (merged by mc2) the field's type is not computed at all: `depFieldType` evaluates `Box(n)` reading the
-- earlier field `n` in an erased position, and the access's exit rejects the fill's dead hole (D156)
def depSt0 : MState := (((recordedF MC1Dep).map (·.2.2)).filter fun st =>
  st.inds.any (·.name == "W") && (fails st).isEmpty).getLast!
def wVal : Value := .ind "W" 0 ⟨"MkW"⟩ [] [fillDead, .ind "Box" 0 ⟨"MkBox"⟩ [.zero] [.zero]]
def depSt : MState := { depSt0 with env := #[{ binds := #[bindOf "w" (.tInd "W" []) wVal] }] }
#guard (fails depSt).isEmpty && byD156 (Ochr.placeType? 1000 (.field ⟨"W", 0, 1, "b"⟩ (.var 0))) depSt &&
  byD156 (Ochr.placeType 1000 (.field ⟨"W", 0, 1, "b"⟩ (.var 0))) depSt

-- (iii) the conversion, at the dead-hole state: of two clean types; and of two Π-types clean as VALUES only (a capture
-- holds the dead hole: not clean types): before D156 both ended clean (the side condition was not shown necessary by
-- these); since D156 the first ends clean and the second is rejected (below). Since
-- D156 no evaluation returns such a Π-type (`tyBad` above), so it is built by hand: the Π-type evaluated where `a`
-- holds `0`, its capture replaced by the fill
/-- `a`'s content at `doorSt`: the fill over the dead `loan_2`. -/
def fillA : Value := doorSt.env.back!.binds.back!.val
/-- `doorSt` with `a` holding `0`. -/
def doorSt0 : MState := { doorSt with env := doorSt.env.modify (doorSt.env.size - 1) fun fr =>
  { fr with binds := fr.binds.modify (fr.binds.size - 1) fun b => { b with val := .zero } } }
/-- A Π-type value with its one capture replaced. -/
def withCap (c : Value) : Value → Value
  | .tPi _ t rd => .tPi [c] t rd
  | v => v
def piCap (k : Term) : Value :=
  withCap fillA (outVal (Ochr.evalType 1000 (.pi [⟨"y"⟩] [.eq .nat (.place (.var 0)) k] .nat)) doorSt0 100000)
def piA : Value := outVal (Ochr.evalType 1000 (.pi [⟨"y"⟩] [.nat] (.eq .nat (.place (.var 0)) .zero))) doorSt 100000
def piB : Value := outVal (Ochr.evalType 1000 (.pi [⟨"y"⟩] [.nat] (.eq .nat .zero (.place (.var 0))))) doorSt 100000
#guard (fails doorSt0).isEmpty && fillA.hasLoan 2 && (piCap .zero).hasLoan 2 && (piCap .zero matches .tPi [_] _ _)
-- since D156 the comparison of the two Π-types whose capture holds the dead hole is itself rejected (its domains are
-- evaluated reading the capture in an erased position)
-- (since F8's clause, mc5: a Π-type whose CAPTURE holds a loan is not clean; the comparison is still rejected by D156)
#guard !valC doorSt.absTy.size (piCap .zero) && !tyC doorSt.absTy.size (piCap .zero) &&
  byD156 (Ochr.conv 1000 (piCap .zero) (piCap (.succ .zero))) doorSt
#guard (piA matches .tPi ..) && tyC doorSt.absTy.size piA && isOk (Ochr.conv 1000 piA piB) doorSt 100000 &&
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

namespace Ochr.Meaning.Steps.CleanAtk.MC2

open Ochr Ochr.Meaning Ochr.Test
open Ochr.Meaning.Steps.CleanAtk (fails tyC valC absOk)
open Ochr.Meaning.Steps.CleanAtk.MC1 (bindOf byD156 errOf)
open Ochr.Meaning.Regress.GenNeutralContent (isOk outSt outVal)
open Ochr.Meaning.Steps.Form.Master (loanAtom)

/-! ## mc2 (docs/31 D333): the four "false until D156" fields against D156 AS LANDED

**`EvalErasedFree` was FALSE as stated even after D156**, twice over. D156's access test reads `Value.loans`, which does
not walk the declared types a closure or Π-type records for its captures (`rd`); "clean" (`ValClean`) did not exclude a
loan or a mark there (`rd` is not a `&`-sensitive position). At the hand-built state `P ↦ Π(y : Nat). Nat` capturing
`0` with the recorded type `lent_3 Nat`, clean in the old form, an erased read of `P` passes D156's test
(`Value.loans` is empty) and returns the mark. And the field asked no clean start at all. RESTATED: "clean" gains the
clause (no loan or mark in a recorded capture type: `Value.loanMisplaced`'s second half, `Value.rdAny`), and
`EvalErasedFree` asks the start clean (state, term, hint, as `MachineClean.eval` does). The checker records only stored
types there (`capture`: `bindTy?`), clean TYPES; main's D156 guards it on 19,433 recorded values. -/

/-- `Π(y : Nat). Nat`, capturing `0`, with the recorded capture type `T`. -/
def piRd (T : Value) : Value := .tPi [.zero] (.pi [⟨"y"⟩] [.nat] .nat) [(default, T)]
def stRd (T : Value) : MState := { env := #[{ binds := #[bindOf "P" (.sort 0) (piRd T)] }], nextLoan := 4 }

/-- "Clean" as it stood before D333: no loan or mark at a `&`-sensitive position only. -/
def valOld (n : Nat) (v : Value) : Bool :=
  absOk n v && !v.refMisplaced && !v.sensAny (·.anyAtom loanAtom)

-- the state was clean in the old form, and is not now (the new clause)
#guard valOld 0 (piRd (.gloan 3 .tNat)) && !valC 0 (piRd (.gloan 3 .tNat)) &&
  (fails (stRd (.gloan 3 .tNat))) == ["omega.vals"]
-- the erased read passes D156's test (the content's loan list is empty) and returns the mark
#guard (piRd (.gloan 3 .tNat)).loans.isEmpty &&
  isOk (Ochr.eval 1000 true (.place (.var 0))) { stRd (.gloan 3 .tNat) with erasedDepth := 1 } 100000 &&
  (outVal (Ochr.eval 1000 true (.place (.var 0))) { stRd (.gloan 3 .tNat) with erasedDepth := 1 } 100000).1.anyAtom
    loanAtom
-- the control: with the recorded type `Nat` the state is clean and the erased read returns no loan atom
#guard (fails (stRd .tNat)).isEmpty &&
  isOk (Ochr.eval 1000 true (.place (.var 0))) { stRd .tNat with erasedDepth := 1 } 100000 &&
  !(outVal (Ochr.eval 1000 true (.place (.var 0))) { stRd .tNat with erasedDepth := 1 } 100000).1.anyAtom loanAtom

/-! **`generalizeNeutral` was FALSE as stated for any value** (its field asked nothing of `v`): at a clean state, the value
`σ1000` (an unknown above the counter) is recorded in `neutrals`, which asks a clean TYPE. RESTATED: `v` is asked
clean (`ValClean`); its callers pass a place's content (`StClean.content`, PROVED) or a value found in the goal. -/
def stN : MState := { env := #[{ binds := #[bindOf "x" .tNat .zero] }] }
#guard (fails stN).isEmpty && isOk (Ochr.generalizeNeutral 1000 (.var 0) (.abs 1000)) stN 100000 &&
  (fails (outSt (Ochr.generalizeNeutral 1000 (.var 0) (.abs 1000)) stN 100000)).contains "neutrals"
-- the control: a clean value (a sealed program naming no unknown) leaves the state clean
#guard isOk (Ochr.generalizeNeutral 1000 (.var 0) (.sealed (.succ .zero))) stN 100000 &&
  (fails (outSt (Ochr.generalizeNeutral 1000 (.var 0) (.sealed (.succ .zero))) stN 100000)).isEmpty

end Ochr.Meaning.Steps.CleanAtk.MC2

open Ochr.Test in
#guard_msgs (drop warning) in
ochr MC2Doors {
  def Pick (n : Nat) (x : &Nat) (y : &Nat) : &Nat := match n { Z => x, S _ => y }
  def H (n : Nat) (e : Eq(Nat, n, 0)) : Nat := 0
  inductive DP (n : Nat) := MkDP(z : Nat)
  inductive Box (n : Nat) := MkBox(c : Nat)
  inductive W := MkW(n : Nat, b : Box(n))
  def E (n : Nat) (b : Nat) : Unit := (let a = 0; let q = Pick(n, &a, &b); ())
}

namespace Ochr.Meaning.Steps.CleanAtk.MC2Atk

open Ochr Ochr.Meaning Ochr.Test
open Ochr.Meaning.Steps.CleanAtk (fails tyC valC)
open Ochr.Meaning.Steps.CleanAtk.MC1 (recordedF bindOf byD156 errOf exitOf)
open Ochr.Meaning.Steps.TabInvAtk (recorded block)
open Ochr.Meaning.Regress.GenNeutralContent (isOk outSt outVal)

/-! ## mc2, task 3 (docs/31 D334): the fields not attacked before, each at a clean state chosen to break it

The door state again (`MC2Doors`, the call's exit: `a`, variable 0, and `b`, variable 1, hold fills over the dead
`loan_2`, the borrow `borrow_2 …` in flight), with a function `H` whose second domain reads the first argument, two
inductives with a parameter, and a dependent constructor `MkW(n : Nat, b : Box(n))`. -/

def st2 : MState := exitOf MC2Doors
def fillA : Value := st2.env.back!.binds.back!.val
/-- The value in flight at the call's exit, with its type. -/
def flight : Value × Option Value := (((recordedF MC2Doors).find? fun (ex, fl, st) =>
  ex && (fl.any fun (v, _) => v matches .borrow 2 _) && !liveLoan st.env 2).get!.2.1).get!
def dOf (n : String) : IndDecl := (st2.inds.find? (·.name == n)).get!
/-- A run that succeeds ends clean, at the erased flag it started from (the anchor's `erased` field, mc2's step (a)),
and its result meets `R`. -/
def okC {α : Type} [Inhabited α] (f : M α) (st : MState) (R : α → MState → Bool := fun _ _ => true) : Bool :=
  !isOk f st 100000 || ((fails (outSt f st 100000)).isEmpty &&
    (outSt f st 100000).erasedDepth == st.erasedDepth && R (outVal f st 100000) (outSt f st 100000))
/-- … and it succeeds. -/
def runsC {α : Type} [Inhabited α] (f : M α) (st : MState) (R : α → MState → Bool := fun _ _ => true) : Bool :=
  isOk f st 100000 && okC f st R

#guard (fails st2).isEmpty && fillA.hasLoan 2 && !liveLoan st2.env 2 && flight.1 matches .borrow 2 _

/-! **`refine` and `etaInPlace`: FALSE as stated** (any `σ`): at the clean `st2` (two typed unknowns), `σ1000` is recorded
in `refs` (and `etaRefs`), which ask `σ` below the counter. RESTATED: `σ < A.absTy.size` (callers refine the
scrutinee's unknown, a place's content in a clean state: `StClean.absContent`). Control: `σ0` refined to `0`, clean. -/
#guard isOk (Ochr.refine 1000 1000 .tNat) st2 100000 && (fails (outSt (Ochr.refine 1000 1000 .tNat) st2 100000)) == ["refs"]
#guard isOk (Ochr.etaInPlace 1000 1000 (dOf "DP") [.zero]) st2 100000 &&
  (fails (outSt (Ochr.etaInPlace 1000 1000 (dOf "DP") [.zero]) st2 100000)) == ["refs", "etaRefs"]
#guard runsC (Ochr.refine 1000 0 .zero) st2

/-! **`scrutType`**: at a dependent field whose earlier field holds the fill, the place's type reads it erased: REJECTED
by D156; at every place of every clean recorded state (sweep below) the parameters are clean types. -/
def wVal : Value := .ind "W" 0 ⟨"MkW"⟩ [] [fillA, .ind "Box" 0 ⟨"MkBox"⟩ [.zero] [.zero]]
def stW : MState := { st2 with env := st2.env.push { binds := #[bindOf "w" (.tInd "W" []) wVal] } }
#guard (fails stW).isEmpty && byD156 (Ochr.scrutType 1000 (.field ⟨"W", 0, 1, "b"⟩ (.var 0)) "Box") stW

/-! **`ctorRefinement`**: at a parameter and at a dependent constructor (fresh unknowns typed from the earlier ones): a
clean type, not a borrow type, the state clean (the counter aligned). STANDING. -/
#guard runsC (Ochr.ctorRefinement 1000 (dOf "DP") [.zero] 0) st2 fun r s => tyC s.absTy.size r && !r.isRefV
#guard runsC (Ochr.ctorRefinement 1000 (dOf "W") [] 0) st2 fun r s => tyC s.absTy.size r && !r.isRefV

/-! **`argHint`**: `H`'s second domain `Eq(Nat, n, 0)` with `n` bound to the fill (a clean argument VALUE): REJECTED by
D156 (the domain reads `n` erased); before D156 it returned the type holding the dead hole. At `0`: a clean type. -/
#guard byD156 (Ochr.argHint 1000 (.gfn "H") none #[fillA]) st2
#guard runsC (Ochr.argHint 1000 (.gfn "H") none #[.zero]) st2 fun r s => r.all (tyC s.absTy.size)

/-! **`dropValue`** (after D329's third clause): the borrow in flight dropped: [End] puts its content into the fills'
holes (inside sealed programs, not at a sensitive position): clean. STANDING. -/
#guard runsC (Ochr.dropValue 1000 flight.1 flight.2) st2

/-! **`checkTail`, `bodyReturns`, `exitWorld`, `joinCont`**: the fill read at the tail; returned with `a` lent; a world
left after a fresh unknown and a refinement (the counter aligned, the records restored); a join's continuation built and
run. STANDING. -/
-- RECORD (main's D175, merged by mc11): `checkTail` of the fill (its hole dead at `st2`) RAN, returning the fill; since D175 the
-- read at the tail meets the access's test
#guard byD156 (Ochr.checkTail 1000 (.place (.var 0)) (fun _ _ => pure ())) st2
#guard runsC (Ochr.bodyReturns 1000 "t" fillA .tNat [.var 0] "lw") st2
def stA : MState := outSt (do let σ ← Ochr.freshAbsR 1000 .tNat; Ochr.refine 1000 σ .zero) st2 100000
#guard (fails stA).isEmpty && stA.refs.length == st2.refs.length + 1 &&
  runsC (Ochr.exitWorld ⟨st2⟩) stA fun _ s => s.absTy.size == stA.absTy.size && s.refs == st2.refs
#guard runsC (do let kc ← Ochr.joinCont 1000 (.matchNat (.var 0) .zero .zero) (fun _ _ => pure ()); kc .zero .tNat) st2

/-! **The sweep**: at every clean recorded state of `MC2Doors`, `Drops`, `StaticEnds`, `HoleSites` (5,369 states), at
every place `x_i`, `*x_i`, `x_i.0` of the top frame: `accessPath`, `accessNeutralHead`, `natScrutinee`, `scrutType`
(parameters clean types), `abstractMatchCheck`; and at the state: `dropTopBind`, `popTemp` (a clean value), `getFlags`,
`setFlags`, `trace`, `pushTemp` and `wholeReturned` of each binding's value. Every successful run ends clean (68,311
successful runs of the four place functions, measured when written). STANDING. -/
def places (st : MState) : List Place :=
  (List.range (st.env.back!.binds.size)).flatMap fun i => [Place.var i, .deref (.var i), .proj 0 (.var i)]
def sweepSt (st : MState) : Bool := (places st).all (fun p =>
  okC (Ochr.accessPath 1000 p) st && okC (Ochr.accessNeutralHead 1000 p) st && okC (Ochr.natScrutinee 1000 p) st &&
  okC (Ochr.scrutType 1000 p "") st (fun r s => r.2.all (tyC s.absTy.size)) &&
  okC (Ochr.abstractMatchCheck p "DP") st) &&
  okC (Ochr.dropTopBind 1000) st && okC Ochr.popTemp st (fun v s => valC s.absTy.size v) &&
  okC Ochr.getFlags st && okC (Ochr.setFlags (true, true)) st && okC (Ochr.trace fun _ => "x") st &&
  (st.env.back!.binds.toList.all fun b => okC (Ochr.pushTemp b.val none "t") st && okC (Ochr.wholeReturned b.val) st)
def cleanSts (sts : List MState) : List MState := sts.filter fun st => (fails st).isEmpty && st.env.size > 0
#guard (cleanSts ((recordedF MC2Doors).map (·.2.2))).all sweepSt
#guard ["Drops", "StaticEnds", "HoleSites"].all fun n => (cleanSts (recorded (block n))).all sweepSt
-- the anchor's erased field, attacked with the flag raised: every evaluation and type evaluation of `Eq(Nat, x_i, 0)`
-- and of `x_i` at every clean recorded state of `MC2Doors`, erased, ends at the flag it started from
#guard (cleanSts ((recordedF MC2Doors).map (·.2.2))).all fun st =>
  let s := { st with erasedDepth := st.erasedDepth + 1 }
  (List.range (st.env.back!.binds.size)).all fun i =>
    okC (Ochr.eval 1000 true (.place (.var i))) s && okC (Ochr.evalType 1000 (.eq .nat (.place (.var i)) .zero)) s &&
      okC (Ochr.eval 1000 true (.eq .nat (.place (.var i)) .zero)) st

end Ochr.Meaning.Steps.CleanAtk.MC2Atk

namespace Ochr.Meaning.Steps.CleanAtk.MC2Leaves

open Ochr Ochr.Meaning Ochr.Test
open Ochr.Meaning.Steps.CleanAtk (fails tyC valC)
open Ochr.Meaning.Steps.CleanAtk.MC1 (recordedF bindOf byD156 errOf)
open Ochr.Meaning.Steps.CleanAtk.MC2Atk (okC cleanSts)
open Ochr.Meaning.Steps.TabInvAtk (recorded block)
open Ochr.Meaning.Regress.GenNeutralContent (isOk outSt outVal)

/-! ## mc2, the plan's step (d): the riskiest leaves attacked before any is proved (docs/31 D336)

**`substV` (and `mapState`, `nfSealed` inside it)**: a substitution into a sealed program re-runs it (`nfSealed`), so a
fill whose program, once its hole is filled, builds a TYPE over the hole's content could put the content's loan or mark
into a type. The program `⌈let c = loan_2; Eq(Nat, c, 0)⌉` (clean: the loan sits in a `let`, not at a sensitive position)
with its hole filled by a dead mark `lent_7 0`: REJECTED by D156 (the re-run evaluates the `Eq` erased, reading `c`); by
a bare loan: stays sealed, clean; by `1`: `False`, clean. In a state: dropping the borrow in flight whose content is the
dead mark (its [End] fills the hole): REJECTED by D156. STANDING. -/
def prog : Term := .letIn ⟨"c"⟩ (.val (.loan 2)) (.eq .nat (.place (.var 0)) .zero)
#guard valC 0 (.sealed prog) && byD156 (Ochr.substV 1000 (.loan 2) (.gloan 7 .zero) (.sealed prog)) {}
#guard isOk (Ochr.substV 1000 (.loan 2) (.loan 9) (.sealed prog)) {} 100000 &&
  valC 0 (outVal (Ochr.substV 1000 (.loan 2) (.loan 9) (.sealed prog)) {} 100000)
#guard isOk (Ochr.substV 1000 (.loan 2) (.succ .zero) (.sealed prog)) {} 100000 &&
  tyC 0 (outVal (Ochr.substV 1000 (.loan 2) (.succ .zero) (.sealed prog)) {} 100000)
def stF : MState :=
  { env := #[{ binds := #[bindOf "f" .tNat (.sealed prog)], temps := #[.borrow 2 (.gloan 7 .zero)] }], nextLoan := 8 }
#guard (fails stF).isEmpty && byD156 (Ochr.dropValue 1000 (.borrow 2 (.gloan 7 .zero)) none) stF

/-! **[End] (`endBorrow`: `substEnv` of a loan by the borrow's content, through `mapState` and `substV`)** at every borrow
in Ω of every clean recorded state of `Drops`, `StaticEnds`, `HoleSites` (4,000 successful [End]s when written): the
end state is clean, at the flag it started from. STANDING. -/
def borrowsOf (st : MState) : List Nat :=
  (st.env.toList.flatMap fun fr => fr.binds.toList.map (·.val) ++ fr.temps.toList).filterMap fun v => match v with
    | .borrow l _ => some l
    | _ => none
#guard ["Drops", "StaticEnds", "HoleSites"].all fun n =>
  (cleanSts (recorded (block n))).all fun st => (borrowsOf st).all fun l => okC (Ochr.endBorrow 1000 l) st

/-! **`lendV`** (a mark `lent_ℓ` is a loan atom: it must never land at a sensitive position or in a recorded type): every
op (`mark`, `ended` to a borrow and to none, `into`) at every label every binding's value of every clean recorded state
of the three blocks holds: the result is clean. `lendV` rewrites loan and mark atoms in place, enters constructor values'
FIELDS (not parameters), captured values (not recorded types), sealed programs' text (not a `fix`'s domains, an
ascription's type, a constructor's parameters). STANDING. -/
def labels (v : Value) : List Nat := (v.loans ++ (match v with | .borrow l _ => [l] | _ => [])).eraseDups
#guard ["Drops", "StaticEnds", "HoleSites"].all fun n =>
  (cleanSts (recorded (block n))).all fun st => (st.env.toList.flatMap (·.binds.toList)).all fun b =>
    (labels b.val).all fun l => [LendOp.mark l 99, .ended l [98], .ended l [], .into l 97].all fun op =>
      !isOk (Ochr.lendV 1000 op b.val) st 100000 || valC st.absTy.size (outVal (Ochr.lendV 1000 op b.val) st 100000)

/-! **`renormV` (`renormAll`: every sealed program of the state re-run after a refinement, `canonNeutral`)**: at every
clean recorded state of `CaseSplits` and `Splitting` (1,744 states, 907 holding a generalisation record), refining each
typed unknown of type `Nat` to `0` (`refine`: the substitution, then `renormAll` when a generalisation record names it;
2,327 refinements, all successful) and `renormAll` alone: the end state is clean, at its flag. STANDING. -/
def natUnknowns (st : MState) : List Nat := (List.range st.absTy.size).filter fun σ => st.absTy[σ]! == .tNat
#guard ["CaseSplits", "Splitting"].all fun n =>
  (cleanSts (recorded (block n))).all fun st =>
    okC (Ochr.renormAll 1000) st && (natUnknowns st).all fun σ => okC (Ochr.refine 1000 σ .zero) st

end Ochr.Meaning.Steps.CleanAtk.MC2Leaves

/-! ## mc3: a borrow type reaching a `&`-sensitive position after a substitution (2026-12-05; FINDING)

**(F1) A re-run.** A clean state may hold, at a `&`-sensitive position, a sealed program whose RE-RUN computes a borrow
type: `T0 = &⌈let x = σ0; match x { Z => &Nat, S _ => Nat }⌉` is a clean TYPE (the sealed program is not itself a
borrow type, and holds no loan). Refining `σ0 := 0` (`substEnv … true` with a clean replacement that is not a borrow type,
as `MachineClean.substEnv` and `.refine` ask) re-runs it (`substV` → `nfSealed`) and leaves `&(&Nat)`: a misplaced `&`.
Unreachable by accepted programs only because of D48 (2), a SYNTACTIC check (`checkDef`: `&` only at the top of a
declared type, never produced by computation), which "clean" does not carry.

**(F2) A record read.** `StClean` asks a refinement record `(σ, r) ∈ refs` a clean type, not "not a borrow type" (which
`refine`'s precondition gives every record the checker writes). At a clean state whose `neutrals` names a sealed program
`σ0` and whose `refs` has `σ0 := &Nat`, `renormAll` (through `canonNeutral`) puts `&Nat` under `Box(·)`. -/

namespace Ochr.Meaning.Steps.CleanAtk.MC3

open Ochr Ochr.Meaning Ochr.Test
open Ochr.Meaning.Steps.CleanAtk (fails tyC)
open Ochr.Meaning.Regress.GenNeutralContent (isOk outSt outVal)

/-- `⌈let x = σ0; match x { Z => &Nat, S _ => Nat }⌉` -/
def sp : Value := .sealed (.letIn ⟨"x"⟩ (.val (.abs 0)) (.matchNat (.var 0) (.ref .nat) .nat))
def T0 : Value := .tRef sp
def st0 : MState := { absTy := #[.tNat], nextAbs := 1 }
def b1 : Binding := { hint := ⟨"y"⟩, ty := some T0, val := .unit }
def f1 : Frame := { binds := #[b1] }
/-- σ0 : Nat, one binding `y : &⌈…⌉`. Clean. -/
def st1 : MState := { st0 with env := #[f1] }

/-- The error a run of `x` from `st` ends with, if it fails (as `Ochr.Units.errAt` on main). -/
def errOf {α : Type} (x : M α) (st : MState) : Option String :=
  match (runMachine x st 100000).1 with
  | .fail (.error m _) => some m
  | _ => none

/-- The run fails with an INTERNAL error of D163's door `tag` (`"[Seal]"`, `"[Eq]"`, `"[Param]"`). -/
def internalAt {α : Type} (tag : String) (x : M α) (st : MState) : Bool :=
  ((errOf x st).map (·.startsWith s!"INTERNAL {tag}")) == some true

/-! RECORD of the checker BEFORE D163 (main 6d77d98ad and earlier; spine efdc42140): at these states `substV σ0 := 0`
returned `&(&Nat)` (`refMisplaced`), and `substEnv … true` and `refine` succeeded leaving `fails … == ["bind.ty"]`
(F1: `MachineClean.substEnv`, `.refine` false). SINCE D163 (main 6eba343f5, merged into the proof line by mc4) each run
is `nfSealed`'s INTERNAL `[Seal]` error; the same states are pinned on main in `Examples/Units.lean`, section D163. -/
-- (F1) `T0` is a clean type; `substV σ0 := 0`, `substEnv … true` and `refine` now stop at the re-run's door
#guard tyC 1 T0 && !T0.refMisplaced && internalAt "[Seal]" (Ochr.substV 100 (.abs 0) .zero T0) st0
#guard fails st1 == [] && internalAt "[Seal]" (Ochr.substEnv 100 (.abs 0) .zero true) st1
#guard internalAt "[Seal]" (Ochr.refine 100 0 .zero) st1

/-- `⌈let x = σ1; match x { Z => Nat, S _ => Nat }⌉`, stuck on σ1, recorded as σ0, σ0 refined to `&Nat`. -/
def sq : Value := .sealed (.letIn ⟨"x"⟩ (.val (.abs 1)) (.matchNat (.var 0) .nat .nat))
def b2 : Binding := { hint := ⟨"y"⟩, ty := some (.tInd "Box" [sq]), val := .unit }
def f2 : Frame := { binds := #[b2] }
def st2a : MState := { absTy := #[.tNat, .tNat], nextAbs := 2, absDecl := #[.other, .other] }
def st2b : MState := { st2a with env := #[f2] }
def st2c : MState := { st2b with neutrals := [(sq, 0)] }
def st2 : MState := { st2c with refs := [(0, .tRef .tNat)] }

-- (F2) `renormAll` (a block function, no precondition) from a clean state ends at `y : Box(&Nat)`
#guard fails st2 == [] && isOk (Ochr.renormAll 100) st2 100000 &&
  fails (outSt (Ochr.renormAll 100) st2 100000) == ["bind.ty"]

end Ochr.Meaning.Steps.CleanAtk.MC3

/-! ## mc3: more `&`-sensitive doors with no test (2026-12-06; FINDING F3 to F5)

The same family as (F1): a borrow type lands at a `&`-sensitive position, through a door the checker does not test,
from a clean state and a clean term; accepted programs never reach it only because of D48 (2)'s syntactic check.
**(F3)** `mkEqM` (every `Eq` the checker builds): `eval` of `Eq(Type, &Nat, Nat)` from the EMPTY state, typed or not,
returns `Eq(Type, &Nat, Nat)`; so does `Eq(Type, x, Nat)` at a binding `x` holding the value `&Nat`. `MachineClean.eval`
FALSE as stated. **(F4)** `ctorRefinement` at parameters `[&Nat]` (clean TYPES, its precondition) returns `MkB` recording
`&Nat`: its postcondition `TyClean r` FALSE. **(F5)** untyped `D(&Nat)` (`evalTInd`: `noBorrowParam` only when typed) and
untyped `MkB` with the given parameter `&Nat`: `MachineClean.eval` FALSE again (typed: rejected). -/

namespace Ochr.Meaning.Steps.CleanAtk.MC3

open Ochr Ochr.Meaning Ochr.Test
open Ochr.Meaning.Steps.CleanAtk (fails tyC)
open Ochr.Meaning.Regress.GenNeutralContent (isOk outSt outVal)

/-- `B (A : Type)` with one constructor `MkB` and no field. -/
def dB : IndDecl := { name := "B", params := [(⟨"A"⟩, .sort 1)], ctors := [("MkB", [])] }
def stB : MState := { inds := [dB] }
def bx : Binding := { hint := ⟨"x"⟩, ty := some (.sort 1), val := .tRef .tNat }
def fx : Frame := { binds := #[bx] }
/-- One binding `x : Type` holding the value `&Nat`. Clean. -/
def stx : MState := { env := #[fx] }

/-- The value of `eval` (typed or not), if the run succeeds. -/
def evOut (typed : Bool) (t : Term) (st : MState) : Option Value :=
  if isOk (Ochr.eval 100 typed t none none) st 100000 then some (outVal (Ochr.eval 100 typed t none none) st 100000).1
  else none

/-! RECORD of the checker BEFORE D163 (main 6d77d98ad): (F3) both equations below were returned as built
(`refMisplaced`), typed and untyped; (F5) untyped `B(&Nat)` and `MkB[&Nat]` were built (typed: `noBorrowParam`).
SINCE D163 (main 6eba343f5) each is an INTERNAL error at `mkEqM`'s last line (`[Eq]`) or `evalParams` (`[Param]`), in
every run; pinned on main in `Examples/Units.lean`, section D163. -/
-- (F3) `Eq(Type, &Nat, Nat)` from the empty state, typed and untyped; `Eq(Type, x, Nat)` at `stx`
#guard [true, false].all fun ty =>
  internalAt "[Eq]" (do let (v, _) ← Ochr.eval 100 ty (.eq (.sort 1) (.ref .nat) .nat) none none; pure v) {} &&
  internalAt "[Eq]" (do let (v, _) ← Ochr.eval 100 ty (.eq (.sort 1) (.place (.var 0)) .nat) none none; pure v) stx
#guard fails stx == []
-- (F4) `ctorRefinement` at the clean type `&Nat` as a parameter
#guard tyC 0 (.tRef .tNat) && isOk (Ochr.ctorRefinement 100 dB [.tRef .tNat] 0) {} 100000 &&
  (outVal (Ochr.ctorRefinement 100 dB [.tRef .tNat] 0) {} 100000).refMisplaced
-- (F5) `B(&Nat)` and `MkB` at the given parameter `&Nat`, untyped and typed: the parameters' door
#guard fails stB == [] && [true, false].all fun ty =>
  internalAt "[Param]" (Ochr.eval 100 ty (.tind "B" [.ref .nat]) none none) stB &&
  internalAt "[Param]" (Ochr.eval 100 ty (.ctor "B" 0 ⟨"MkB"⟩ [.ref .nat] []) none none) stB

/-! (ii)'s probe (RULING-mc3-2): a sealed program's run that tries to return a borrow of its own local is rejected at the
drop of the local (`[Drop] x dies while a value in flight borrows it`), and one that reads the local back returns it
loan-free: the evidence that "an empty-state run of a hole-free text returns no loan" is true where runs go. -/

def nfOut (t : Term) : Option Value :=
  let st : MState := { absTy := #[.tNat], nextAbs := 1, absDecl := #[.other] }
  if isOk (Ochr.nfSealed 100 t) st 100000 then some (outVal (Ochr.nfSealed 100 t) st 100000) else none

#guard nfOut (.letIn ⟨"x"⟩ .zero (.borrow (.var 0))) == none
#guard nfOut (.letIn ⟨"x"⟩ .zero (.letIn ⟨"r"⟩ (.borrow (.var 0)) (.succ (.place (.var 0))))) == none
#guard (nfOut (.letIn ⟨"x"⟩ .zero (.letIn ⟨"r"⟩ (.borrow (.var 0)) (.place (.var 1))))).map
  (·.anyAtom fun | .loan _ | .gloan _ _ => true | _ => false) == some false

end Ochr.Meaning.Steps.CleanAtk.MC3


/-! ## mc4: the inferred parameters of an unchecked constructor (2026-12-06; FINDING F6)

D163 tests a constructor's GIVEN parameters (`evalParams`) in every run, and its INFERRED ones only in a checked run
(`noBorrowParam`, `evalCtor`'s typed tail). An UNCHECKED run with no parameter written solves them from the fields'
computed types (`unifyParams` over `inferFrom FT`) or the hint, and records them in the value (D88). A field's computed
type is a clean TYPE, which may be a borrow type at its top (`x : &Nat`), so the parameter solved from a field typed by the
bare parameter is `&Nat`, at a `&`-sensitive position: `MachineClean.eval` FALSE as stated, from a clean state, at a clean
term (the checker agent's raised position, D163 "Raised and not changed"). Typed: rejected (`noBorrowParam`). -/

namespace Ochr.Meaning.Steps.CleanAtk.MC4

open Ochr Ochr.Meaning Ochr.Test
open Ochr.Meaning.Steps.CleanAtk (fails)
open Ochr.Meaning.Steps.CleanAtk.MC1 (bindOf)
open Ochr.Meaning.Steps.CleanAtk.MC3 (internalAt)

/-- `Box (A : Type) := MkBox(a : A)`. -/
def boxD : IndDecl := { name := "Box", params := [(⟨"A"⟩, .sort 1)], ctors := [("MkBox", [("a", .place (.var 0))])] }
/-- `n ↦ loan_1` (`Nat`), `x ↦ borrow_1 0` (`&Nat`): clean. -/
def stI : MState :=
  { inds := [boxD], env := #[{ binds := #[bindOf "n" .tNat (.loan 1), bindOf "x" (.tRef .tNat) (.borrow 1 .zero)] }],
    nextLoan := 2 }
def mkBoxX (typed : Bool) : M (Value × Option Value) :=
  Ochr.eval 100 typed (.ctor "Box" 0 ⟨"MkBox"⟩ [] [.place (.var 0)]) none none

/-! RECORD of the checker BEFORE D164 (main 6eba343f5 to 9e0791507; spine efb7dbc97): untyped `MkBox(x)` returned
`MkBox(borrow_1 0)` recording the inferred parameter `&Nat` (a misplaced `&`, `refMisplaced`). SINCE D164 (main
51bc56e0e, merged by mc5) it is an INTERNAL error at `evalCtor`'s unchecked tail (`[Ctor]`); pinned on main in
`Examples/Units.lean`, section D164. Typed: `noBorrowParam`, unchanged. -/
-- (F6) untyped `MkBox(x)`: the door's internal error; typed: `noBorrowParam`
#guard fails stI == [] && internalAt "[Ctor]" (mkBoxX false) stI &&
  (match (runMachine (mkBoxX true) stI 100000).1 with
   | .fail (.error m _) => m.startsWith "Box at &Nat: no borrows inside data" | _ => false)

end Ochr.Meaning.Steps.CleanAtk.MC4

/-! (F6, the same position elsewhere, RULING-mc4-1) The only other place the checker SOLVES parameters rather than
evaluating given ones is `indValType?` (Machine.lean:2134, reached from `valType?` at a constructor value that recorded
no parameters, D89): it solves them from the fields' VALUE types, and a field may hold a borrow, so `valType?` of the
clean value `MkBox(borrow_1 0)` (no parameters recorded) returns `Box(&Nat)`. A data TYPE's parameters are never solved
(`evalTInd` evaluates the written ones through `evalParams`, tested by D163). -/

namespace Ochr.Meaning.Steps.CleanAtk.MC4

open Ochr Ochr.Meaning Ochr.Test
open Ochr.Meaning.Steps.CleanAtk.MC3 (internalAt)

/-! RECORD of the checker BEFORE D164 (main 6eba343f5 to 9e0791507; spine efb7dbc97): `valType?` of the clean value
`MkBox(borrow_1 0)` (no parameters recorded) returned `Box(&Nat)` (`refMisplaced`). SINCE D164 (main 51bc56e0e, merged
by mc5) it is an INTERNAL error at `indValType?`'s last line (`[Val-type]`). -/
#guard !(Value.ind "Box" 0 ⟨"MkBox"⟩ [] [.borrow 1 .zero]).refMisplaced &&
  internalAt "[Val-type]" (Ochr.valType? 100 (.ind "Box" 0 ⟨"MkBox"⟩ [] [.borrow 1 .zero])) stI

end Ochr.Meaning.Steps.CleanAtk.MC4


/-! ## mc5: a borrow type built over a borrow type (2026-12-07; FINDING F7)

"&&T is outside the core" (WF8, D48 (2)) is tested where a borrow is MADE: `borrowPlace` refuses a place whose content
is a borrow VALUE at its top (`[Borrow] a borrow of a borrow`), and a checked `&p` refuses a borrow-TYPED place (the
user's error). Two lines BUILD a borrow type over a computed type with no test: `valType?`'s borrow arm
(`(← valType? fuel' w).map .tRef`: a borrow's content whose type is a borrow type, e.g. a borrow of a borrow, or a borrow
of an unknown of a borrow type) and the unchecked `&p` (`T.map .tRef` with `T := placeType? p`, the place's stored type).
A clean term or state reaches each, and `MachineClean.eval`'s returned type is then `&(&Nat)`, not a clean TYPE
(`refMisplaced`): FALSE as stated. `eval` reaches the first through an embedded value's type (typed or not, where a type
is wanted). -/

namespace Ochr.Meaning.Steps.CleanAtk.MC5

open Ochr Ochr.Meaning Ochr.Test
open Ochr.Meaning.Steps.CleanAtk (fails tyC)
open Ochr.Meaning.Steps.CleanAtk.MC1 (bindOf)
open Ochr.Meaning.Steps.CleanAtk.MC3 (internalAt)

/-- The returned type of a successful run, and whether it is a clean TYPE at the state it ends in. -/
def tyOut (x : M (Value × Option Value)) (st : MState) : Option (Option Value × Bool) :=
  match (runMachine x st 100000).1 with
  | .ok (_, T) s => some (T, T.all (tyC s.absTy.size))
  | _ => none

/-- The empty state, a type wanted. Clean. -/
def st0 : MState := { wantTy := true }
/-- `x ↦ σ0`, `x : &Nat`, `σ0 : &Nat` (an unknown of a borrow type, as a generic body's parameter `r : &X`). Clean. -/
def st2 : MState :=
  { env := #[{ binds := #[bindOf "x" (.tRef .tNat) (.abs 0)] }], absTy := #[.tRef .tNat], nextAbs := 1,
    absDecl := #[.other], wantTy := true }

/-! RECORD of the checker BEFORE D166 (main 51bc56e0e to 510a91b9a's parent; spine 656377933): (F7a) `eval` of the
clean embedded value `borrow_2 (borrow_1 0)`, typed and untyped, returned the type `&(&Nat)`; (F7b) the unchecked `&x`
at `st2` returned `borrow_0 σ0 : &(&Nat)`; (F7c) `valType?` of `borrow_1 σ0` at `st2` returned `&(&Nat)`. SINCE D166
(main cc3b8d5c3, merged by mc5) each is an INTERNAL error of the borrow type's one constructor `refTy` (`[Ref-type]`);
the checked `&x` still fails with the user's error. -/
-- (F7a)
#guard fails st0 == [] && [true, false].all fun ty =>
  internalAt "[Ref-type]" (Ochr.eval 100 ty (.val (.borrow 2 (.borrow 1 .zero))) none none) st0
-- (F7b)
#guard fails st2 == [] && internalAt "[Ref-type]" (Ochr.eval 100 false (.borrow (.var 0)) none none) st2 &&
  tyOut (Ochr.eval 100 true (.borrow (.var 0)) none none) st2 == none &&
  !internalAt "[Ref-type]" (Ochr.eval 100 true (.borrow (.var 0)) none none) st2
-- (F7c)
#guard internalAt "[Ref-type]" (Ochr.valType? 100 (.borrow 1 (.abs 0))) st2

/-! (F8, mc5, 2026-12-07) A closure's TYPE is built from its captures: `valType?`'s closure arm returns
`.tPi cs (.pi hs ds c) rd` with the closure's own captures `cs`. "Clean" (`ValClean`) does not ask a closure's captures to
be loan-free (they are not a `&`-sensitive position, and D333's clause covers only the recorded types `rd`), so the clean
value `clo [loan_1] (fix f (x : Nat) : Nat := x) []` has the type `Π(x : Nat). Nat where κ1 = loan_1`, which holds a loan:
not a clean TYPE (`TyClean` asks no loan). `MachineClean.eval` is FALSE as stated: from the empty state, at the clean term
`.val` of that closure, typed and untyped, a type is returned holding a loan. -/
def clL : Value := .clo [.loan 1] (.fix ⟨"f"⟩ [⟨"x"⟩] [.nat] .nat none (.place (.var 0))) []
-- RECORD before F8's clause (mc5, side branch spine-mc5-f8): `clL` was clean and the guard below held with `valC 0 clL`;
-- since the clause `clL` is NOT clean (a loan in a closure's capture), so F8's state is excluded by "clean"
-- RECORD (main's D175, merged by mc11): `.val clL` (typed and untyped) RETURNED the closure with its Π-type holding `loan_1`; since
-- D175 the embedded value's test refuses it (`INTERNAL [Val]`, every position)
#guard !Ochr.Meaning.Steps.CleanAtk.valC 0 clL && fails st0 == [] && [true, false].all fun ty =>
  internalAt "[Val]" (Ochr.eval 100 ty (.val clL) none none) st0
#guard (match (runMachine (Ochr.valType? 100 clL) st0 100000).1 with
  | .ok (some T) _ => !tyC 0 T | _ => false)

/-! (F8's builders attacked, RULING-mc5-4) The clause "a closure or Π-type holds no loan or mark" at its builders, from
clean states. FALSE at two: (F8a) `capture` (the evaluator's `fix`/`pi` arms) takes the captured place's content after
the access, which ends the LIVE borrows inside it, but tests only a borrow and `⊥` at its top: a DEAD loan or mark (its
borrow not in Ω) passes into the captures (`readPlace` asserts D111 at a read; `capture` does not); the typed run fails
later, reading the capture in the body (`INTERNAL [Read]`, D111) or moving it ([D53]). (F8b) an untyped `fix`/`pi` copies
its code unevaluated, so a loan embedded in a domain lands in the closure's code and its TYPE `Π(y : loan_1). Nat`
(typed: D156's `INTERNAL [Val]`, the domain evaluated in an erased position). The LIVE ones are ended by the access:
a loan, a mark or a sealed program's loan inside a field all come out as the content (`MkBox(0)`). -/
def stX (v : Value) : MState := { env := #[{ binds := #[bindOf "x" .tNat v] }], nextLoan := 6, wantTy := true }
def fx2 : Term := .fix ⟨"f"⟩ [⟨"y"⟩] [.nat] .nat none (.place (.var 2))
def capsHold (x : M (Value × Option Value)) (st : MState) : Bool :=
  match (runMachine x st 100000).1 with
  | .ok (.clo cs _ _, some T) _ => cs.any (·.anyAtom fun | .loan _ | .gloan _ _ => true | _ => false) && !tyC 0 T
  | _ => false
/-! RECORD of the checker BEFORE D167 (main 95116c589 to e81002d44; spine 3e81c5fcb): (F8a) at `stX (loan_5)` and
`stX (lent_5 0)` the untyped `fx2` returned a closure whose captures held the dead loan or mark and a type that was not a
clean TYPE; typed, the body's read of the capture failed with `INTERNAL [Read]` (D111). (F8b) the untyped
`fix f (y : ⌜loan_1⌝) : Nat := 0` returned a type holding `loan_1`; typed, D156's `INTERNAL [Val]`. SINCE D167 (main
d813005f5, merged into the proof line by mc6) each run, typed and untyped, is the fix arm's `INTERNAL [Capture]` (the
closure tested where it is built, before `checkFix`); the same states are pinned on main in `Examples/Units.lean`,
section D167. -/
-- (F8a) a dead loan, a dead mark: clean states; the closure former's test, typed and untyped
-- RECORD (main's D175, merged by mc11): each was the closure former's `INTERNAL [Capture]` (D167); since D175 the capture's access
-- refuses the dead loan or mark first (`INTERNAL [Access]`)
#guard [Value.loan 5, .gloan 5 .zero].all fun v => fails (stX v) == [] &&
  [true, false].all fun ty => internalAt "[Access]" (Ochr.eval 100 ty fx2 none none) (stX v)
-- (F8b) a loan in a domain: the closure former's test, typed and untyped; the Π-type former's likewise
#guard [true, false].all fun ty =>
  internalAt "[Capture]" (Ochr.eval 100 ty (.fix ⟨"f"⟩ [⟨"y"⟩] [.val (.loan 1)] .nat none .zero) none none) st0 &&
  internalAt "[Capture]" (Ochr.eval 100 ty (.pi [⟨"y"⟩] [.val (.loan 1)] .nat) none none) st0

/-! (F9, mc5, 2026-12-08) `sealedType?` (D97) reads a type off a sealed program's TEXT when the text holds a loan (a fill
is not run): a cell's ascribed type `(u : T)`, a bound value's type, or the head's declared codomain. Nothing tests the
type read off the text, and "clean" asks of a term's embedded values only `RefOk` (no term position is `&`-sensitive),
so the clean value `⌈let c = (0 : ⌜loan_1⌝); peek(c)⌉` has the "type" `loan_1`: `valType?` returns it, and `eval` of
that embedded value (typed and untyped, a type wanted) returns it: not a clean TYPE. `MachineClean.eval` FALSE as stated.
In a reachable fill the cell's type is the declared type [Close] wrote (a stored type: a clean TYPE). -/
def txF9 : Term := .letIn ⟨"c"⟩ (.ascribe (.val .zero) (.val (.loan 1))) (.prim "peek" [.place (.var 0)])
/-! RECORD of the checker BEFORE D167 (main 95116c589 to e81002d44; spine 3e81c5fcb): `valType?` of the clean value
`⌈txF9⌉` returned `loan_1`, and `eval` of it (typed and untyped, a type wanted) returned the type `loan_1`. SINCE D167
(main d813005f5, merged by mc6) each is `sealedType?`'s `INTERNAL [Sealed-type]` (the type read off the text tested
where it is read). -/
#guard Ochr.Meaning.Steps.CleanAtk.valC 0 (.sealed txF9) && fails st0 == [] &&
  internalAt "[Sealed-type]" (Ochr.valType? 100 (.sealed txF9)) st0 &&
  [true, false].all fun ty => internalAt "[Val]" (Ochr.eval 100 ty (.val (.sealed txF9)) none none) st0
-- RECORD (main's D175, merged by mc11): `eval` of `.val ⌈txF9⌉` was `sealedType?`'s `INTERNAL [Sealed-type]`; since D175 the
-- embedded value's test refuses it first (`INTERNAL [Val]`); `valType?` on it directly still meets D167's

end Ochr.Meaning.Steps.CleanAtk.MC5

/-! ## mc6 (2026-12-08): FINDING F10, and the four items of the type-source table attacked (RULING-mc6-1, RULING-mc6-2)

(F10) A GLOBAL whose value holds a loan at a position where no type is read (`g : Nat := S(loan_1)`) was clean ("clean"
asked of a global's value only a clean VALUE). The evaluator's constant arm returns the value untested, so the equation
`Eq(Nat, g, σ0)` evaluated to the type `Eq(Nat, S(loan_1), σ0)` (a loan on a side: not even a clean value), and an erased
read of `g` returned `S(loan_1)` (the erased run's second clause). RULING-mc6-2: a clause of "clean", a global holds no
loan and no mark (its value, its type, a function global's term); the top level establishes it where a global is
recorded (proposed D169). RECORD: `stG` was clean before the clause; since the clause it is not (`globals`), and the
checker's behaviour at it is unchanged (the door is closed by "clean", not by the checker). -/

namespace Ochr.Meaning.Steps.CleanAtk.MC6

open Ochr Ochr.Meaning Ochr.Test
open Ochr.Meaning.Steps.CleanAtk (fails tyC valC)
open Ochr.Meaning.Steps.CleanAtk.MC3 (internalAt)
open Ochr.Meaning.Steps.CleanAtk.MC5 (tyOut)

def gL : GDef := { name := "g", ty := .tNat, fn? := none, val := .succ (.loan 1) }
def stG0 : MState := { globals := [gL], env := #[{}], absTy := #[.tNat], nextAbs := 1, absDecl := #[DeclInfo.other] }
def stG : MState := { stG0 with wantTy := true }
def eqT : Term := .eq .nat (.const "g") (.val (.abs 0))
/-- The value of a successful run, and whether it is a clean VALUE at the state it ends in. -/
def valOut (x : M (Value × Option Value)) (st : MState) : Option (Value × Bool) :=
  match (runMachine x st 100000).1 with
  | .ok (v, _) s => some (v, valC s.absTy.size v)
  | _ => none
def eqL : Value := .tEq .tNat (.succ (.loan 1)) (.abs 0)
/-! RECORD of the checker BEFORE D173 (main e171f2946 and earlier; spine 3bff06918): at `stG` the equation evaluated
(`eval`, typed and untyped, and `evalType`) to `eqL`, `Eq(Nat, S(loan_1), σ0)`, a value that is no clean value and a type
that is no clean type. SINCE D173 (main f2a85fa6f, merged into the proof line by mc10) each run is `mkEqM`'s INTERNAL
`[Eq]` error (the equation holds a loan); main pins the same state in `Examples/Units.lean` (D169's "the read the clause
closes", re-recorded at D173). -/
#guard fails stG == ["globals"] && valC 1 gL.val && !tyC 1 eqL &&
  [true, false].all (fun ty => internalAt "[Eq]" (Ochr.eval 100 ty eqT none none) stG) &&
  internalAt "[Eq]" (Ochr.evalType 100 eqT) stG
#guard valOut (inStatement (Ochr.eval 100 false (.const "g") none none)) stG == some (.succ (.loan 1), true)
-- control: the same global with the loan's content in place is clean, and the equation is a clean value
#guard fails { stG with globals := [{ gL with val := .succ .zero }] } == [] &&
  valOut (Ochr.eval 100 false eqT none none) { stG with globals := [{ gL with val := .succ .zero }] } ==
    some (.tEq .tNat (.succ .zero) (.abs 0), true)

/-! (a) The deferred call's arguments (RULING-mc6-1): `eval`'s field asked clean TYPES of the arguments it records for a
deferred call's type, FALSE: from a clean state, the untyped `f(S(⌜loan_1⌝))` (an embedded closure, a clean term)
records the argument `S(loan_1)`, a clean value holding a loan where no type is read. RESTATED: clean VALUES (the state's
own clause since D328; forcing the type evaluates the codomain in an erased position, where D156's tests read them). -/
def cloF : Value := .clo [] (.fix ⟨"f"⟩ [⟨"x"⟩] [.nat] .nat none .zero) []
def stA : MState := { deferCallTy := true, wantTy := true, env := #[{}] }
-- RECORD (main's D175, merged by mc11): the untyped call RECORDED the argument `S(loan_1)` for the deferred type (a clean value
-- holding a loan); since D175 the embedded argument `S(⌜loan_1⌝)` is refused by the embedded value's test
#guard fails stA == [] &&
  internalAt "[Val]" (Ochr.eval 100 false (.call (.val cloF) [.val (.succ (.loan 1))] false) none none) stA

/-! (b) The generalisation records: TRUE by D156's tests where a neutral is recorded (`generalizeNeutral`,
`generalizeFound`): a neutral holding a loan or a mark is the internal [Split] error. -/
def nL : Value := .sealed (.call (.val (.loan 1)) [] true)
def stN : MState := { env := #[{ binds := #[{ hint := ⟨"x"⟩, ty := some .tNat, val := nL }] }], wantTy := true }
#guard internalAt "[Split]" (Ochr.generalizeNeutral 100 (.var 0) nL) stN &&
  internalAt "[Split]" (Ochr.generalizeFound 100 nL .tNat) stN &&
  internalAt "[Split]" (Ochr.generalizeNeutral 100 (.var 0) (.succ (.gloan 3 .zero))) stN

/-! (c) `depFieldType` returns a clean TYPE: an earlier field holding a dead loan is D156's internal [Access] (the field's
type reads it erased); a live loan is resolved (D117) and the type holds none. -/
def dD : IndDecl := { name := "D", ctors := [("MkD", [("n", .nat), ("e", .eq .nat (.place (.var 1)) (.val .zero))])] }
def dv (n : Value) : Value := .ind "D" 0 ⟨"MkD"⟩ [] [n, .proof]
def bDx (n : Value) : Binding := { hint := ⟨"x"⟩, ty := some (.tInd "D" []), val := dv n }
def bDr : Binding := { hint := ⟨"r"⟩, ty := some (.tRef .tNat), val := .borrow 5 (.succ .zero) }
def stDd : MState := { inds := [dD], env := #[{ binds := #[bDx (.loan 5)] }], nextLoan := 6 }
def stDl : MState := { inds := [dD], env := #[{ binds := #[bDx (.loan 5), bDr] }], nextLoan := 6 }
#guard fails stDd == [] && internalAt "[Access]" (Ochr.depFieldType 100 dD [] ⟨"D", 0, 1, "e"⟩ (.var 0)) stDd
#guard fails stDl == [] && (match (runMachine (Ochr.depFieldType 100 dD [] ⟨"D", 0, 1, "e"⟩ (.var 1)) stDl 100000).1 with
  | .ok T s => tyC s.absTy.size T | _ => false)

end Ochr.Meaning.Steps.CleanAtk.MC6

/-! ## mc7 (2026-12-08): D169 merged (main c30c20eba into the proof line). RECORD of what changed at the lane's states

Before D169 (main 273e080e5 and earlier; the proof line through ff0f0d332) `checkDef` accepted the constant
`def g : Nat := ⌜S(loan_1)⌝` and recorded F10's global `g := S(loan_1)` (MC6's `gL`), and accepted
`def f (x : Nat) : Nat := ⌜S(loan_1)⌝`, recording a term holding the loan; at a call's head with the erased flag down,
`cong(id, ⌜S(loan_1)⌝)` passed the loan untested (`⋆` untyped). Since D169: the INTERNAL [Def] error at each record
(mc6's stand-in `CheckDefRecordsClean` is now the theorem `checkDefRecordsClean`, `Clean/TopDoor.lean`), and D156's
INTERNAL [Val] error at the head (the arm runs erased). MC6's guards run from hand-built states: unchanged. -/

namespace Ochr.Meaning.Steps.CleanAtk.MC7

open Ochr Ochr.Meaning Ochr.Test
open Ochr.Meaning.Steps.CleanAtk.MC3 (internalAt)

def dG : Def := { name := "g", hs := [], doms := [], cod := .nat, body := .val (.succ (.loan 1)) }
def dF : Def := { name := "f", hs := [⟨"x"⟩], doms := [.nat], cod := .nat, body := .val (.succ (.loan 1)) }
-- RECORD (main's D175, merged by mc11): the constant `g` was `checkDef`'s value test `INTERNAL [Def]` (D169); since D175
-- its body's run meets the embedded value's test first (`INTERNAL [Val]`); the function `f` is unchanged (its term is
-- tested before any run, D169)
#guard internalAt "[Val]" (Ochr.checkDef dG) {} && internalAt "[Def]" (Ochr.checkDef dF) {}
def idC : Value := .clo [] (.fix ⟨"f"⟩ [⟨"x"⟩] [.nat] .nat none (.place (.var 0))) []
#guard [true, false].all fun ty =>
  internalAt "[Val]" (Ochr.eval 100 ty (.cong (.val idC) (.val (.succ (.loan 1)))) none none)
    { env := #[{}], wantTy := true, headEval := true }

end Ochr.Meaning.Steps.CleanAtk.MC7

/-! ## mc14: joinEnds' marking around a borrow (RULING-mc14-1; the repair is main's D180, to come)

`joinEnds`' mode-1 loop writes `setPlace q (lentTo [k] w)` with `w ← content? q`. A capture by `&` whose content is a borrow
(blockCaptures K1(b) gives a borrow variable BORROWED whole mode 1; D48 refuses `&q` wherever it runs, so it sits only in
an arm the run does not take) is marked `lent_k (borrow_j c)`: a borrow below a root, "clean"'s clause on Ω false, and the
checker's own D111 assertion (`dropTopBind`) fires on a user's program. Pinned AS THEY ARE TODAY: the merge of D180 (the
marking THROUGH the borrow, `borrow_j (lent_k c)`, as a capture of `*q` is) flips every guard below. Probes: scratchpad
`mc14/J2.lean` (hand-built), `J3.lean`, `J5main.lean` (main's checker, 900da8327). -/
namespace Ochr.Meaning.Steps.CleanAtk.MC14

open Ochr Ochr.Meaning Ochr.Test
open Ochr.Meaning.Steps.CleanAtk (fails)
open Ochr.Meaning.Steps.TabInvAtk (recorded)
open Ochr.Meaning.Regress.GenNeutralContent (isOk outSt outVal)

def bnd (n : String) (v : Value) (T : Option Value := some .tNat) : Binding := { hint := ⟨n⟩, ty := T, val := v }
/-- (A) `z := loan_1`, `q := borrow_1 0` (declared `T`), `y := 0`, `n := 0` (variables 3 to 0): clean. -/
def stA (T : Option Value) : MState :=
  { env := #[{ binds := #[bnd "z" (.loan 1), bnd "q" (.borrow 1 .zero) T, bnd "y" .zero, bnd "n" .zero] }], nextLoan := 5 }
/-- `match n { Z => &y, S _ => &q }`, not in tail position: the S arm (`&q`, a borrow of a borrow) is not run. -/
def runA (typed : Bool) : M (Value × Option Value) :=
  Ochr.evalMatch 100 typed (.var 0) (.borrow (.var 1)) (.borrow (.var 2)) none false
/-- (B) `r := 0` (declared `T`), `y := 0`, `w := 0`, `n := S 0`: clean. -/
def stB (T : Option Value) : MState :=
  { env := #[{ binds := #[bnd "r" .zero T, bnd "y" .zero, bnd "w" .zero, bnd "n" (.succ .zero)] }], nextLoan := 5 }
/-- untyped `match n { Z => &y, S _ => (r := &w; &y) }`: the taken arm writes a borrow into `r`, a capture by `&`. -/
def runB : M (Value × Option Value) :=
  Ochr.evalMatch 100 false (.var 0) (.borrow (.var 2)) (.seq (.assign (.var 3) (.borrow (.var 1))) (.borrow (.var 2))) none false
/-- `q`'s value after the run. -/
def qAfter {α : Type} (f : M α) (st : MState) (i : Nat) : Value := ((outSt f st 100000).env.back!.binds[i]!).val

-- (A) clean before; after the match `q` holds `lent_6 (borrow_1 0)`, typed and untyped, declared `Nat` or `&Nat`
#guard [some .tNat, some (.tRef .tNat)].all fun T => (fails (stA T)).isEmpty &&
  [true, false].all fun ty => isOk (runA ty) (stA T) 100000 && fails (outSt (runA ty) (stA T) 100000) == ["omega.vals"] &&
    qAfter (runA ty) (stA T) 1 == .gloan 6 (.borrow 1 .zero)
-- (B) clean before; after the match `r` holds `lent_7 (borrow_6 0)` (declared `Nat` or undeclared); declared `&Nat`, `r` is
-- moved by K1(b) (mode 2) and the state stays clean (the control)
#guard [some .tNat, none].all fun T => (fails (stB T)).isEmpty && isOk runB (stB T) 100000 &&
  fails (outSt runB (stB T) 100000) == ["omega.vals"] && qAfter runB (stB T) 0 == .gloan 7 (.borrow 6 .zero)
#guard isOk runB (stB (some (.tRef .tNat))) 100000 && (fails (outSt runB (stB (some (.tRef .tNat))) 100000)).isEmpty

end Ochr.Meaning.Steps.CleanAtk.MC14

-- the surface: `F1` ACCEPTED with a recorded state holding `lent_2 (borrow_0 0)`; `F5` stopped by the checker's own D111
-- assertion ("INTERNAL [Drop] q holds a borrow below its root"); the controls `F3`, `F5c` (the dead arm `&*q`: the mark
-- goes inside the borrow) accepted and clean
open Ochr.Test in
#guard_msgs (drop warning) in
ochr MC14Mark {
  def F1 (m : Nat) : Nat := (let z = 0; let q = &z; let y = 0; let n = 0; let r = match n { Z => &y, S _ => &q }; 0)
  reject def F5 (m : Nat) : Nat := (let z = 0; let y = 0; let r = (let q = &z; let n = 0; let s = match n { Z => &y, S _ => &q }; s); clone(*r))
}
open Ochr.Test in
#guard_msgs (drop warning) in
ochr MC14MarkC {
  def F3 (m : Nat) : Nat := (let z = 0; let q = &z; let y = 0; let n = 0; let r = match n { Z => &y, S _ => &*q }; 0)
  def F5c (m : Nat) : Nat := (let z = 0; let y = 0; let r = (let q = &z; let n = 0; let s = match n { Z => &y, S _ => &*q }; s); clone(*r))
}
namespace Ochr.Meaning.Steps.CleanAtk.MC14
open Ochr Ochr.Test
open Ochr.Meaning.Steps.CleanAtk (fails)
open Ochr.Meaning.Steps.TabInvAtk (recorded)
#guard (recorded MC14Mark).any fun st => fails st == ["omega.vals"] &&
  st.env.toList.any fun fr => fr.binds.toList.any (·.val == .gloan 2 (.borrow 0 .zero))
#guard let sts := recorded MC14MarkC; !sts.isEmpty && sts.all fun st => (fails st).isEmpty
end Ochr.Meaning.Steps.CleanAtk.MC14
