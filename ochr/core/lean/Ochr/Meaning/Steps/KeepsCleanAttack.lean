import Ochr.Meaning.Steps.CleanAttack
import Ochr.Meaning.Steps.TopFix

/-!
# `KeepsClean` of `checkFix`'s continuation at an ERASED body is false as quantified (lead55, 2026-11-29; docs/31 D314)

`KeepsClean k` asks every run of `k v T` from EVERY clean anchor to end clean. `checkFix`'s continuation at a function
whose calls are erased (a lemma, a type-returning function) pops the body's frame from the environment at the body's start
(`fixCont n name (some env₀)`, main's D142: `popBody` sets `env := env₀`), and that environment binds the function's
parameters to its generic unknowns (`σ0` for a data parameter). From a clean anchor whose counter is `0` the continuation
succeeds and ends with `σ0` in Ω and no typed unknown: not clean (`omega.vals`). So `FixCheckAt`'s and `FixNCheckAt`'s
clause `KeepsClean (fixCont w.n d.name w.start)` is FALSE at every function whose calls are erased and whose start
environment names an unknown (e.g. `def L (n : Nat) : Eq(Nat, n, n) := refl`): the top's links are unsatisfiable at any
program holding one. Without the erased start (`none`) the same run ends clean (the control).

No field of `MachineClean` repairs it (`popBody`'s field already takes the start environment, asking `{A with env := env₀}`
clean): the statement is over-quantified. The repair is a `KeepsClean` relative to the check's start (anchors grown from
it), under which the continuation's run is a theorem from `MachineClean` (`popBody`'s precondition from the anchor's
cleanliness, the start's, and the counter only growing). Guarded here, not kernel-checked (the run uses
well-founded checker code the kernel does not reduce).

REPAIRED (lead55, docs/31 D315, the orchestrator's ruling): `TailAt`, `FixCheckAt`, `FixNCheckAt` ask `KeepsCleanFrom`
(anchors whose counter covers the check's start), and `Top.keepsCleanFixFrom` PROVES it from `MachineClean` at
`start = some B.env` (`StClean.withEnv`). The guards below stay as the regression against the old form.
-/

namespace Ochr.Meaning.Steps.CleanAtk

open Ochr Ochr.Meaning
open Ochr.Meaning.Regress.GenNeutralContent (isOk outSt)

/-- The start environment of an erased body with one data parameter: the parameter bound to the generic unknown `σ0`,
the body's frame on top. -/
def env0 : Env := #[{ binds := #[{ hint := ⟨"n"⟩, ty := some .tNat, val := .abs 0 }] }, {}]

/-- A clean anchor with no typed unknown, one frame, the goal `Nat`. -/
def anchor0 : MState := { env := #[{}], goal := some .tNat }

-- the anchor and the leaf's value and type are clean; the continuation succeeds and leaves `σ0` untyped in Ω
#guard (fails anchor0).isEmpty && valC 0 .zero && tyC 0 .tNat &&
  isOk (Ochr.Meaning.Steps.Form.Top.fixCont 100 "L" (some env0) .zero .tNat) anchor0 100000 &&
  (fails (outSt (Ochr.Meaning.Steps.Form.Top.fixCont 100 "L" (some env0) .zero .tNat) anchor0 100000)).contains
    "omega.vals"

-- the control: without the erased start, the same continuation from the same anchor (with the body's frame) ends clean
#guard isOk (Ochr.Meaning.Steps.Form.Top.fixCont 100 "L" none .zero .tNat) { anchor0 with env := #[{}, {}] } 100000 &&
  (fails (outSt (Ochr.Meaning.Steps.Form.Top.fixCont 100 "L" none .zero .tNat)
    { anchor0 with env := #[{}, {}] } 100000)).isEmpty

end Ochr.Meaning.Steps.CleanAtk
