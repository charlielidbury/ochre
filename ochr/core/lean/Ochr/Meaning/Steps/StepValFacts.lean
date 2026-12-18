import Ochr.Meaning.Steps.SealRerunVals

/-!
# `StepVal`'s facts (lead78, docs/31 D398): the checker-side fact the twelfth change makes owed

Since the model's twelfth named change the reference types a type value by its own universe (`tyUniv`, read off its
meaning's `TyM.level`), as the checker's `valType` types it by `Sort (sortOf v)`. The agreement of the two at a checked
`.val` of a type value is then this one fact about the checker's `sortOf` against the meaning.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-- (S) **The checker's sort of a type value is its meaning's level** (MIXED; STATED; docs/31 D398): from a state meeting
`Pre` whose table types every unknown the value names (`EmbTyped`'s `TypedAt`), where the checker's `sortOf` of a type
value succeeds with `l`, the reference's type for it (the universe its meaning's level gives) is the code of `Sort l`.
Shadow: the sweep's row V11 (`sortOf` against `isPropV`; `&A`'s sort against `A`'s).
FALSE AS STATED (lead125, 18 December, on paper; `OPEN.md` row 101): at the ill-formed type value
`.tEq .tNat .tUnit .tUnit` (no unknowns, so `EmbTyped` holds; `sortOf` reads the syntax and returns `0` at any state) the
meaning is the error type (`EqOk` fails: `.ty TyM.unit` is no member of `Nat`), whose level is none, so `tyUniv` gives
the error type, not `Sort 0`; likewise `.tInd n ps` where `paramsOk` fails. `Strict.VOk` does not exclude them (it asks
of `.tEq A a b` only its parts, of `.tInd _ ps` only `ps`). Split (lead125) into a checker half `SortTyCkG` and a model
half `SortTyMG` below; not derived from them (no run of the value is in its premises). -/
def SortLevelG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (st st' : MState) (fuel bh l : Nat) (v : Value) (hint : TyS),
    Pre K ρ st → v.isTyVal = true → (∀ σ, (Term.val v).AbsReach st σ → TypedAt K ρ st σ) →
    Runs (Ochr.sortOf fuel v) st bh l st' →
    (tyUniv (meanV K ρ φ hint v)).m = TyM.univ l

/-- (S-C) **The checker types a type value by the sort `sortOf` gives it** (CHECKER; lead125, 18 December; the checker half
of splitting `SortLevelG`, `OPEN.md` row 262): at a run of the embedded type value `.val v` from a plain-mode state that
returns a type `T`, where the checker's `sortOf` of `v` at the run's entry state succeeds with `l`, `T` is `Sort l` (the
checker's `valType`). Swept: V11t (at every recorded such run, `sortOf` at fuel 1000; a failing `sortOf` is counted
violated). -/
def SortTyCkG : Prop :=
  ∀ (n : Nat) (typed : Bool) (v : Value) (hint given : Option Value) (st st' : MState) (bh : Nat) (w T : Value)
    (fuel b l : Nat) (stS : MState),
    ModeR st → v.isTyVal = true →
    Runs (Ochr.eval n typed (.val v) hint given) st bh (w, some T) st' →
    Runs (Ochr.sortOf fuel v) st b l stS → T = .sort l

/-- (S-M) **The sort the checker types a type value by is its meaning's level** (MODEL; lead125, 18 December, STATEMENT
ONLY; the model half of splitting `SortLevelG`, `OPEN.md` row 263): from a plain-mode state meeting `Pre` whose table
types the value's unknowns, at a type value whose meaning is a type WITH A LEVEL (the premise `SortLevelG` lacks: an
ill-formed equation or inductive means the error type), where the checker's run of `.val v` returns `Sort l`, the
reference's type for it (`tyUniv`) is the code of `Sort l`. Risk: `&A` at a proposition `A` (`sortOf` reads `&A` as `1`,
the model reads `&A` as `A`, level `0`; V11's second clause). With `SortTyCkG` it gives `SortLevelG`'s conclusion
wherever the value has such a run, and the meaning a level. -/
def SortTyMG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (n : Nat) (typed : Bool) (v : Value) (hint given : Option Value)
    (st st' : MState) (bh l : Nat) (w : Value) (H : TyS),
    ModeR st → Pre K ρ st → v.isTyVal = true → (∀ σ, (Term.val v).AbsReach st σ → TypedAt K ρ st σ) →
    (∃ T : TyM, meanV K ρ φ H v = .ty T ∧ T.level.isSome = true) →
    Runs (Ochr.eval n typed (.val v) hint given) st bh (w, some (.sort l)) st' →
    (tyUniv (meanV K ρ φ H v)).m = TyM.univ l

end Ochr.Meaning.Steps.Form.Master
