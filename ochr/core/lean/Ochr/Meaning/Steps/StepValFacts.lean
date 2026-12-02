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
Shadow: the sweep's row V11 (`sortOf` against `isPropV`; `&A`'s sort against `A`'s). -/
def SortLevelG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (st st' : MState) (fuel bh l : Nat) (v : Value) (hint : TyS),
    Pre K ρ st → v.isTyVal = true → (∀ σ, (Term.val v).AbsReach st σ → TypedAt K ρ st σ) →
    Runs (Ochr.sortOf fuel v) st bh l st' →
    (tyUniv (meanV K ρ φ hint v)).m = TyM.univ l

end Ochr.Meaning.Steps.Form.Master
