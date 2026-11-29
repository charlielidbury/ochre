import Ochr.Meaning.Steps.DropOne

/-!
# D153's check in `content` reads only (main's merge, lead52)

Since main's D153 `content` (the value of a place, every reader's) checks each field step it takes
from `⋆` (`Value.proofFieldSteps`) with `proofField`: a field of a proof is read only where the
positional `p.i` could be. The check reads the state only (`ppPlace` for the message, `lookupInd`
and `fieldTermIsProp` for the test), so a successful `content` is the old one: the value followed,
the state unchanged. `runs_proofCheck_inv` is what each inversion of `content` takes after the
path is followed.
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Slice

theorem keep_topIdx' : Keep topIdx := by unfold topIdx; keep_go

theorem keep_ppPlace' (p : Place) : Keep (ppPlace p) := by
  unfold ppPlace; keep_go
  all_goals exact keep_topIdx'

/-- D154's question behind D153's test (main's merge, lead53): it reads only. -/
theorem keep_fieldRead? (d : IndDecl) (i : Nat) : Keep (fieldRead? d i) := by
  unfold fieldRead?; keep_go
  all_goals first | exact keep_fieldTermIsProp _ _ | skip

theorem keep_oneCtorField (d : IndDecl) (i : Nat) (shown many : String) : Keep (oneCtorField d i shown many) := by
  unfold oneCtorField; keep_go
  all_goals first | exact keep_fieldRead? _ _ | skip

theorem keep_proofField (g : FieldRef) (shown : String) : Keep (proofField g shown) := by
  unfold proofField; keep_go
  all_goals first | exact keep_oneCtorField _ _ _ _ | skip

/-- `content`'s loop of D153 checks reads only. -/
theorem keep_proofChecks (p : Place) (gs : List FieldRef) :
    Keep (forIn gs PUnit.unit fun g (_ : PUnit) => (do
      let d ← ppPlace p
      proofField g (toString d)
      pure (ForInStep.yield PUnit.unit) : M (ForInStep PUnit))) :=
  keep_forIn _ _ fun _ _ => keep_bind (keep_ppPlace' _) fun _ => keep_bind (keep_proofField _ _) fun _ => keep_pure _

/-- **A successful `content` after its path is followed** (D153's check passed): the value
followed, the state unchanged. -/
theorem runs_proofCheck_inv {X : M PUnit} {c : Bool} {w v : Value} {s s' : MState} {b : Nat}
    (hX : Keep X) (h : Runs (if c = true then (X >>= fun _ => pure w) else pure w) s b v s') : v = w ∧ s' = s := by
  split at h
  · obtain ⟨_, s₁, b₁, hx, h₂⟩ := Runs.bind_inv h
    have := runs_keep hX hx; subst this
    exact runs_pure_inv h₂
  · exact runs_pure_inv h

end Ochr.Meaning.Steps.Machine
