import Ochr.Meaning.Steps.UnderCheck
import Ochr.Meaning.Steps.Machine.RerunMode

/-!
# The re-run's mode, at its own start state (lead89, RULING-89-3; D174)

`RerunModeG` asked the runtime mode of the CALLER's state at every run of `nfSealed` (FALSE at 19 covered definitions:
a re-run inside an observation's copy). Since D174 the re-run starts from `rerunStart s` (the other lane's, PROVED by
unfolding: `Machine.runs_nfSealed_rerun`), whatever the caller's mode; there the mode `EvalAt` asks holds by definition
(`Machine.rerunMode`). So the fact is a theorem about the re-run's own start state, and the hypothesis is deleted.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps

/-- **The re-run's start is in the mode `EvalAt` asks** (PROVED): every run of `nfSealed` on a text with no hole runs its
text by `eval` from `rerunStart s` (`Machine.runs_nfSealed_rerun`), where `ModeR`, `tailDecl = none`,
`tailNext = false` and `deferCallTy = false` hold. The reading mode (`ModeR.liveScope`, lead165) is the CALLER's:
`rerunStart` inherits `liveScope` (the checker's D174 comment: "raised only around `Decide`'s readers, which cannot
run"), so the caller's `s.liveScope = false` is a hypothesis (no consumer today). -/
theorem rerunModeR {n : Nat} {t : Term} {s s' : MState} {b : Nat} {v : Value}
    (h : Runs (Ochr.nfSealed (n + 1) t) s b v s') (ht : t.hasLoanAtom = false)
    (hl : s.liveScope = false) :
    ModeR (Machine.rerunStart s) ∧ (Machine.rerunStart s).tailDecl = none ∧
      (Machine.rerunStart s).tailNext = false ∧ (Machine.rerunStart s).deferCallTy = false ∧
      ∃ (r : Option Value) (s₁ : MState) (b₁ : Nat),
        Runs (catchStuck (Ochr.eval n false t none none >>= fun p => pure (some p.1)) fun _ => pure none)
          (Machine.rerunStart s) b₁ r s₁ ∧
        ∀ v₀, r = some v₀ → v = v₀ ∧ ∃ (T : Option Value) (b₀ : Nat) (s₀ : MState),
          Runs (Ochr.eval n false t none none) (Machine.rerunStart s) b₀ (v₀, T) s₀ := by
  obtain ⟨h1, h2, h3, h4, h5, h6, -⟩ := Machine.rerunMode s
  exact ⟨⟨h1, h2, h3, hl⟩, h4, h5, h6, (Machine.runs_nfSealed_rerun h ht).2⟩

end Ochr.Meaning.Steps.Form.Master
