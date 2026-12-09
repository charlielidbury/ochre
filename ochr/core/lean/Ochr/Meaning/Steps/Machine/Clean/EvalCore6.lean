import Ochr.Meaning.Steps.Machine.Clean.EvalCore5
import Ochr.Meaning.Steps.Machine.Clean.Call

/-!
# The evaluator's core: the call's arm (mc10, job 1)

`.call f as hd` is `evalCall` at once (no hint, no given): its role (`evalCall_step`, Clean/Call.lean) carries both
clauses, the erased one from `callFn`'s.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Machine

variable {nf : Nat}

/-- A call's arguments are clean terms when the call is. -/
theorem termClean_call_args {n : Nat} {f : Term} {as : List Term} {hd : Bool} (h : TermClean n (.call f as hd)) :
    ∀ a ∈ as, TermClean n a := by
  rw [termClean_iff] at h
  simp only [Term.anyAtom, Bool.or_eq_false_iff] at h
  exact termCleanList_iff.2 ⟨fun σ hσ => (h.1 σ hσ).2, h.2.1.2, h.2.2.1.2, h.2.2.2.1.2, h.2.2.2.2.1.2, h.2.2.2.2.2.2⟩

set_option maxHeartbeats 4000000 in
/-- **The call's arm, with the erased clause** (IH only). -/
theorem ecArm_call (ih : MachineCleanIH nf) (f : Term) (as : List Term) (hd : Bool) : ECArm nf (.call f as hd) := by
  intro typed hint given A ht hh hg
  unfold Ochr.evalCore
  simp only [Term.placeOperand?]
  try simp only [ite_bind_rejoin, ite_bind_rejoin', ite_bind_rejoin_none, ite_bind_rejoin2, ite_bind_rejoin3,
    ite_bind_rejoin4, ite_pure_rejoin]
  try simp only [err_bind_eq, bind_assoc, pure_bind]
  clean_walk! ih
  ec_close
  pf_close
  ec_erased
  all_goals (refine TermClean.mono (termClean_call_args ht _ ‹_›) ?_; clean_facts; omega)

end Ochr.Meaning.Steps.Form.Master
