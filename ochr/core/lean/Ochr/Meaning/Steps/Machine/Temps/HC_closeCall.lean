import Ochr.Meaning.Steps.Machine.Temps.Hand

/-!
# The temporaries' fact: the call family by hand (mc8)
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.DecideScope

variable {nf : Nat}

set_option maxHeartbeats 16000000 in
theorem tstep_closeCall (ih : MachineTemps nf) :
    ∀ (n : Nat) (kind : Kind) (res : DeclInfo) (fills : Array Bool) (tys : Array (Option Value)), ∀ (s₀ : MState) (F₀ P₀ : List Nat), PLe F₀ (subTop (n + 1) P₀) → TIn s₀ F₀ P₀ F₀ (subTop (n + 1) P₀) (Ochr.closeCall (nf + 1) n kind res fills tys) := by
  intros
  refine TIn.of_ple fun hFP => ?_
  unfold Ochr.closeCall; tin_go ih
  all_goals (trace_state; sorry)

end Ochr.Meaning.Steps.Machine
