import Ochr.Meaning.Steps.Machine.Temps.Hand

/-!
# The temporaries' fact: the call family by hand (mc8)
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.DecideScope

variable {nf : Nat}

set_option maxHeartbeats 64000000 in
theorem tstep_callFn (ih : MachineTemps nf) :
    ∀ (typed : Bool) (fT : Option Value) (n : Nat) (tys : Array (Option Value)) (head : Bool) (cls? : Option Nat) (recUid? : Option Nat) (res : DeclInfo) (fills : Array Bool) (want : Bool) (defer : Bool) (resTy : Option Value) (blockRun : Option (Bool × Option Value)) (blockHint : Option (Option Value)), ∀ (s₀ : MState) (F₀ P₀ : List Nat), PLe F₀ (subTop (n + 1) P₀) → TIn s₀ F₀ P₀ F₀ (subTop (n + 1) P₀) (Ochr.callFn (nf + 1) typed fT n tys head cls? recUid? res fills want defer resTy blockRun blockHint) := by
  intros
  refine TIn.of_ple fun hFP => ?_
  unfold Ochr.callFn; tin_go ih
  all_goals (trace_state; sorry)

end Ochr.Meaning.Steps.Machine
