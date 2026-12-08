import Ochr.Meaning.Steps.Machine.Temps.Loops

/-!
# The temporaries' fact: the call family by hand (mc8)
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.DecideScope

variable {nf : Nat}

set_option maxHeartbeats 16000000 in
theorem tstep_evalCall (ih : MachineTemps nf) :
    ∀ (typed : Bool) (f : Term) (as : List Term) (head : Bool) (cls? : Option Nat) (res? : Option DeclInfo) (given : Option (Value × List Value)), ∀ (s₀ : MState) (F₀ P₀ : List Nat), TIn s₀ F₀ P₀ F₀ P₀ (Ochr.evalCall (nf + 1) typed f as head cls? res? given) := by
  intros
  refine TIn.of_ple fun hFP => ?_
  unfold Ochr.evalCall; tin_go ih with tin_forIn_list_bump' tin_mapM_array_size_bind
  all_goals (trace_state; sorry)

end Ochr.Meaning.Steps.Machine
