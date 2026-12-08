import Ochr.Meaning.Steps.Machine.Temps.Loops

/-!
# The temporaries' fact: the call family by hand (mc8)
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.DecideScope

variable {nf : Nat}

set_option maxHeartbeats 16000000 in
theorem tstep_evalCtor (ih : MachineTemps nf) :
    ∀ (typed : Bool) (ty : String) (c : Nat) (h : Hint) (pts : List Term) (as : List Term) (hint : Option Value), ∀ (s₀ : MState) (F₀ P₀ : List Nat), TIn s₀ F₀ P₀ F₀ P₀ (Ochr.evalCtor (nf + 1) typed ty c h pts as hint) := by
  intros
  refine TIn.of_ple fun hFP => ?_
  unfold Ochr.evalCtor; tin_go ih with tin_forIn_list_mv tin_atLoc_gen tin_mapM_array_size_bind tin_ite_dep
  all_goals len_close

end Ochr.Meaning.Steps.Machine
