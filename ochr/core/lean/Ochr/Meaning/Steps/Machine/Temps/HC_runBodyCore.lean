import Ochr.Meaning.Steps.Machine.Temps.Hand

/-!
# The temporaries' fact: the call family by hand (mc8)
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.DecideScope

variable {nf : Nat}

set_option maxHeartbeats 16000000 in
theorem tstep_runBodyCore (ih : MachineTemps nf) :
    ∀ (fv : Value) (cs : List Value) (t : Term) (rd : List (DeclInfo × Value)) (ws : Array Value) (B : Option Value) (self : Hint) (hs : List Hint) (ds : List Term) (c : Term) (dec : Option Nat) (body : Term) (blockRun : Option (Bool × Option Value)) (blockHint : Option (Option Value)), ∀ (s₀ : MState) (F₀ P₀ : List Nat), PLe F₀ (subTop (ws.size + 1) P₀) → TIn s₀ F₀ P₀ F₀ (subTop (ws.size + 1) P₀) (Ochr.runBodyCore (nf + 1) fv cs t rd ws B self hs ds c dec body blockRun blockHint) := by
  intros
  refine TIn.of_ple fun hFP => ?_
  unfold Ochr.runBodyCore; tin_go ih with tin_pure_bind

end Ochr.Meaning.Steps.Machine
