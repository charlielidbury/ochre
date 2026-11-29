import Ochr.Meaning.Steps.Machine.Keeps.IH

/-!
# The step of the induction for the tables' shape (lead53, docs/31 D308; generated from `Machine/Step*.lean`): substitution and normal forms

Each function at fuel `nf + 1`, its body walked by `keeps_go ih` (the induction hypothesis at `nf`).
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps

variable {nf : Nat}

theorem kstep_substV (ih : MachineKeeps nf) :
    ∀ (x : Value) (r : Value) (v : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.substV ((nf + 1)) x r v) := by
  intro x r v
  unfold Ochr.substV; keeps_go ih

theorem kstep_substT (ih : MachineKeeps nf) :
    ∀ (x : Value) (r : Value) (t : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.substT ((nf + 1)) x r t) := by
  intro x r t
  unfold Ochr.substT; keeps_go ih

theorem kstep_substEnv (ih : MachineKeeps nf) :
    ∀ (x : Value) (r : Value) (types : Bool) (hx : types = true → ∀ l, x ≠ Value.sort l), ∀ S₀ : MState, KeepsIn S₀ (Ochr.substEnv ((nf + 1)) x r types) := by
  intro x r types hx
  unfold Ochr.substEnv; keeps_go ih

theorem kstep_nfSealed (ih : MachineKeeps nf) :
    ∀ (t : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.nfSealed ((nf + 1)) t) := by
  intro t
  unfold Ochr.nfSealed; keeps_go ih

end Ochr.Meaning.Steps.Machine
