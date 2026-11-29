import Ochr.Meaning.Steps.Machine.Keeps.IH

/-!
# The step of the induction for the tables' shape (lead53, docs/31 D308; generated from `Machine/Step*.lean`): observations, Id, tail position, [Fix]

Each function at fuel `nf + 1`, its body walked by `keeps_go ih` (the induction hypothesis at `nf`).
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps

variable {nf : Nat}


theorem kstep_observe (ih : MachineKeeps nf) :
    ∀ (typed : Bool) (t : Term) (A : Value) (W : List Pos) (refs : List (Place × Value × Value)) (consumed : List Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.observe ((nf + 1)) typed t A W refs consumed) := by
  intro typed t A W refs consumed
  rw [observe_succ]; keeps_go ih

theorem kstep_idType (ih : MachineKeeps nf) :
    ∀ (typed : Bool) (A : Term) (t : Term) (u : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.idType ((nf + 1)) typed A t u) := by
  intro typed A t u
  unfold Ochr.idType; keeps_go ih

theorem kstep_stuckScrutinee (ih : MachineKeeps nf) :
    ∀ (t : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.stuckScrutinee ((nf + 1)) t) := by
  intro t
  unfold Ochr.stuckScrutinee; keeps_go ih

theorem kstep_findSplit (ih : MachineKeeps nf) :
    ∀ (f : String) (G : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.findSplit ((nf + 1)) f G) := by
  intro f G
  unfold Ochr.findSplit; keeps_go ih

theorem kstep_generalizeFound (ih : MachineKeeps nf) :
    ∀ (n : Value) (T : Value) (hn : ∀ l, n ≠ Value.sort l), ∀ S₀ : MState, KeepsIn S₀ (Ochr.generalizeFound ((nf + 1)) n T) := by
  intro n T hn
  unfold Ochr.generalizeFound; keeps_go ih

theorem kstep_splitTarget (ih : MachineKeeps nf) :
    ∀ (f : String), ∀ S₀ : MState, KeepsIn S₀ (Ochr.splitTarget ((nf + 1)) f) := by
  intro f
  unfold Ochr.splitTarget; keeps_go ih

theorem kstep_checkTail (ih : MachineKeeps nf) :
    ∀ (t : Term) (k : Value → Value → M Unit) (hk : ∀ r R, ∀ S₀ : MState, KeepsIn S₀ (k r R)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.checkTail ((nf + 1)) t k) := by
  intro t k hk
  unfold Ochr.checkTail; keeps_go ih

theorem kstep_checkTailAt (ih : MachineKeeps nf) :
    ∀ (t : Term) (k : Value → Value → M Unit) (hk : ∀ r R, ∀ S₀ : MState, KeepsIn S₀ (k r R)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.checkTailAt ((nf + 1)) t k) := by
  intro t k hk
  unfold Ochr.checkTailAt; keeps_go ih

theorem kstep_checkFix (ih : MachineKeeps nf) :
    ∀ (fv : Value) (cs : List Value) (t : Term) (capRec : Array (Option Nat)) (rd : List (DeclInfo × Value)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.checkFix ((nf + 1)) fv cs t capRec rd) := by
  intro fv cs t capRec rd
  unfold Ochr.checkFix; keeps_go ih

end Ochr.Meaning.Steps.Machine
