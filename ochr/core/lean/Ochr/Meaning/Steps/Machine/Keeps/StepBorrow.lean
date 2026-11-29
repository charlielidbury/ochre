import Ochr.Meaning.Steps.Machine.Keeps.IH

/-!
# The step of the induction for the tables' shape (lead53, docs/31 D308; generated from `Machine/Step*.lean`): borrows ([End], [Access], [Repack])

Each function at fuel `nf + 1`, its body walked by `keeps_go ih` (the induction hypothesis at `nf`).
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps

variable {nf : Nat}

theorem kstep_endBorrow (ih : MachineKeeps nf) :
    ∀ (l : Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.endBorrow ((nf + 1)) l) := by
  intro l
  unfold Ochr.endBorrow; keeps_go ih

theorem kstep_lentUnknown (ih : MachineKeeps nf) :
    ∀ (v : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.lentUnknown ((nf + 1)) v) := by
  intro v
  unfold Ochr.lentUnknown; keeps_go ih

theorem kstep_repackCheck (ih : MachineKeeps nf) :
    ∀ (what : String) (v : Value) (T : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.repackCheck ((nf + 1)) what v T) := by
  intro what v T
  unfold Ochr.repackCheck; keeps_go ih

theorem kstep_repackAt (ih : MachineKeeps nf) :
    ∀ (p : Place) (T : Value) (what : String), ∀ S₀ : MState, KeepsIn S₀ (Ochr.repackAt ((nf + 1)) p T what) := by
  intro p T what
  unfold Ochr.repackAt; keeps_go ih

theorem kstep_bodyReturns (ih : MachineKeeps nf) :
    ∀ (what : String) (v : Value) (T : Value) (lent : List Place) (lentWhat : String), ∀ S₀ : MState, KeepsIn S₀ (Ochr.bodyReturns ((nf + 1)) what v T lent lentWhat) := by
  intro what v T lent lentWhat
  unfold Ochr.bodyReturns; keeps_go ih

theorem kstep_endAll (ih : MachineKeeps nf) :
    ∀ S₀ : MState, KeepsIn S₀ (Ochr.endAll ((nf + 1))) := by
  unfold Ochr.endAll; keeps_go ih

theorem kstep_obsResult (ih : MachineKeeps nf) :
    ∀ (r : Value) (T : Option Value) (σw? : Option Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.obsResult ((nf + 1)) r T σw?) := by
  intro r T σw?
  unfold Ochr.obsResult; keeps_go ih

theorem kstep_endTopLoan (ih : MachineKeeps nf) :
    ∀ (l : Nat) (site : String) (p? : Option Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.endTopLoan ((nf + 1)) l site p?) := by
  intro l site p?
  unfold Ochr.endTopLoan; keeps_go ih

theorem kstep_accessPath (ih : MachineKeeps nf) :
    ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.accessPath ((nf + 1)) p) := by
  intro p
  unfold Ochr.accessPath; keeps_go ih

theorem kstep_accessInside (ih : MachineKeeps nf) :
    ∀ (p : Place) (owned : Bool), ∀ S₀ : MState, KeepsIn S₀ (Ochr.accessInside ((nf + 1)) p owned) := by
  intro p owned
  unfold Ochr.accessInside; keeps_go ih

theorem kstep_accessNeutralHead (ih : MachineKeeps nf) :
    ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.accessNeutralHead ((nf + 1)) p) := by
  intro p
  unfold Ochr.accessNeutralHead; keeps_go ih

end Ochr.Meaning.Steps.Machine
