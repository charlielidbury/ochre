import Ochr.Meaning.Steps.Machine.Keeps.IH

/-!
# The step of the induction for the tables' shape (lead53, docs/31 D308; generated from `Machine/Step*.lean`): the join and stuck blocks

Each function at fuel `nf + 1`, its body walked by `keeps_go ih` (the induction hypothesis at `nf`).
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps

variable {nf : Nat}

theorem kstep_staticJoin (ih : MachineKeeps nf) :
    ∀ (mt : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.staticJoin ((nf + 1)) mt) := by
  intro mt
  unfold Ochr.staticJoin; keeps_go ih

theorem kstep_joinDrop (ih : MachineKeeps nf) :
    ∀ (mt : Term) (run : M (Value × Option Value)) (hrun : ∀ S₀ : MState, KeepsIn S₀ run), ∀ S₀ : MState, KeepsIn S₀ (Ochr.joinDrop ((nf + 1)) mt run) := by
  intro mt run hrun
  unfold Ochr.joinDrop; keeps_go ih

theorem kstep_joinCont (ih : MachineKeeps nf) :
    ∀ (mt : Term) (k : Value → Value → M Unit) (hk : ∀ r R, ∀ S₀ : MState, KeepsIn S₀ (k r R)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.joinCont ((nf + 1)) mt k) := by
  intro mt k hk
  unfold Ochr.joinCont; keeps_go ih

theorem kstep_joinEnds (ih : MachineKeeps nf) :
    ∀ (mt : Term) (tail : Bool) (run : M (Value × Option Value)) (hrun : ∀ S₀ : MState, KeepsIn S₀ run), ∀ S₀ : MState, KeepsIn S₀ (Ochr.joinEnds ((nf + 1)) mt tail run) := by
  intro mt tail run hrun
  unfold Ochr.joinEnds; keeps_go ih

theorem kstep_blockEntry (ih : MachineKeeps nf) :
    ∀ (mt : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.blockEntry ((nf + 1)) mt) := by
  intro mt
  unfold Ochr.blockEntry; keeps_go ih

theorem kstep_entryAccess (ih : MachineKeeps nf) :
    ∀ (capsS : Array (Place × Nat)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.entryAccess ((nf + 1)) capsS) := by
  intro capsS
  unfold Ochr.entryAccess; keeps_go ih

theorem kstep_dropAtJoin (ih : MachineKeeps nf) :
    ∀ (q : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.dropAtJoin ((nf + 1)) q) := by
  intro q
  unfold Ochr.dropAtJoin; keeps_go ih

theorem kstep_blockCaptures (ih : MachineKeeps nf) :
    ∀ (mt : Term) (armMovedAll : List Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.blockCaptures ((nf + 1)) mt armMovedAll) := by
  intro mt armMovedAll
  unfold Ochr.blockCaptures; keeps_go ih

theorem kstep_closeBlock (ih : MachineKeeps nf) :
    ∀ (mt : Term) (arms : List BlockArm) (harms : ∀ a ∈ arms, (∀ S₀ : MState, KeepsIn S₀ a.setup) ∧ ∀ r, ∀ S₀ : MState, KeepsIn S₀ (a.body r)) (B? : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.closeBlock ((nf + 1)) mt arms B?) := by
  intro mt arms harms B?
  unfold Ochr.closeBlock; keeps_go ih

end Ochr.Meaning.Steps.Machine
