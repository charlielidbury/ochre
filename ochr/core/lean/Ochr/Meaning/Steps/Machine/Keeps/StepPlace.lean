import Ochr.Meaning.Steps.Machine.Keeps.IH

/-!
# The step of the induction for the tables' shape (lead53, docs/31 D308; generated from `Machine/Step*.lean`): reads, borrows, assignments, drops, a place's type

Each function at fuel `nf + 1`, its body walked by `keeps_go ih` (the induction hypothesis at `nf`).
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps

variable {nf : Nat}

theorem kstep_openWrite (ih : MachineKeeps nf) :
    ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.openWrite ((nf + 1)) p) := by
  intro p
  unfold Ochr.openWrite; keeps_go ih

theorem kstep_readPlace (ih : MachineKeeps nf) :
    ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.readPlace ((nf + 1)) p) := by
  intro p
  unfold Ochr.readPlace; keeps_go ih

theorem kstep_copyRead (ih : MachineKeeps nf) :
    ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.copyRead ((nf + 1)) p) := by
  intro p
  unfold Ochr.copyRead; keeps_go ih

theorem kstep_borrowPlace (ih : MachineKeeps nf) :
    ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.borrowPlace ((nf + 1)) p) := by
  intro p
  unfold Ochr.borrowPlace; keeps_go ih

theorem kstep_assignPlace (ih : MachineKeeps nf) :
    ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.assignPlace ((nf + 1)) p) := by
  intro p
  unfold Ochr.assignPlace; keeps_go ih

theorem kstep_dropTopBind (ih : MachineKeeps nf) :
    ∀ S₀ : MState, KeepsIn S₀ (Ochr.dropTopBind ((nf + 1))) := by
  unfold Ochr.dropTopBind; keeps_go ih

theorem kstep_endLoansOfTopBind (ih : MachineKeeps nf) :
    ∀ (f : Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.endLoansOfTopBind ((nf + 1)) f) := by
  intro f
  unfold Ochr.endLoansOfTopBind; keeps_go ih

theorem kstep_dropValue (ih : MachineKeeps nf) :
    ∀ (v : Value) (T : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.dropValue ((nf + 1)) v T) := by
  intro v T
  unfold Ochr.dropValue; keeps_go ih

theorem kstep_endLoansOfTopTemp (ih : MachineKeeps nf) :
    ∀ S₀ : MState, KeepsIn S₀ (Ochr.endLoansOfTopTemp ((nf + 1))) := by
  unfold Ochr.endLoansOfTopTemp; keeps_go ih

theorem kstep_popFrame (ih : MachineKeeps nf) :
    ∀ S₀ : MState, KeepsIn S₀ (Ochr.popFrame ((nf + 1))) := by
  unfold Ochr.popFrame; keeps_go ih

theorem kstep_popBody (ih : MachineKeeps nf) :
    ∀ (start : Option Env) (v : Value) (T : Option Value) (site : String), ∀ S₀ : MState, KeepsIn S₀ (Ochr.popBody ((nf + 1)) start v T site) := by
  intro start v T site
  unfold Ochr.popBody; keeps_go ih

theorem kstep_placeTypeQ (ih : MachineKeeps nf) :
    ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.placeType? ((nf + 1)) p) := by
  intro p
  unfold Ochr.placeType?; keeps_go ih

theorem kstep_placeType (ih : MachineKeeps nf) :
    ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.placeType ((nf + 1)) p) := by
  intro p
  unfold Ochr.placeType; keeps_go ih

theorem kstep_natPlace (ih : MachineKeeps nf) :
    ∀ (q : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.natPlace ((nf + 1)) q) := by
  intro q
  unfold Ochr.natPlace; keeps_go ih

theorem kstep_projIn (ih : MachineKeeps nf) :
    ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.projIn ((nf + 1)) p) := by
  intro p
  unfold Ochr.projIn; keeps_go ih

theorem kstep_projMatch (ih : MachineKeeps nf) :
    ∀ (q : Place) (i : Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.projMatch ((nf + 1)) q i) := by
  intro q i
  unfold Ochr.projMatch; keeps_go ih

theorem kstep_projStep (ih : MachineKeeps nf) :
    ∀ (s : Place × Nat × (Place → Place)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.projStep ((nf + 1)) s) := by
  intro s
  unfold Ochr.projStep; keeps_go ih

theorem kstep_depFieldType (ih : MachineKeeps nf) :
    ∀ (d : IndDecl) (ps : List Value) (g : FieldRef) (q : Place) (declared : Bool), ∀ S₀ : MState, KeepsIn S₀ (Ochr.depFieldType ((nf + 1)) d ps g q declared) := by
  intro d ps g q declared
  unfold Ochr.depFieldType; keeps_go ih

end Ochr.Meaning.Steps.Machine
