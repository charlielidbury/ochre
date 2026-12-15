import Ochr.Meaning.Steps.Machine.Keeps.IH

/-!
# The step of the induction for the tables' shape (lead53, docs/31 D308; generated from `Machine/Step*.lean`): matches, refinement, generalisation

Each function at fuel `nf + 1`, its body walked by `keeps_go ih` (the induction hypothesis at `nf`).
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps

variable {nf : Nat}

theorem kstep_refine (ih : MachineKeeps nf) :
    ∀ (σ : Nat) (r : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.refine ((nf + 1)) σ r) := by
  intro σ r
  unfold Ochr.refine; keeps_go ih

theorem kstep_evalMatch (ih : MachineKeeps nf) :
    ∀ (typed : Bool) (p : Place) (z : Term) (s : Term) (expected : Option Value) (tail : Bool), ∀ S₀ : MState, KeepsIn S₀ (Ochr.evalMatch ((nf + 1)) typed p z s expected tail) := by
  intro typed p z s expected tail
  unfold Ochr.evalMatch; keeps_go ih

theorem kstep_natScrutinee (ih : MachineKeeps nf) :
    ∀ (p : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.natScrutinee ((nf + 1)) p) := by
  intro p
  unfold Ochr.natScrutinee; keeps_go ih

theorem kstep_generalizeNeutral (ih : MachineKeeps nf) :
    ∀ (p : Place) (n : Value) (hn : ∀ l, n ≠ Value.sort l), ∀ S₀ : MState, KeepsIn S₀ (Ochr.generalizeNeutral ((nf + 1)) p n) := by
  intro p n hn
  unfold Ochr.generalizeNeutral; keeps_go ih

theorem kstep_renormAll (ih : MachineKeeps nf) :
    ∀ S₀ : MState, KeepsIn S₀ (Ochr.renormAll ((nf + 1))) := by
  unfold Ochr.renormAll; keeps_go ih

theorem kstep_renormV (ih : MachineKeeps nf) :
    ∀ (v : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.renormV ((nf + 1)) v) := by
  intro v
  unfold Ochr.renormV; keeps_go ih

theorem kstep_renormT (ih : MachineKeeps nf) :
    ∀ (t : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.renormT ((nf + 1)) t) := by
  intro t
  unfold Ochr.renormT; keeps_go ih

theorem kstep_splitThenClose (ih : MachineKeeps nf) :
    ∀ (p : Place) (z : Term) (s : Term) (σ : Option Nat) (expected : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.splitThenClose ((nf + 1)) p z s σ expected) := by
  intro p z s σ expected
  unfold Ochr.splitThenClose; keeps_go ih

theorem kstep_splitArmsThenClose (ih : MachineKeeps nf) :
    ∀ (mt : Term) (σ? : Option Nat) (p : Place) (arms : List (M Value × Term)) (harms : ∀ a ∈ arms, ∀ S₀ : MState, KeepsIn S₀ a.1) (expected : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.splitArmsThenClose ((nf + 1)) mt σ? p arms expected) := by
  intro mt σ? p arms harms expected
  unfold Ochr.splitArmsThenClose; keeps_go ih

theorem kstep_blockCall (ih : MachineKeeps nf) :
    ∀ (typed : Bool) (mt : Term) (p : Place) (arms : List (M Value × Term)) (harms : ∀ a ∈ arms, ∀ S₀ : MState, KeepsIn S₀ a.1) (expected : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.blockCall ((nf + 1)) typed mt p arms expected) := by
  intro typed mt p arms harms expected
  unfold Ochr.blockCall; keeps_go ih

theorem kstep_ctorRefinement (ih : MachineKeeps nf) :
    ∀ (d : IndDecl) (ps : List Value) (c : Nat), ∀ S₀ : MState, KeepsIn S₀ (Ochr.ctorRefinement ((nf + 1)) d ps c) := by
  intro d ps c
  unfold Ochr.ctorRefinement; keeps_go ih

theorem kstep_scrutType (ih : MachineKeeps nf) :
    ∀ (p : Place) (ty : String), ∀ S₀ : MState, KeepsIn S₀ (Ochr.scrutType ((nf + 1)) p ty) := by
  intro p ty
  unfold Ochr.scrutType; keeps_go ih

theorem kstep_evalMatchByType (ih : MachineKeeps nf) :
    ∀ (typed : Bool) (p : Place) (ty : String) (arms : List (Hint × Term)) (expected : Option Value) (tail : Bool), ∀ S₀ : MState, KeepsIn S₀ (Ochr.evalMatchByType ((nf + 1)) typed p ty arms expected tail) := by
  intro typed p ty arms expected tail
  unfold Ochr.evalMatchByType; keeps_go ih

theorem kstep_evalMatchInd (ih : MachineKeeps nf) :
    ∀ (typed : Bool) (p : Place) (ty : String) (arms : List (Hint × Term)) (expected : Option Value) (tail : Bool), ∀ S₀ : MState, KeepsIn S₀ (Ochr.evalMatchInd ((nf + 1)) typed p ty arms expected tail) := by
  intro typed p ty arms expected tail
  unfold Ochr.evalMatchInd; keeps_go ih

theorem kstep_etaInPlace (ih : MachineKeeps nf) :
    ∀ (σ : Nat) (d : IndDecl) (ps : List Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.etaInPlace ((nf + 1)) σ d ps) := by
  intro σ d ps
  unfold Ochr.etaInPlace; keeps_go ih

theorem kstep_etaPlace (ih : MachineKeeps nf) :
    ∀ (q : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.etaPlace ((nf + 1)) q) := by
  intro q
  unfold Ochr.etaPlace; keeps_go ih

theorem kstep_movedPlace (ih : MachineKeeps nf) :
    ∀ (q : Place), ∀ S₀ : MState, KeepsIn S₀ (Ochr.movedPlace ((nf + 1)) q) := by
  intro q
  unfold Ochr.movedPlace; keeps_go ih

end Ochr.Meaning.Steps.Machine
