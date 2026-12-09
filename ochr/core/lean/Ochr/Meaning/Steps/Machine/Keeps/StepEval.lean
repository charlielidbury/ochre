import Ochr.Meaning.Steps.Machine.Keeps.IH

/-!
# The step of the induction for the tables' shape (lead53, docs/31 D308; generated from `Machine/Step*.lean`): evaluation

Each function at fuel `nf + 1`, its body walked by `keeps_go ih` (the induction hypothesis at `nf`).
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps

variable {nf : Nat}

theorem kstep_mkEqM (ih : MachineKeeps nf) :
    ∀ (A : Value) (a : Value) (b : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.mkEqM ((nf + 1)) A a b) := by
  intro A a b
  unfold Ochr.mkEqM; keeps_go ih

theorem kstep_rewriteGoal (ih : MachineKeeps nf) :
    ∀ (rev : Bool) (h : Term) (G : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.rewriteGoal ((nf + 1)) rev h G) := by
  intro rev h G
  unfold Ochr.rewriteGoal; keeps_go ih

theorem kstep_expectTy (ih : MachineKeeps nf) :
    ∀ (what : String) (T : Option Value) (A : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.expectTy ((nf + 1)) what T A) := by
  intro what T A
  unfold Ochr.expectTy; keeps_go ih

theorem kstep_eval (ih : MachineKeeps nf) :
    ∀ (typed : Bool) (t : Term) (hint : Option Value) (given : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.eval ((nf + 1)) typed t hint given) := by
  intro typed t hint given
  unfold Ochr.eval; keeps_go ih

theorem kstep_evalAt (ih : MachineKeeps nf) :
    ∀ (typed : Bool) (t : Term) (hint : Option Value) (given : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.evalAt ((nf + 1)) typed t hint given) := by
  intro typed t hint given
  unfold Ochr.evalAt; keeps_go ih

theorem kstep_jMotiveAt (ih : MachineKeeps nf) :
    ∀ (A : Term) (P : Term) (av : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.jMotiveAt ((nf + 1)) A P av) := by
  intro A P av
  unfold Ochr.jMotiveAt; keeps_go ih

set_option maxHeartbeats 4000000 in
theorem kstep_evalCore (ih : MachineKeeps nf) :
    ∀ (typed : Bool) (t : Term) (hint : Option Value) (given : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.evalCore ((nf + 1)) typed t hint given) := by
  intro typed t hint given
  unfold Ochr.evalCore; keeps_go ih

theorem kstep_lentProofAssign (ih : MachineKeeps nf) :
    ∀ (p : Place) (u : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.lentProofAssign ((nf + 1)) p u) := by
  intro p u
  unfold Ochr.lentProofAssign; keeps_go ih

theorem kstep_evalTInd (ih : MachineKeeps nf) :
    ∀ (typed : Bool) (n : String) (as : List Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.evalTInd ((nf + 1)) typed n as) := by
  intro typed n as
  unfold Ochr.evalTInd; keeps_go ih

theorem kstep_evalParams (ih : MachineKeeps nf) :
    ∀ (n : String) (as : List Term) (typed : Bool), ∀ S₀ : MState, KeepsIn S₀ (Ochr.evalParams ((nf + 1)) n as typed) := by
  intro n as typed
  unfold Ochr.evalParams; keeps_go ih

theorem kstep_checkParams (ih : MachineKeeps nf) :
    ∀ (d : IndDecl) (n : String) (vs : Array Value) (tys : Array (Option Value)), ∀ S₀ : MState, KeepsIn S₀ (Ochr.checkParams ((nf + 1)) d n vs tys) := by
  intro d n vs tys
  unfold Ochr.checkParams; keeps_go ih

set_option maxHeartbeats 4000000 in
theorem kstep_evalCtor (ih : MachineKeeps nf) :
    ∀ (typed : Bool) (ty : String) (c : Nat) (h : Hint) (pts : List Term) (as : List Term) (hint : Option Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.evalCtor ((nf + 1)) typed ty c h pts as hint) := by
  intro typed ty c h pts as hint
  unfold Ochr.evalCtor; keeps_go ih

end Ochr.Meaning.Steps.Machine
