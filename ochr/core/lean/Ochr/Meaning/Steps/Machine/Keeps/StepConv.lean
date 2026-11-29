import Ochr.Meaning.Steps.Machine.Keeps.IH

/-!
# The step of the induction for the tables' shape (lead53, docs/31 D308; generated from `Machine/Step*.lean`): the comparison

Each function at fuel `nf + 1`, its body walked by `keeps_go ih` (the induction hypothesis at `nf`).
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps

variable {nf : Nat}

theorem kstep_conv (ih : MachineKeeps nf) :
    ∀ (v : Value) (w : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.conv ((nf + 1)) v w) := by
  intro v w
  unfold Ochr.conv; keeps_go ih

theorem kstep_convList (ih : MachineKeeps nf) :
    ∀ (as : List Value) (bs : List Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.convList ((nf + 1)) as bs) := by
  intro as bs
  unfold Ochr.convList; keeps_go ih

theorem kstep_convTList (ih : MachineKeeps nf) :
    ∀ (as : List Term) (bs : List Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.convTList ((nf + 1)) as bs) := by
  intro as bs
  unfold Ochr.convTList; keeps_go ih

theorem kstep_convPi (ih : MachineKeeps nf) :
    ∀ (P : Value) (Q : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.convPi ((nf + 1)) P Q) := by
  intro P Q
  unfold Ochr.convPi; keeps_go ih

theorem kstep_convT (ih : MachineKeeps nf) :
    ∀ (t : Term) (u : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.convT ((nf + 1)) t u) := by
  intro t u
  unfold Ochr.convT; keeps_go ih

theorem kstep_convFn (ih : MachineKeeps nf) :
    ∀ (f : Value) (g : Value), ∀ S₀ : MState, KeepsIn S₀ (Ochr.convFn ((nf + 1)) f g) := by
  intro f g
  unfold Ochr.convFn; keeps_go ih

theorem kstep_convFnRun (ih : MachineKeeps nf) :
    ∀ (f : Value) (g : Value) (pf : Value) (cs : List Value) (hs : List Hint) (ds : List Term) (c : Term), ∀ S₀ : MState, KeepsIn S₀ (Ochr.convFnRun ((nf + 1)) f g pf cs hs ds c) := by
  intro f g pf cs hs ds c
  unfold Ochr.convFnRun; keeps_go ih

end Ochr.Meaning.Steps.Machine
