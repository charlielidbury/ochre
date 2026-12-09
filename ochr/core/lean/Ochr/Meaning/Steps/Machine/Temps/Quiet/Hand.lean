import Ochr.Meaning.Steps.Machine.Temps.Quiet.IH

/-!
# The quiet operations' fact: the step written by hand (mc11)

`endBorrow`, the one function of the closure that writes a temporary in place: the REMAINDER (`setAt` at the borrow's
holder), a `KE` step by `KE.remainder` (`Quiet/Values.lean`). Its fill (`substEnv` at a loan) and its `.ended` lend are
`KE` steps through `qin_mapState` (`retK_substV_ke`, `retK_lendV_ke`).
-/

namespace Ochr.Meaning.Steps.Machine.Quiet

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.DecideScope

variable {nf : Nat}

/-- A write at any position: below the floor, at a temporary, the value written keeps or ends the anchor's. -/
theorem qin_setAt {s₀ : MState} {F P : List Nat} (p : Pos) (v : Value)
    (hv : ∀ f i, p = .temp f i → i < F.getD f 0 → ∀ w, tempAt s₀ f i = some w → KE w v) :
    QIn s₀ F P F P (setAt p v) := by
  cases p with
  | bind f i => exact qin_setAt_bind f i v
  | temp f i => exact qin_setAt_temp f i v (hv f i rfl)

theorem tsteps_remainder' {s₀ s : MState} {F P : List Nat} {f i l : Nat} {c rest : Value}
    (hc : (valAt s.env (.temp f i)).takeBorrow l = some (c, rest)) (hs : QAnc s₀ F P s) :
    i < F.getD f 0 → ∀ w, tempAt s₀ f i = some w → KE w rest := tsteps_remainder hs hc

theorem tsteps_remainder'' {s₀ s : MState} {F P : List Nat} {f i l : Nat} {u c rest : Value}
    (hv : valAt s.env (.temp f i) = u) (hc : u.takeBorrow l = some (c, rest)) (hs : QAnc s₀ F P s) :
    i < F.getD f 0 → ∀ w, tempAt s₀ f i = some w → KE w rest := tsteps_remainder hs (hv ▸ hc)

attribute [quiet] qin_setAt

macro "rem_close" : tactic => `(tactic| (injections; subst_vars; first
  | (apply tsteps_remainder' <;> assumption)
  | (apply tsteps_remainder'' <;> assumption)))

set_option maxHeartbeats 4000000 in
theorem qstep_endBorrow (ih : MachineQuiet nf) :
    ∀ (l : Nat), ∀ (s₀ : MState) (F₀ P₀ : List Nat), QIn s₀ F₀ P₀ F₀ P₀ (Ochr.endBorrow (nf + 1) l) := by
  intros
  refine QIn.of_ple fun hFP => ?_
  unfold Ochr.endBorrow; qin_go ih
  all_goals first | contradiction | rem_close

end Ochr.Meaning.Steps.Machine.Quiet
