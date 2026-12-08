import Ochr.Meaning.Steps.Machine.Temps.IH

/-!
# The temporaries' fact: the steps written by hand (mc8)

`refine` (the one named stand-in, `RefineLoanFree`), `checkFix` (its tail check makes no claim; the whole state is
restored at its end), and the functions that write a temporary in place or move the profile by a count the walk cannot
see (`Temps/gen/hand.txt`).
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.DecideScope

variable {nf : Nat}

/-- **The one named stand-in** (RULING-mc8-1): a successful run of `refine σ r` has `r` holding no loan and no mark.
In the checker's terms, so that it becomes a theorem by unfolding at the checker's test in `refine` (`if
r.hasLoanOrMark then err …` as its first line after the fuel; D156's principle: a value that enters a record, here
`refs`, holds no loan and no mark, tested where it is recorded). -/
def RefineLoanFree : Prop :=
  ∀ nf σ r s f l u s' f' l', runAll (Ochr.refine nf σ r) s f l = ((.ok (.ok (u, s')), f'), l') → LF r

/-- A refinement recorded: the records still hold no loan. -/
theorem Anc.push_ref {s₀ s s' : MState} {F P : List Nat} (h : Anc s₀ F P s) {σ : Nat} {r : Value} (hr : LF r)
    (e₁ : s'.env = s.env) (e₂ : s'.refs = (σ, r) :: s.refs) : Anc s₀ F P s' := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨by rw [prof_of_env e₁, h₁], h₂, fun f i v hi hv => ?_, fun p hp => ?_⟩
  · obtain ⟨v', h', hs⟩ := h₃ f i v hi hv
    exact ⟨v', by rw [tempAt_of_env e₁]; exact h', hs⟩
  · rw [e₂] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hr
    · exact h₄ p hp

theorem tstep_refine (hR : RefineLoanFree) (ih : MachineTemps nf) :
    ∀ (σ : Nat) (r : Value), ∀ (s₀ : MState) (F₀ P₀ : List Nat), TIn s₀ F₀ P₀ F₀ P₀ (Ochr.refine (nf + 1) σ r) := by
  intro σ r s₀ F₀ P₀ s f l a s' f' l' hs h
  have hr : LF r := hR _ _ _ _ _ _ _ _ _ _ h
  have key : TIn s₀ F₀ P₀ F₀ P₀ (Ochr.refine (nf + 1) σ r) := by
    refine TIn.of_ple fun hFP => ?_
    unfold Ochr.refine; tin_go ih
    all_goals (rename_i s₁ hs₁; exact Anc.push_ref hs₁ hr rfl rfl)
  exact key s f l a s' f' l' hs h

set_option maxHeartbeats 4000000 in
/-- `checkFix`: its tail check makes no claim, and the whole state is restored at its end. -/
theorem tstep_checkFix (ih : MachineTemps nf) :
    ∀ (fv : Value) (cs : List Value) (t : Term) (capRec : Array (Option Nat)) (rd : List (DeclInfo × Value)),
    ∀ (s₀ : MState) (F₀ P₀ : List Nat), TIn s₀ F₀ P₀ F₀ P₀ (Ochr.checkFix (nf + 1) fv cs t capRec rd) := by
  intros
  unfold Ochr.checkFix; tin_go! ih

end Ochr.Meaning.Steps.Machine
