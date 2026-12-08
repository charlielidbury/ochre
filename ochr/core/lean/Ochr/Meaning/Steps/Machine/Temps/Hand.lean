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

/-- A write at any position: below the floor, at a temporary, the value written is a rewrite of the anchor's. -/
theorem tin_setAt {s₀ : MState} {F P : List Nat} (p : Pos) (v : Value)
    (hv : ∀ f i, p = .temp f i → i < F.getD f 0 → ∀ w, tempAt s₀ f i = some w → TSteps w v) :
    TIn s₀ F P F P (setAt p v) := by
  cases p with
  | bind f i => exact tin_setAt_bind f i v
  | temp f i => exact tin_setAt_temp f i v (hv f i rfl)

theorem tsteps_remainder' {s₀ s : MState} {F P : List Nat} {f i l : Nat} {c rest : Value}
    (hc : (valAt s.env (.temp f i)).takeBorrow l = some (c, rest)) (hs : Anc s₀ F P s) :
    i < F.getD f 0 → ∀ w, tempAt s₀ f i = some w → TSteps w rest := tsteps_remainder hs hc

theorem tsteps_content {s₀ s : MState} {F P : List Nat} {f i l nf : Nat} {c rest T σ : Value}
    (hc : (valAt s.env (.temp f i)).takeBorrow l = some (c, rest)) (hσ : Ret (Ochr.absOf nf T) σ) (hs : Anc s₀ F P s) :
    i < F.getD f 0 → ∀ w, tempAt s₀ f i = some w → TSteps w ((valAt s.env (.temp f i)).setBorrowContent l σ) := by
  intro hi w hw
  obtain ⟨v₁, hv₁, hst⟩ := hs.2.2.1 f i w hi hw
  obtain ⟨fr, hfr, hi₁⟩ := tempAt_some hv₁
  have e : valAt s.env (.temp f i) = v₁ := by simp [valAt, getElem!_def, hfr, hi₁]
  rw [e] at hc ⊢
  exact hst.tail (.content nf l T σ (by rw [hc]; rfl) hσ)

theorem tin_absOf_bind {α : Type} {s₀ : MState} {F P F' P' : List Nat} {n : Nat} {T : Value} {k : Value → M α}
    (hk : ∀ σ, Ret (Ochr.absOf n T) σ → TIn s₀ F P F' P' (k σ)) : TIn s₀ F P F' P' (Ochr.absOf n T >>= k) :=
  tin_bind_ret (tin_absOf _ _) ⟨fun s f l a s' f' l' h => ⟨s, f, l, s', f', l', h⟩⟩ hk

attribute [temps] tin_setAt tin_absOf_bind

/-- The write of a borrow's remainder or content where the state read held it: a rewrite of the anchor's value. -/
theorem tsteps_remainder'' {s₀ s : MState} {F P : List Nat} {f i l : Nat} {u c rest : Value}
    (hv : valAt s.env (.temp f i) = u) (hc : u.takeBorrow l = some (c, rest)) (hs : Anc s₀ F P s) :
    i < F.getD f 0 → ∀ w, tempAt s₀ f i = some w → TSteps w rest := tsteps_remainder hs (hv ▸ hc)

macro "rem_close" : tactic => `(tactic| (injections; subst_vars; first
  | (apply tsteps_remainder' <;> assumption)
  | (apply tsteps_remainder'' <;> assumption)
  | (apply tsteps_content <;> assumption)))

set_option maxHeartbeats 4000000 in
theorem tstep_endBorrow (ih : MachineTemps nf) :
    ∀ (l : Nat), ∀ (s₀ : MState) (F₀ P₀ : List Nat), TIn s₀ F₀ P₀ F₀ P₀ (Ochr.endBorrow (nf + 1) l) := by
  intros
  refine TIn.of_ple fun hFP => ?_
  unfold Ochr.endBorrow; tin_go ih
  all_goals first | contradiction | rem_close

set_option maxHeartbeats 4000000 in
theorem tstep_unknownLent (ih : MachineTemps nf) :
    ∀ (what : String) (ls : List Nat), ∀ (s₀ : MState) (F₀ P₀ : List Nat), TIn s₀ F₀ P₀ F₀ P₀ (Ochr.unknownLent (nf + 1) what ls) := by
  intros
  refine TIn.of_ple fun hFP => ?_
  unfold Ochr.unknownLent; tin_go ih
  all_goals first | contradiction | rem_close

end Ochr.Meaning.Steps.Machine
