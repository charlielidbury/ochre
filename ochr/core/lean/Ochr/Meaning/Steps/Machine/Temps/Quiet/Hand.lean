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

/-! ### The call's argument positions (mc12: `closeCall` joined the closure, RULING-mc12-1; ported from `Temps/Hand.lean`) -/

theorem qinr_err_bind {α β : Type} {s₀ : MState} {F P F' P' : List Nat} {Q : β → Prop} (m : String) (k : α → M β) :
    TInR s₀ F P F' P' (err m >>= k) Q := by
  intro s f l a s' f' l' _ h; cases h

theorem getD_subTopQ {P : List Nat} (hP : P ≠ []) (k : Nat) :
    (subTop k P).getD (topOf P) 0 = P.getD (topOf P) 0 - k := by
  have hlt : topOf P < P.length := by unfold topOf; have := List.length_pos_iff.mpr hP; omega
  simp [subTop, subAt, getD_modify, hlt]

/-- **A call's argument position lies above the floor** (the call's temporaries are taken off above it): `closeCall`'s
writes `setAt (callArgPos f0 n i) .bot` are at the call's own arguments, so they keep every temporary below the floor. -/
theorem qin_callArgPos_bind {α : Type} {s₀ : MState} {F P F' P' : List Nat} {f n i : Nat} {k : Pos → M α}
    (hF : PLe F (subTop (n + 1) P)) (hf : f = topOf P)
    (hk : ∀ f' j, F.getD f' 0 ≤ j → QIn s₀ F P F' P' (k (.temp f' j))) :
    QIn s₀ F P F' P' (callArgPos f n i >>= k) := by
  refine qin_bind_r (Q := fun p => ∃ f' j, p = .temp f' j ∧ F.getD f' 0 ≤ j) ?_ fun p ⟨f', j, e, hj⟩ => e ▸ hk f' j hj
  unfold callArgPos
  refine tinr_get_bind fun s hs => ?_
  dsimp only
  split
  · first | exact qinr_err_bind _ _ | exact tinr_err _
  · rename_i hc
    refine tinr_pure ⟨f, s.env[f]!.temps.size - n + i, rfl, ?_⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt, Nat.not_le] at hc
    by_cases hP : P = []
    · subst hP
      have h0 : (subTop (n + 1) ([] : List Nat)).length = 0 := by simp [subTop, subAt]
      have : F = [] := List.eq_nil_of_length_eq_zero (by have := hF.1; omega)
      subst this; simp
    · have hlt : f < P.length := by subst hf; unfold topOf; have := List.length_pos_iff.mpr hP; omega
      have hPf : P.getD f 0 = s.env[f]!.temps.size := by
        rw [← hs.1, prof_getD]
        have : f < s.env.size := by rw [← hs.1] at hlt; simpa [prof] using hlt
        simp [getElem!_def, Array.getElem?_eq_getElem this]
      have h2 := hF.2 f
      rw [hf, getD_subTopQ hP, ← hf] at h2
      rw [← hPf] at hc ⊢
      omega

attribute [quiet] qin_callArgPos_bind

end Ochr.Meaning.Steps.Machine.Quiet
