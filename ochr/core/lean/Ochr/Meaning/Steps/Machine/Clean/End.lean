import Ochr.Meaning.Steps.Machine.Clean.MkEq

/-!
# The end of a borrow (`endBorrow`, [End]) keeps the state clean (mc4, 2026-12-06)

From `repackCheck`'s field and `substEnv … false`'s (the loan's fill) at the fuel below. The borrow's content and the
value left behind (`takeBorrow`) are sub-values of a clean value of Ω, so clean; the stored type read for [Repack] is a
clean type of a clean state.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Machine

/-- `repackCheck`'s field at fuel `n` (role table: a clean value, a clean type; nothing returned). -/
def FRepackCheck (n : Nat) : Prop :=
  ∀ (what : String) (v T : Value) (A : MState), ValClean A.absTy.size v → TyClean A.absTy.size T →
    CleanInA A (Ochr.repackCheck n what v T)

/-- `substEnv … false`'s field at fuel `n` (`MachineClean.substEnv` without types: a loan filled by a clean value). -/
def FSubstEnvF (n : Nat) : Prop :=
  ∀ (l : Nat) (r : Value) (A : MState), ValClean A.absTy.size r → r.hasBorrow = false →
    CleanInA A (Ochr.substEnv n (.loan l) r false)

theorem substEnvF_step {n : Nat} (hV : FSubstV n) : FSubstEnvF (n + 1) :=
  fun l _ A hr hrb => substEnv_vals_step hV _ _ A ⟨hr, Or.inr ⟨l, rfl⟩, hrb⟩

theorem takeBorrow_none_nb {l : Nat} : ∀ {w : Value}, w.hasBorrow = false → w.takeBorrow l = none
  | .borrow _ _, h => by simp [Value.hasBorrow, Value.anyAtom] at h
  | .succ w, h => by
    have : w.hasBorrow = false := by simpa [Value.hasBorrow, Value.anyAtom] using h
    simp [Value.takeBorrow, takeBorrow_none_nb this]
  | .zero, _ | .unit, _ | .gfn _, _ | .clo _ _ _, _ | .tPi _ _ _, _ | .loan _, _ | .gloan _ _, _ | .bot, _
  | .abs _, _ | .proof, _ | .tNat, _ | .tUnit, _ | .sort _, _ | .tRef _, _ | .tEq _ _ _, _ | .sealed _, _
  | .tInd _ _, _ | .ind _ _ _ _ _, _ => by simp [Value.takeBorrow]

/-- With no borrow below its root, a value gives up the borrow `ℓ` only at its root, leaving `⊥` (mc13: the copy of the
temporaries lane's `takeBorrow_nbbr`, which this lane does not import); the content holds no borrow. -/
theorem takeBorrow_root {l : Nat} {w c r : Value} (hb : w.borrowBelowRoot = false) (h : w.takeBorrow l = some (c, r)) :
    c.hasBorrow = false ∧ r = .bot := by
  cases w with
  | borrow m w =>
    simp only [Value.borrowBelowRoot] at hb
    simp only [Value.takeBorrow, takeBorrow_none_nb hb, Option.map_none] at h
    split at h
    · cases h; exact ⟨hb, rfl⟩
    · cases h
  | _ =>
    simp only [Value.borrowBelowRoot] at hb
    rw [takeBorrow_none_nb hb] at h; cases h

/-- The borrow's content and what is left behind are clean when the value was. -/
theorem valClean_takeBorrow {n l : Nat} {v c rest : Value} (hv : ValClean n v) (h : v.takeBorrow l = some (c, rest)) :
    ValClean n c ∧ ValClean n rest := by
  revert c rest
  fun_induction Value.takeBorrow l v <;> intro c rest h
  · cases h; exact ⟨valClean_borrow.1 hv, tyClean_bot'.1⟩
  · rename_i ih
    obtain ⟨⟨c', w'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
    cases h2
    obtain ⟨hc, hw⟩ := ih (valClean_borrow.1 hv) h1
    exact ⟨hc, valClean_borrow.2 hw⟩
  · rename_i ih
    obtain ⟨⟨c', w'⟩, h1, h2⟩ := Option.map_eq_some_iff.1 h
    cases h2
    obtain ⟨hc, hw⟩ := ih (valClean_succ.1 hv) h1
    exact ⟨hc, valClean_succ.2 hw⟩
  · cases h

/-- A binding's stored type in a clean state is a clean type. -/
theorem cleanInA_tyAt {A : MState} (p : Pos) :
    CleanInA A (tyAt p) (fun T s => ∀ T', T = some T' → TyClean s.absTy.size T') := by
  cases p with
  | bind f i =>
    unfold tyAt
    refine cleanInA_get_bind fun s hs => cleanInA_pure _ fun s' hs' T' hT => ?_
    have hfr : FrClean s.absTy.size s.env[f]! := by
      by_cases hf : f < s.env.size
      · rw [getElem!_pos s.env f hf]; exact hs.clean.frame (Array.getElem_mem_toList ..)
      · rw [getElem!_neg s.env f hf]; exact FrClean.default _
    by_cases hi : i < s.env[f]!.binds.size
    · rw [getElem!_pos s.env[f]!.binds i hi] at hT
      exact ((hfr.2 _ (Array.getElem_mem_toList ..)).2.1 T' hT).mono hs'.le
    · rw [getElem!_neg s.env[f]!.binds i hi] at hT; cases hT
  | temp f i => unfold tyAt; exact cleanInA_pure _ fun _ _ T' hT => by cases hT

/-- **The end of a borrow's step**: from `repackCheck`'s and `substEnv … false`'s fields at the fuel below. -/
theorem endBorrow_step {n : Nat} (hR : FRepackCheck n) (hS : FSubstEnvF n) (l : Nat) (A : MState) :
    CleanInA A (Ochr.endBorrow (n + 1) l) := by
  unfold Ochr.endBorrow
  refine cleanInA_get_bind fun s0 hs0 => ?_
  -- the content's fill and the loans' re-marking, after the place is written
  have hTail : ∀ (p : Pos) (c rest : Value) (B : MState), s0.absTy.size ≤ B.absTy.size →
      ValClean s0.absTy.size c → ValClean s0.absTy.size rest → c.hasBorrow = false → rest.borrowBelowRoot = false →
      CleanInA B (do
        setAt p rest
        Ochr.substEnv n (Value.loan l) c false
        let s ← get
        lendEnv n (LendOp.ended l (liveLoansIn s.env c))) := by
    intro p c rest B hB hc hr hcb hrb
    refine cleanInA_bind (cleanInA_setAt p (hr.mono hB) hrb) fun _ s₁ hs₁ _ => ?_
    refine cleanInA_bind (hS l c s₁ (hc.mono (Nat.le_trans hB hs₁.le)) hcb) fun _ s₂ hs₂ _ => ?_
    exact cleanInA_get_bind fun s₃ _ => cleanInA_lendEnv _ _
  have herr : ∀ {β : Type} (m : String) (k : PUnit → M β) (B : MState), CleanInA B (err m >>= k) :=
    fun m k B => cleanInA_bind (P := fun _ _ => False) (cleanInA_err m) fun _ _ _ h => h.elim
  extract_lets env
  split
  · exact cleanInA_pure _ fun _ _ => trivial
  rename_i p hp
  have hv : ValClean s0.absTy.size (valAt env p) := hs0.clean.valAt_clean p
  have hvr : (valAt env p).borrowBelowRoot = false := hs0.clean.valAt_root p
  clear_value env
  refine cleanInA_get_bind fun s1 hs1 => ?_
  extract_lets jp
  -- the join point after the [Id-typestate] check: the borrow taken out, [Repack], the moved-out check, the tail
  have hjp : ∀ u (B : MState), s0.absTy.size ≤ B.absTy.size → CleanInA B (jp u) := by
    intro u B hB
    simp (config := { zeta := false }) only [jp]
    split
    · exact cleanInA_pure _ fun _ _ => trivial
    rename_i c rest hcr
    obtain ⟨hc, hrest⟩ := valClean_takeBorrow hv hcr
    obtain ⟨hcb, hrb⟩ := takeBorrow_root hvr hcr
    refine cleanInA_get_bind fun s2 hs2 => ?_
    extract_lets jpTail jpErr jpHole
    have hTl : ∀ u (B' : MState), s0.absTy.size ≤ B'.absTy.size → CleanInA B' (jpTail u) := by
      intro u B' hB'
      simp (config := { zeta := false }) only [jpTail]
      exact hTail p c rest B' hB' hc hrest hcb (by rw [hrb]; rfl)
    clear_value jpTail
    have hEr : ∀ u (B' : MState), CleanInA B' (jpErr u) := by
      intro u B'
      simp (config := { zeta := false }) only [jpErr]
      exact herr _ _ _
    clear_value jpErr
    have hHo : ∀ u (B' : MState), s0.absTy.size ≤ B'.absTy.size → CleanInA B' (jpHole u) := by
      intro u B' hB'
      simp only [jpHole]
      repeat' first
        | exact hEr _ _
        | exact hTl _ _ hB'
        | exact herr _ _ _
        | split
    clear_value jpHole
    split
    · refine cleanInA_bind (cleanInA_tyAt p) fun T s3 hs3 hT => ?_
      split
      · rename_i A' heqT
        simp only [Prod.mk.injEq] at heqT
        have hTA := tyClean_iff.1 (hT _ heqT.2)
        have sA := valClean_tRef.1 hTA.1
        refine cleanInA_bind (hR _ c A' s3 (hc.mono (by clean_facts; omega)) (tyClean_iff.2 ⟨sA.1, sA.2.2,
          by simpa only [hasBorrow_eq, Value.anyAtom, borrowAtom, Bool.false_or] using hTA.2.2⟩))
          fun _ _ _ _ => hHo _ _ (by clean_facts; omega)
      · exact hHo _ _ (by clean_facts; omega)
    · exact hHo _ _ (by clean_facts; omega)
  clear_value jp
  repeat' first
    | exact hjp _ _ (by clean_facts; omega)
    | exact herr _ _ _
    | refine cleanInA_bind (cleanInA_fire _ _) fun _ _ _ _ => ?_
    | split

end Ochr.Meaning.Steps.Form.Master
