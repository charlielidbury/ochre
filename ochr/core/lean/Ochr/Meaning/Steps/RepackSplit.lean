import Ochr.Meaning.Steps.MasterPlace
import Ochr.Meaning.Steps.DropRuns

/-!
# [Repack]'s run, inverted (lead114)

`RepackSplitC` (Steps/MasterPlace.lean, OPEN.md row 233) is the inversion of the checker's own `repackAt` and
`repackCheck`: where "read whole" passes at `p`, `content? p` gave `none`, `⊥`, or a content where [Repack] skipped
(`hasDependent` answered `false`) or passed its full test (`lentUnknown`, then `packedErr` answering `none`). PROVED
here by unfolding (the machine lane's `Runs` inversions: `Runs.bind_inv`, `runs_content?_inv`, `runs_err_false`).
`repackPlainG_of'` is then `RepackPlainG` from the three facts, one per exit, that remain.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps

/-- An exhausted run returns nothing. -/
theorem runs_exhausted_false {α : Type} {m : String} {a : α} {st st' : MState} {b : Nat}
    (h : Runs (exhausted m : M α) st b a st') : False := by
  obtain ⟨L, left, log, h⟩ := h
  simp [runMachineL_exhausted] at h

/-- **`RepackSplitC` PROVED**: [Repack]'s run, inverted. -/
theorem repackSplitC : RepackSplitC := by
  intro n p T st₁ ⟨b, st', h⟩
  unfold Ochr.repackAt at h
  cases n with
  | zero => exact (runs_exhausted_false h).elim
  | succ k =>
    obtain ⟨o, st₂, b₂, hc, h2⟩ := Runs.bind_inv h
    obtain ⟨hst, -⟩ := runs_content?_inv hc
    rw [hst] at h2
    refine ⟨o, ⟨b, _, hc⟩, ?_⟩
    rcases o with _ | v
    · exact .inl rfl
    by_cases hv : v = .bot
    · exact .inr (.inl (by rw [hv]))
    refine .inr (.inr ⟨v, rfl, ?_⟩)
    simp only [] at h2
    split at h2
    · exfalso
      rename_i hm
      cases v <;> simp_all
    obtain ⟨_, st₃, b₃, hpp, h3⟩ := Runs.bind_inv h2
    rw [runs_ppPlace_inv hpp] at h3
    clear h2 hpp
    unfold Ochr.repackCheck at h3
    split at h3
    case h_2 => exact (runs_exhausted_false h3).elim
    split at h3
    rename_i v₁ T₁ heq
    have e : repackStrip v T = (v₁, T₁) := by
      unfold repackStrip
      first | exact heq | (rw [← heq]; rfl)
    obtain ⟨bd, st₄, b₄, hhd, h4⟩ := Runs.bind_inv h3
    cases bd with
    | false => exact .inl ⟨b₃, st₄, by rw [e]; exact hhd⟩
    | true =>
      simp only [Bool.not_true, Bool.false_eq_true, if_false] at h4
      obtain ⟨w', st₅, b₅, hlu, h5⟩ := Runs.bind_inv h4
      obtain ⟨u, st₆, b₆, hfi, h6⟩ := Runs.bind_inv h5
      obtain ⟨o', st₇, b₇, hpe, h7⟩ := Runs.bind_inv h6
      cases o' with
      | some m => exact (runs_err_false h7).elim
      | none =>
        exact .inr ⟨b₃, b₄, b₅, b₆, _, st₄, st₅, st₆, st₇, w', _, by rw [e]; exact hhd, by rw [e]; exact hlu, hfi,
          by rw [e]; exact hpe⟩

/-- **[Repack]'s check, inverted** (lead145; CHECKER; PROVED): a passing `repackCheck … v T` skipped (`hasDependent`
false after the root-borrow step) or passed its full test. `repackSplitC`'s last part on its own: the split of
`RepackEndM` (the end's re-test, `EndRetest`) into the read's SKIP and FULL questions. -/
theorem repackCheck_split {n : Nat} {what : String} {v T : Value} {st st' : MState} {b : Nat}
    (h : Runs (Ochr.repackCheck n what v T) st b () st') : RepackSkipped T st v ∨ RepackPassed T st v := by
  unfold Ochr.repackCheck at h
  split at h
  case h_2 => exact (runs_exhausted_false h).elim
  split at h
  rename_i v₁ T₁ heq
  have e : repackStrip v T = (v₁, T₁) := by
    unfold repackStrip
    first | exact heq | (rw [← heq]; rfl)
  obtain ⟨bd, st₄, b₄, hhd, h4⟩ := Runs.bind_inv h
  cases bd with
  | false => exact .inl ⟨b, st₄, by rw [e]; exact hhd⟩
  | true =>
    simp only [Bool.not_true, Bool.false_eq_true, if_false] at h4
    obtain ⟨w', st₅, b₅, hlu, h5⟩ := Runs.bind_inv h4
    obtain ⟨u, st₆, b₆, hfi, h6⟩ := Runs.bind_inv h5
    obtain ⟨o', st₇, b₇, hpe, h7⟩ := Runs.bind_inv h6
    cases o' with
    | some m => exact (runs_err_false h7).elim
    | none =>
      exact .inr ⟨b, b₄, b₅, b₆, _, st₄, st₅, st₆, st₇, w', _, by rw [e]; exact hhd, by rw [e]; exact hlu, hfi,
        by rw [e]; exact hpe⟩

/-- **`RepackPlainG` DERIVED** from the three facts that remain, one per exit of [Repack]'s run. -/
theorem repackPlainG_of' (hU : RepackUnreachedG) (hF : RepackFullG) (hK : RepackSkipG) : RepackPlainG :=
  repackPlainG_of repackSplitC hU hF hK

end Ochr.Meaning.Steps.Form.Master
