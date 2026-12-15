import Ochr.Meaning.Steps.MasterTail
import Ochr.Meaning.Steps.Machine.Inv

/-!
# `TailOtherInv`, proved (machine9)

`checkTail` of a term it does not treat by shape: `locatedTail` (the editor's notes and the arm's record, which
change only `locs`, inside `located`, which changes only `locs` around its body: `Runs.located_inv`), then
`checkTailAt`'s default case (every other case is a shape `tailShaped` names), the typed `eval` at the goal and the
continuation. The run's end is the continuation's but for `locs` (the restatement of 2026-11-22).
-/

namespace Ochr.Meaning.Steps.Machine
open Ochr Ochr.Meaning Ochr.Meaning.Steps

theorem LocsEq.trans {a b c : MState} (h₁ : LocsEq a b) (h₂ : LocsEq b c) : LocsEq a c := by
  unfold LocsEq at *; rw [← h₂, ← h₁]

set_option maxHeartbeats 4000000 in
/-- `locatedTail`'s editor prefix changes only the editor's fields. -/
theorem Runs.locatedTail_inv {α : Type} {t : Term} {x : M α} {st st' : MState} {b : Nat} {r : α}
    (h : Runs (locatedTail t x) st b r st') :
    ∃ st₀ b₀ st₁, LocsEq st st₀ ∧ Runs x st₀ b₀ r st₁ ∧ LocsEq st₁ st' := by
  unfold locatedTail at h
  obtain ⟨st₀, b₀, st₁, hl0, hx, hl1⟩ := Runs.located_inv h
  simp only [runs_get_bind] at hx
  split at hx
  · repeat (any_goals first
      | (split at hx)
      | (with_reducible replace hx := Runs.log_bind hx)
      | (simp only [noteAt, noteLoc, placeContent?, bind_assoc, runs_get_bind, runs_modify_bind, runs_pure_bind',
          pure_bind] at hx))
    all_goals exact ⟨_, _, st₁, hl0.trans (by unfold LocsEq; rfl), hx, hl1⟩
  · exact ⟨st₀, b₀, st₁, hl0, hx, hl1⟩

set_option maxHeartbeats 4000000 in
theorem tailOtherInv : Form.Master.TailOtherInv := by
  intro n t k st st' bh ht pt h
  cases n with
  | zero => unfold Ochr.checkTail at h; simp only [runs_exhausted_iff] at h
  | succ n =>
  unfold Ochr.checkTail at h
  obtain ⟨st₀, b₀, st₁, hl0, hx, hl1⟩ := Runs.locatedTail_inv h
  cases n with
  | zero => unfold Ochr.checkTailAt at hx; simp only [runs_exhausted_iff] at hx
  | succ m =>
  unfold Ochr.checkTailAt at hx
  split at hx
  all_goals first
    | (simp [Form.Master.tailShaped] at ht)
    | skip
  -- D157: the goal is read twice (the hint and the given type)
  rw [runs_get_bind, runs_get_bind] at hx
  obtain ⟨⟨v, T?⟩, s₂, b₂, hev, hk⟩ := Runs.bind_inv hx
  have hg : st₀.goal = st.goal := by rw [← hl0]
  cases T? with
  | none => exact absurd hk (fun h => runs_err_false h)
  | some T =>
    -- merge2 (D188): the leaf reads the flags (a read of the state), runs `k`, then returns its path's type and flag
    simp only [Ochr.getFlags, bind_assoc, runs_get_bind, runs_pure_bind'] at hk
    obtain ⟨⟨⟩, s₃, b₃, hkr, hp⟩ := Runs.bind_inv hk
    have hs₃ : st₁ = s₃ := by
      obtain ⟨L, left, log, hp⟩ := hp
      simp only [runMachineL_pure, Prod.mk.injEq, Outcome.ok.injEq] at hp
      exact hp.1.2.symm
    subst hs₃
    refine ⟨m, st₀, s₂, st₁, v, T, b₀, b₂, by omega, ?_, ?_, by rw [← hl0], by rw [← hl0], hg, by rw [← hg]; exact hev,
      hkr, hl1⟩
    · rw [← hl0]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    · rw [← hl0]; exact ⟨rfl, rfl, rfl, rfl⟩

/-- **The tail step for every term `checkTail` does not treat by shape, with nothing assumed of the checker.** -/
theorem tStepOther_free (K : RunCtx) (φ : Future) : Form.Master.TStepOther K φ :=
  Form.Master.tStepOther tailOtherInv K φ

end Ochr.Meaning.Steps.Machine
