import Ochr.Meaning.Steps.Machine.EvalInvF

/-!
# An evaluation restores the typing flag (lead154)

`eval`'s wrapper (`evalAt`, Machine.lean, `typing0`) reads the state's `typing` flag on entry, sets it to the run's
`typed` before `evalCore` (on the erased path inside `inStatement`'s private copy too), and writes `typing0` back
UNCONDITIONALLY after it: in `onFail`'s handler on the failure path, and on the success path right after `onFail`. What
the wrapper does before the set (the pre-pass: `declOf`, `preFlags`) and after the restore (the after-the-fact
classification: `getFlags`, `ctorIsProof`, `jErased`, `leafProof`, `typeDecl` under `withLive`; `setFlags`; the
environment's restore of an erased term) never writes the flag, so every successful run of `eval` ends with the flag it
started with, WHATEVER `evalCore` did to it: no induction over the checker. `Runs` speaks of successful runs only; on the
failure path the handler restores the flag too (`onFail`'s handler), which no statement here needs.

Not under one of the four whole-checker inductions' import closures (`Machine.All`, `Keeps.All`, `Temps.All`,
`Temps.Quiet.All`): a new file, so that none of them rebuilds.
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.DecideScope Ochr.Meaning.Steps.Slice
open Ochr.Meaning.Steps.Form

set_option maxHeartbeats 4000000 in
/-- **`evalAt` restores the typing flag** (PROVED, by unfolding the wrapper once). -/
theorem evalAt_typing {n : Nat} {typed : Bool} {t : Term} {hint given : Option Value} {st st' : MState} {bh : Nat}
    {r : Value × Option Value} (h : Runs (Ochr.evalAt n typed t hint given) st bh r st') : st'.typing = st.typing := by
  unfold Ochr.evalAt at h
  split at h
  rotate_left
  · simp only [runs_exhausted_iff] at h
  peel h
  -- the reading handed down, or the pre-pass's `declOf` (a decision procedure: keeps the state), or none
  -- (the condition's `t matches .val _` first; at a value the condition is false)
  cases hhe : st.headEval <;> simp only [hhe, Bool.not_true, Bool.not_false, Bool.false_and, Bool.true_and,
    Bool.false_eq_true, if_false, ite_false, ↓reduceIte] at h
  case' false =>
    split at h <;> simp only [Bool.not_true, Bool.not_false, Bool.false_eq_true, if_false, ite_false, if_true,
      ite_true, ↓reduceIte] at h
  all_goals (try (cases htd : st.tailDecl <;> simp only [htd] at h))
  all_goals peel h
  all_goals try (
    obtain ⟨d?, s₁, b₁, hd, h⟩ := Runs.bind_inv h
    obtain ⟨d, hd', rfl⟩ := Runs.map_inv hd
    have hs1 := runs_keep (keep_withLive _ ((decideKeep _).2.2.2.2.2.2.2.2.1 _ _ _ _)) hd'
    subst hs1
    clear hd hd'
    peel h)
  -- the pre-pass's flags (`preFlags`: keeps the state)
  all_goals try (
    obtain ⟨pre, s₂, b₂, hp, h⟩ := Runs.bind_inv h
    have hs2 := runs_keep (keep_preFlags _ _) hp
    subst hs2
    clear hp
    peel h)
  -- the flag set to the run's, `evalCore` (on the private copy or not: any end state), the flag restored
  all_goals (
    obtain ⟨r', s₃, b₃, -, h₃⟩ := Runs.bind_inv h
    clear h)
  all_goals rw [runs_modify_bind] at h₃
  all_goals (try split at h₃)
  all_goals repeat first
    | (obtain ⟨x, s₄, b₄, hcl, h₄⟩ := Runs.bind_inv h₃
       refine (fun (hs : s₄ = _) => ?_) (runs_keep ?hk hcl)
       case hk =>
         keep_go
         all_goals first
           | exact keep_getFlags | exact keep_ctorIsProof _ | exact keep_jErased _ _
           | exact keep_leafProof _ _ _ | exact (decideKeep _).2.2.2.2.2.2.2.2.2.1 _ _ _ _ _ _
       subst hs
       clear hcl h₃
       have h₃ := h₄
       clear h₄)
  all_goals (
    repeat (any_goals first
      | (simp only [runs_modify_bind, runs_pure_bind', pure_bind,
           runs_err_bind, runs_err_iff, setFlags, Bool.false_eq_true, if_false, ite_false] at h₃)
      | (split at h₃))
    all_goals first
      | (obtain ⟨rfl, rfl⟩ := runs_pure_inv h₃; rfl)
      | skip)

/-- **An evaluation restores the typing flag** (PROVED): `eval` is `evalAt` located and noted, neither of which writes
the flag. -/
theorem eval_typing {n : Nat} {typed : Bool} {t : Term} {hint given : Option Value} {st st' : MState} {bh : Nat}
    {r : Value × Option Value} (h : Runs (Ochr.eval n typed t hint given) st bh r st') : st'.typing = st.typing := by
  unfold Ochr.eval at h
  split at h
  rotate_left
  · simp only [runs_exhausted_iff] at h
  obtain ⟨sa, ba, sb, hla, hna, hlb⟩ := Runs.located_inv h
  obtain ⟨ba', hat⟩ := Runs.noteValue_inv hna
  have e1 : sa.typing = st.typing := by rw [← hla]
  have e2 : st'.typing = sb.typing := by rw [← hlb]
  rw [e2, evalAt_typing hat, e1]

end Ochr.Meaning.Steps.Machine
