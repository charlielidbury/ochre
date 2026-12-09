import Ochr.Meaning.Steps.Machine.EvalInv
import Ochr.Meaning.Steps.TempsUniform

/-!
# The call facts' checker halves (mc12, RULING-mc12-2)

The lead lane's call facts (lead90, docs/31 D433) carry clauses on the waiting temporaries in CHECKER form. Each that
splits is proved here as a theorem about the checker alone, of exactly its checker half.

* `LemmaCallRunG`'s new conjunct ("the erased call's private copy puts every temporary back", row LC01): an evaluation
  whose classification ends ERASED (`lastErased`) leaves Ω exactly as it found it (`evalAt`'s last lines: `if erased then
  modify fun s => { s with env := before }`, after the pre-pass's private copy). The link from the table's reading to the
  checker's flag is the lead lane's (the same reading that gives `v = .proof`). PROVED: `eval_erased_temps` (the
  conjunct's shape), from `eval_erased_env` and `evalAt_erased_env` (every term, not only a call). The proof peels the
  run of `evalAt` (top-level-only rewrites, `Runs.ite_inv`, `split`, `Runs.bind_inv` on every other head) down to its
  last `pure`, where the state is the one the last lines built: `env := before` in every branch the flag says erased.
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.DecideScope

/-- A run of an `if` is a run of one of its branches, with its condition. -/
theorem Runs.ite_inv {α : Type} {c : Prop} [Decidable c] {x y : M α} {st st' : MState} {b : Nat} {a : α}
    (h : Runs (if c then x else y) st b a st') : (c ∧ Runs x st b a st') ∨ (¬ c ∧ Runs y st b a st') := by
  by_cases hc : c
  · rw [if_pos hc] at h; exact .inl ⟨hc, h⟩
  · rw [if_neg hc] at h; exact .inr ⟨hc, h⟩

/-- The flags set, as a state change. -/
theorem runs_setFlags_bind {β : Type} {p : Bool × Bool} {k : PUnit → M β} {st st' : MState} {b : Nat} {y : β} :
    Runs (setFlags p >>= k) st b y st' ↔ Runs (k ()) { st with lastErased := p.1, lastProof := p.2 } b y st' := by
  unfold setFlags; exact runs_modify_bind

set_option maxHeartbeats 4000000 in
/-- **An erased evaluation puts Ω back** (`evalAt`): a successful run whose classification ends erased ends with the
Ω it started with (`evalAt`'s `if erased then modify fun s => { s with env := before }`, `before` read at its start). -/
theorem evalAt_erased_env {n : Nat} {typed : Bool} {t : Term}
    {hint given : Option Value} {st st' : MState} {bh : Nat} {r : Value × Option Value}
    (h : Runs (Ochr.evalAt n typed t hint given) st bh r st') (he : st'.lastErased = true) :
    st'.env = st.env := by
  cases n with
  | zero => unfold Ochr.evalAt at h; exact (runs_exhausted_iff.mp h).elim
  | succ n =>
    unfold Ochr.evalAt at h
    simp only [bind_assoc, runs_get_bind, runs_modify_bind, runs_pure_bind', pure_bind] at h
    repeat' (first
      | (simp only [runs_modify_bind, runs_setFlags_bind, runs_pure_bind'] at h)
      | (with_reducible replace h := Runs.ite_inv h
         rcases h with ⟨hc, h⟩ | ⟨hc, h⟩)
      | (split at h)
      | (with_reducible replace h := Runs.bind_inv h
         obtain ⟨_, _, _, -, h⟩ := h))
    all_goals (obtain ⟨-, rfl⟩ := runs_pure_inv h)
    all_goals first | rfl | exact absurd he (by assumption) | contradiction

/-- **An erased evaluation puts Ω back** (`eval`: `located` and `noteValue` move only the editor's locations and the
log). -/
theorem eval_erased_env {n : Nat} {typed : Bool} {t : Term} {hint given : Option Value} {st st' : MState} {bh : Nat}
    {r : Value × Option Value} (h : Runs (Ochr.eval n typed t hint given) st bh r st') (he : st'.lastErased = true) :
    st'.env = st.env := by
  cases n with
  | zero => unfold Ochr.eval at h; exact (runs_exhausted_iff.mp h).elim
  | succ n =>
    unfold Ochr.eval at h
    obtain ⟨st₀, b₀, st₁, h₀, hx, h₁⟩ := Runs.located_inv h
    obtain ⟨b', hx⟩ := Runs.noteValue_inv hx
    have e₀ : st₀.env = st.env := by rw [← h₀]
    have e₁ : st'.env = st₁.env := by rw [← h₁]
    have he₁ : st₁.lastErased = true := by rw [← he, ← h₁]
    rw [e₁, evalAt_erased_env hx he₁, e₀]

/-- **`LemmaCallRunG`'s new conjunct, its checker half** (lead90, docs/31 D433, row LC01; mc12, RULING-mc12-2): a
successful evaluation whose classification ends ERASED puts every temporary back, at the same frame and index. The
lead lane's conjunct follows at a call the table reads as a proof, from the reading's link to the checker's flag
(`lastErased`, which `evalAt` sets last: the pre-pass's verdict, asserted equal to the after-the-fact one). -/
theorem eval_erased_temps {n : Nat} {typed : Bool} {t : Term} {hint given : Option Value} {st st' : MState} {bh : Nat}
    {r : Value × Option Value} (h : Runs (Ochr.eval n typed t hint given) st bh r st') (he : st'.lastErased = true) :
    ∀ f i w, Form.Master.tempAtM st f i = some w → Form.Master.tempAtM st' f i = some w := by
  intro f i w hw
  unfold Form.Master.tempAtM at hw ⊢
  rw [eval_erased_env h he]; exact hw

end Ochr.Meaning.Steps.Machine
