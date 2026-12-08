import Ochr.Meaning.Steps.Machine.Inv
import Ochr.Meaning.Steps.DropOne
import Ochr.Meaning.Conv.Refine

/-!
# A sealed program's re-run starts in the runtime mode (mc10, job 0b; main's D174)

A checker-alone fact, by unfolding: `nfSealed` runs a text with no hole by `eval` from `rerunStart s` (an empty Ω, no
observation's frame, the depth raised by one, the triggering context's reading modes off and every one-shot flag
`evalAt` reads at entry cleared: D174), whatever state `s` it was called in. So the re-run's `eval` starts in the mode
`EvalAt` asks (`ModeR`'s three fields `headEval`, `copying`, `inPlace` false; `tailDecl = none`, `tailNext = false`, `deferCallTy = false`, and `wantTy = false`), every other
field the caller's. For the lead lane's `RerunModeG` (stated on `spine-lead87-temps` about the CALLER's state, which
D174 leaves free): restated about the re-run's start state, it is `rerunMode` below.
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.DecideScope

/-- The state at which `nfSealed` runs its text (D174's start state, `Machine.nfSealed`'s `modify`). -/
def rerunStart (s : MState) : MState :=
  { s with
    env := #[{}], obsFrame := none, depth := s.depth + 1, copying := false, inPlace := false,
    headEval := false, tailDecl := none, tailNext := false, wantTy := false, deferCallTy := false }

/-- **The re-run's start is in the runtime mode** (D174), whatever the caller's: the mode `EvalAt` asks at entry. -/
theorem rerunMode (s : MState) :
    (rerunStart s).headEval = false ∧ (rerunStart s).copying = false ∧ (rerunStart s).inPlace = false ∧
      (rerunStart s).tailDecl = none ∧ (rerunStart s).tailNext = false ∧
      (rerunStart s).deferCallTy = false ∧ (rerunStart s).wantTy = false ∧ (rerunStart s).env = #[{}] ∧
      (rerunStart s).obsFrame = none ∧ (rerunStart s).depth = s.depth + 1 :=
  ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- A run of `catchStuck x h` is a run of `x`, or (its failure stuck) a run of the handler from the same state. -/
theorem runs_catchStuck_inv {α : Type} {x : M α} {hd : Option Value → M α} {s s' : MState} {b : Nat} {r : α}
    (h : Runs (catchStuck x hd) s b r s') : Runs x s b r s' ∨ ∃ on b', Runs (hd on) s b' r s' := by
  obtain ⟨L, left, log, h⟩ := h
  have key : ∀ {β : Type} (y : M β) (st : MState) (b : Nat) (L : Array LogEntry),
      runMachineL y st b L = (match runAll y st ⟨b⟩ L with
        | ((r, fl), log) => ((match r with
          | .error e => Outcome.exhausted e.msg
          | .ok (.error f) => .fail f
          | .ok (.ok (a, st')) => .ok a st'), fl.left, log)) := fun _ _ _ _ => rfl
  rw [key] at h
  unfold catchStuck tryCatchThe at h
  rw [show ∀ {β : Type} (y : M β) (k : Fail → M β), (MonadExceptOf.tryCatch y k : M β) = tryCatch y k from
    fun _ _ => rfl, runAll_tryCatch] at h
  rcases e : runAll x s ⟨b⟩ L with ⟨⟨e₁ | e₁ | ⟨a', s₁⟩, f₁⟩, l₁⟩ <;> rw [e] at h
  · simp at h
  · simp only at h
    cases e₁ with
    | stuck on =>
      right
      refine ⟨on, f₁.left, l₁, left, log, ?_⟩
      rw [key]
      obtain ⟨fb⟩ := f₁
      exact h
    | error m l =>
      have : runAll (throwThe Fail (Fail.error m l) : M α) s f₁ l₁ = ((.ok (.error (.error m l)), f₁), l₁) := rfl
      simp only [this] at h
      cases h
  · left
    exact ⟨L, left, log, by rw [key, e]; exact h⟩

/-- **`RerunMode`: what a run of `nfSealed` on a text with no hole runs** (D174; by unfolding): its `catchStuck` block
from `rerunStart s` (the caller's depth below the bound), and when that block returns a value, the value returned is it
and it came from a successful run of `eval n false t` from `rerunStart s`. -/
theorem runs_nfSealed_rerun {n : Nat} {t : Term} {s s' : MState} {b : Nat} {v : Value}
    (h : Runs (Ochr.nfSealed (n + 1) t) s b v s') (ht : t.hasLoanAtom = false) :
    s.depth < 2000 ∧ ∃ (r : Option Value) (s₁ : MState) (b₁ : Nat),
      Runs (catchStuck (Ochr.eval n false t none none >>= fun p => pure (some p.1)) fun _ => pure none)
        (rerunStart s) b₁ r s₁ ∧
      ∀ v₀, r = some v₀ → v = v₀ ∧ ∃ (T : Option Value) (b₀ : Nat) (s₀ : MState),
        Runs (Ochr.eval n false t none none) (rerunStart s) b₀ (v₀, T) s₀ := by
  unfold Ochr.nfSealed at h
  simp only [ht, Bool.false_eq_true, ↓reduceIte] at h
  obtain ⟨saved, s₂, b₂, hg, h1⟩ := Runs.bind_inv h
  clear h
  obtain ⟨rfl, rfl⟩ := runs_get_inv hg
  split at h1
  · obtain ⟨_, _, _, he, _⟩ := Runs.bind_inv h1
    exact (Ochr.Meaning.Conv.runs_exhausted_false he).elim
  rename_i hd
  refine ⟨Nat.lt_of_not_le hd, ?_⟩
  obtain ⟨u, s₃, b₃, hm, h2⟩ := Runs.bind_inv h1
  have e3 := runs_modify_inv hm
  subst e3
  obtain ⟨r, s₄, b₄, hc, h3⟩ := Runs.bind_inv h2
  refine ⟨r, s₄, b₃, hc, fun v₀ hr => ?_⟩
  subst hr
  obtain ⟨u', s₅, b₅, hk, h4⟩ := Runs.bind_inv h3
  refine ⟨?_, ?_⟩
  · simp only at h4
    repeat' (first
      | exact (runs_pure_inv h4).1.symm
      | exact (runs_pure_inv h4).1
      | (obtain ⟨_, _, _, he, _⟩ := Runs.bind_inv h4; exact (runs_err_false he).elim)
      | split at h4)
  · rcases runs_catchStuck_inv hc with hx | ⟨on, b', hh⟩
    · obtain ⟨p, s₀, b₀, he, hp⟩ := Runs.bind_inv hx
      have := (runs_pure_inv hp).1
      obtain ⟨v₁, T⟩ := p
      cases this
      exact ⟨T, b₃, s₀, he⟩
    · cases (runs_pure_inv hh).1

end Ochr.Meaning.Steps.Machine
