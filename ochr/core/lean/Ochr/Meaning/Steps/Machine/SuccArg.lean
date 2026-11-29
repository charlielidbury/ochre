import Ochr.Meaning.Steps.Machine.HintKeep
import Ochr.Meaning.RunLib

/-!
# D150: `S(u)` hands `u` the hint `Nat` where a call hands an argument its parameter's type

Main's D150 (lead52's merge): `evalCore`'s `.succ u` decides `u`'s hint by `argTakesHint` (the one
decision `evalCall` makes for an argument), then runs `u` at `Nat` if it says so, with no hint
otherwise. `SuccArg` is that pair of runs, as the inversions of `S(u)` conclude it (`SuccInvR`,
`SuccInvD`, the lead's `SuccInv`); `argTakesHint` reads only (`keep_argTakesHint`). What it hands:
in a typed run exactly at `u.argHinted` (the model's test for a call's argument, `runArgs`); in an
untyped run only there (and there only where `readsHint` says the run reads it).
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Slice

/-- **The run of `S(u)`'s argument** (D150): `argTakesHint` decides the hint (reading only), and `u`
runs at `Nat` where it says so, with no hint otherwise. -/
def SuccArg (n : Nat) (typed : Bool) (u : Term) (st₀ : MState) (bh₁ : Nat) (r : Value × Option Value)
    (st₁ : MState) : Prop :=
  ∃ (bt : Bool) (bh₀ : Nat), Runs (Ochr.argTakesHint n typed false u) st₀ bh₀ bt st₀ ∧
    Runs (Ochr.eval n typed u (if bt then some Value.tNat else none)) st₀ bh₁ r st₁

theorem runs_pure_inv' {α : Type} {a a' : α} {st st' : MState} {b : Nat} (h : Runs (pure a : M α) st b a' st') :
    a' = a ∧ st' = st := by
  obtain ⟨L, left, log, h⟩ := h
  simp only [runMachineL_pure, Prod.mk.injEq, Outcome.ok.injEq] at h
  exact ⟨h.1.1.symm, h.1.2.symm⟩

/-- **What `argTakesHint` answers**: only at the model's argument forms (`Term.argHinted`), and in
a typed run exactly there. -/
theorem runs_argTakesHint {n : Nat} {typed byRef : Bool} {u : Term} {s s' : MState} {bh : Nat} {bt : Bool}
    (h : Runs (Ochr.argTakesHint n typed byRef u) s bh bt s') :
    s' = s ∧ (bt = true → u.argHinted = true) ∧ (typed = true → bt = u.argHinted) := by
  have hk := runs_keep (keep_argTakesHint _ _ _ _) h
  subst hk
  refine ⟨rfl, ?_⟩
  unfold Ochr.argTakesHint at h
  cases u
  all_goals first
    | (simp only [Term.argHinted] at h ⊢
       obtain ⟨rfl, -⟩ := runs_pure_inv' h
       simp)
    | skip
  case val | ctor =>
    simp only [Term.argHinted]
    refine ⟨fun _ => trivial, fun ht => ?_⟩
    subst ht
    simp at h
    exact (runs_pure_inv' h).1
  case prim n args =>
    by_cases hr : n = "rewrite" ∨ n = "rewriteR" ∨ n = "hole"
    · have ha : (Term.prim n args).argHinted = true := by
        simp only [Term.argHinted]; rcases hr with rfl | rfl | rfl <;> rfl
      rw [ha]
      refine ⟨fun _ => rfl, fun ht => ?_⟩
      subst ht
      rcases hr with rfl | rfl | rfl <;> (simp at h; exact (runs_pure_inv' h).1)
    · have ha : (Term.prim n args).argHinted = false := by
        simp only [Term.argHinted]; simp only [not_or] at hr
        simp [hr.1, hr.2.1, hr.2.2]
      simp only [ha]
      have : bt = false := by
        simp only [not_or] at hr
        split at h
        all_goals first
          | (simp_all; done)
          | (simp at h; exact (runs_pure_inv' h).1)
      subst this; simp

/-- At a term that is not an argument form (a numeral, a variable, a call, …), `S`'s argument runs
with no hint, as before D150. -/
theorem SuccArg.plain {n : Nat} {typed : Bool} {u : Term} {st₀ st₁ : MState} {bh₁ : Nat} {r : Value × Option Value}
    (h : SuccArg n typed u st₀ bh₁ r st₁) (hu : u.argHinted = false) :
    Runs (Ochr.eval n typed u none) st₀ bh₁ r st₁ := by
  obtain ⟨bt, bh₀, hb, he⟩ := h
  obtain ⟨-, h1, -⟩ := runs_argTakesHint hb
  cases bt with
  | false => simpa using he
  | true => rw [h1 rfl] at hu; cases hu

/-- In a typed run, `S`'s argument runs at `Nat` exactly at an argument form. -/
theorem SuccArg.typed {n : Nat} {u : Term} {st₀ st₁ : MState} {bh₁ : Nat} {r : Value × Option Value}
    (h : SuccArg n true u st₀ bh₁ r st₁) :
    Runs (Ochr.eval n true u (if u.argHinted then some Value.tNat else none)) st₀ bh₁ r st₁ := by
  obtain ⟨bt, bh₀, hb, he⟩ := h
  obtain ⟨-, -, h2⟩ := runs_argTakesHint hb
  rw [← h2 rfl]; exact he

/-- The hint `S`'s argument runs at: none, or `Nat` at an argument form; in a typed run, exactly
`Nat` at an argument form. -/
theorem SuccArg.hint {n : Nat} {typed : Bool} {u : Term} {st₀ st₁ : MState} {bh₁ : Nat} {r : Value × Option Value}
    (h : SuccArg n typed u st₀ bh₁ r st₁) :
    ∃ hu : Option Value, (hu = none ∨ (hu = some Value.tNat ∧ u.argHinted = true)) ∧
      (typed = true → hu = if u.argHinted then some Value.tNat else none) ∧
      Runs (Ochr.eval n typed u hu) st₀ bh₁ r st₁ := by
  obtain ⟨bt, bh₀, hb, he⟩ := h
  obtain ⟨-, h1, h2⟩ := runs_argTakesHint hb
  refine ⟨_, ?_, fun ht => by rw [← h2 ht], he⟩
  cases bt with
  | false => exact Or.inl rfl
  | true => exact Or.inr ⟨rfl, h1 rfl⟩

end Ochr.Meaning.Steps.Machine
