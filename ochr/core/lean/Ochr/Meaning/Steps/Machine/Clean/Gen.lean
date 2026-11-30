import Ochr.Meaning.Steps.Machine.Clean.Core
import Ochr.Meaning.Steps.Machine.Keeps.Core

/-!
# `CleanIn` in the generator's form (mc2, 2026-11-30; the plan's step (b), `Machine/HANDOFF.md` section mc2)

`CleanIn` (`CleanDefs.lean`) is stated over `Runs`; the generated steps of the shape fact (`KeepsIn`, `keeps_go`) are
stated over `runAll`. `CleanInA` is `CleanIn` over `runAll`; the two are equivalent (`CleanInA.cleanIn`,
`CleanIn.cleanInA`, through `runs_runAll`/`runs_of_runAll`), so the generated induction can be written in either form and
`MachineClean` projected from it. The combinators below mirror `Keeps/Core.lean`'s, with `cleanIn_bind`'s re-anchoring
(a postcondition is read at the intermediate state, the continuation anchored there).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.DecideScope Ochr.Meaning.Steps.Machine

/-- **`CleanIn` over `runAll`** (the generator's form). -/
def CleanInA (A : MState) {α : Type} (x : M α) (post : α → MState → Prop := fun _ _ => True) : Prop :=
  ∀ s f l a s' f' l', OnAnchorC A s → runAll x s f l = ((.ok (.ok (a, s')), f'), l') → OnAnchorC A s' ∧ post a s'

variable {A : MState} {α β : Type} {x : M α} {P Q : α → MState → Prop}

/-- The bridge, one way. -/
theorem CleanInA.cleanIn (h : CleanInA A x P) : CleanIn A x P := fun s b a s' hs hr =>
  let ⟨L, f', l', e⟩ := runs_runAll hr
  h s ⟨b⟩ L a s' f' l' hs e

/-- The bridge, the other way. -/
theorem CleanIn.cleanInA (h : CleanIn A x P) : CleanInA A x P := fun s f l a s' f' l' hs e => by
  obtain ⟨b⟩ := f
  exact h s b a s' hs (runs_of_runAll e)

theorem cleanInA_iff : CleanInA A x P ↔ CleanIn A x P := ⟨CleanInA.cleanIn, CleanIn.cleanInA⟩

/-- **Bind, re-anchoring at the intermediate state** (as `cleanIn_bind`). -/
theorem cleanInA_bind {k : α → M β} {Q : β → MState → Prop} (hx : CleanInA A x P)
    (hk : ∀ a s₁, OnAnchorC A s₁ → P a s₁ → CleanInA s₁ (k a) Q) : CleanInA A (x >>= k) Q := by
  intro s f l b s' f' l' hs h
  rw [runAll_bind] at h
  revert h
  rcases e : runAll x s f l with ⟨⟨e₁ | e₁ | ⟨a, s₁⟩, f₁⟩, l₁⟩
  · intro h; cases h
  · intro h; cases h
  · intro h
    obtain ⟨hs₁, hP⟩ := hx s f l a s₁ f₁ l₁ hs e
    obtain ⟨hs', hQ⟩ := hk a s₁ hs₁ hP s₁ f₁ l₁ b s' f' l' (OnAnchorC.refl hs₁.clean) h
    exact ⟨hs₁.trans hs', hQ⟩

theorem cleanInA_pure (a : α) (hQ : ∀ s, OnAnchorC A s → Q a s) : CleanInA A (pure a : M α) Q := by
  intro s f l b s' f' l' hs h
  simp only [runAll, pure, StateT.pure, ExceptT.pure, ExceptT.mk] at h
  cases h; exact ⟨hs, hQ s hs⟩

theorem cleanInA_err (m : String) : CleanInA A (err m : M α) Q := by
  intro s f l b s' f' l' _ h; cases h

theorem cleanInA_throw (e : Fail) : CleanInA A (throw e : M α) Q := by
  intro s f l b s' f' l' _ h; cases h

theorem cleanInA_exhausted (m : String) : CleanInA A (exhausted m : M α) Q := by
  intro s f l b s' f' l' _ h; cases h

theorem cleanInA_stuckOn (v : Value) : CleanInA A (stuckOn v : M α) Q := by
  intro s f l b s' f' l' _ h; cases h

theorem cleanInA_stuckNow : CleanInA A (stuckNow : M α) Q := by
  intro s f l b s' f' l' _ h; cases h

/-- **A read of the state re-anchors the rest at the state read.** -/
theorem cleanInA_get_bind {k : MState → M β} {Q : β → MState → Prop} (hk : ∀ s, OnAnchorC A s → CleanInA s (k s) Q) :
    CleanInA A (get >>= k) Q := by
  intro s f l b s' f' l' hs h
  obtain ⟨h', hQ⟩ := hk s hs s f l b s' f' l' (OnAnchorC.refl hs.clean) h
  exact ⟨hs.trans h', hQ⟩

/-- A write of the state that keeps the anchor (with `OnAnchorC.of_eqs` for a flag's write). -/
theorem cleanInA_modify {g : MState → MState} (hg : ∀ s, OnAnchorC A s → OnAnchorC A (g s)) :
    CleanInA A (modify g : M Unit) := by
  intro s f l b s' f' l' hs h
  cases h; exact ⟨hg s hs, trivial⟩

theorem cleanInA_ite {c : Prop} [Decidable c] {y : M α} (hx : CleanInA A x Q) (hy : CleanInA A y Q) :
    CleanInA A (if c then x else y) Q := by
  split <;> assumption

theorem cleanInA_dite {c : Prop} [Decidable c] {x : c → M α} {y : ¬ c → M α}
    (hx : ∀ h, CleanInA A (x h) Q) (hy : ∀ h, CleanInA A (y h) Q) : CleanInA A (if h : c then x h else y h) Q := by
  split
  · exact hx _
  · exact hy _

/-- **Bind at a fixed anchor** (as `keepsIn_bind`): for the parts whose postcondition is not read by the rest. -/
theorem cleanInA_bind' {k : α → M β} {Q : β → MState → Prop} (hx : CleanInA A x P) (hk : ∀ a, CleanInA A (k a) Q) :
    CleanInA A (x >>= k) Q := by
  intro s f l b s' f' l' hs h
  rw [runAll_bind] at h
  revert h
  rcases e : runAll x s f l with ⟨⟨e₁ | e₁ | ⟨a, s₁⟩, f₁⟩, l₁⟩
  · intro h; cases h
  · intro h; cases h
  · intro h
    exact hk a s₁ f₁ l₁ b s' f' l' (hx s f l a s₁ f₁ l₁ hs e).1 h

/-- A map of the result, at a monotone postcondition. -/
theorem cleanInA_map (g : α → β) {Q : β → MState → Prop} (hQ : CMono Q) (hx : CleanInA A x (fun a s => Q (g a) s)) :
    CleanInA A (g <$> x) Q := by
  rw [map_eq_pure_bind]
  exact cleanInA_bind hx fun a s₁ _ hq => cleanInA_pure _ fun s hs => hQ _ _ _ hs.le hq

theorem cleanInA_discard (hx : CleanInA A x) : CleanInA A (discard x) := by
  show CleanInA A (Functor.mapConst PUnit.unit x)
  rw [LawfulFunctor.map_const]
  exact cleanInA_map _ (fun _ _ _ _ _ => trivial) (by intro s f l a s' f' l' hs e; exact ⟨(hx s f l a s' f' l' hs e).1, trivial⟩)

/-- A computation that keeps the state keeps cleanliness (the state-only leaves: `Slice.Keep`). -/
theorem cleanInA_of_keep (h : Slice.Keep x) (hQ : ∀ a s, OnAnchorC A s → Q a s) : CleanInA A x Q := by
  intro s f l b s' f' l' hs e
  rw [h s f l b s' f' l' e]; exact ⟨hs, hQ b s hs⟩

/-- A loop over a list at a fixed anchor (the body's postcondition not read). -/
theorem cleanInA_forIn_list {γ : Type} (xs : List γ) (b : β) {body : γ → β → M (ForInStep β)}
    (hb : ∀ a ∈ xs, ∀ b, CleanInA A (body a b)) : CleanInA A (forIn xs b body) := by
  induction xs generalizing b with
  | nil => exact cleanInA_pure b fun _ _ => trivial
  | cons a as ih =>
    rw [List.forIn_cons]
    exact cleanInA_bind' (hb a (List.mem_cons_self ..) b) fun r => by cases r with
      | done b' => exact cleanInA_pure b' fun _ _ => trivial
      | yield b' => exact ih b' (fun a h => hb a (List.mem_cons_of_mem _ h))

theorem cleanInA_forIn_array {γ : Type} (xs : Array γ) (b : β) {body : γ → β → M (ForInStep β)}
    (hb : ∀ a b, CleanInA A (body a b)) : CleanInA A (forIn xs b body) := by
  rw [← Array.forIn_toList]
  exact cleanInA_forIn_list _ _ fun a _ b => hb a b

end Ochr.Meaning.Steps.Form.Master
