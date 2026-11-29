import Ochr.Meaning.Steps.FormKern
import Ochr.Meaning.Steps.Machine.Defs

/-!
# Clean values and states: what the whole-checker theorem `MachineClean` keeps (lead54, 2026-11-29; docs/31 D310, D311)

The orchestrator's ruling on D310: (K′) on a predicate "clean", not `Inv` itself. "Clean" is the part of the checker's
invariant that composes across function boundaries: per value, monotone in the counter of unknowns (a value clean at a
state is clean at every state grown from it) and insensitive to duplication (a value held in Ω and read in place, or held
in flight, is clean in both). The borrow clauses of `Inv` (WF1: one borrow per label; WF2: a loan occurs once with its
borrow in Ω; WF3, WF12, WF14) are not of that kind: `borrowPlace` from a state meeting `Inv` ends with `p ↦ loan_l` and
RETURNS `borrow_l v`, so at its boundary WF2 fails and `Inv` holds only with the result in flight. They stay with the
simulation's steps, which hold the value in flight (`withTempT`).

* `ValClean n v`: `v` names only unknowns below `n` (WF6's content) and has no misplaced `&` (WF8's).
* `TyClean n T`: a clean value that also holds no loan, anywhere, a sealed program's holes included (WF11's): what a
  TYPE must be (a stored, deferred or unknown's type, the goal, a record, a refinement, a global's type).
* `StClean st`: every value the KERNEL holds is clean (`Kern` keeps it: `StClean.of_kern`): Ω's values (bindings'
  and temporaries'), the bindings' stored and deferred types, the unknowns' types, the goal, the refinements, the η and
  generalisation records, the globals (type, value, the holes' unknowns and types). Not read: the temporaries' stored
  types (the checker never reads them, D104), the conversion and [Rec] stacks (compared only), the deferred call's record
  (cleared when every evaluation starts, D130, and read only right after one: `eval`'s postcondition carries it), the
  editor's fields. `Steps/CleanAttack.lean` checks every one of these (and the four not read) at every recorded state.
* `CleanIn A x post`: anchored as the shape fact's `KeepsIn` (a private copy's exit restores values from a saved state
  read at or after the anchor): every successful run from a state grown from `A` and clean ends in one, and the result and
  end state meet `post`.
* `KeepsClean k`: at a clean value and a clean type, the continuation's every run keeps cleanliness (D310's form).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-- **A clean value**: it names only unknowns below `n` (WF6's content) and has no misplaced `&` (WF8's). It may hold
loans (a lender's place does). -/
def ValClean (n : Nat) (v : Value) : Prop := (∀ σ, v.hasAbs σ = true → σ < n) ∧ v.refMisplaced = false

/-- **A clean type**: a clean value holding no loan anywhere, a sealed program's holes included (WF11's content). -/
def TyClean (n : Nat) (T : Value) : Prop := ValClean n T ∧ ∀ l, T.hasLoan l = false

/-- No misplaced `&` in a value: the part of `ValClean` that does not read the counter. -/
def RefOk (v : Value) : Prop := v.refMisplaced = false

/-- **A clean term**: its embedded values name only unknowns below `n` and have no misplaced `&` (`absBelow` and
`valsOk RefOk`, two counter-monotone halves). As `EvalAt`/`TailAt` stood they asked `absBelow` and the strict run's
`ValsP`, which admits a misplaced `&` (`⟦&A⟧ = ⟦A⟧`, `Value.mean`'s `.tRef` clause; docs/31 D311). -/
def TermClean (n : Nat) (t : Term) : Prop := t.absBelow n ∧ t.valsOk RefOk

/-- An optional type, clean when present. -/
def OptTyClean (n : Nat) (T? : Option Value) : Prop := ∀ T, T? = some T → TyClean n T

/-- A clean global: its type a clean type, its value clean, every hole it records below `n` at a clean type. -/
def GDefClean (n : Nat) (g : GDef) : Prop :=
  TyClean n g.ty ∧ ValClean n g.val ∧ ∀ σ T, (σ, T) ∈ g.absTys → σ < n ∧ TyClean n T

/-- **A clean state**: every value its kernel holds is clean, at the number of typed unknowns. Read through `env.erase`
(Ω without the temporaries' stored types), so a state with the same kernel is clean alike (`StClean.of_kern`). -/
def StClean (st : MState) : Prop :=
  (∀ fr ∈ st.env.erase.toList, (∀ v ∈ fr.temps.toList, ValClean st.absTy.size v) ∧
    ∀ b ∈ fr.binds.toList, ValClean st.absTy.size b.val ∧ (∀ T, b.ty = some T → TyClean st.absTy.size T) ∧
      ∀ P ws j, b.lazyTy = some (P, ws, j) → TyClean st.absTy.size P ∧ ∀ w ∈ ws, TyClean st.absTy.size w) ∧
  (∀ T ∈ st.absTy.toList, TyClean st.absTy.size T) ∧
  (∀ G, st.goal = some G → TyClean st.absTy.size G) ∧
  (∀ σ r, (σ, r) ∈ st.refs → σ < st.absTy.size ∧ TyClean st.absTy.size r) ∧
  (∀ σ r, (σ, r) ∈ st.etaRefs → σ < st.absTy.size ∧ TyClean st.absTy.size r) ∧
  (∀ m σ, (m, σ) ∈ st.neutrals → σ < st.absTy.size ∧ TyClean st.absTy.size m) ∧
  (∀ g ∈ st.globals, GDefClean st.absTy.size g)

/-- A state with the same kernel is clean alike. -/
theorem StClean.of_kern {st st' : MState} (hk : Kern st st') (h : StClean st) : StClean st' := by
  unfold StClean at *
  rw [← hk.env, ← hk.absTy, ← hk.goal, ← hk.refs, ← hk.etaRefs, ← hk.neutrals, ← hk.globals]
  exact h

/-- No optional type at all is clean. -/
theorem optTyClean_none (n : Nat) : OptTyClean n none := fun _ h => by cases h

theorem OptTyClean.mono {n n' : Nat} {T? : Option Value} (h : OptTyClean n T?) (hn : n ≤ n') : OptTyClean n' T? :=
  fun T hT => let ⟨⟨h1, h2⟩, h3⟩ := h T hT; ⟨⟨fun σ hσ => Nat.lt_of_lt_of_le (h1 σ hσ) hn, h2⟩, h3⟩

/-- **A clean start for an evaluation** (lead55, docs/31 D312; the entry condition `EvalAt` and its column forms ask,
as `TailAt` asks `StClean` and `RefOk`): the state is clean, no embedded value of the term has a misplaced `&` (with
`absBelow`, which `EvalAt` asks beside it, this is `TermClean`), and the hint, where one is handed, is a clean type.
Exactly what `MachineClean.eval` asks of a run's start, so a step that has a sub-run of `eval` gets the sub-run's
returned value, type and end state clean from it. `RefOk` is not folded into the strict run's `ValsP`: that predicate is
about meanings, which do not see a misplaced `&` (`⟦&A⟧ = ⟦A⟧`). -/
structure EvalClean (st : MState) (t : Term) (hint : Option Value) : Prop where
  clean : StClean st
  vals : t.valsOk RefOk
  hintC : OptTyClean st.absTy.size hint

/-- A state with the same kernel starts an evaluation as cleanly. -/
theorem EvalClean.of_kern {st st' : MState} {t : Term} {hint : Option Value} (hk : Kern st st')
    (h : EvalClean st t hint) : EvalClean st' t hint :=
  ⟨h.clean.of_kern hk, h.vals, by rw [← hk.absTy]; exact h.hintC⟩

/-- A frame's values and types clean at the counter `n` (what `StClean` asks of each frame of `env.erase`). -/
def FrClean (n : Nat) (fr : Frame) : Prop :=
  (∀ v ∈ fr.temps.toList, ValClean n v) ∧
    ∀ b ∈ fr.binds.toList, ValClean n b.val ∧ (∀ T, b.ty = some T → TyClean n T) ∧
      ∀ P ws j, b.lazyTy = some (P, ws, j) → TyClean n P ∧ ∀ w ∈ ws, TyClean n w

/-- A clean state with its environment replaced by one whose every frame is an old one or a clean one is clean. -/
theorem StClean.of_env {st : MState} {E : Env} (h : StClean st)
    (hE : ∀ fr ∈ E.toList, fr ∈ st.env.toList ∨ FrClean st.absTy.size fr) : StClean { st with env := E } := by
  refine ⟨fun fr hfr => ?_, h.2⟩
  simp only [Env.erase, Array.toList_map, List.mem_map] at hfr
  obtain ⟨fr₀, h₀, rfl⟩ := hfr
  rcases hE fr₀ h₀ with h₁ | h₁
  · exact h.1 _ (by simp only [Env.erase, Array.toList_map, List.mem_map]; exact ⟨fr₀, h₁, rfl⟩)
  · exact h₁

/-- A member of a list modified at one index is an old member or the modified one. -/
theorem mem_modify_cases {α : Type} {l : List α} {i : Nat} {f : α → α} {x : α} (h : x ∈ l.modify i f) :
    x ∈ l ∨ ∃ y ∈ l, x = f y := by
  obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem h
  rw [List.getElem_modify]
  split
  · right; exact ⟨_, List.getElem_mem _, rfl⟩
  · left; exact List.getElem_mem _

/-- The frames of a clean state are clean. -/
theorem StClean.frame {st : MState} (h : StClean st) {fr : Frame} (hfr : fr ∈ st.env.toList) :
    FrClean st.absTy.size fr :=
  h.1 (Frame.erase fr) (by simp only [Env.erase, Array.toList_map, List.mem_map]; exact ⟨fr, hfr, rfl⟩)

/-- `s` grew from the anchor `A` (the tables, and the number of typed unknowns), and both are clean. -/
def OnAnchorC (A s : MState) : Prop := TablesGrow A s ∧ A.absTy.size ≤ s.absTy.size ∧ StClean A ∧ StClean s

/-- **`x` keeps cleanliness, anchored at `A`**: every successful run from a clean state grown from `A` ends in one, and its
result and end state meet `post`. -/
def CleanIn (A : MState) {α : Type} (x : M α) (post : α → MState → Prop := fun _ _ => True) : Prop :=
  ∀ s b a s', OnAnchorC A s → Runs x s b a s' → OnAnchorC A s' ∧ post a s'

/-- **A continuation keeps cleanliness** (docs/31 D310's form, the orchestrator's ruling): at a value clean and a type
clean at the anchor's counter, every run of `k v T` keeps cleanliness. The leaf's type `T` is asked clean: `fixCont`'s
conversion types fresh unknowns from it (D310 (c) 2). -/
def KeepsClean (k : Value → Value → M Unit) : Prop :=
  ∀ (v T : Value) (A : MState), ValClean A.absTy.size v → TyClean A.absTy.size T → CleanIn A (k v T)

end Ochr.Meaning.Steps.Form.Master
