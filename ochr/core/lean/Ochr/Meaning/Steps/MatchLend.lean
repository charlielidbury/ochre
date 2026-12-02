import Ochr.Meaning.Steps.MasterMatch
import Ochr.Meaning.Steps.FrameMatch

/-!
# A borrow-typed match's static ends, stated (lead75; docs/31 D388)

`StepMatchNat` at a known constructor, not at the end of a body, where the match's declared type is a borrow:
`joinEnds` (Machine.lean, rule 2) runs, after `blockEntry`,
1. the MARKING (`markReserved`): a label `g` is reserved (`freshLoan`) and the places lent by the borrow variables
   the block would take by move are marked for it (`lendEnv (.mark j g)`);
2. the arm and the join's drops (`joinDrop`), the reserved label untouched;
3. the LENDING (`lendResult`): with the arm's result `borrow k` held as a temporary, the places the block would take
   by `&` are lent to `k`, and `g`'s marks are handed to `k` (`lendEnv (.ended g [k])`).

The reference: `matchEntry` takes the snapshot (`entrySnapshot`, the by-move borrows' sites as fills) after its entry,
and after its join `entryLend` lends the result's label the `&`-captures' fills and the snapshot, absorbing the label's
own loans beneath them (the model's tenth named change, D386).

Here: the three facts the borrow-typed step needs beyond the non-borrow one's (`JoinMarkG`, `ReservedKeptG`,
`JoinLendG`), stated; and `JoinLendG`'s MODEL HALF, PROVED: the reference's lending changes only the result label's
table (`entryLend_eq`, `entryLend_dead`), keeps goodness (`sgood_entryLend`), keeps the relation exactly when the
sites clause holds at the new table (`rel_entryLend`), and the new table is the old one's unabsorbed sites, the
`&`-captures' fills and the snapshot (`mem_entryLend_lent`). The instances at `W1`: `Regress/JoinFacts.lean`.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-- `joinEnds`' marking before the arm (after `blockEntry`), at a match whose declared type is a borrow. -/
def markReserved (m : Nat) (caps : Array (Place × Nat)) : M Nat := do
  let g ← Ochr.freshLoan
  for (q, mode) in caps do
    if mode == 2 then
      if let some (.borrow j _) ← Ochr.content? q then Ochr.lendEnv m (.mark j g)
  pure g

/-- `joinEnds`' lending after the arm and the drops, the result `v : T` held as a temporary. -/
def lendResult (m g : Nat) (caps : Array (Place × Nat)) (v : Value) (T : Option Value) : M (Value × Option Value) := do
  Ochr.pushTemp v T "joinEnds"
  match v with
  | .borrow k _ =>
    for (q, mode) in caps do
      if mode == 1 then
        if let some w ← Ochr.content? q then Ochr.setPlace q (Ochr.lentTo [k] w)
    Ochr.lendEnv m (.ended g [k])
  | _ => Ochr.lendEnv m (.ended g [])
  pure (← Ochr.popTemp, T)

/-- A label RESERVED and not issued: below the counter, and no borrow or loan of it anywhere (only marks). -/
def Reserved (g : Nat) (st : MState) : Prop := g < st.nextLoan ∧ ¬ st.Occurs g

/-- The reserved label's sites in the checker's environment (its marks, each a fill) are the reference's snapshot. -/
def MarksAre (g : Nat) (snap : List Site) (env : Env) : Prop := ∀ x, x ∈ snap ↔ x ∈ Env.sitesOf env g

/-- **The marking before the arm** (mixed, NEW, lead75; the first half of the prose `JoinLendG`): from the state after
the entry (related to the reference's after `matchEntry`'s access, `sE`), the checker's marking keeps `Pre` and the
relation to the SAME reference state (no clause reads a reserved label, D386), and the reserved label's marks are the
snapshot the reference takes at `sE`. The captures are the table's (`bc`, `Decisions.blockCaps`). -/
def JoinMarkG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (stE stM : MState) (sE : SState)
    (bc : List Place × List (Place × Nat)) (caps : Array (Place × Nat)) (m b g : Nat),
    0 < stE.env.size → Pre K ρ stE → Rel K ρ φ π stE sE → Strict.SGood K.dm K.Γ φ sE → caps.toList = bc.2 →
    Runs (markReserved m caps) stE b g stM →
    Pre K ρ stM ∧ Rel K ρ φ π stM sE ∧ Kept stE stM ∧ Reserved g stM ∧ MarksAre g (entrySnapshot bc sE) stM.env

/-- **The reserved label is untouched by the arm and the drops** (a fact about the checker alone, NEW, lead75; READ
TRUE: only `joinEnds` and a call's static ends hand on marks, each its own label, issued later): `joinDrop` running an
arm keeps the label reserved and its marks where they were. -/
def ReservedKeptG : Prop :=
  ∀ (m b g : Nat) (t a : Term) (typed tl w : Bool) (e : Option Value) (stM st₂ : MState) (r : Value × Option Value),
    Reserved g stM →
    Runs (Ochr.joinDrop m t (do Ochr.demand w; modify fun s => { s with tailNext := tl }; Ochr.eval m typed a e))
      stM b r st₂ →
    Reserved g st₂ ∧ ∀ x, x ∈ Env.sitesOf st₂.env g ↔ x ∈ Env.sitesOf stM.env g

/-- **The lending after the join** (mixed, NEW, lead75; the second half of the prose `JoinLendG`, in the form the
repaired model makes true): from the state after the drops, the result `v` in flight and related to the reference's
`r`, the reserved label's marks being the snapshot, the checker's lending (the `&`-captures to `k`, then `g`'s marks
handed to `k`) returns `v` and keeps `Pre`, and the relation holds to the reference's `entryLend` at the result's
label, under the same renaming (the lending makes no unknown and issues no label). FALSE under the old lend at `W1`
(`Regress/JoinSites.not_rel_E`); its model half is PROVED below. -/
def JoinLendG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st₂ st₃ : MState) (s₂ : SState)
    (bc : List Place × List (Place × Nat)) (snap : List Site) (caps : Array (Place × Nat))
    (v : Value) (T? : Option Value) (r : Res) (out : Value × Option Value) (m b g : Nat),
    caps.toList = bc.2 →
    Pre K ρ (st₂.withTempT v T?) → Rel K ρ φ π (st₂.withTempT v T?) s₂ → Strict.SGood K.dm K.Γ φ s₂ →
    meanV K ρ (fun l => φ (π l)) r.2 v = r.1 → (∀ T, T? = some T → StrAgree K ρ T r.2) →
    r.2.label = (Value.heldLabel v).map π →
    Reserved g st₂ → MarksAre g snap st₂.env →
    Runs (lendResult m g caps v T?) st₂ b out st₃ →
    out = (v, T?) ∧ Kept st₂ st₃ ∧
      Pre K ρ (st₃.withTempT v T?) ∧ Rel K ρ φ π (st₃.withTempT v T?) (entryLend bc snap r.2.label s₂)

/-! ## `JoinLendG`'s model half (PROVED) -/

section
variable {K : RunCtx} {ρ : Assignment} {φ : Future}

/-- The reference's lending keeps goodness. -/
theorem sgood_entryLend {s : SState} (hs : Strict.SGood K.dm K.Γ φ s) (bc : List Place × List (Place × Nat))
    (snap : List Site) (lab : Option Nat) : Strict.SGood K.dm K.Γ φ (entryLend bc snap lab s) := by
  cases lab with
  | none => exact hs
  | some k =>
    by_cases hk : s.Live k
    · rw [FrameEnd.entryLend_eq bc snap k s hk]; exact Strict.sgood_setLent hs _ _
    · rw [FrameEnd.entryLend_dead bc snap k s hk]; exact hs

/-- Changing only the reference's lent table keeps the relation exactly when the sites clause holds at the new
table: no other clause reads it. -/
theorem rel_setLent {π : Nat → Nat} {st : MState} {s : SState} (hr : Rel K ρ φ π st s) (k : Nat) (L : List Site)
    (hsites : ∀ l, liveLoan st.env l = true → ∀ x, x ∈ (s.setLent k L).lent (π l) ↔ x ∈ Env.sitesOf st.env l) :
    Rel K ρ φ π st (s.setLent k L) :=
  { hr with sites := hsites }

/-- **The reference's lending keeps the relation exactly when the sites clause holds at its new table.** -/
theorem rel_entryLend {π : Nat → Nat} {st : MState} {s : SState} (hr : Rel K ρ φ π st s)
    (bc : List Place × List (Place × Nat)) (snap : List Site) (lab : Option Nat)
    (hsites : ∀ l, liveLoan st.env l = true → ∀ x,
      x ∈ (entryLend bc snap lab s).lent (π l) ↔ x ∈ Env.sitesOf st.env l) :
    Rel K ρ φ π st (entryLend bc snap lab s) := by
  cases lab with
  | none => exact hr
  | some k =>
    by_cases hk : s.Live k
    · rw [FrameEnd.entryLend_eq bc snap k s hk] at hsites ⊢; exact rel_setLent hr k _ hsites
    · rw [FrameEnd.entryLend_dead bc snap k s hk]; exact hr

end

/-- **The new table**: at the result's label (live), the old sites not absorbed by an added one, the `&`-captures'
fills, and the snapshot; every other label's table unchanged. -/
theorem mem_entryLend_lent (bc : List Place × List (Place × Nat)) (snap : List Site) (k : Nat) (s : SState)
    (hk : s.Live k) (l : Nat) (x : Site) :
    x ∈ (entryLend bc snap (some k) s).lent l ↔
      if l = k then (x ∈ s.lent k ∧ absorbedBy (FrameEnd.capSites bc.2 s ++ snap) x = false) ∨
        x ∈ FrameEnd.capSites bc.2 s ∨ x ∈ snap
      else x ∈ s.lent l := by
  rw [FrameEnd.entryLend_eq bc snap k s hk]
  simp only [SState.setLent]
  by_cases e : l = k
  · subst e; simp [List.mem_append, List.mem_filter, or_assoc]
  · simp [e]

end Ochr.Meaning.Steps.Form.Master
