import Ochr.Meaning.Steps.Machine.Temps.Core

/-!
# The quiet operations' fact: the statement (mc11, RULING-mc11-1)

The third whole-checker fact (`Temps/`) says a temporary below the floor is rewritten by SOME chain of five named
rewrites; it never says which. The lead lane's ten quiet operations (`Steps/TempsUniform.lean`, `KeptOrEnded`) need
more: a waiting value with no loan, no mark and no borrow below its root is, after the operation, THE SAME value, or it
held a borrow and is `⊥`. By reading (mc11), outside a private copy those operations reach only three writes below the
floor (all in `endBorrow`): the remainder (`setAt` at the borrow's holder), the fill (`substEnv (loan ℓ) c`) and the
`.ended` lend; no refinement, renormalisation, fresh unknown or `.into` lend.

This is `Temps/Defs.lean`'s anchor with the relation "kept or ended" (`KE`) in place of the chain of rewrites (`TSteps`),
over the CLOSURE of the functions the ten reach outside a private copy (`Quiet/gen/closure.py`, `Quiet/IH.lean`).
`KE` is reflexive and transitive, so the closure lemmas of `Temps/Core.lean` carry over verbatim (`Quiet/Core.lean`).

THE FILES. `Defs` (this), `Values` (the three writes as `KE` steps: `KE.remainder`, `retK_substV_ke`, `retK_lendV_ke`;
`Value.anyAtom_or`), then COPIES of the temporaries' machinery renamed by `gen/rename.py` (`TIn`→`QIn`, `Anc`→`QAnc`,
`tin_`→`qin_`, `@[temps]`→`@[quiet]`, namespace `…Machine.Quiet`): `Core` (Temps/Core's monad part; the profile algebra
is imported), `Attr`, `Tactic`, `Moves`, `EnvLeaves`, `DecideLeaves`, `MachineLeaves`, `Refs`. The patches after the
renaming, all where the relation enters: `Tactic` (a write above the floor closes a `KE` goal; `mapState`'s function by
`retK_substV_ke`/`retK_lendV_ke`; the side conditions `≠ .into` and `∃ l, x = .loan l`; the restore walk `qfrom_go` hands
the continuation after `restoreKeep`/`restoreNames` back to the walk), `Moves` (`KE` for `TSteps`, `.trans` for `.tail`;
the three `retK_…_step` dropped), `EnvLeaves` (the remainder by `KE.remainder`), `MachineLeaves` (`qin_lendEnv` only off
`.into`). Then the table: `gen/closure.py` (the closure, from the block's call graph), `gen/quiet.py` (`IH`, `Step`,
`Zero`, `All`), `Hand` (`endBorrow`), `Discharge` (the lead lane's ten `Quiet…G`, by the role at the anchor).
REGENERATE after a checker change: `python3 Temps/Quiet/gen/closure.py && python3 Temps/Quiet/gen/quiet.py` (from
Steps/Machine), after the temporaries' table (`Temps/IH.lean`) is regenerated.
-/

namespace Ochr.Meaning.Steps.Machine.Quiet

open Ochr Ochr.Meaning Ochr.Meaning.Steps
open Ochr.Meaning.Steps.Machine (prof tempAt PLe RefsLF topOf bumpAt subAt bumpTop subTop PLe.refl)

/-- **Kept or ended**: a value with no loan, no mark and no borrow below its root is `w'` unchanged, or it held a borrow
(at its root) and `w'` is `⊥`. Nothing is said of any other value. -/
def KE (w w' : Value) : Prop :=
  w.hasLoanOrMark = false → w.borrowBelowRoot = false → w' = w ∨ ((∃ l c, w = .borrow l c) ∧ w' = .bot)

theorem KE.refl (w : Value) : KE w w := fun _ _ => .inl rfl

theorem KE.trans {u v w : Value} (h₁ : KE u v) (h₂ : KE v w) : KE u w := by
  intro hl hb
  rcases h₁ hl hb with rfl | ⟨hu, rfl⟩
  · exact h₂ hl hb
  · rcases h₂ rfl rfl with rfl | ⟨⟨_, _, h⟩, _⟩
    · exact .inr ⟨hu, rfl⟩
    · cases h

/-- **The content below the floor `F`**: every temporary of `s₀` below `F` is at `s` (same frame, same index), kept or
ended. -/
def QBelow (F : List Nat) (s₀ s : MState) : Prop :=
  ∀ f i v, i < F.getD f 0 → tempAt s₀ f i = some v → ∃ v', tempAt s f i = some v' ∧ KE v v'

/-- **The anchor `(s₀, F, P)`**: as `Temps/Defs.lean`'s `Anc`, with `QBelow`. -/
def QAnc (s₀ : MState) (F P : List Nat) (s : MState) : Prop := prof s = P ∧ PLe F P ∧ QBelow F s₀ s ∧ RefsLF s

/-- An Ω `e` at the anchor `(s₀, F, Pe)` (whatever the records). -/
def QAncEnv (s₀ : MState) (F Pe : List Nat) (e : Env) : Prop := ∀ t : MState, RefsLF t → QAnc s₀ F Pe { t with env := e }

/-- **A function's quiet role**: every successful run of `x` from a state at the anchor `(s₀, F, P)` ends at
`(s₀, F', P')`. -/
def QIn (s₀ : MState) (F P F' P' : List Nat) {α : Type} (x : M α) : Prop :=
  ∀ s f l a s' f' l', QAnc s₀ F P s → DecideScope.runAll x s f l = ((.ok (.ok (a, s')), f'), l') → QAnc s₀ F' P' s'

/-- The uniform quiet role. -/
def QKeeps {α : Type} (x : M α) : Prop := ∀ s₀ F P, QIn s₀ F P F P x

theorem QBelow.refl (F : List Nat) (s : MState) : QBelow F s s := fun _ _ v _ h => ⟨v, h, KE.refl v⟩

/-- At the anchor `(s, F s, prof s)`, a quiet role keeps or ends every temporary below `F s`. -/
theorem QIn.below {α : Type} {x : M α} {F F' P' : List Nat} {s s' : MState} {a : α} {f l f' l'}
    (h : QIn s F (prof s) F' P' x) (hF : PLe F (prof s)) (hs : RefsLF s)
    (hr : DecideScope.runAll x s f l = ((.ok (.ok (a, s')), f'), l')) : QBelow F' s s' :=
  (h s f l a s' f' l' ⟨rfl, hF, QBelow.refl _ _, hs⟩ hr).2.2.1

end Ochr.Meaning.Steps.Machine.Quiet
