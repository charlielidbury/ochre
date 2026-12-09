import Ochr.Meaning.Steps.Master
import Ochr.Meaning.Steps.Machine.Temps.All
import Ochr.Meaning.Steps.Machine.Temps.LoanFree
import Ochr.Meaning.Steps.Machine.Temps.Moves

/-!
# The twelfth change by the uniform route (lead88's experiment, RULING-88-4; lead89, the split route)

The clause (`TempsMean`, `TempsMeanBelow F`) across a function of the checker, from the third whole-checker fact
(`Machine.machineTemps`: every function of the machine's mutual block rewrites the temporaries below its role's floor
only by the five named rewrites, `Machine.TSteps`) and a model fact about those rewrites at a waiting temporary. One
lemma per role: the uniform role (`TKeeps`, the whole profile), the call family's `subTop (n+1)` (`callFn`,
`closeCall`, `endBorrowArgs`; `runBody` at `ws.size + 1`), `popFrame`'s `dropLast`, `assignPlace`'s `subTop 1`.
Chaining needs no profile bookkeeping (`TempsMean.trans'`).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-- A position of a state lies within its profile. -/
theorem lt_profM_of_tempAtM {s : MState} {f i : Nat} {w : Value} (h : tempAtM s f i = some w) :
    i < (profM s).getD f 0 := by
  unfold tempAtM at h
  cases hf : s.env[f]? with
  | none => rw [hf] at h; cases h
  | some fr =>
    rw [hf] at h
    have hi := (Array.getElem?_eq_some_iff.1 h).1
    simp [profM, List.getD_eq_getElem?_getD, Array.getElem?_toList, hf, hi]

/-- **Chaining needs no profile bookkeeping** (lead88's finding (1)): the first segment puts each temporary of the entry
at a position of the middle state, which lies within that state's profile. -/
theorem TempsMean.trans' {K : RunCtx} {ρ ρ₁ ρ₂ : Assignment} {φ : Future} {π π₁ π₂ : Nat → Nat} {st st₁ st₂ : MState}
    {Δ₁ Δ₂ : Nat → TyS} (h₁ : TempsMean K ρ φ π st st₁ ρ₁ Δ₁ π₁)
    (h₂ : TempsMean { K with Δ := Δ₁ } ρ₁ φ π₁ st₁ st₂ ρ₂ Δ₂ π₂) : TempsMean K ρ φ π st st₂ ρ₂ Δ₂ π₂ :=
  fun f i w hi hw => by
    obtain ⟨w₁, hw₁, hk₁⟩ := h₁ f i w hi hw
    obtain ⟨w₂, hw₂, hk₂⟩ := h₂ f i w₁ (lt_profM_of_tempAtM hw₁) hw₁
    exact ⟨w₂, hw₂, hk₁.trans hk₂⟩

/-- A floored segment followed by a whole one: the floored segment's temporaries are at positions of the middle state. -/
theorem TempsMeanBelow.trans_mean {F : List Nat} {K : RunCtx} {ρ ρ₁ ρ₂ : Assignment} {φ : Future}
    {π π₁ π₂ : Nat → Nat} {st st₁ st₂ : MState} {Δ₁ Δ₂ : Nat → TyS} (h₁ : TempsMeanBelow F K ρ φ π st st₁ ρ₁ Δ₁ π₁)
    (h₂ : TempsMean { K with Δ := Δ₁ } ρ₁ φ π₁ st₁ st₂ ρ₂ Δ₂ π₂) : TempsMeanBelow F K ρ φ π st st₂ ρ₂ Δ₂ π₂ :=
  fun f i w hi hw => by
    obtain ⟨w₁, hw₁, hk₁⟩ := h₁ f i w hi hw
    obtain ⟨w₂, hw₂, hk₂⟩ := h₂ f i w₁ (lt_profM_of_tempAtM hw₁) hw₁
    exact ⟨w₂, hw₂, hk₁.trans hk₂⟩

/-- A whole segment followed by a floored one whose floor covers the entry's positions it is asked at. -/
theorem TempsMean.trans_below {F : List Nat} {K : RunCtx} {ρ ρ₁ ρ₂ : Assignment} {φ : Future}
    {π π₁ π₂ : Nat → Nat} {st st₁ st₂ : MState} {Δ₁ Δ₂ : Nat → TyS} (hF : ∀ f, (profM st).getD f 0 ≤ F.getD f 0)
    (h₁ : TempsMean K ρ φ π st st₁ ρ₁ Δ₁ π₁)
    (h₂ : TempsMeanBelow F { K with Δ := Δ₁ } ρ₁ φ π₁ st₁ st₂ ρ₂ Δ₂ π₂) : TempsMean K ρ φ π st st₂ ρ₂ Δ₂ π₂ :=
  fun f i w hi hw => by
    obtain ⟨w₁, hw₁, hk₁⟩ := h₁ f i w hi hw
    obtain ⟨w₂, hw₂, hk₂⟩ := h₂ f i w₁ (Nat.lt_of_lt_of_le hi (hF f)) hw₁
    exact ⟨w₂, hw₂, hk₁.trans hk₂⟩

/-! ## The clause across a function, by its role (the positions and rewrites from `machineTemps`) -/

/-- `tempAt` and `tempAtM` are one reading. -/
theorem tempAtM_eq (s : MState) (f i : Nat) : tempAtM s f i = Machine.tempAt s f i := rfl

theorem profM_eq (s : MState) : profM s = Machine.prof s := rfl

/-- **The clause below a floor across a function with a role from that floor** (any role: the anchor `(st, F, prof st)`
is met at the entry; the role's conclusion `RelBelow F` gives the positions and the rewrites). -/
theorem tempsMeanBelow_of_tin {α : Type} {x : M α} {F P' : List Nat} {K : RunCtx} {ρ ρ' : Assignment}
    {φ : Future} {π π' : Nat → Nat} {Δ' : Nat → TyS} {st st' : MState} {b : Nat} {a : α}
    (hk : Machine.TIn st F (Machine.prof st) F P' x) (hF : Machine.PLe F (Machine.prof st))
    (hRL : Machine.RefsLF st) (hr : Runs x st b a st')
    (hTS : ∀ f i w w', tempAtM st f i = some w → Machine.TSteps w w' → TempKept K ρ φ π ρ' Δ' π' w w') :
    TempsMeanBelow F K ρ φ π st st' ρ' Δ' π' := fun f i w hi hw => by
  obtain ⟨f₀, l₀, f₁, l₁, e⟩ := Machine.runAll_of_runs hr
  obtain ⟨-, -, hrel, -⟩ := hk st f₀ l₀ a st' f₁ l₁ ⟨rfl, hF, Machine.RelBelow.refl _ _, hRL⟩ e
  obtain ⟨w', hw', hts⟩ := hrel f i w hi hw
  exact ⟨w', hw', hTS f i w w' hw hts⟩

/-- **The uniform role** (lead88): the whole profile. -/
theorem tempsMean_of_keeps {α : Type} {x : M α} (hk : Machine.TKeeps x) {K : RunCtx} {ρ ρ' : Assignment}
    {φ : Future} {π π' : Nat → Nat} {Δ' : Nat → TyS} {st st' : MState} {b : Nat} {a : α}
    (hRL : Machine.RefsLF st) (hr : Runs x st b a st')
    (hTS : ∀ f i w w', tempAtM st f i = some w → Machine.TSteps w w' → TempKept K ρ φ π ρ' Δ' π' w w') :
    TempsMean K ρ φ π st st' ρ' Δ' π' :=
  tempsMeanBelow_of_tin (hk st _ _) (Machine.PLe.refl _) hRL hr hTS

theorem ple_subTop (k : Nat) (P : List Nat) : Machine.PLe (Machine.subTop k P) P := by
  have := Machine.PLe.subTop_le 0 k (F := Machine.subTop k P) (P := P) (by simpa using Machine.PLe.refl _)
  simpa using this

theorem ple_dropLast (P : List Nat) : Machine.PLe P.dropLast P := by
  refine ⟨by simp, fun f => ?_⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_dropLast]
  split <;> simp

/-- **The call family's role** (`callFn`, `closeCall`, `endBorrowArgs` at `n + 1`; `runBody`, `runBodyCore` at
`ws.size + 1`): the head and the arguments are taken off the top frame ABOVE the floor `subTop k` of the entry's
profile, so the clause holds below it. -/
theorem tempsMean_subTop {α : Type} {x : M α} {k : Nat}
    (hk : ∀ s₀ F₀ P₀, Machine.PLe F₀ (Machine.subTop k P₀) → Machine.TIn s₀ F₀ P₀ F₀ (Machine.subTop k P₀) x)
    {K : RunCtx} {ρ ρ' : Assignment} {φ : Future} {π π' : Nat → Nat} {Δ' : Nat → TyS} {st st' : MState} {b : Nat}
    {a : α} (hRL : Machine.RefsLF st) (hr : Runs x st b a st')
    (hTS : ∀ f i w w', tempAtM st f i = some w → Machine.TSteps w w' → TempKept K ρ φ π ρ' Δ' π' w w') :
    TempsMeanBelow (Machine.subTop k (profM st)) K ρ φ π st st' ρ' Δ' π' :=
  tempsMeanBelow_of_tin (hk st _ _ (Machine.PLe.refl _)) (ple_subTop k _) hRL hr hTS

/-- **`popFrame`'s role** (and `popBody`'s, its `start` at the same anchor): the top frame goes; below it, the clause. -/
theorem tempsMean_dropLast {α : Type} {x : M α}
    (hk : ∀ s₀ F₀ P₀, Machine.PLe F₀ P₀.dropLast → Machine.TIn s₀ F₀ P₀ F₀ P₀.dropLast x)
    {K : RunCtx} {ρ ρ' : Assignment} {φ : Future} {π π' : Nat → Nat} {Δ' : Nat → TyS} {st st' : MState} {b : Nat}
    {a : α} (hRL : Machine.RefsLF st) (hr : Runs x st b a st')
    (hTS : ∀ f i w w', tempAtM st f i = some w → Machine.TSteps w w' → TempKept K ρ φ π ρ' Δ' π' w w') :
    TempsMeanBelow (profM st).dropLast K ρ φ π st st' ρ' Δ' π' :=
  tempsMeanBelow_of_tin (hk st _ _ (Machine.PLe.refl _)) (ple_dropLast _) hRL hr hTS

/-! ## The quiet operations (lead89, RULING-89-1): the checker-alone hypotheses the uniform half rests on

The third whole-checker fact says a waiting temporary is rewritten by SOME chain of the five named rewrites, never which;
so a model fact about some of them has nothing to stand on (lead89's finding). Instead, ONE checker-alone form per QUIET
operation (one that, outside a private copy, ends, fills and lends but refines, generalises and re-runs nothing on a
waiting value): the value is the SAME, or it held a label and is `⊥`. Its premises are per temporary: the parent vouches
for the temporaries it names (no loan, no mark, no borrow below the root); nothing is claimed of the others (the
discarded value `dropValue` pushes is one). The model clause for these operations is then PROVED from it (unchanged:
case (a) by stability; `⊥`: case (b)). Each is the other lane's to prove (from the proved fact and which rewrites fire
outside a private copy); rows KO01 to KO10. -/

/-- **A quiet operation keeps or ends a waiting temporary** (lead89, RULING-89-1; checker-alone): from a state whose
records hold no loan and no mark, every temporary below the floor `F st` holding no loan, no mark and no borrow below its
root is, after a successful run of `x`, at the same frame and index, and is the SAME value, or held a label and is `⊥`. -/
def KeptOrEnded {α : Type} (x : M α) (F : MState → List Nat) : Prop :=
  ∀ (st : MState) (b : Nat) (a : α) (st' : MState), Machine.RefsLF st → Runs x st b a st' →
    ∀ (f i : Nat) (w : Value), i < (F st).getD f 0 → Machine.tempAt st f i = some w → Machine.LF w →
      w.borrowBelowRoot = false →
      ∃ w', Machine.tempAt st' f i = some w' ∧ (w' = w ∨ ((Value.heldLabel w).isSome ∧ w' = .bot))

/-- The seq's discard, at the whole profile (row KO01). -/
def QuietDropValueG : Prop := ∀ nf v T, KeptOrEnded (Ochr.dropValue nf v T) Machine.prof
/-- The `let`'s drop, at the whole profile (row KO03). -/
def QuietDropTopBindG : Prop := ∀ nf, KeptOrEnded (Ochr.dropTopBind nf) Machine.prof
/-- Ending the borrowers of the top binding's loans, at the whole profile (row KO04). -/
def QuietEndLoansOfTopBindG : Prop := ∀ nf f, KeptOrEnded (Ochr.endLoansOfTopBind nf f) Machine.prof
/-- Ending the borrowers of the top temporary's loans, at the whole profile (row KO02). -/
def QuietEndLoansOfTopTempG : Prop := ∀ nf, KeptOrEnded (Ochr.endLoansOfTopTemp nf) Machine.prof
/-- The borrow's lend, at the whole profile (row KO05). -/
def QuietBorrowPlaceG : Prop := ∀ nf p, KeptOrEnded (Ochr.borrowPlace nf p) Machine.prof
/-- The open after a borrow or a write, at the whole profile (row KO06). -/
def QuietOpenWriteG : Prop := ∀ nf p, KeptOrEnded (Ochr.openWrite nf p) Machine.prof
/-- A join's drop of one moved place, at the whole profile (row KO07). -/
def QuietDropAtJoinG : Prop := ∀ nf q, KeptOrEnded (Ochr.dropAtJoin nf q) Machine.prof
/-- The frame's pop, below the popped frame (`dropLast`; row KO08). -/
def QuietPopFrameG : Prop := ∀ nf, KeptOrEnded (Ochr.popFrame nf) fun s => (Machine.prof s).dropLast
/-- The write, below the value assigned (`subTop 1`; row KO09). -/
def QuietAssignPlaceG : Prop := ∀ nf p, KeptOrEnded (Ochr.assignPlace nf p) fun s => Machine.subTop 1 (Machine.prof s)
/-- The end of a call's arguments' borrows, below the head and the arguments (`subTop (n+1)`; row KO10). -/
def QuietEndBorrowArgsG : Prop :=
  ∀ nf n, KeptOrEnded (Ochr.endBorrowArgs nf n) fun s => Machine.subTop (n + 1) (Machine.prof s)

/-- **The value a successful evaluation returns holds no loan, no mark and no borrow below its root** (lead89,
RULING-89-1; checker-alone; row EV01): where a parent gets the premises of the clause for a value it pushes (a field,
an argument, a head, an arm's value: each an evaluation's returned value). From a clean start, as `EvalErasedFree`
(`MachineClean.lean`, the other lane's, proved so far only under a raised erased flag), at every flag. -/
def EvalRetLFG : Prop :=
  ∀ (n : Nat) (typed : Bool) (t : Term) (hint given : Option Value) (s : MState) (b : Nat) (r : Value × Option Value)
    (s' : MState), StClean s → TermClean s.absTy.size t → HintClean s.absTy.size hint → OptTyClean s.absTy.size given →
      Runs (Ochr.eval n typed t hint given) s b r s' → Machine.LF r.1 ∧ r.1.borrowBelowRoot = false

end Ochr.Meaning.Steps.Form.Master
