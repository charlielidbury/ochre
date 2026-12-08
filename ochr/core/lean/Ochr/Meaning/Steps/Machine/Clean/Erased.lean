import Ochr.Meaning.Steps.Machine.Clean.EvalCore2
import Ochr.Meaning.Steps.Machine.Temps.LoanFree

/-!
# The erased run's clause through the temporaries (mc9, RULING-mc9-6)

A value an evaluator arm holds as a temporary while something else runs (D115: `pushTemp v; x; popTemp`) comes back
the value pushed rewritten by the named rewrites (the third whole-checker fact, `machineTemps`), so, from a clean state
(its refinement records hold no loan and no mark, `StClean`'s clause, D171), one holding no loan and no mark comes back
holding none (`push_run_pop_lf`, corollary (i)). `cleanInA_push_run_pop` is that in the clean walk's form; `borrowErased`
makes `&p`'s erased clause (`BorrowErased`, mc7's one named clause) a THEOREM. Every theorem here carries the one named
stand-in `MkEqMLoanFree` (RULING-mc9-4 (b): the checker's test at `mkEqM`'s `.tEq`, D173, awaiting its merge).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.DecideScope Ochr.Meaning.Steps.Machine

theorem lf_iff_loanAtom {v : Value} : LF v ↔ v.anyAtom loanAtom = false := by
  have e : v.hasLoanOrMark = v.anyAtom loanAtom := by unfold Value.hasLoanOrMark; congr 1
  simp only [LF, e]

/-- A clean state's refinement records hold no loan and no mark (`StClean`'s clause, D171). -/
theorem refsLF_of_stClean {s : MState} (h : StClean s) : RefsLF s := fun p hp => (h.2.2.2.1 p.1 p.2 hp).2.2.2

/-- **A value held across a run, in the clean walk's form**: `pushTemp b; x; popTemp` with `x` clean and of the uniform
temporaries' role; under the raised flag a pushed value with no loan and no mark comes back with none. -/
theorem cleanInA_push_run_pop (hT : MachineTempsAll) (hE : MkEqMLoanFree) {A : MState} {b : Value} {R : Option Value}
    {site : String} {x : M Unit} (hx : CleanInA A x) (hxT : TKeeps x) {β : Type} {k : Value → M β}
    {Q : β → MState → Prop} (hbc : ValClean A.absTy.size b) (hb : 0 < A.erasedDepth → b.anyAtom loanAtom = false)
    (hk : ∀ w, (0 < A.erasedDepth → w.anyAtom loanAtom = false) → CleanInA A (k w) Q) :
    CleanInA A (pushTemp b R site >>= fun _ => x >>= fun _ => popTemp >>= k) Q := by
  intro s f l a s' f' l' hs e
  obtain ⟨b₀⟩ := f
  rw [runAll_bind] at e; revert e
  rcases e₁ : runAll (pushTemp b R site) s ⟨b₀⟩ l with ⟨⟨_ | _ | ⟨u₁, s₁⟩, ⟨b₁⟩⟩, l₁⟩ <;> intro e <;> try cases e
  dsimp only at e
  rw [runAll_bind] at e; revert e
  rcases e₂ : runAll x s₁ ⟨b₁⟩ l₁ with ⟨⟨_ | _ | ⟨u₂, s₂⟩, ⟨b₂⟩⟩, l₂⟩ <;> intro e <;> try cases e
  dsimp only at e
  rw [runAll_bind] at e; revert e
  rcases e₃ : runAll popTemp s₂ ⟨b₂⟩ l₂ with ⟨⟨_ | _ | ⟨w, s₃⟩, f₃⟩, l₃⟩ <;> intro e <;> try cases e
  dsimp only at e
  have hs₁ := (cleanInA_pushTemp (A := A) b R site hbc s ⟨b₀⟩ l u₁ s₁ ⟨b₁⟩ l₁ hs e₁).1
  have hs₂ := (hx s₁ ⟨b₁⟩ l₁ u₂ s₂ ⟨b₂⟩ l₂ hs₁ e₂).1
  have hs₃ := (cleanInA_popTemp (A := A) s₂ ⟨b₂⟩ l₂ w s₃ f₃ l₃ hs₂ e₃).1
  refine hk w (fun hpos => ?_) s₃ f₃ l₃ a s' f' l' hs₃ e
  exact lf_iff_loanAtom.1 (push_run_pop_lf hT hE hxT (lf_iff_loanAtom.2 (hb hpos)) (refsLF_of_stClean hs.clean)
    (runs_of_runAll e₁) (runs_of_runAll e₂) (runs_of_runAll e₃))

theorem erased_of_imp {S : MState} {w : Value} (h : 0 < S.erasedDepth → w.anyAtom loanAtom = false)
    (hp : 0 < S.erasedDepth) : w.anyAtom loanAtom = false := h hp

/-- `cleanInA_push_run_pop` at `&p`'s exit (the run between, `openWrite`: clean by the hypothesis, of the uniform
temporaries' role by `machineTemps`). The walk applies it (local `cleanA`), leaving `ih`, `hT`, `hE` as goals. -/
theorem cleanInA_push_openWrite_pop {nf : Nat} (ih : MachineCleanIH nf) (hT : MachineTempsAll) (hE : MkEqMLoanFree)
    {A : MState} {b : Value} {R : Option Value} {site : String} {p : Place} {β : Type} {k : Value → M β}
    {Q : β → MState → Prop} (hbc : ValClean A.absTy.size b) (hb : 0 < A.erasedDepth → b.anyAtom loanAtom = false)
    (hk : ∀ w, (0 < A.erasedDepth → w.anyAtom loanAtom = false) → CleanInA A (k w) Q) :
    CleanInA A (pushTemp b R site >>= fun _ => Ochr.openWrite nf p >>= fun _ => popTemp >>= k) Q :=
  cleanInA_push_run_pop hT hE (ih.openWrite p A) (fun s₀ F P => (hT nf).openWrite p s₀ F P) hbc hb hk

attribute [local cleanA] cleanInA_ite_dep cleanInA_push_openWrite_pop in
set_option maxHeartbeats 4000000 in
/-- **`&p`'s erased clause, a THEOREM** (mc7's named clause `BorrowErased`): under the raised flag the borrow `&p`
returns holds no loan and no mark. The borrow `borrowPlace` makes holds none (its role's erased clause: D156's test at
`accessInside`'s exit, owed by borrowPlace's own step), and it comes back through the temporaries rewritten only by the
named rewrites (`cleanInA_push_run_pop`). Assumes `MkEqMLoanFree` (the one named stand-in, D173). -/
theorem borrowErased {nf : Nat} (ih : MachineCleanIH nf) (hT : MachineTempsAll) (hE : MkEqMLoanFree) (p : Place) :
    BorrowErased nf p := by
  intro typed hint given A ht hh hg
  unfold Ochr.evalCore
  simp only [Term.placeOperand?, err_bind_eq, map_eq_pure_bind, bind_assoc, pure_bind]
  clean_walk ih
  all_goals try exact ih
  all_goals try exact hT
  all_goals try exact hE
  ec_close
  all_goals try (refine cleanInA_of_keep (keep_isBorrowable _ _) ?_; intro _ _ _)
  all_goals try first
    | clean_go
    | (refine TyClean.mono ((‹OptTyClean _ (some _)›) _ rfl) ?_; clean_facts; omega)
  ec_erased
  -- the value popped: loan-free under the flag of the push's anchor, the arm's own by the anchors between
  all_goals (apply erased_of_imp; assumption; erased_pos)

/-- **`&p`'s arm with both clauses**, its erased one from `borrowErased`: assumes `MkEqMLoanFree` only (beside the
induction hypothesis and `machineTemps`, a theorem). -/
theorem ecArm_borrow_of {nf : Nat} (ih : MachineCleanIH nf) (hT : MachineTempsAll) (hE : MkEqMLoanFree) (p : Place) :
    ECArm nf (.borrow p) :=
  ecArm_borrow ih p (borrowErased ih hT hE p)

end Ochr.Meaning.Steps.Form.Master
