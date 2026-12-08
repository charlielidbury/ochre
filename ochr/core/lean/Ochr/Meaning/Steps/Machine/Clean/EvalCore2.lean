import Ochr.Meaning.Steps.Machine.Clean.EvalCore

/-!
# The evaluator's core by hand, second batch (mc6, job 2): the place forms

The read of a place and the borrow `&p` (each first through the projection prefix: a place operand with a field step
runs as the match naming it, `projIn`/`evalMatchInd`). The assignment `p := u` is in `Clean/EvalCore3.lean` (mc7): the
walk timed out on it here (its early return and five optional reads copy its tail 640 times); the rejoin equations undo
the copying.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Machine

variable {nf : Nat}

theorem keep_sortOfQ (n : Nat) (T : Value) : Slice.Keep (sortOf? n T) := by
  cases n <;> (unfold sortOf?; keep_go)
  all_goals first
    | exact Slice.keep_map _ (keep_sortOf _ _)
    | exact Slice.keep_sealedSort _
    | exact Slice.keep_pure _
    | exact Slice.keep_exhausted _
    | (refine Slice.keep_bind (Slice.keep_absReading _) ?_; intro r; split <;> exact Slice.keep_pure _)

theorem keep_isBorrowable (n : Nat) (T : Value) : Slice.Keep (isBorrowable n T) := by
  cases n <;> (unfold isBorrowable; keep_go)
  all_goals first
    | exact Slice.keep_pure _
    | exact Slice.keep_exhausted _
    | exact Slice.keep_bind (keep_sortOfQ _ _) fun _ => Slice.keep_pure _

attribute [local cleanA] cleanInA_ite_dep in
set_option maxHeartbeats 4000000 in
/-- **(3a) The borrow `&p`**, its value and type (the erased run's clause apart: `BorrowErased`). -/
theorem ecArm_borrow2 (ih : MachineCleanIH nf) (p : Place) : ECArm2 nf (.borrow p) := by
  intro typed hint given A ht hh hg
  unfold Ochr.evalCore
  simp only [Term.placeOperand?, err_bind_eq, map_eq_pure_bind, bind_assoc, pure_bind]
  clean_walk ih
  ec_close
  all_goals try (refine cleanInA_of_keep (keep_isBorrowable _ _) ?_; intro _ _ _)
  all_goals try first
    | clean_go
    | (refine TyClean.mono ((‹OptTyClean _ (some _)›) _ rfl) ?_; clean_facts; omega)

/-- **`&p`'s erased run's clause: a THEOREM, `borrowErased` (`Clean/Erased.lean`, mc9), assuming `MkEqMLoanFree`
only (RULING-mc9-4 (b), D173); stated here as mc7 named it (RULING-mc7-3).** Under the raised flag the borrow `&p` returns holds no
loan and no mark: TRUE on every probe (mc7, scratchpad A1.lean: D156's test at the access's exit), but its value comes
back through the temporaries (`pushTemp b; openWrite p; popTemp`), and nothing in the hypothesis ties the value popped to
the value pushed: the temporaries family (nine exits), on which the orchestrator rules (a test at the pop, or a
whole-checker fact keeping the temporaries' loan-freedom). -/
def BorrowErased (nf : Nat) (p : Place) : Prop :=
  ∀ (typed : Bool) (hint given : Option Value) (A : MState), TermClean A.absTy.size (.borrow p) →
    OptTyClean A.absTy.size hint → OptTyClean A.absTy.size given →
    CleanInA A (Ochr.evalCore (nf + 1) typed (.borrow p) hint given) (fun r _ => 0 < A.erasedDepth → r.1.anyAtom loanAtom = false)

theorem ecArm_borrow (ih : MachineCleanIH nf) (p : Place) (hE : BorrowErased nf p) : ECArm nf (.borrow p) := by
  intro typed hint given A ht hh hg
  have h1 := ecArm_borrow2 ih p typed hint given A ht hh hg
  have h2 := hE typed hint given A ht hh hg
  exact CleanInA.post' (CleanInA.and h1 h2) fun _ _ h => ⟨h.1.1, h.1.2, h.2⟩

attribute [local cleanA] cleanInA_ite_dep in
set_option maxHeartbeats 1000000 in
/-- **(3c) The read of a place.** -/
theorem ecArm_place (ih : MachineCleanIH nf) (p : Place) : ECArm nf (.place p) := by
  intro typed hint given A ht hh hg
  unfold Ochr.evalCore
  simp only [Term.placeOperand?, err_bind_eq, map_eq_pure_bind, bind_assoc, pure_bind]
  clean_walk ih
  ec_close
  ec_erased

end Ochr.Meaning.Steps.Form.Master
