import Ochr.Meaning.Steps.Machine.Clean.EvalCore

/-!
# The evaluator's core by hand, second batch (mc6, job 2): the place forms

The read of a place and the borrow `&p` (each first through the projection prefix: a place operand with a field step
runs as the match naming it, `projIn`/`evalMatchInd`). The assignment `p := u` is NOT here: the walk times out on it
even at 6,000,000 heartbeats (its early return from `lentProofAssign` and its five optional reads); it needs the
handoff's join-point technique (Machine/HANDOFF.md, section mc6).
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
/-- **(3a) The borrow `&p`.** -/
theorem ecArm_borrow (ih : MachineCleanIH nf) (p : Place) : ECArm nf (.borrow p) := by
  intro typed hint given A ht hh hg
  unfold Ochr.evalCore
  simp only [Term.placeOperand?, err_bind_eq, map_eq_pure_bind, bind_assoc, pure_bind]
  clean_walk ih
  ec_close
  all_goals try (refine cleanInA_of_keep (keep_isBorrowable _ _) ?_; intro _ _ _)
  all_goals try first
    | clean_go
    | (refine TyClean.mono ((‹OptTyClean _ (some _)›) _ rfl) ?_; clean_facts; omega)

attribute [local cleanA] cleanInA_ite_dep in
set_option maxHeartbeats 1000000 in
/-- **(3c) The read of a place.** -/
theorem ecArm_place (ih : MachineCleanIH nf) (p : Place) : ECArm nf (.place p) := by
  intro typed hint given A ht hh hg
  unfold Ochr.evalCore
  simp only [Term.placeOperand?, err_bind_eq, map_eq_pure_bind, bind_assoc, pure_bind]
  clean_walk ih
  ec_close

end Ochr.Meaning.Steps.Form.Master
