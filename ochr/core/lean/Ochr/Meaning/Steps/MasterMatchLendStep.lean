import Ochr.Meaning.Steps.MasterMatchSevStep
import Ochr.Meaning.Steps.MatchLend

/-!
# The match on several constructors not at tail, on a constructor value, THE LENDING PATH (lead91)

The declared type is a borrow: `joinEnds` runs, after the entry, the MARKING (`markReserved`), the arm and the join's
drops (`joinDrop`), the LENDING (`lendResult`); `Machine.runs_joinEnds_inv` exposes the run at those boundaries. The
reference lends after its join (`matchEntry`'s second half, `entryLend` at the result's label).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

set_option pp.deepTerms false
set_option pp.deepTerms.threshold 6

/-! ## The segments' tables and records (PROVED) -/

theorem grows_markReserved (m : Nat) (caps : Array (Place × Nat)) : GrowsM (markReserved m caps) :=
  Machine.growsM_of_growsIn fun _ => by
    unfold markReserved
    refine Machine.growsIn_bind Machine.growsIn_freshLoan fun g => ?_
    refine Machine.growsIn_bind (Machine.growsIn_forIn_array caps _ fun qm _ => ?_) fun _ => Machine.growsIn_pure _
    refine Machine.growsIn_ite (Machine.growsIn_bind (Machine.growsIn_content? _) fun c => ?_) (Machine.growsIn_pure _)
    split
    · exact Machine.growsIn_bind (Machine.growsIn_lendEnv _ _) fun _ => Machine.growsIn_pure _
    · exact Machine.growsIn_pure _

theorem grows_lendResult (m g : Nat) (caps : Array (Place × Nat)) (v : Value) (T : Option Value) :
    GrowsM (lendResult m g caps v T) :=
  Machine.growsM_of_growsIn fun _ => by
    unfold lendResult
    refine Machine.growsIn_bind (Machine.growsIn_pushTemp _ _ _) fun _ => ?_
    split
    · refine Machine.growsIn_bind (Machine.growsIn_forIn_array caps _ fun qm _ => ?_) fun _ => ?_
      · refine Machine.growsIn_ite (Machine.growsIn_bind (Machine.growsIn_content? _) fun c => ?_)
          (Machine.growsIn_pure _)
        split
        · exact Machine.growsIn_bind (Machine.growsIn_setPlace _ _) fun _ => Machine.growsIn_pure _
        · exact Machine.growsIn_pure _
      · exact Machine.growsIn_bind (Machine.growsIn_lendEnv _ _) fun _ =>
          Machine.growsIn_bind Machine.growsIn_popTemp fun _ => Machine.growsIn_pure _
    · exact Machine.growsIn_bind (Machine.growsIn_lendEnv _ _) fun _ =>
        Machine.growsIn_bind Machine.growsIn_popTemp fun _ => Machine.growsIn_pure _

theorem tkeeps_markReserved (m : Nat) (caps : Array (Place × Nat)) : Machine.TKeeps (markReserved m caps) := by
  intro s₀ F P; unfold markReserved; tin_go

/-- The arm and the join's drops keep the temporaries' role (`machineTemps`, the third whole-checker fact, PROVED). -/
theorem tkeeps_joinDropArm (j n : Nat) (mt : Term) (w tl typed : Bool) (a : Term) (e : Option Value) :
    Machine.TKeeps (Ochr.joinDrop j mt
      (do Ochr.demand w; modify fun s => { s with tailNext := tl }; Ochr.eval n typed a e)) :=
  fun s₀ F P => (Machine.machineTemps j).joinDrop mt _ (fun s₀ F₀ P₀ => by
    have he := (Machine.machineTemps n).eval typed a e none s₀ F₀ P₀
    tin_go) s₀ F P

/-- The records stay loan-free across a run that keeps the temporaries' role. -/
theorem refsLF_of_tkeeps {α : Type} {x : M α} (hx : Machine.TKeeps x) {st st' : MState} {b : Nat} {a : α}
    (hRL : Machine.RefsLF st) (hr : Runs x st b a st') : Machine.RefsLF st' := by
  obtain ⟨f₀, l₀, f₁, l₁, e⟩ := Machine.runAll_of_runs hr
  exact Machine.refsLF_of_keeps hx hRL e

end Ochr.Meaning.Steps.Form.Master
