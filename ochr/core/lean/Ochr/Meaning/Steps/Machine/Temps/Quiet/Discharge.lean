import Ochr.Meaning.Steps.TempsUniform
import Ochr.Meaning.Steps.Machine.Temps.Quiet.All
import Ochr.Meaning.Steps.MachineClean

/-!
# The ten quiet operations keep or end the waiting temporaries: the lead lane's hypotheses, PROVED (mc11)

`Steps/TempsUniform.lean` (lead89, RULING-89-1) states ten checker-alone hypotheses `Quiet…G`, each `KeptOrEnded x F`: from
a state whose records hold no loan and no mark, every temporary below the floor `F` that holds no loan, no mark and no
borrow below its root is, after a successful run of `x`, the same value at the same frame and index, or it held a borrow
and is `⊥`. Each is the quiet role (`machineQuiet`, `Quiet/All.lean`) at the anchor `(st, F st, prof st)`: the role's
relation `KE` is exactly that conclusion. Nothing is assumed.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form
open Ochr.Meaning.Steps.Machine.Quiet (QIn KE machineQuiet)

/-- A quiet role at the anchor `(st, F st, prof st)` gives `KeptOrEnded` at the floor `F`. -/
theorem keptOrEnded_of_qin {α : Type} {x : M α} {F P' : MState → List Nat}
    (hF : ∀ s, Machine.PLe (F s) (Machine.prof s)) (h : ∀ s, QIn s (F s) (Machine.prof s) (F s) (P' s) x) :
    KeptOrEnded x F := by
  intro st b a st' hr hrun f i w hi hw hl hb
  obtain ⟨fu, lg, fu', lg', e⟩ := Machine.runAll_of_runs hrun
  have hA := h st st fu lg a st' fu' lg' ⟨rfl, hF st, Machine.Quiet.QBelow.refl _ _, hr⟩ e
  obtain ⟨w', hw', hk⟩ := hA.2.2.1 f i w hi hw
  refine ⟨w', hw', ?_⟩
  rcases hk hl hb with rfl | ⟨⟨l, c, rfl⟩, rfl⟩
  · exact .inl rfl
  · exact .inr ⟨rfl, rfl⟩

theorem quietDropValueG : QuietDropValueG := fun nf v T =>
  keptOrEnded_of_qin (P' := Machine.prof) (fun s => Machine.PLe.refl _) fun s => (machineQuiet nf).dropValue v T s _ _

theorem quietDropTopBindG : QuietDropTopBindG := fun nf =>
  keptOrEnded_of_qin (P' := Machine.prof) (fun s => Machine.PLe.refl _) fun s => (machineQuiet nf).dropTopBind s _ _

theorem quietEndLoansOfTopBindG : QuietEndLoansOfTopBindG := fun nf f =>
  keptOrEnded_of_qin (P' := Machine.prof) (fun s => Machine.PLe.refl _) fun s => (machineQuiet nf).endLoansOfTopBind f s _ _

theorem quietEndLoansOfTopTempG : QuietEndLoansOfTopTempG := fun nf =>
  keptOrEnded_of_qin (P' := Machine.prof) (fun s => Machine.PLe.refl _) fun s => (machineQuiet nf).endLoansOfTopTemp s _ _

theorem quietBorrowPlaceG : QuietBorrowPlaceG := fun nf p =>
  keptOrEnded_of_qin (P' := Machine.prof) (fun s => Machine.PLe.refl _) fun s => (machineQuiet nf).borrowPlace p s _ _

theorem quietOpenWriteG : QuietOpenWriteG := fun nf p =>
  keptOrEnded_of_qin (P' := Machine.prof) (fun s => Machine.PLe.refl _) fun s => (machineQuiet nf).openWrite p s _ _

theorem quietDropAtJoinG : QuietDropAtJoinG := fun nf q =>
  keptOrEnded_of_qin (P' := Machine.prof) (fun s => Machine.PLe.refl _) fun s => (machineQuiet nf).dropAtJoin q s _ _

theorem quietPopFrameG : QuietPopFrameG := fun nf =>
  keptOrEnded_of_qin (P' := fun s => (Machine.prof s).dropLast) (fun s => ple_dropLast _)
    fun s => (machineQuiet nf).popFrame s _ _ (Machine.PLe.refl _)

theorem quietAssignPlaceG : QuietAssignPlaceG := fun nf p =>
  keptOrEnded_of_qin (P' := fun s => Machine.subTop 1 (Machine.prof s)) (fun s => ple_subTop _ _)
    fun s => (machineQuiet nf).assignPlace p s _ _ (Machine.PLe.refl _)

theorem quietEndBorrowArgsG : QuietEndBorrowArgsG := fun nf n =>
  keptOrEnded_of_qin (P' := fun s => Machine.subTop (n + 1) (Machine.prof s)) (fun s => ple_subTop _ _)
    fun s => (machineQuiet nf).endBorrowArgs n s _ _ (Machine.PLe.refl _)

/-! ### The call family's three (lead90, RULING-90-1 (1); mc12, RULING-mc12-1): `closeCall` joined the closure as a root
(`gen/closure.py`; it brought no other function in), its quiet step by the generated walk with `qin_callArgPos_bind`
(`Quiet/Hand.lean`: its two writes `setAt (callArgPos …) .bot` are at the call's own arguments, above the floor); the
lend's two quiet forms are the leaf `qin_lendEnv` itself (every lend but `.into` keeps or ends a waiting value). -/

theorem quietCloseCallG : QuietCloseCallG := fun nf n kind res fills tys =>
  keptOrEnded_of_qin (P' := fun s => Machine.subTop (n + 1) (Machine.prof s)) (fun s => ple_subTop _ _)
    fun s => (machineQuiet nf).closeCall n kind res fills tys s _ _ (Machine.PLe.refl _)

theorem quietLendMarkG : QuietLendMarkG := fun nf l g =>
  keptOrEnded_of_qin (P' := Machine.prof) (fun s => Machine.PLe.refl _) fun s =>
    Machine.Quiet.qin_lendEnv nf (.mark l g) (by intro _ _ h; cases h)

theorem quietLendEndedG : QuietLendEndedG := fun nf l to =>
  keptOrEnded_of_qin (P' := Machine.prof) (fun s => Machine.PLe.refl _) fun s =>
    Machine.Quiet.qin_lendEnv nf (.ended l to) (by intro _ _ h; cases h)

/-- **`EvalRetLFG`, both halves, is a projection of `MachineClean` at `eval`** (mc13, design (α), RULING-mc12-4): the
loan-free half is the field `evalRetLF` (D175), the no-borrow-below-the-root half `eval`'s generated post-clause. It
closes as the whole-checker table closes (`MachineClean` is the table's conclusion). -/
theorem evalRetLFG_of_machineClean (hcl : MachineClean) : EvalRetLFG := by
  intro n typed t hint given s b r s' hs ht hh hg hr
  refine ⟨?_, ((hcl.eval n typed t hint given s ht hh hg).run hs hr).2.2.2.2⟩
  have h := hcl.evalRetLF n typed t hint given s b r s' hs ht hh hg hr
  exact h

end Ochr.Meaning.Steps.Form.Master
