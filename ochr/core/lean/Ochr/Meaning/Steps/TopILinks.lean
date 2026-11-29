import Ochr.Meaning.Steps.TopIStart

/-!
# The acceptance test at `Idn`: the links read off the decisions and the model (lead51, docs/31 D298 on)

`FixNStableAt` (the function's parts at the end-of-body state's table and at the item's final table: `DecI` at both,
`GG_I_D`), `FixNCongrAt` (the body holds no unknown: `runT_congrA`), `FixFitsAt`, `FixPartsAt`, `FixClosedAt`,
`FixFlagAt` (as at `R`, from `DecI`), and the leaf (`FixNLeafAt`): derived in general from `TailAt`'s conclusion and
the three named leaf facts (`fixNLeaf_of`, `Leaf.fixLeafG_of` at `startU` and `fixBodyU`), then discharged at `Idn`.
-/

namespace Ochr.Meaning.Steps.Form.Top.IT

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master
open Ochr.Consistency Ochr.Meaning.Assembly
open Ochr.Meaning.Steps.Form.ColumnI (psI outI)

section
variable {dm : DataModel} {Γ : List IndDecl}

/-- **`FixNStableAt` at `Idn`** (PROVED, at every stage, final state and witness): both tables are the chain's, so both
meet `DecI` (`decI_chain`, at every state); the domains and codomain are `psI`, `outI` at both, and the closure's
function is the same (`GG_I_D`). The constant's lesson (D256) holds: the check is simulated at the end-of-body state's
decisions, and this link carries its result to the final state's. -/
theorem fixNStable_I (P : ProgState) (st' : MState) (w : FixWit) :
    FixNStableAt dm (chainDecisions F) Γ P defId st' w := by
  intro ρ φ
  have h1 : DecI (P.ctx dm (chainDecisions F) Γ w.st₁).D := decI_chain w.st₁
  have h2 : DecI (P.ctx dm (chainDecisions F) Γ st').D := decI_chain st'
  refine ⟨?_, ?_, ?_⟩
  · show psG (P.ctx dm (chainDecisions F) Γ w.st₁) ρ φ [.nat] = psG (P.ctx dm (chainDecisions F) Γ st') ρ φ [.nat]
    rw [psG_I _ ρ φ h1, psG_I _ ρ φ h2]
  · show outG (P.ctx dm (chainDecisions F) Γ w.st₁) ρ φ [.nat] .nat = outG (P.ctx dm (chainDecisions F) Γ st') ρ φ [.nat] .nat
    rw [outG_I, outG_I]
  · exact GG_I_D (P.ctx dm (chainDecisions F) Γ w.st₁) (chainDecisions F st') h1 h2 ρ φ

/-- **`FixNCongrAt` at `Idn`** (PROVED): the body holds no unknown, so its run reads neither the assignment nor Δ. -/
theorem fixNCongr_I (P : ProgState) (w : FixWit) : FixNCongrAt dm (chainDecisions F) Γ P defId w := by
  intro ρ ρa Δa φ h s
  exact (Ochr.Meaning.runT_congrA (P.ctx dm (chainDecisions F) Γ w.st₁) Δa ρ ρa φ true bodyId h s
    (fun σ hσ => by simp [bodyId, Term.anyAtom] at hσ)).symm

/-- **`FixFitsAt` at `Idn`** (PROVED at every state): `Π(n : Nat). Nat` at level `1`. -/
theorem fixFits_I (P : ProgState) (st : MState) : FixFitsAt dm (chainDecisions F) Γ P defId st := by
  intro ρ φ
  have hd : DecI (P.ctx dm (chainDecisions F) Γ st).D := decI_chain st
  show PiFits dm.read (lG (P.ctx dm (chainDecisions F) Γ st) [⟨"n"⟩] [.nat] .nat)
    (psG (P.ctx dm (chainDecisions F) Γ st) ρ φ [.nat]) (outG (P.ctx dm (chainDecisions F) Γ st) ρ φ [.nat] .nat)
    (fun _ => True)
  rw [psG_I _ ρ φ hd, outG_I, lG_I _ hd]
  exact ⟨by decide, fun _ _ _ => Nat.le_refl 1⟩

/-- **`FixPartsAt` at `Idn`** (PROVED at every state): the domain and codomain `Nat` have a level at every member. -/
theorem fixParts_I (P : ProgState) (st : MState) : FixPartsAt dm (chainDecisions F) Γ P defId st := by
  have hd : DecI (P.ctx dm (chainDecisions F) Γ st).D := decI_chain st
  show PiOk dm.read (psG (P.ctx dm (chainDecisions F) Γ st) (fun _ => .err) noFuture [.nat]) []
    (outG (P.ctx dm (chainDecisions F) Γ st) (fun _ => .err) noFuture [.nat] .nat)
  rw [psG_I _ _ _ hd, outG_I]
  exact ⟨rfl, fun _ _ => rfl⟩

/-- **`FixClosedAt` at `Idn`** (PROVED): its `fix` term is closed. -/
theorem fixClosed_I : FixClosedAt defId := rfl

/-- **`FixFlagAt` at `Idn`** (PROVED, vacuous: the table does not read `Idn`'s `fix` term as a proof). -/
theorem fixFlag_I (P : ProgState) (st : MState) : FixFlagAt dm (chainDecisions F) Γ P defId st := by
  intro h
  have : ((chainDecisions F st).flags [] fixId).2 = true := h
  rw [(decI_chain st).2.2.2.1] at this
  cases this

end

end Ochr.Meaning.Steps.Form.Top.IT
