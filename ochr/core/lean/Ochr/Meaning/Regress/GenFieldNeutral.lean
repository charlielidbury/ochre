import Ochr.Meaning.Steps.Master

/-!
# A generalisation that REWRITES a waiting value: the clause at `TMAttacks87.GenField` (lead90; handoff 87 item 4)

`TMAttacks87.GenField` (SweepProbes) is `MkP2(F(clone(n)), match F(clone(n)) { Z => 0, S(m) => 1, })`. Its first field
`F(σ0)` closes off (the body is stuck on the unknown `σ0`), so the constructor's loop holds the sealed program `⌈F(σ0)⌉`
waiting while the second field runs. The second field's match generalises the same program to a fresh unknown `σ1`
(`generalizeNeutral`: the record `(⌈F(σ0)⌉, σ1)` enters `neutrals`, and `substEnv` rewrites every occurrence in Ω).
The waiting temporary becomes `σ1` (row TM05, report: `⌈F(σ0)⌉ ↦ σ1`), the twelfth change's case (a) with a REWRITTEN
value. This file proves the clause's meaning half for that rewrite by the model's definitions:
- the assignment's `neutral` clause (`TypedAssignment.neutral`): `ρ' σ1` is the text's meaning at the err future and at
  the unknown's type;
- the hint-independence of a sealed text (`runT_sealedTop_hint`): a text of `closeCall`'s shapes runs alike at every
  hint at `tl = false`;
- the future-independence of a text holding no loan (`meanV_congr`);
- the agreement of the exit's assignment with the entry's at the old unknown `σ0` (`Ext.agree`, `meanV_congrA`).
The general form is `gen_keeps_meaning`, for every generalisation of a loan-free text of `closeCall`'s shapes; the
instance is `genField_tempKept`.
-/

namespace Ochr.Meaning.Regress.GenFieldNeutral
open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form.Master

/-- The shapes a sealed program's text has at its top (`Machine.closeCall`'s, the only place a sealed program is made):
a `let` (a cell, or `r` bound to the call), a sequence (the call, then the cell's `peek`), or the call itself. -/
def SealedTop : Term → Prop
  | .letIn _ _ _ => True
  | .seq _ _ => True
  | .call _ _ _ => True
  | _ => False

/-- **The hint-independence of a sealed text** (PROVED): at `tl = false`, how `meanV` runs a sealed program, a text of
`closeCall`'s shapes reads no hint. A `let`'s and a sequence's tail run at `tailHint false _ = err`, and a call's clause
reads none. -/
theorem runT_sealedTop_hint (K : RunCtx) (ρ : Assignment) (φ : Future) (h h' : TyS) :
    ∀ (t : Term), SealedTop t → ∀ s, runT K ρ φ false h t s = runT K ρ φ false h' t s
  | .letIn _ _ _, _, _ => by rw [runT, runT]; rfl
  | .seq _ _, _, _ => by rw [runT, runT]; rfl
  | .call _ _ _, _, _ => by rw [runT, runT]

/-- The meaning of a sealed text of `closeCall`'s shapes reads no hint. -/
theorem meanV_sealed_hint (K : RunCtx) (ρ : Assignment) (φ : Future) (h h' : TyS) (t : Term) (ht : SealedTop t) :
    meanV K ρ φ h (.sealed t) = meanV K ρ φ h' (.sealed t) := by
  simp only [meanV, runT_sealedTop_hint K ρ φ h h' t ht]

/-- **(β) A generalisation keeps a waiting value's meaning** (PROVED): the unknown `σ` a loan-free text `t` of
`closeCall`'s shapes is generalised to means, under an exit assignment `ρ'` meeting the assignment's `neutral` clause at
the record `(⌈t⌉, σ)` (at the unknown's type `A`) and agreeing with the entry's at the text's own unknowns, what the text
meant, at every type and future. -/
theorem gen_keeps_meaning (K : RunCtx) (Δ' : Nat → TyS) (ρ ρ' : Assignment) (φ φ' : Future) (T : TyS) (A : TyM)
    (t : Term) (σ : Nat) (hK : ∀ n, (K.C.global n).2.label = none) (ht : SealedTop t)
    (hnl : ∀ l, (Value.sealed t).hasLoanM l = false)
    (hagree : ∀ σ', (Value.sealed t).anyAtom (· == .abs σ') = true → ρ σ' = ρ' σ' ∧ K.Δ σ' = Δ' σ')
    (hneu : ρ' σ = Value.mean K.dm ({ K with Δ := Δ' } : RunCtx).M K.Γ ρ' (fun _ => .err) (.plain A) (.sealed t)) :
    meanV { K with Δ := Δ' } ρ' φ' T (.abs σ) = meanV K ρ φ T (.sealed t) := by
  have e1 : meanV { K with Δ := Δ' } ρ' φ' T (.abs σ) = ρ' σ := by simp only [meanV]
  rw [e1, hneu]
  refine (meanV_eq_mean { K with Δ := Δ' } ρ' (fun _ => .err) (.plain A) (.sealed t)).trans ?_
  rw [meanV_sealed_hint _ ρ' _ (.plain A) T t ht,
    meanV_congr { K with Δ := Δ' } ρ' (fun _ => .err) φ T (.sealed t) hK (fun l h => by rw [hnl l] at h; cases h)]
  exact (meanV_congrA K Δ' ρ ρ' φ (.sealed t) T hagree).symm

/-- `TMAttacks87.GenField`'s waiting text: `F(σ0)` closed off (`closeCall`'s `C`, no borrow argument, the head call
marked). -/
def tF : Term := .call (.val (.gfn "F")) [.val (.abs 0)] true

/-- **THE CLAUSE AT `GenField`** (PROVED; the twelfth change's case (a) for the generalisation `⌈F(σ0)⌉ ↦ σ1`): the
waiting `⌈F(σ0)⌉` and the `σ1` it becomes are vouched for, hold no label, and mean the same at every good reference
result, under an exit assignment meeting the `neutral` clause at `(⌈F(σ0)⌉, σ1)` and agreeing at `σ0`. -/
theorem genField_tempKept (K : RunCtx) (Δ' : Nat → TyS) (ρ ρ' : Assignment) (φ : Future) (π π' : Nat → Nat) (A : TyM)
    (hK : ∀ n, (K.C.global n).2.label = none) (hagree : ρ 0 = ρ' 0 ∧ K.Δ 0 = Δ' 0)
    (hneu : ρ' 1 = Value.mean K.dm ({ K with Δ := Δ' } : RunCtx).M K.Γ ρ' (fun _ => .err) (.plain A) (.sealed tF)) :
    TempKept K ρ φ π ρ' Δ' π' (.sealed tF) (.abs 1) := by
  left
  refine ⟨rfl, fun h => ?_, ⟨rfl, rfl⟩, fun r _ hm => ?_⟩
  · exact absurd h (by simp [tF])
  rw [gen_keeps_meaning K Δ' ρ ρ' (fun l => φ (π l)) (fun l => φ (π' l)) r.2 A tF 1 hK trivial
    (fun l => by simp [tF, Value.hasLoanM, Value.anyAtom, Term.anyAtom, Term.anyAtomList, BEq.beq, Value.beq])
    (fun σ' h => by
      have : σ' = 0 := by
        simp [tF, Value.anyAtom, Term.anyAtom, Term.anyAtomList, BEq.beq, Value.beq] at h
        omega
      subst this; exact hagree) hneu]
  exact hm

end Ochr.Meaning.Regress.GenFieldNeutral
