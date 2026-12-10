import Ochr.Meaning.Regress.GenFieldNeutral

/-!
# A generalisation, then an η, rewriting a waiting value: the clause at `UnkAttacks91.N1` (lead91, RULING-91-3 (5))

`UnkAttacks91.N1` (SweepProbes) is `let y = Fb(clone(x)); Wb(Fb(clone(x)), match y { MkB(v) => clone(v), })`, `Box` a
type with ONE constructor `MkB(v : Nat)` and no parameters, `Fb` stuck on the unknown `σ0`. The call's first argument,
`⌈Fb(σ0)⌉`, waits while the match runs; the match GENERALISES the same program to `σ1` (`generalizeNeutral`: the record
`(⌈Fb(σ0)⌉, σ1)` in `neutrals`, `substEnv` through Ω), re-enters, finds the unknown `σ1` of a one-constructor
declaration and refines it IN PLACE to `MkB(σ2)` (`etaInPlace`: the record `(σ1, MkB(σ2))` in `etaRefs`, `refine`
through Ω). The waiting temporary goes `⌈Fb(σ0)⌉ ↦ σ1 ↦ MkB(σ2)` (row TM05, report). This file proves the twelfth
change's case (a) for the COMPOSED rewrite by the model's definitions:
- the generalisation's record (`TypedAssignment.neutral`) and `gen_keeps_meaning` ((β), lead90): `σ1` means the text;
- the η's record (`TypedAssignment.eta`): `σ1` means `MkB(σ2)`;
- a constructor value of a declaration without parameters reads no hint, and a loan-free one no future
  (`meanV_ind_hint`, `meanV_congr`).
-/

namespace Ochr.Meaning.Regress.GenEtaNeutral
open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form.Master
open Ochr.Meaning.Regress.GenFieldNeutral (SealedTop gen_keeps_meaning)

/-- **A constructor value of a declaration without parameters reads no hint** (PROVED, by `meanV`'s clause: the hint
is read only for a value written without its parameters of a declaration that has some). -/
theorem meanV_ind_hint (K : RunCtx) (ρ : Assignment) (φ : Future) (h h' : TyS) (ty : String) (c : Nat) (hh : Hint)
    (fs : List Value) (hp : ∀ d, K.Γ.find? (·.name == ty) = some d → d.params = []) :
    meanV K ρ φ h (.ind ty c hh [] fs) = meanV K ρ φ h' (.ind ty c hh [] fs) := by
  simp only [meanV]
  split
  · rename_i d e
    simp only [hp d e, List.isEmpty_nil, List.isEmpty_nil, Bool.not_true, Bool.and_false, Bool.false_eq_true, if_false]
  · rfl

/-- `N1`'s waiting text: `Fb(σ0)` closed off (`closeCall`'s `C`, no borrow argument, the head call marked). -/
def tFb : Term := .call (.val (.gfn "Fb")) [.val (.abs 0)] true

/-- `N1`'s η record for `σ1`: `MkB(σ2)`. -/
def vMkB (hh : Hint) : Value := .ind "Box" 0 hh [] [.abs 2]

/-- **THE CLAUSE AT `N1`** (PROVED; the twelfth change's case (a) for `⌈Fb(σ0)⌉ ↦ σ1 ↦ MkB(σ2)`): under an exit
assignment meeting the generalisation's record at `(⌈Fb(σ0)⌉, σ1)` and the η's at `(σ1, MkB(σ2))` (both at `σ1`'s
type `A`), agreeing with the entry's at `σ0`, the waiting value and what it becomes mean the same at every good reference
result. -/
theorem genEtaN1_tempKept (K : RunCtx) (Δ' : Nat → TyS) (ρ ρ' : Assignment) (φ : Future) (π π' : Nat → Nat) (A : TyM)
    (hh : Hint) (hK : ∀ n, (K.C.global n).2.label = none)
    (hp : ∀ d, K.Γ.find? (·.name == "Box") = some d → d.params = [])
    (hagree : ρ 0 = ρ' 0 ∧ K.Δ 0 = Δ' 0)
    (hneu : ρ' 1 = Value.mean K.dm ({ K with Δ := Δ' } : RunCtx).M K.Γ ρ' (fun _ => .err) (.plain A) (.sealed tFb))
    (heta : ρ' 1 = Value.mean K.dm ({ K with Δ := Δ' } : RunCtx).M K.Γ ρ' (fun _ => .err) (.plain A) (vMkB hh)) :
    TempKept K ρ φ π ρ' Δ' π' (.sealed tFb) (vMkB hh) := by
  left
  refine ⟨rfl, fun h => ?_, ⟨rfl, rfl⟩, fun r _ hm => ?_⟩
  · exact absurd h (by simp [tFb])
  -- the η's record: `MkB(σ2)` means `ρ' σ1` (no hint, no future: a constructor value of `Box`, loan-free)
  have hη : meanV { K with Δ := Δ' } ρ' (fun l => φ (π' l)) r.2 (vMkB hh) = ρ' 1 := by
    rw [heta, meanV_eq_mean { K with Δ := Δ' } ρ' (fun _ => .err) (.plain A) (vMkB hh),
      meanV_congr { K with Δ := Δ' } ρ' (fun l => φ (π' l)) (fun _ => .err) r.2 (vMkB hh) hK
        (fun l h => by simp [vMkB, Value.hasLoanM, Value.anyAtom, Value.anyAtomList, BEq.beq, Value.beq] at h)]
    exact meanV_ind_hint { K with Δ := Δ' } ρ' (fun _ => .err) r.2 (.plain A) "Box" 0 hh [.abs 2] hp
  -- the generalisation's record: `σ1` means the text, which means what it meant at the entry ((β))
  have hβ := gen_keeps_meaning K Δ' ρ ρ' (fun l => φ (π l)) (fun l => φ (π' l)) r.2 A tFb 1 hK trivial
    (fun l => by simp [tFb, Value.hasLoanM, Value.anyAtom, Term.anyAtom, Term.anyAtomList, BEq.beq, Value.beq])
    (fun σ' h => by
      have : σ' = 0 := by
        simp [tFb, Value.anyAtom, Term.anyAtom, Term.anyAtomList, BEq.beq, Value.beq] at h
        omega
      subst this; exact hagree) hneu
  have e1 : meanV { K with Δ := Δ' } ρ' (fun l => φ (π' l)) r.2 (.abs 1) = ρ' 1 := by simp only [meanV]
  rw [hη, ← e1, hβ]
  exact hm

end Ochr.Meaning.Regress.GenEtaNeutral
