import Ochr.Meaning.Strict.VOkDef
import Ochr.Meaning.UcCongr

/-!
# A sound value does not read the boundary of the unchecked suffix (lead127; PROVED)

`VOk` reads the context through the reference only (`meanV`, `runT`, `valT`, `capsVals`, `capsTys`, `meanParams`,
`Value.tyS` at `K.M`) and through `K.dm`, `K.Δ`, `K.Γ`; none reads `K.uc` (`UcCongr.lean`: the `_uc` equations). So
`VOk` at `KU K u` (the context with another boundary) IS `VOk` at `K`: `vok_uc`. What it serves: `Rel.widen` and
`Rel.narrow` (`Steps/UcTransport.lean`) change the boundary and carry `Rel.vok` across by this equation.
-/

namespace Ochr.Meaning.Strict

open Ochr Ochr.Meaning

section
variable (K : RunCtx) (u : Option Nat)

theorem meanParams_uc : meanParams (KU K u) = meanParams K := by
  funext ρ φ d i earlier vs; exact (meanParams_congrU K u ρ φ d vs i earlier fun _ _ => ⟨rfl, rfl⟩).symm

theorem valT_uc : valT (KU K u) = valT K := by
  funext ρ φ hint v; unfold valT; rw [meanParams_uc]; simp only [runT_uc, capsVals_uc, capsTys_uc, meanV_uc]

/-- The clauses of `VOk` other than its recursion, at `KU K u` and at `K`, are one. -/
theorem vokParts_uc (ρ : Assignment) (ψ : Future) :
    (∀ v, MeansTy (KU K u) ρ ψ v = MeansTy K ρ ψ v) ∧
    (∀ cs t rd, PiCanon (KU K u) ρ ψ cs t rd = PiCanon K ρ ψ cs t rd) ∧
    (∀ cs t rd, CloOk (KU K u) ρ ψ cs t rd = CloOk K ρ ψ cs t rd) ∧
    (∀ t, SealedOk (KU K u) ρ ψ t = SealedOk K ρ ψ t) ∧
    (∀ ty c h ps fs, IndOk (KU K u) ρ ψ ty c h ps fs = IndOk K ρ ψ ty c h ps fs) ∧
    (∀ cs rd, CapsOk (KU K u).dm.read (capsVals (KU K u) ρ ψ cs) (capsTys (KU K u) ρ ψ rd) =
      CapsOk K.dm.read (capsVals K ρ ψ cs) (capsTys K ρ ψ rd)) := by
  refine ⟨fun v => ?_, fun cs t rd => ?_, fun cs t rd => ?_, fun t => ?_, fun ty c h ps fs => ?_, fun cs rd => ?_⟩
  · unfold MeansTy; rw [meanV_uc]; try rfl
  · unfold PiCanon; rw [meanV_uc]; try rfl
  · unfold CloOk CloRunOk CloPiOk CloGood; rw [meanV_uc, runT_uc, capsVals_uc, capsTys_uc, M_uc]; try rfl
  · unfold SealedOk; rw [runT_uc]; try rfl
  · unfold IndOk; rw [meanV_uc, valT_uc]; try rfl
  · rw [capsVals_uc, capsTys_uc]; try rfl

/-- `PsOk` (lead142's (R1)) at `KU K u` is `PsOk` at `K`. -/
theorem psOk_uc (ρ : Assignment) (ψ : Future) (ty : String) (ps : List Value) :
    PsOk (KU K u) ρ ψ ty ps = PsOk K ρ ψ ty ps := by
  unfold PsOk; rw [meanParams_uc]; rfl

mutual
theorem vok_uc (ρ : Assignment) (ψ : Future) : ∀ (cl : Bool) (v : Value), VOk (KU K u) ρ ψ cl v = VOk K ρ ψ cl v
  | _, .zero | _, .unit | _, .tNat | _, .tUnit | _, .sort _ | _, .bot | _, .proof | _, .loan _ | _, .gfn _ => by
    simp only [VOk]
  | cl, .succ w => by simp only [VOk]; rw [vok_uc ρ ψ cl w, meanV_uc]; try rfl
  | _, .abs σ => by simp only [VOk]; try rfl
  | cl, .borrow _ w | cl, .gloan _ w => by simp only [VOk]; rw [vok_uc ρ ψ cl w]; try rfl
  | cl, .ind ty c h ps fs => by
    simp only [VOk]
    rw [vokL_uc ρ ψ true ps, vokL_uc ρ ψ _ fs, (vokParts_uc K u ρ ψ).2.2.2.2.1, psOk_uc K u ρ ψ]; try rfl
  | _, .tRef A => by
    simp only [VOk, RefOk]; rw [vok_uc ρ ψ true A, (vokParts_uc K u ρ ψ).1, meanV_uc]; try rfl
  | _, .tEq A a b => by
    simp only [VOk]; rw [vok_uc ρ ψ true A, vok_uc ρ ψ true a, vok_uc ρ ψ true b, (vokParts_uc K u ρ ψ).1]; try rfl
  | _, .tInd n ps => by simp only [VOk]; rw [vokL_uc ρ ψ true ps, (vokParts_uc K u ρ ψ).1]; try rfl
  | _, .tPi cs t rd => by
    simp only [VOk]
    rw [vokL_uc ρ ψ true cs, vokRd_uc ρ ψ rd, tok_uc ρ ψ t, (vokParts_uc K u ρ ψ).2.2.2.2.2, (vokParts_uc K u ρ ψ).1 (.tPi cs t rd)]; try rfl
  | _, .clo cs t rd => by
    simp only [VOk]; rw [vokL_uc ρ ψ true cs, vokRd_uc ρ ψ rd, tok_uc ρ ψ t, (vokParts_uc K u ρ ψ).2.2.1]; try rfl
  | _, .sealed t => by simp only [VOk]; rw [tok_uc ρ ψ t, (vokParts_uc K u ρ ψ).2.2.2.1]; try rfl

theorem vokL_uc (ρ : Assignment) (ψ : Future) : ∀ (cl : Bool) (vs : List Value), VOkL (KU K u) ρ ψ cl vs = VOkL K ρ ψ cl vs
  | _, [] => by simp only [VOkL]; try rfl
  | cl, v :: vs => by simp only [VOkL]; rw [vok_uc ρ ψ cl v, vokL_uc ρ ψ cl vs]; try rfl

theorem vokRd_uc (ρ : Assignment) (ψ : Future) : ∀ (rd : List (DeclInfo × Value)), VOkRd (KU K u) ρ ψ rd = VOkRd K ρ ψ rd
  | [] => by simp only [VOkRd]; try rfl
  | (_, v) :: rd => by simp only [VOkRd]; rw [vok_uc ρ ψ true v, vokRd_uc ρ ψ rd]; try rfl

theorem tok_uc (ρ : Assignment) (ψ : Future) : ∀ (t : Term), TOk (KU K u) ρ ψ t = TOk K ρ ψ t
  | .val v => by simp only [TOk]; rw [vok_uc ρ ψ true v, vokSealed_uc ρ ψ v]; try rfl
  | .assign _ t | .succ t | .ref t => by simp only [TOk]; rw [tok_uc ρ ψ t]; try rfl
  | .letIn _ t w | .seq t w | .cong t w | .ascribe t w | .matchNat _ t w => by
    simp only [TOk]; rw [tok_uc ρ ψ t, tok_uc ρ ψ w]
  | .eq a b c | .id a b c => by simp only [TOk]; rw [tok_uc ρ ψ a, tok_uc ρ ψ b, tok_uc ρ ψ c]; try rfl
  | .pi _ ds c => by simp only [TOk]; rw [tokL_uc ρ ψ ds, tok_uc ρ ψ c]; try rfl
  | .fix _ _ ds c _ b => by simp only [TOk]; rw [tokL_uc ρ ψ ds, tok_uc ρ ψ c, tok_uc ρ ψ b]; try rfl
  | .call f as _ => by simp only [TOk]; rw [tok_uc ρ ψ f, tokL_uc ρ ψ as]; try rfl
  | .prim _ as | .tind _ as => by simp only [TOk]; rw [tokL_uc ρ ψ as]; try rfl
  | .ctor _ _ _ ps as => by simp only [TOk]; rw [tokL_uc ρ ψ ps, tokL_uc ρ ψ as]; try rfl
  | .matchInd _ _ arms => by simp only [TOk]; rw [tokArms_uc ρ ψ arms]; try rfl
  | .place _ | .borrow _ | .const _ | .sort _ | .nat | .zero | .unit | .tt => by simp only [TOk]; try rfl

theorem vokSealed_uc (ρ : Assignment) (ψ : Future) : ∀ (v : Value), VOkSealed (KU K u) ρ ψ v = VOkSealed K ρ ψ v
  | v => by
    rw [VOkSealed.eq_def, VOkSealed.eq_def]
    split
    · rename_i c body rd
      by_cases hrd : rd.isEmpty
      · simp [hrd]
      · simp only [hrd, Bool.false_eq_true, ↓reduceIte]; rw [tok_uc ρ ψ body, tok_uc ρ ψ c]
    · rfl

theorem tokL_uc (ρ : Assignment) (ψ : Future) : ∀ (ts : List Term), TOkL (KU K u) ρ ψ ts = TOkL K ρ ψ ts
  | [] => by simp only [TOkL]; try rfl
  | t :: ts => by simp only [TOkL]; rw [tok_uc ρ ψ t, tokL_uc ρ ψ ts]; try rfl

theorem tokArms_uc (ρ : Assignment) (ψ : Future) : ∀ (ts : List (Hint × Term)), TOkArms (KU K u) ρ ψ ts = TOkArms K ρ ψ ts
  | [] => by simp only [TOkArms]; try rfl
  | (_, t) :: ts => by simp only [TOkArms]; rw [tok_uc ρ ψ t, tokArms_uc ρ ψ ts]; try rfl
end

end

end Ochr.Meaning.Strict
