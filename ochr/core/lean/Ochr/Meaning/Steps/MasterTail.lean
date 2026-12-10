import Ochr.Meaning.Steps.MasterLeaf
import Ochr.Meaning.Steps.MasterGuards

/-!
# The master induction's tail step for a term `checkTail` does not treat by shape (lead22, 2026-11-22; docs/31 D151)

`checkTailAt`'s default case evaluates the term TYPED with the goal as its hint and hands the value and
its type to the continuation. So `TStepOther` is the evaluation step at a lower fuel, read in tail
position: `tStepOther` proves it from the induction hypothesis, one new fact about the checker
(`TailOtherInv`: that inversion, stated and guarded here) and one fact about the model proved here
(`runT_tl_indep`: the reference reads its tail flag only at `let`, `;` and the two matches).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-! ## The reference reads the tail flag only at the shapes `checkTail` treats -/

/-- **The reference's run of a term `checkTail` does not treat by shape reads no tail flag.** -/
theorem runT_tl_indep {K : RunCtx} {ρ : Assignment} {φ : Future} (t : Term) (ht : tailShaped t = false)
    (tl tl' : Bool) (hint : TyS) : runT K ρ φ tl hint t = runT K ρ φ tl' hint t := by
  cases t with
  | letIn => simp [tailShaped] at ht
  | seq => simp [tailShaped] at ht
  | matchNat => simp [tailShaped] at ht
  | matchInd => simp [tailShaped] at ht
  | prim n args =>
    by_cases e1 : ∃ h, n = "symm" ∧ args = [h]
    · obtain ⟨h0, rfl, rfl⟩ := e1; rw [runT, runT]
    by_cases e2 : ∃ h k, n = "trans" ∧ args = [h, k]
    · obtain ⟨h0, k0, rfl, rfl⟩ := e2; rw [runT, runT]
    by_cases e3 : ∃ h u, n = "rewrite" ∧ args = [h, u]
    · obtain ⟨h0, u0, rfl, rfl⟩ := e3; simp [tailShaped] at ht
    by_cases e4 : ∃ h u, n = "rewriteR" ∧ args = [h, u]
    · obtain ⟨h0, u0, rfl, rfl⟩ := e4; simp [tailShaped] at ht
    by_cases hJ : ∃ A a b P h t, n = "J" ∧ args = [A, a, b, P, h, t]
    · obtain ⟨A, a, b, P, h', t, rfl, rfl⟩ := hJ; rw [runT, runT]
    by_cases hc : ∃ u, (n = "clone" ∨ n = "peek" ∨ n = "inplace") ∧ args = [u]
    · obtain ⟨u, hn, rfl⟩ := hc
      rcases hn with rfl | rfl | rfl <;> rw [runT, runT]
    by_cases hsp : ∃ f u, n = "split" ∧ args = [.const f, u]
    · obtain ⟨f, u, rfl, rfl⟩ := hsp; simp [tailShaped] at ht
    have hs' : ∀ f u, n = "split" → args = [.const f, u] → False := fun f u e1 e2 => hsp ⟨f, u, e1, e2⟩
    have hJ' : ∀ (A a b P h t : Term), n = "J" → args = [A, a, b, P, h, t] → False :=
      fun A a b P h t e1 e2 => hJ ⟨A, a, b, P, h, t, e1, e2⟩
    have hc1 : ∀ u, n = "clone" → args = [u] → False := fun u e1 e2 => hc ⟨u, .inl e1, e2⟩
    have hc2 : ∀ u, n = "peek" → args = [u] → False := fun u e1 e2 => hc ⟨u, .inr (.inl e1), e2⟩
    have hc3 : ∀ u, n = "inplace" → args = [u] → False := fun u e1 e2 => hc ⟨u, .inr (.inr e1), e2⟩
    have f1 : ∀ h, n = "symm" → args = [h] → False := fun h0 a b => e1 ⟨h0, a, b⟩
    have f2 : ∀ h k, n = "trans" → args = [h, k] → False := fun h0 k0 a b => e2 ⟨h0, k0, a, b⟩
    have f3 : ∀ h u, n = "rewrite" → args = [h, u] → False := fun h0 u0 a b => e3 ⟨h0, u0, a, b⟩
    have f4 : ∀ h u, n = "rewriteR" → args = [h, u] → False := fun h0 u0 a b => e4 ⟨h0, u0, a, b⟩
    rw [runT, runT]
    all_goals first | rfl | exact f1 | exact f2 | exact f3 | exact f4 | exact hJ' | exact hc1 | exact hc2 | exact hc3 | exact hs'
  | _ => rw [runT.eq_def, runT.eq_def]

/-! ## The checker's default case in tail position -/

/-- **`checkTail` of a term it does not treat by shape** (a fact about the checker alone, NEW, for the
machine lane; guarded below): the run is `eval` of the term, typed, two fuel down, with the goal as its
hint, from a state with the same kernel, mode, handed-down reading, tail flag and goal (the editor's
`locatedTail` touches none of them), returning a type, followed by the continuation on the value and
that type, which ends the run UP TO THE EDITOR'S FIELDS: `located` puts back the editor's argument ranges and
innermost range (`locs.callArgs`, `locs.here`) after the continuation, so the run's end is the continuation's
end with `locs` replaced. RESTATED by machine9 (2026-11-22): it said the continuation ends at `st'` itself,
false where the editor's table is not empty (counterexample in `TailGuards` below: a continuation that reads
`locs.callArgs`). -/
def TailOtherInv : Prop :=
  ∀ (n : Nat) (t : Term) (k : Value → Value → M Unit) (st st' : MState) (bh : Nat),
    tailShaped t = false → Runs (Ochr.checkTail n t k) st bh () st' →
    ∃ (m : Nat) (st₀ st₁ st₂ : MState) (v T : Value) (b₁ b₂ : Nat),
      m + 2 ≤ n ∧ Kern st st₀ ∧ ModeEq st st₀ ∧ st₀.tailDecl = st.tailDecl ∧ st₀.tailNext = st.tailNext ∧
      st₀.goal = st.goal ∧
      Runs (Ochr.eval m true t st.goal st.goal) st₀ b₁ (v, some T) st₁ ∧ Runs (k v T) st₁ b₂ () st₂ ∧
      { st₂ with locs := st'.locs } = st'

namespace TailGuards

open Ochr.Meaning.Regress.GenNeutralContent (isOk)

/-- A continuation that succeeds exactly on `S(Z)` at `Nat`. -/
def kOne : Value → Value → M Unit := fun v T => if v == .succ .zero && T == .tNat then pure () else err "k"

-- the default case hands the continuation the value and type of the typed evaluation
#guard isOk (Ochr.checkTail 100 (.succ .zero) kOne) { goal := some .tNat } 100000
#guard !isOk (Ochr.checkTail 100 .zero kOne) { goal := some .tNat } 100000
#guard !isOk (Ochr.checkTail 100 (.succ .zero) (fun _ _ => err "k")) { goal := some .tNat } 100000
-- a term of the shape the default case does not treat: `tailShaped` is `false` on both, `true` on `let`
#guard tailShaped (.succ .zero) == false && tailShaped (.prim "clone" [.place (.var 0)]) == false &&
  tailShaped (.letIn ⟨"x"⟩ .zero .zero) == true && tailShaped (.prim "rewrite" [.zero, .zero]) == true

/-- A continuation that succeeds exactly where the editor's argument ranges are empty. -/
def kLocs : Value → Value → M Unit := fun _ _ => do
  if (← get).locs.callArgs.isEmpty then pure () else err "k"

/-- A state whose editor table is not empty (one unrelated address) and whose argument ranges are set. -/
def tblE : Std.HashMap USize Loc := ({} : Std.HashMap USize Loc).insert 12345 ⟨0, 1⟩
def stE : MState := { env := #[{}], goal := some .tNat, locs := { table := tblE, callArgs := #[some ⟨3, 4⟩] } }

-- the counterexample to `TailOtherInv`'s first form (the continuation ending at the run's end): `located` clears
-- the argument ranges while the term and the continuation run, and puts them back after, so `kLocs` succeeds
-- inside the run, the run ends with the ranges set, and `kLocs` fails from every state with them set
#guard isOk (Ochr.checkTail 100 .zero kLocs) stE 100000
#guard (Ochr.Meaning.Regress.GenNeutralContent.outSt (Ochr.checkTail 100 .zero kLocs) stE 100000).locs.callArgs.size == 1
#guard !isOk (kLocs .zero .tNat) (Ochr.Meaning.Regress.GenNeutralContent.outSt (Ochr.checkTail 100 .zero kLocs) stE 100000) 100000

end TailGuards

/-! ## The step -/

/-- **The tail step for every term `checkTail` does not treat by shape, in general**: `TStepOther` for every
context and future. ASSUMES 1 fact about the checker, `TailOtherInv`; the model fact it uses,
`runT_tl_indep`, is proved. -/
theorem tStepOther (hT : TailOtherInv) (K : RunCtx) (φ : Future) : TStepOther K φ := by
  intro n ih Δ ρ t ht st k s π bh st' huc hm htn hne htd hk _ _ hcl hrf hp hrt hr hS hv hab het hnh hD hrun
  obtain ⟨m, st₀, st₁, st₂, v, T, b₁, b₂, hmn, hk₀, hme₀, htd₀, htn₀, hg₀, hev, hkr, hst₂⟩ :=
    hT n t k st st' bh ht hrun
  -- the run's end is the continuation's but for the editor's fields, which no table reads
  have hD₂ : DecTab K.D st₂ :=
    DecTab.of_kern (by rw [← hst₂]; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hD
  have hD₁ : DecTab K.D st₁ := hD₂.back (hk v T st₁ b₂ () st₂ hkr)
  have hab₀ : t.absBelow st₀.absTy.size := by rw [← hk₀.absTy]; exact hab
  -- the hint handed down is the state's goal, whose unknowns `Pre`'s (WF6) bounds (`Refd.goal`; docs/31 D179)
  have hgb : HintBelow st.goal st₀.absTy.size := fun G hG σ hσ => by
    rw [← hk₀.absTy]
    exact hp.inv.2.2.2.2.1.1 σ (MState.Refd.goal G hG hσ)
  -- the evaluation starts clean: the state's kernel is the start's, the term's values are the tail's, and the hint is the
  -- goal, a clean type in a clean state (`StClean`'s goal clause; lead55, docs/31 D312)
  have hgc : OptTyClean st₀.absTy.size st.goal := fun G hG => by rw [← hk₀.absTy]; exact hcl.2.2.1 G hG
  have hec : EvalClean K.Γ st₀ t st.goal := ⟨hcl.of_kern hk₀, hrf, .of_optTyClean hgc⟩
  have hO := (ih m (by omega) Δ ρ).1 K.uc t st₀ st₁ true st.goal v (some T) s π (UcEntry.of_none huc) (hm.of_modeEq hme₀)
    (fun _ => htn₀.trans htn) (by rw [← ColumnC.size_of_erase hk₀.env]; exact hne)
    (Or.inl (htd₀.trans htd)) (hp.of_kern hk₀) (hrt.of_kern hk₀) (hr.of_kern hk₀) hS hv hab₀ (het.of_absTy hk₀.absTy.symm) hgb hec hnh (fun h => h.elim (fun e => by cases e) (fun _ => sorry /- REAL#1: a tail term embedding a bare ⋆: TailAt has no success premise ((b) must extend to TailAt) -/)) hD₁ st.goal hgc b₁ hev
  refine TailConcl.of_K huc ⟨st₁, v, T, ⟨b₂, st₂, hkr⟩, ?_, (Kept.of_kern hk₀ hme₀).trans hO.2.1⟩
  rw [runT_tl_indep t ht true st₀.tailNext]
  exact OutG.of_kern hk₀ (Kern.rfl' _) hO.1.outG

end Ochr.Meaning.Steps.Form.Master
