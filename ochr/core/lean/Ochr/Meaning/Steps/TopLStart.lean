import Ochr.Meaning.Steps.TopLLinks
import Ochr.Meaning.Steps.TopIStart

/-!
# The acceptance test at `L`: the start of the check (`FixNStartAt`; lead56)

`L`'s generic state is `Idn`'s (`stI`: the slot `()` and `n ↦ σ0 : Nat`) but for the goal, `⊤` (`Eq(Nat, σ0, σ0)`
evaluated, `GoalLG`), and the erased depth `1`, which the kernel (`MState.norm`) forgets. So `Pre`, the start relation
and the frame's goodness are `Idn`'s, but for the goal's clauses: `⊤` holds no unknown and no loan, and its meaning
has a level where the program's declarations hold the library's `True` (sort `0`, no parameter). The hint: the goal
`⊤` means `prop P` with `P` true (the library's `True` is inhabited in a faithful model, `proof_mem_tyR`), and the
codomain at `a` is `prop (a = a)`: equal by `propext`. This is where `Eq`'s computation to `True` ([Eq-refl], done by
the checker when it evaluated the goal) meets the reference's reading of the statement.
-/

namespace Ochr.Meaning.Steps.Form.Top.LT

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master
open Ochr.Consistency Ochr.Meaning.Assembly
open Ochr.Meaning.Steps.Form.ColumnI (psI outI nB unitB piNat stI ρAt ΔI frI)
open Ochr.Meaning.Steps.Form.Top.IT (SM_stI_K sgood_stIΓ)

/-- The kernel of `L`'s generic state: `Idn`'s with the goal `⊤`. -/
def stIIL (I : List IndDecl) : MState := { stI with inds := I, goal := some (.tInd "True" []) }

/-- The library's `True`, as the stage's declarations hold it (irreducible: unfolding it runs the library's check). -/
@[irreducible] def trueD : IndDecl := libInds[2]!

theorem trueD_facts : trueD.sort = 0 ∧ trueD.params = [] ∧ trueD.ctors = [("I", [])] := by
  obtain ⟨-, -, -, -, h2s, h2p, h2c, -⟩ := libInds_facts
  unfold trueD
  refine ⟨h2s, List.isEmpty_iff.1 h2p, ?_⟩
  generalize (libInds[2]!).ctors = cs at h2c
  rcases cs with _ | ⟨⟨n, fs⟩, _ | ⟨c, cs⟩⟩
  · cases h2c
  · simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, List.length_eq_zero_iff,
      and_true] at h2c
    rw [h2c.1, h2c.2]
  · simp at h2c

/-- **Every declaration list extending the library's finds `True` as the library declares it.** -/
theorem find_true {Γ : List IndDecl} (h : libInds <+: Γ) : Γ.find? (·.name == "True") = some trueD := by
  obtain ⟨rest, rfl⟩ := h
  rw [List.find?_append]
  have aux : ∀ l0 l1 l2 l3 : IndDecl, (indsShape l0 l1 l2 l3).find? (·.name == "True") =
      some (indsShape l0 l1 l2 l3)[2]! := fun _ _ _ _ => rfl
  have : libInds.find? (·.name == "True") = some trueD := by
    have h := aux libInds[0]! libInds[1]! libInds[2]! libInds[3]!
    rw [← libInds_shape] at h
    unfold trueD
    exact h
  rw [this]; rfl

/-- `⊤` read as a type at a declaration list holding the library's `True`: `True`'s code. -/
theorem tyM_top {dm : DataModel} {C : CodeMeaning} {Γ : List IndDecl} {ρ : Assignment} {φ : Future}
    (hT : Γ.find? (·.name == "True") = some trueD) : Value.tyM dm C Γ ρ φ (.tInd "True" []) = dm.tyM trueD [] := by
  unfold Value.tyM
  rw [Value.mean]
  simp only [hT]
  have hp : paramsOk dm trueD (Value.meanParams dm C Γ ρ φ trueD 0 [] []) := fun i v h => by
    rw [show Value.meanParams dm C Γ ρ φ trueD 0 [] [] = [] by rw [Value.meanParams]] at h; simp at h
  rw [if_pos hp, show Value.meanParams dm C Γ ρ φ trueD 0 [] [] = [] by rw [Value.meanParams]]
  generalize dm.tyM trueD [] = T
  rfl

/-- `True`'s code is a proposition. -/
theorem tyM_trueD (dm : DataModel) : ∃ P, dm.tyM trueD [] = TyM.prop P :=
  ⟨_, dm.tyR_prop trueD _ (by rw [trueD_facts.1]; rfl)⟩

theorem norm_st0L (I : List IndDecl) (u : Nat) : (st0L I u).norm = stIIL I := by
  simp [st0L, stIIL, stI, MState.norm, Env.erase, Frame.erase, unitB, nB]

theorem SM_st0L (K : RunCtx) (ρ : Assignment) (I : List IndDecl) (u : Nat) : SM' K ρ (st0L I u) = SM' K ρ stI := rfl

open ColumnI.Aux in
theorem refd_stIIL {I : List IndDecl} {σ : Nat} (h : (stIIL I).Refd σ) : σ < 1 := by
  refine MState.refd_lt (stIIL I) 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ σ h
  · intro v hv σ hσ; rw [show (stIIL I).env = stI.env from rfl, values_stI] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact (Bool.false_ne_true hσ).elim
    · have := abs_hasAbs_eq hσ; omega
  · intro f i b T hb hT σ hσ
    rcases bind_stI hb with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp [unitB, nB] at hT <;> subst hT <;>
      exact (Bool.false_ne_true hσ).elim
  · intro f i b P ws j hb hT
    rcases bind_stI hb with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp [unitB, nB] at hT
  · intro G hG σ hσ; simp [stIIL, stI] at hG; subst hG; exact (Bool.false_ne_true hσ).elim
  · intro m σ' h; simp [stIIL, stI] at h
  · intro σ' v h; simp [stIIL, stI] at h
  · intro σ' T h σ hσ
    rcases σ' with _ | σ'
    · simp [stIIL, stI] at h; subst h; exact (Bool.false_ne_true hσ).elim
    · simp [stIIL, stI] at h

open ColumnI.Aux in
/-- **The checker's invariant at `Idn`'s generic state**, at every declaration list and stage declarations, at a table
reading the own-name slot `()` as `.unit` (every aligned one, `pd_slot`): the column's `inv_stI` with the stage's
declarations. -/
theorem inv_stIIL (Dd : Decisions) (Γ : List IndDecl) (I : List IndDecl) (hpd1 : Dd.placeDecl RIu (.var 1) = .unit) :
    Inv Dd Γ (stIIL I) := by
  have hR : ∀ σ, (stIIL I).Refd σ → σ < 1 := fun σ h => refd_stIIL h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ProofBinds.of_B (by first | rfl | (unfold proofBindsB; rw [he]; rfl))⟩, ?_, ?_⟩
  · intro p hp; rcases mem_allPos hp with rfl | rfl <;> exact Bool.false_ne_true
  · intro p _ q _ l h; rw [show (stIIL I).env = stI.env from rfl, shape_stI] at h; cases h
  · intro v hv l hl; rcases mem_values hv with rfl | rfl <;> (first | (cases hl; done) | (rcases hl with hl | hl <;> first | (cases hl; done) | simp [Value.hasLoanM, Value.anyAtom, Value.isSealed] at hl))
  · intro l; rw [show (stIIL I).env = stI.env from rfl, values_stI]; exact Nat.zero_le _
  · exact ⟨fun a => ⟨a, fun b ⟨p, hp, w, hw, _⟩ => by rcases mem_allPos hp with rfl | rfl <;> cases hw⟩⟩
  · intro v hv; rcases mem_values hv with rfl | rfl <;> exact Bool.false_ne_true
  · intro σ h; exact hR σ h
  · intro T hT σ hσ; simp [stIIL, stI] at hT; subst hT; exact (Bool.false_ne_true hσ).elim
  · intro σ r h; simp [stIIL, stI] at h
  · rfl
  · intro v hv l hl; rcases mem_values hv with rfl | rfl <;> (first | (cases hl; done) | (rcases hl with hl | hl <;> first | (cases hl; done) | simp [Value.hasLoanM, Value.anyAtom, Value.isSealed] at hl))
  · intro v hv; rcases mem_values hv with rfl | rfl <;> rfl
  · intro f i b hb T hT; rcases bind_stI hb with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp [unitB, nB] at hT <;> subst hT <;> rfl
  · intro T hT; simp [stIIL, stI] at hT; subst hT; rfl
  · intro G hG; simp [stIIL, stI] at hG; subst hG; rfl
  · intro v hv; rcases mem_values hv with rfl | rfl <;> rfl
  · intro f i b hb; rcases bind_stI hb with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact ⟨fun T hT l => by simp [unitB] at hT; subst hT; rfl, fun P ws j h => by simp [unitB] at h⟩
    · exact ⟨fun T hT l => by simp [nB] at hT; subst hT; rfl, fun P ws j h => by simp [nB] at h⟩
  · intro T hT l; simp [stIIL, stI] at hT; subst hT; rfl
  · intro G hG l; simp [stIIL, stI] at hG; subst hG; rfl
  · intro n σ h; simp [stIIL, stI] at h
  · intro σ v h; simp [stIIL, stI] at h
  · intro k l hk; simp [show (stIIL I).env = stI.env from rfl, liveLoan_stI] at hk
  · intro pos path _ l hl; simp [show (stIIL I).env = stI.env from rfl, liveLoan_stI] at hl
  · intro v hv l; rcases mem_values hv with rfl | rfl <;> rfl
  · intro v hv; rcases mem_values hv with rfl | rfl <;> rfl
  · intro p v n args hc hpd _
    rcases ckContent_stI hc with rfl | rfl
    · rw [IT.ckContent_stI_unit hc, show DecideScope.topReadings (stIIL I) = RIu from rfl, hpd1] at hpd; cases hpd
    · rfl
  · intro v hv l hl; rcases mem_values hv with rfl | rfl <;> (first | (cases hl; done) | (rcases hl with hl | hl <;> first | (cases hl; done) | simp [Value.hasLoanM, Value.anyAtom, Value.isSealed] at hl))
  · intro v hv; rcases mem_values hv with rfl | rfl <;> rfl
  · intro p _ h; rcases ckContent_stI h with h | h <;> cases h
  · intro σ r h; simp [stIIL, stI] at h
  · intro σ r h; simp [stIIL, stI] at h
  · refine ⟨?_, fun σ l h => ?_⟩
    · first | rfl | simp [stIIL, stI] | decide
    · rcases σ with _ | σ <;> simp [stIIL, stI] at h
  · intro l h; exact absurd h (occurs_stI l)
  · refine (fun f i b hb => ?_)
    · rcases f with _ | _ | f
      · simp [stIIL, stI] at hb
      · rcases i with _ | _ | i
        · simp only [stIIL, stI] at hb; cases hb
          exact ⟨fun l c e => (nomatch e), fun l c e => (nomatch e)⟩
        · simp only [stIIL, stI] at hb; cases hb
          exact ⟨fun l c e => (nomatch e), fun l c e => (nomatch e)⟩
        · simp [stIIL, stI] at hb
      · simp [stIIL, stI] at hb

open ColumnI.Aux in
/-- **The assignment at `Idn`'s generic state**, at every context reading `σ0` as a number (`ΔI`). -/
theorem asg_stIIL (K : RunCtx) (I : List IndDecl) (ρ : Assignment) (hρ : ∃ m, ρ 0 = .el0 Nat m)
    (hT : K.Γ.find? (·.name == "True") = some trueD) :
    Asg { K with Δ := ΔI } ρ (stIIL I) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro σ _ h
    have : σ = 0 := by simp [stIIL, stI] at h; omega
    subst this
    show ρ 0 ∈ₛ[K.dm.read] MState.absTyM K.dm _ K.Γ ρ (stIIL I) 0
    unfold MState.absTyM
    obtain ⟨m, hm⟩ := hρ; exact ⟨m, hm.symm⟩
  · intro n σ h; simp [stIIL, stI] at h
  · intro σ v h; simp [stIIL, stI] at h
  · intro σ r h; simp [stIIL, stI] at h
  · intro σ _ h
    have : σ = 0 := by simp [stIIL, stI] at h; omega
    subst this; rfl
  · intro G h; simp only [MState.goalM, stIIL, stI, Option.map_some, Option.some.injEq] at h; subst h
    rw [tyM_top hT]
    obtain ⟨P, hP⟩ := tyM_trueD K.dm
    rw [hP]; rfl
  · intro σ _ h
    have : σ = 0 := by simp [stIIL, stI] at h; omega
    subst this; rfl

/-- **The library's `True` is inhabited in a faithful model**: its code is a TRUE proposition (`proof_mem_tyR` at its
constructor `I`, which has no field; the record's leaves from faithfulness). -/
theorem trueD_inhabited {K : RunCtx} (hf : DeclFaithful K trueD) :
    ∃ P, K.dm.tyM trueD [] = TyM.prop P ∧ P := by
  obtain ⟨hs, hp, hc⟩ := trueD_facts
  have hok : K.dm.RecLeafOk trueD (K.dm.recOf trueD []) :=
    (hf (fun _ => .plain .err) (fun _ => .err)).2.2.leafOk [] (by rw [hp]; rfl) (fun j h => by simp at h)
  have hmem := K.dm.proof_mem_tyR trueD (K.dm.recOf trueD []) 0 [] (by rw [hs]; rfl) (by rw [hc]; decide)
    (by unfold DataLib.arity; rw [hc]; rfl) (fun i f h => by simp at h) hok
  have ht := K.dm.tyR_prop trueD (K.dm.recOf trueD []) (by rw [hs]; rfl)
  refine ⟨_, ht, ?_⟩
  rw [ht] at hmem
  obtain ⟨⟨hP⟩, -⟩ := hmem
  exact hP

/-- `startU` at `L` is the checker's generic state read as a reference state (as at `Idn`: the same frames). -/
theorem startU_L (K K' : RunCtx) (hd : DecL K.D) (ρ : Assignment) (φ : Future) (I : List IndDecl) (u m : Nat) :
    startU K ρ φ [.nat] codL [.el0 Nat m] = SM' K' (ρAt ρ m) (st0L I u) := by
  unfold startU
  rw [psG_L K ρ φ hd, show formG = emptyState 0 from rfl,
    ColumnI.start_I (dm := K'.dm) (D := K'.D) (ρ := ρ) (φ := φ) (fbG K ρ φ [.nat] codL) (bindsOf_L K ρ φ hd) m, SM_st0L]
  exact SM_stI_K _ _ _

/-- **`Pre` at `L`'s generic state in the check's context** (as `IT.pre_st0I`, but for the goal: `⊤` has a level where
the program's declarations hold the library's `True`). -/
theorem pre_st0L {dm : DataModel} {D : MState → Decisions} {Γ : List IndDecl} {P : ProgState} {st : MState}
    (hpd1 : (D st).placeDecl RIu (.var 1) = .unit) (hΓP : P.inds <+: Γ) (hcov : ∀ d ∈ Γ, dm.covers d)
    (hf : DeclsFaithful (P.ctx dm D Γ st) P.inds) (hnr : ∀ d ∈ P.inds, ∀ c j, fieldTermRef d c j = false)
    (hPm : P.means = []) (hT : Γ.find? (·.name == "True") = some trueD)
    (u : Nat) (ρ : Assignment) (hρ : ∃ m, ρ 0 = .el0 Nat m) (hpt : ProgDec (D st)) (hsl : ∀ d ∈ P.inds, d.sort ≤ 1) :
    Pre { P.ctx dm D Γ st with Δ := ΔI } ρ (st0L P.inds u) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [norm_st0L]
  · refine ⟨hΓP, hcov, fun d hd Δ ρ' => ?_, fun n => ?_, GlobalsOk.of_globals (globalsOk_nil _) rfl, hnr,
      fun n => ?_, hpt, hsl⟩
    · obtain ⟨h1, h2, h3⟩ := hf d hd Δ ρ'
      exact ⟨h1, h2, ⟨h3.types, h3.values, h3.smallOnly, h3.leafOk⟩⟩
    · show (P.globalTy n).label = none
      unfold ProgState.globalTy
      rw [hPm]
      rfl
    · -- lead138 (`CtxS.closed`): no definition yet, so every name means `dfltGlobal`'s token
      show ClosedTip dm.read (P.globalMean n)
      unfold ProgState.globalMean
      rw [hPm]
      exact tip_proof
  · exact inv_stIIL _ _ _ hpd1
  · exact asg_stIIL _ P.inds ρ hρ hT

/-- **`FixNStartAt` at `L`** (PROVED at every witness whose generic state is `st0L` of the stage's declarations, the
library's, and whose end state keeps them and an empty Σ; the inversion of `L`'s check gives such a witness). At each
number `m`: `σ0 ↦ m`, `Δa = ΔI`, `π = id`; `Pre` (`pre_st0L`), the tie, the start relation, the frame good, the body
closed, the table the chain's; the HINT: the goal `⊤` means a true proposition (the library's `True`, inhabited in a
faithful model) and the codomain at `m` is `prop (m = m)`: equal by `propext`. -/
theorem fixNStart_L {dm : DataModel} {Γ : List IndDecl} {P : ProgState} (hPg : P.globals = []) (hPm : P.means = [])
    (hPi : P.inds = libInds) (hfaith : DataFaithful dm (chainDecisions F) Γ P) (hcov : ∀ d ∈ Γ, dm.covers d)
    (hΓP : P.inds <+: Γ) (w : FixWit) (u : Nat) (hw0 : w.st₀ = st0L P.inds u) (hi1 : w.st₁.inds = P.inds) :
    FixNStartAt dm (chainDecisions F) Γ P defL w := by
  intro ρ φ a ha
  have hd : DecL (P.ctx dm (chainDecisions F) Γ w.st₁).D := decL_chain w.st₁
  change DomMembers dm.read (psG (P.ctx dm (chainDecisions F) Γ w.st₁) ρ φ [.nat]) a at ha
  rw [psG_L _ ρ φ hd] at ha
  obtain ⟨m, rfl⟩ := ColumnR.domMembers_one ha
  have hρ : ∃ k, ρAt ρ m 0 = .el0 Nat k := ⟨m, by simp [ρAt]⟩
  have hT : Γ.find? (·.name == "True") = some trueD := find_true (hPi ▸ hΓP)
  have hf := hfaith w.st₁ hi1 (by rw [hPg]; exact List.nil_prefix)
  have hst : startU (P.ctx dm (chainDecisions F) Γ w.st₁) ρ φ defL.doms defL.cod [.el0 Nat m] =
      SM' (ctxN dm (chainDecisions F) Γ P w ΔI) (ρAt ρ m) w.st₀ := by
    rw [hw0]; exact startU_L _ _ hd ρ φ P.inds u m
  have hSM : SM' (ctxN dm (chainDecisions F) Γ P w ΔI) (ρAt ρ m) w.st₀ =
      SM' (ColumnI.KI dm (chainDecisions F w.st₁) φ) (ρAt ρ m) stI := by
    rw [hw0, SM_st0L]; exact SM_stI_K _ _ _
  refine ⟨ρAt ρ m, ΔI, id, ?_, RecTie.nil rfl (by rw [hw0]; rfl), ?_, ?_, ?_, ?_, ?_, rfl, One.decTab_chain F w.st₁, ?_⟩
  · rw [hw0]
    exact pre_st0L (hpt := ⟨F, _, rfl⟩) (hsl := fun d hd => Ochr.Meaning.Steps.Form.Top.sortLe_indsOf {} F libItems d (by rw [hPi] at hd; exact hd)) (IT.pd_slot (One.decTab_chain F w.st₁)) hΓP hcov hf
      (fun d hd => Ochr.Meaning.Steps.Form.Top.noRef_indsOf {} F libItems d (by rw [hPi] at hd; exact hd)) hPm hT u
      (ρAt ρ m) hρ
  · rw [hst]
    -- lead130 (`Rel.vok`): the state holds `()` and the unknown `σ0`, a number (`hρ`)
    exact Rel.start_abs0 _ _ _ _ (fun l h => by
      rw [hSM] at h; simp [SState.Live, ColumnI.Aux.liveLabels_SM] at h)
      (fun v hv => by
        rw [hw0] at hv; simp [MState.heldVals, st0L, stI, unitB, nB] at hv
        rcases hv with rfl | rfl <;> simp [Strict.VOk])
      (by obtain ⟨k, hk⟩ := hρ; show ρAt ρ m 0 ∈ₛ[_] (ΔI 0).m; rw [hk]; exact ⟨k, rfl⟩)
      (fun v hv => by rw [hw0] at hv; simp [MState.heldVals, st0L, stI, unitB, nB] at hv; rcases hv with rfl | rfl <;> exact ⟨rfl, rfl⟩)
  · rw [hst, hSM]
    exact sgood_stIΓ dm _ φ Γ φ (ρAt ρ m) hρ
  · exact valsOk_of_valFree _ _ (by decide)
  · intro σ h; simp [defL, bodyL, Term.anyAtom, Term.anyAtomList] at h
  · exact .of_noAbs fun σ => by simp [defL, bodyL, Term.anyAtom, Term.anyAtomList]
  · rw [hw0]
    show Value.tyS dm (ctxN dm (chainDecisions F) Γ P w ΔI).M Γ (ρAt ρ m) (.tInd "True" []) =
      TyS.plain ((outG (P.ctx dm (chainDecisions F) Γ w.st₁) ρ φ [.nat] codL).cod [.el0 Nat m])
    rw [codL_at _ ρ φ hd m]
    show TyS.plain (Value.tyM dm _ Γ (ρAt ρ m) (fun _ => .err) (.tInd "True" [])) = _
    rw [tyM_top hT]
    obtain ⟨Q, hQ, hq⟩ := trueD_inhabited (hf trueD (by
      rw [hPi]; exact List.mem_of_find?_eq_some (find_true (List.prefix_refl libInds))))
    rw [show dm.tyM trueD [] = TyM.prop Q from hQ]
    congr 2
    exact propext ⟨fun _ => rfl, fun _ => hq⟩

end Ochr.Meaning.Steps.Form.Top.LT
