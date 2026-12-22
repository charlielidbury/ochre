import Ochr.Meaning.Steps.TopSCheck

/-!
# The acceptance test at `Sn`: the start of the check (`FixNStartAt`; lead51, docs/31 D298 on; copied for `Sn` by lead52, docs/31 D304)

`FixNStartAt` at `Sn`'s program, at the witness the checker's inversion gives (`w.st₀ = st0I P.inds u`: the column's
`stI` with the stage's declarations). The check's context is the item's at the state the body's check ends in, its Δ
reading `σ0` as a number (`ΔI`); no function under check, an empty [Rec] stack (`RecTie.nil`). The parts: `Pre` there
(the declarations faithful: the stage's faithfulness at that state, every Δ; Σ empty so `GlobalsOk` is vacuous; the
invariant and the assignment as the column's, with the stage's declarations), the start relation (the checker's
start state read as a reference state IS `startU`'s: the slot `()` and the parameter on both sides), the frame good,
the table aligned (the chain's at that state), the hint the codomain.
-/

namespace Ochr.Meaning.Steps.Form.Top.ST

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master
open Ochr.Consistency Ochr.Meaning.Assembly
open Ochr.Meaning.Steps.Form.ColumnI (psI outI nB unitB piNat stI ρAt ΔI frI)

/-! ## The checker's start state read as a reference state, at every context -/

/-- A reference reading of a checker state reads only its frames and its label counter. -/
theorem SM_st0I (K : RunCtx) (ρ : Assignment) (I : List IndDecl) (u : Nat) : SM' K ρ (st0I I u) = SM' K ρ stI := rfl

/-- **`stI` read as a reference state is the same at every context** (its bindings' types are `Unit` and `Nat`, its
values `()` and an unknown). -/
theorem SM_stI_K (K K' : RunCtx) (ρ : Assignment) : SM' K ρ stI = SM' K' ρ stI := by
  apply ColumnI.sstate_ext
  · unfold SM' MState.sstate
    simp only [stI, List.zipIdx, List.map, Nat.zero_add]
    rw [show (#[{}, { binds := #[unitB, nB] }] : Env) = stI.env from rfl,
      Binding.refTy_unmarked _ _ _ _ _ _ _ _ rfl, Binding.refTy_unmarked _ _ _ _ _ _ _ _ rfl,
      Binding.refTy_unmarked _ _ _ _ _ _ _ _ rfl, Binding.refTy_unmarked _ _ _ _ _ _ _ _ rfl]
    rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

/-! ## `Pre` at `Sn`'s generic state -/

open ColumnI.Aux in
theorem refd_stII {I : List IndDecl} {σ : Nat} (h : (stII I).Refd σ) : σ < 1 := by
  refine MState.refd_lt (stII I) 1 ?_ ?_ ?_ ?_ ?_ ?_ ?_ σ h
  · intro v hv σ hσ; rw [show (stII I).env = stI.env from rfl, values_stI] at hv
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
    rcases hv with rfl | rfl
    · exact (Bool.false_ne_true hσ).elim
    · have := abs_hasAbs_eq hσ; omega
  · intro f i b T hb hT σ hσ
    rcases bind_stI hb with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp [unitB, nB] at hT <;> subst hT <;>
      exact (Bool.false_ne_true hσ).elim
  · intro f i b P ws j hb hT
    rcases bind_stI hb with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp [unitB, nB] at hT
  · intro G hG σ hσ; simp [stII, stI] at hG; subst hG; exact (Bool.false_ne_true hσ).elim
  · intro m σ' h; simp [stII, stI] at h
  · intro σ' v h; simp [stII, stI] at h
  · intro σ' T h σ hσ
    rcases σ' with _ | σ'
    · simp [stII, stI] at h; subst h; exact (Bool.false_ne_true hσ).elim
    · simp [stII, stI] at h

/-- Only the own-name slot holds `()`. -/
theorem ckContent_stI_unit {p : Place} (h : ckContent stI.env p = some .unit) : p = .var 1 := by
  rcases hp : p.steps with ⟨i, path⟩
  simp only [ckContent, hp] at h
  unfold ckVarPos at h
  by_cases hi : i < 2
  · have hi' : i < stI.env[stI.env.size - 1]!.binds.size := hi
    rw [if_pos hi'] at h
    simp only [Option.bind_some] at h
    rcases i with _ | _ | i
    · have h0 : (Value.abs 0).follow path = some .unit := h
      cases path with
      | nil => simp [Value.follow] at h0
      | cons s ss => cases s <;> simp [Value.follow, stepV] at h0
    · have h1 : (Value.unit).follow path = some .unit := h
      cases path with
      | nil => exact RT.steps_nil hp
      | cons s ss => cases s <;> simp [Value.follow, stepV] at h1
    · omega
  · have hi' : ¬ i < stI.env[stI.env.size - 1]!.binds.size := hi
    rw [if_neg hi'] at h; cases h

open ColumnI.Aux in
/-- **The checker's invariant at `Sn`'s generic state**, at every declaration list and stage declarations, at a table
reading the own-name slot `()` as `.unit` (every aligned one, `pd_slot`): the column's `inv_stI` with the stage's
declarations. -/
theorem inv_stII (Dd : Decisions) (Γ : List IndDecl) (I : List IndDecl) (hpd1 : Dd.placeDecl RIu (.var 1) = .unit) :
    Inv Dd Γ (stII I) := by
  have hR : ∀ σ, (stII I).Refd σ → σ < 1 := fun σ h => refd_stII h
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ProofBinds.of_B (by first | rfl | (unfold proofBindsB; rw [he]; rfl))⟩, ?_, ?_⟩
  · intro p hp; rcases mem_allPos hp with rfl | rfl <;> exact Bool.false_ne_true
  · intro p _ q _ l h; rw [show (stII I).env = stI.env from rfl, shape_stI] at h; cases h
  · intro v hv l hl; rcases mem_values hv with rfl | rfl <;> (first | (cases hl; done) | (rcases hl with hl | hl <;> first | (cases hl; done) | simp [Value.hasLoanM, Value.anyAtom, Value.isSealed] at hl))
  · intro l; rw [show (stII I).env = stI.env from rfl, values_stI]; exact Nat.zero_le _
  · exact ⟨fun a => ⟨a, fun b ⟨p, hp, w, hw, _⟩ => by rcases mem_allPos hp with rfl | rfl <;> cases hw⟩⟩
  · intro v hv; rcases mem_values hv with rfl | rfl <;> exact Bool.false_ne_true
  · intro σ h; exact hR σ h
  · intro T hT σ hσ; simp [stII, stI] at hT; subst hT; exact (Bool.false_ne_true hσ).elim
  · intro σ r h; simp [stII, stI] at h
  · rfl
  · intro v hv l hl; rcases mem_values hv with rfl | rfl <;> (first | (cases hl; done) | (rcases hl with hl | hl <;> first | (cases hl; done) | simp [Value.hasLoanM, Value.anyAtom, Value.isSealed] at hl))
  · intro v hv; rcases mem_values hv with rfl | rfl <;> rfl
  · intro f i b hb T hT; rcases bind_stI hb with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp [unitB, nB] at hT <;> subst hT <;> rfl
  · intro T hT; simp [stII, stI] at hT; subst hT; rfl
  · intro G hG; simp [stII, stI] at hG; subst hG; rfl
  · intro v hv; rcases mem_values hv with rfl | rfl <;> rfl
  · intro f i b hb; rcases bind_stI hb with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact ⟨fun T hT l => by simp [unitB] at hT; subst hT; rfl, fun P ws j h => by simp [unitB] at h⟩
    · exact ⟨fun T hT l => by simp [nB] at hT; subst hT; rfl, fun P ws j h => by simp [nB] at h⟩
  · intro T hT l; simp [stII, stI] at hT; subst hT; rfl
  · intro G hG l; simp [stII, stI] at hG; subst hG; rfl
  · intro n σ h; simp [stII, stI] at h
  · intro σ v h; simp [stII, stI] at h
  · intro k l hk; simp [show (stII I).env = stI.env from rfl, liveLoan_stI] at hk
  · intro pos path _ l hl; simp [show (stII I).env = stI.env from rfl, liveLoan_stI] at hl
  · intro v hv l; rcases mem_values hv with rfl | rfl <;> rfl
  · intro v hv; rcases mem_values hv with rfl | rfl <;> rfl
  · intro p v n args hc hpd _
    rcases ckContent_stI hc with rfl | rfl
    · rw [ckContent_stI_unit hc, show DecideScope.topReadings (stII I) = RIu from rfl, hpd1] at hpd; cases hpd
    · rfl
  · intro v hv l hl; rcases mem_values hv with rfl | rfl <;> (first | (cases hl; done) | (rcases hl with hl | hl <;> first | (cases hl; done) | simp [Value.hasLoanM, Value.anyAtom, Value.isSealed] at hl))
  · intro v hv; rcases mem_values hv with rfl | rfl <;> rfl
  · intro p _ h; rcases ckContent_stI h with h | h <;> cases h
  · intro σ r h; simp [stII, stI] at h
  · intro σ r h; simp [stII, stI] at h
  · refine ⟨?_, fun σ l h => ?_⟩
    · first | rfl | simp [stII, stI] | decide
    · rcases σ with _ | σ <;> simp [stII, stI] at h
  · intro l h; exact absurd h (occurs_stI l)
  · refine (fun f i b hb => ?_)
    · rcases f with _ | _ | f
      · simp [stII, stI] at hb
      · rcases i with _ | _ | i
        · simp only [stII, stI] at hb; cases hb
          exact ⟨fun l c e => (nomatch e), fun l c e => (nomatch e)⟩
        · simp only [stII, stI] at hb; cases hb
          exact ⟨fun l c e => (nomatch e), fun l c e => (nomatch e)⟩
        · simp [stII, stI] at hb
      · simp [stII, stI] at hb

open ColumnI.Aux in
/-- **The assignment at `Sn`'s generic state**, at every context reading `σ0` as a number (`ΔI`). -/
theorem asg_stII (K : RunCtx) (I : List IndDecl) (ρ : Assignment) (hρ : ∃ m, ρ 0 = .el0 Nat m) :
    Asg { K with Δ := ΔI } ρ (stII I) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro σ _ h
    have : σ = 0 := by simp [stII, stI] at h; omega
    subst this
    show ρ 0 ∈ₛ[K.dm.read] MState.absTyM K.dm _ K.Γ ρ (stII I) 0
    unfold MState.absTyM
    obtain ⟨m, hm⟩ := hρ; exact ⟨m, hm.symm⟩
  · intro n σ h; simp [stII, stI] at h
  · intro σ v h; simp [stII, stI] at h
  · intro σ r h; simp [stII, stI] at h
  · intro σ _ h
    have : σ = 0 := by simp [stII, stI] at h; omega
    subst this; rfl
  · intro G h; simp only [MState.goalM, stII, stI, Option.map_some, Option.some.injEq] at h; subst h; rfl
  · intro σ _ h
    have : σ = 0 := by simp [stII, stI] at h; omega
    subst this; rfl

/-- **`Pre` at `Sn`'s generic state in the check's context** (the item's context at a state `st` whose table reads the
slot as `.unit`, `Δ = ΔI`, the assignment giving `σ0` a number): the stage's declarations a prefix of the program's,
covered and faithful (at every Δ, so at `ΔI`), the stage's meanings none so no global carries a label, Σ empty so
`GlobalsOk` holds vacuously, the invariant, the assignment. -/
theorem pre_st0I {dm : DataModel} {D : MState → Decisions} {Γ : List IndDecl} {P : ProgState} {st : MState}
    (hpd1 : (D st).placeDecl RIu (.var 1) = .unit) (hΓP : P.inds <+: Γ) (hcov : ∀ d ∈ Γ, dm.covers d)
    (hf : DeclsFaithful (P.ctx dm D Γ st) P.inds) (hnr : ∀ d ∈ P.inds, ∀ c j, fieldTermRef d c j = false)
    (hPm : P.means = []) (u : Nat) (ρ : Assignment) (hρ : ∃ m, ρ 0 = .el0 Nat m) (hpt : ProgDec (D st)) (hsl : ∀ d ∈ P.inds, d.sort ≤ 1) :
    Pre { P.ctx dm D Γ st with Δ := ΔI } ρ (st0I P.inds u) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [norm_st0I]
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
  · exact inv_stII _ _ _ hpd1
  · exact asg_stII _ P.inds ρ hρ

open ColumnI.Aux in
/-- **`stI`'s reference reading is a good state** at every declaration list (the column's `sgood_stI` at `Γ`). -/
theorem sgood_stIΓ (dm : DataModel) (Dx : Decisions) (φx : Future) (Γ : List IndDecl) (φ' : Future) (ρ : Assignment)
    (hρ : ∃ m, ρ 0 = .el0 Nat m) : Strict.SGood dm Γ φ' (SM' (ColumnI.KI dm Dx φx) ρ stI) where
  bind := fun ψ _ f i hp => by
    rw [positions_SM] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, Pos.bind.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · rw [valAt_SM_eq, tyAt_SM_self]
      exact Strict.goodVal_of_mem dm.read_wholeFields Γ (unit_mem dm.read)
    · rw [valAt_SM_eq, tyAt_SM_n]
      obtain ⟨m, hm⟩ := hρ
      exact Strict.goodVal_of_mem dm.read_wholeFields Γ (show ρ 0 ∈ₛ[dm.read] TyM.nat from ⟨m, hm.symm⟩)
  holder := fun ψ _ p l hl => by rw [shape_SM] at hl; cases hl
  held := fun l hl => by rw [liveLabels_SM] at hl; cases hl
  holderTy := fun f i l hl => by rw [shape_SM] at hl; cases hl
  acyc := ⟨fun p ψ ψ' _ => valAt_SM_const p ψ ψ', fun r x _ hr => (by rw [shape_SM] at hr; cases hr),
    fun p x hp => (by rw [shape_SM] at hp; cases hp)⟩
  fresh := fun p l h => by
    obtain ⟨ψ, x, hne⟩ := h
    exact absurd (valAt_SM_const p ψ (ψ.upd l x)) hne
  uniq := fun p _ l hp _ => by rw [shape_SM] at hp; cases hp

/-- **`startU` at `Sn` is the checker's generic state read as a reference state** in any context (`start_I`: the slot
`()` and the parameter on both sides; the reading is the same at every context, `SM_stI_K`). -/
theorem startU_I (K K' : RunCtx) (hd : DecI K.D) (ρ : Assignment) (φ : Future) (I : List IndDecl) (u m : Nat) :
    startU K ρ φ [.nat] .nat [.el0 Nat m] = SM' K' (ρAt ρ m) (st0I I u) := by
  unfold startU
  rw [psG_I K ρ φ hd, fbG_I K ρ φ hd, show formG = emptyState 0 from rfl,
    ColumnI.start_I (dm := K'.dm) (D := K'.D) (ρ := ρ) (φ := φ) fbI rfl m, SM_st0I]
  exact SM_stI_K _ _ _

/-- **`FixNStartAt` at `Sn`** (PROVED at every witness whose generic state is `st0I` of the stage's declarations and
whose end state keeps the stage's declarations and an empty Σ; the inversion of `Sn`'s check gives such a witness,
`TopICheck`). At each number `m`: the assignment `σ0 ↦ m`, `Δa = ΔI`, `π = id`; `Pre` (`pre_st0I`), the tie (`RecTie.nil`:
no function under check, an empty stack), the start relation (`Rel.start_noLive`: no label), the frame good, the body
closed, the table the chain's at the state the check ends in, the hint the codomain `Nat`. -/
theorem fixNStart_I {dm : DataModel} {Γ : List IndDecl} {P : ProgState} (hPg : P.globals = []) (hPm : P.means = [])
    (hfaith : DataFaithful dm (chainDecisions F) Γ P) (hcov : ∀ d ∈ Γ, dm.covers d) (hΓP : P.inds <+: Γ)
    (hnr : ∀ d ∈ P.inds, ∀ c j, fieldTermRef d c j = false) (hsl : ∀ d ∈ P.inds, d.sort ≤ 1)
    (w : FixWit) (u : Nat) (hw0 : w.st₀ = st0I P.inds u) (hg1 : w.st₁.globals = []) (hi1 : w.st₁.inds = P.inds) :
    FixNStartAt dm (chainDecisions F) Γ P defSn w := by
  intro ρ φ a ha
  have hd : DecI (P.ctx dm (chainDecisions F) Γ w.st₁).D := decI_chain w.st₁
  change DomMembers dm.read (psG (P.ctx dm (chainDecisions F) Γ w.st₁) ρ φ [.nat]) a at ha
  rw [psG_I _ ρ φ hd] at ha
  obtain ⟨m, rfl⟩ := ColumnR.domMembers_one ha
  have hρ : ∃ k, ρAt ρ m 0 = .el0 Nat k := ⟨m, by simp [ρAt]⟩
  have hst : startU (P.ctx dm (chainDecisions F) Γ w.st₁) ρ φ defSn.doms defSn.cod [.el0 Nat m] =
      SM' (ctxN dm (chainDecisions F) Γ P w ΔI) (ρAt ρ m) w.st₀ := by
    rw [hw0]; exact startU_I _ _ hd ρ φ P.inds u m
  have hSM : SM' (ctxN dm (chainDecisions F) Γ P w ΔI) (ρAt ρ m) w.st₀ =
      SM' (ColumnI.KI dm (chainDecisions F w.st₁) φ) (ρAt ρ m) stI := by
    rw [hw0, SM_st0I]; exact SM_stI_K _ _ _
  refine ⟨ρAt ρ m, ΔI, id, ?_, RecTie.nil rfl (by rw [hw0]; rfl), ?_, ?_, ?_, ?_, ?_, rfl, One.decTab_chain F w.st₁, ?_⟩
  · rw [hw0]
    exact pre_st0I (hpt := ⟨F, _, rfl⟩) (hsl := hsl) (pd_slot (One.decTab_chain F w.st₁)) hΓP hcov
      (hfaith w.st₁ hi1 (by rw [hPg]; exact List.nil_prefix)) hnr hPm u (ρAt ρ m) hρ
  · rw [hst]
    -- lead130 (`Rel.vok`): the state holds `()` and the unknown `σ0`, a number (`hρ`)
    exact Rel.start_abs0 _ _ _ _ (fun l h => by
      rw [hSM] at h; simp [SState.Live, ColumnI.Aux.liveLabels_SM] at h)
      (fun v hv => by
        rw [hw0] at hv; simp [MState.heldVals, st0I, stI, unitB, nB] at hv
        rcases hv with rfl | rfl <;> simp [Strict.VOk])
      (by obtain ⟨k, hk⟩ := hρ; show ρAt ρ m 0 ∈ₛ[_] (ΔI 0).m; rw [hk]; exact ⟨k, rfl⟩)
      (fun v hv => by rw [hw0] at hv; simp [MState.heldVals, st0I, stI, unitB, nB] at hv; rcases hv with rfl | rfl <;> exact ⟨rfl, rfl⟩)
  · rw [hst, hSM]
    exact sgood_stIΓ dm _ φ Γ φ (ρAt ρ m) hρ
  · simp [defSn, bodySn, Term.valsOk]
  · intro σ h; simp [defSn, bodySn, Term.anyAtom] at h
  · exact .of_noAbs fun σ => by simp [defSn, bodySn, Term.anyAtom]
  · rw [hw0]
    show hintM (ctxN dm (chainDecisions F) Γ P w ΔI) (ρAt ρ m) (some .tNat) =
      (fbG (P.ctx dm (chainDecisions F) Γ w.st₁) ρ φ [.nat] .nat).2.1 [.el0 Nat m]
    rw [fbG_I _ ρ φ hd]
    rfl

end Ochr.Meaning.Steps.Form.Top.ST
