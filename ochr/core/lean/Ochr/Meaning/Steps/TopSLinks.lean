import Ochr.Meaning.Steps.TopSStart

/-!
# The acceptance test at `Sn`: the links read off the decisions and the model (lead51, docs/31 D298 on; copied for `Sn` by lead52, docs/31 D304)

`FixNStableAt` (the function's parts at the end-of-body state's table and at the item's final table: `DecI` at both,
`GG_I_D`), `FixNCongrAt` (the body holds no unknown: `runT_congrA`), `FixFitsAt`, `FixPartsAt`, `FixClosedAt`,
`FixFlagAt` (as at `R`, from `DecI`), and the leaf (`FixNLeafAt`): derived in general from `TailAt`'s conclusion and
the three named leaf facts (`fixNLeaf_of`, `Leaf.fixLeafG_of` at `startU` and `fixBodyU`), then discharged at `Sn`.
-/

namespace Ochr.Meaning.Steps.Form.Top.ST

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master
open Ochr.Consistency Ochr.Meaning.Assembly
open Ochr.Meaning.Steps.Form.ColumnI (psI outI)

section
variable {dm : DataModel} {Γ : List IndDecl}

/-- **`FixNStableAt` at `Sn`** (PROVED, at every stage, final state and witness): both tables are the chain's, so both
meet `DecI` (`decI_chain`, at every state); the domains and codomain are `psI`, `outI` at both, and the closure's
function is the same (`GG_I_D`). The constant's lesson (D256) holds: the check is simulated at the end-of-body state's
decisions, and this link carries its result to the final state's. -/
theorem fixNStable_I (P : ProgState) (st' : MState) (w : FixWit) :
    FixNStableAt dm (chainDecisions F) Γ P defSn st' w := by
  intro ρ φ
  have h1 : DecI (P.ctx dm (chainDecisions F) Γ w.st₁).D := decI_chain w.st₁
  have h2 : DecI (P.ctx dm (chainDecisions F) Γ st').D := decI_chain st'
  refine ⟨?_, ?_, ?_⟩
  · show psG (P.ctx dm (chainDecisions F) Γ w.st₁) ρ φ [.nat] = psG (P.ctx dm (chainDecisions F) Γ st') ρ φ [.nat]
    rw [psG_I _ ρ φ h1, psG_I _ ρ φ h2]
  · show outG (P.ctx dm (chainDecisions F) Γ w.st₁) ρ φ [.nat] .nat = outG (P.ctx dm (chainDecisions F) Γ st') ρ φ [.nat] .nat
    rw [outG_I, outG_I]
  · exact GG_I_D (P.ctx dm (chainDecisions F) Γ w.st₁) (chainDecisions F st') h1 h2 ρ φ

/-- **`FixNCongrAt` at `Sn`** (PROVED): the body holds no unknown, so its run reads neither the assignment nor Δ. -/
theorem fixNCongr_I (P : ProgState) (w : FixWit) : FixNCongrAt dm (chainDecisions F) Γ P defSn w := by
  intro ρ ρa Δa φ h s
  exact (Ochr.Meaning.runT_congrA (P.ctx dm (chainDecisions F) Γ w.st₁) Δa ρ ρa φ true bodySn h s
    (fun σ hσ => by simp [bodySn, Term.anyAtom] at hσ)).symm

/-- **`FixFitsAt` at `Sn`** (PROVED at every state): `Π(n : Nat). Nat` at level `1`. -/
theorem fixFits_I (P : ProgState) (st : MState) : FixFitsAt dm (chainDecisions F) Γ P defSn st := by
  intro ρ φ
  have hd : DecI (P.ctx dm (chainDecisions F) Γ st).D := decI_chain st
  show PiFits dm.read (lG (P.ctx dm (chainDecisions F) Γ st) [⟨"n"⟩] [.nat] .nat)
    (psG (P.ctx dm (chainDecisions F) Γ st) ρ φ [.nat]) (outG (P.ctx dm (chainDecisions F) Γ st) ρ φ [.nat] .nat)
    (fun _ => True)
  rw [psG_I _ ρ φ hd, outG_I, lG_I _ hd]
  exact ⟨by decide, fun _ _ _ => Nat.le_refl 1⟩

/-- **`FixPartsAt` at `Sn`** (PROVED at every state): the domain and codomain `Nat` have a level at every member. -/
theorem fixParts_I (P : ProgState) (st : MState) : FixPartsAt dm (chainDecisions F) Γ P defSn st := by
  have hd : DecI (P.ctx dm (chainDecisions F) Γ st).D := decI_chain st
  show PiOk dm.read (psG (P.ctx dm (chainDecisions F) Γ st) (fun _ => .err) noFuture [.nat]) []
    (outG (P.ctx dm (chainDecisions F) Γ st) (fun _ => .err) noFuture [.nat] .nat)
  rw [psG_I _ _ _ hd, outG_I]
  exact ⟨rfl, fun _ _ => rfl⟩

/-- **`FixClosedAt` at `Sn`** (PROVED): its `fix` term is closed. -/
theorem fixClosed_I : FixClosedAt defSn := rfl

/-- **`FixFlagAt` at `Sn`** (PROVED, vacuous: the table does not read `Sn`'s `fix` term as a proof). -/
theorem fixFlag_I (P : ProgState) (st : MState) : FixFlagAt dm (chainDecisions F) Γ P defSn st := by
  intro h
  have : ((chainDecisions F st).flags [] fixSn).2 = true := h
  rw [(decI_chain st).2.2.2.1] at this
  cases this

end

/-! ## The leaf -/

section
variable {dm : DataModel} {D : MState → Decisions} {Γ : List IndDecl}
open Ochr.Meaning.Steps.Form.Top.Leaf (LeafReturnG LeafConvG LeafPopG foldl_fixStep_cells)

/-- **`FixNLeafAt` from `TailAt`'s conclusion and the three named leaf facts, at every function without `by` with no
borrow parameter and a data codomain whose body the table reads as data** (PROVED from `LeafReturnG`, `LeafConvG`,
`LeafPopG`; `Leaf.fixLeafG_of` at `startU` and `fixBodyU`, the check's context `ctxN`). The leaf's result is the
body's run's (`heq`), good by the fundamental lemma (`hfund`); [Return] excludes `⊥`; its type is the leaf type's
meaning, the leaf goal's (N3), the start goal's (the clause), the codomain at `a` (the start's hint); the pop's ends
(`LeafPopG`); no cell, so no final. -/
theorem fixNLeaf_of (hRet : LeafReturnG) (hConv : LeafConvG) (hPop : LeafPopG)
    (P : ProgState) (d : Def) (w : FixWit) (hst : w.start = none)
    (hside : ∀ ρ φ, fnErasedD (fbG (P.ctx dm D Γ w.st₁) ρ φ d.doms d.cod).2.2 = false ∧
      (∀ p ∈ psG (P.ctx dm D Γ w.st₁) ρ φ d.doms, p.isRef = false) ∧
      (outG (P.ctx dm D Γ w.st₁) ρ φ d.doms d.cod).isRef = false ∧
      ∀ a, (outG (P.ctx dm D Γ w.st₁) ρ φ d.doms d.cod).cod a ≠ TyM.err)
    (hfl : ∀ (Δa : Nat → TyS) ρ φ a, ((ctxN dm D Γ P w Δa).D.flags
      (scopeOf (startU (P.ctx dm D Γ w.st₁) ρ φ d.doms d.cod a)) d.body).2 = false) :
    FixNLeafAt dm D Γ P d w := by
  intro ρ ρa Δa φ π a _ _ _ hhint hT heq hfund
  obtain ⟨her, hnoref, hdata, hcod⟩ := hside ρ φ
  obtain ⟨stl, v, T, ⟨bk, stk, hk⟩, ⟨ρ', Δ', π', r, s', -, hx, hmv, hstr, -, hpl, hrl, hgoal, -⟩, -⟩ :=
    hT.1 (hfl Δa ρ φ a)
  rw [heq] at hx
  obtain ⟨hgood, hsg⟩ := hfund r s' hx
  have hty : r.2.m = (outG (P.ctx dm D Γ w.st₁) ρ φ d.doms d.cod).cod a := by
    rw [← hstr T rfl (.inl rfl), hConv _ _ _ v T stl stk bk hk _ ρ' hpl, hgoal, hhint]
    rfl
  have hmem : r.1 ∈ₛ[dm.read] (outG (P.ctx dm D Γ w.st₁) ρ φ d.doms d.cod).cod a := by
    rcases hgood with h | h | ⟨he, -⟩
    · rw [← hty]; exact h
    · exact absurd (hmv.trans h) (hRet _ _ _ v T stl stk bk hk _ ρ' _ r.2 hpl)
    · exact absurd (hty ▸ he) (hcod a)
  have hcells : ∀ s₀ : SState, ((a.zip (psG (P.ctx dm D Γ w.st₁) ρ φ d.doms)).foldl
      (fixStep (fbG (P.ctx dm D Γ w.st₁) ρ φ d.doms d.cod)) (s₀, [], [])).2.2 = [] := fun s₀ =>
    foldl_fixStep_cells (fbG (P.ctx dm D Γ w.st₁) ρ φ d.doms d.cod)
      (a.zip (psG (P.ctx dm D Γ w.st₁) ρ φ d.doms)) s₀ [] [] (fun p hp => hnoref p.2 (List.of_mem_zip hp).2)
  unfold fixBodyU fixBodyWith
  dsimp only
  generalize hF : List.foldl (fixStep (fbG (P.ctx dm D Γ w.st₁) ρ φ d.doms d.cod)) _
    (a.zip (psG (P.ctx dm D Γ w.st₁) ρ φ d.doms)) = F
  have hs₂ : startU (P.ctx dm D Γ w.st₁) ρ φ d.doms d.cod a = F.1 := by rw [← hF]; rfl
  have hc₂ : F.2.2 = [] := by rw [← hF]; exact hcells _
  obtain ⟨s₂, acc, cells⟩ := F
  simp only at hs₂ hc₂
  subst hc₂
  rw [her, SM.bodyRun_false]
  rw [← hs₂, hx]
  simp only [hdata, Bool.false_eq_true, if_false]
  have hends := (hPop w.n d.name v T stl stk bk (hst ▸ hk) { ctxN dm D Γ P w Δa with Δ := Δ' } (P.ctx dm D Γ w.st₁) ρ'
    φ π' s' rfl rfl hpl hrl hsg)
  have hkeep : (if (outG (P.ctx dm D Γ w.st₁) ρ φ d.doms d.cod).isRef = true then r.2.label else none) = none := by
    rw [hdata]; rfl
  rw [hkeep, if_pos hends]
  refine ⟨_, rfl, ⟨hmem, fun i p hi hr => ?_⟩, fun h => ?_, ?_⟩
  · rw [hnoref p (List.mem_of_getElem? hi)] at hr; cases hr
  · rw [hdata] at h; cases h
  · simp only [List.map_nil, List.length_nil]
    rw [eq_comm, List.length_eq_zero_iff, List.filter_eq_nil_iff]
    intro p hp; simp [hnoref p hp]

end

section
variable {dm : DataModel} {Γ : List IndDecl}
open Ochr.Meaning.Steps.Form.Top.Leaf (LeafReturnG LeafConvG LeafPopG)

/-- **`FixNLeafAt` at `Sn`** (PROVED from the three named leaf facts, `LeafReturnG`, `LeafConvG`, `LeafPopG`, each
general and about the checker's `fixCont` and N3, none about `Sn`): `fixNLeaf_of` with its side conditions computed
(no borrow parameter, the codomain `Nat` data and not `err`, not erased; the body read as data at both frames the
closure can run it in). -/
theorem fixNLeaf_I (hRet : LeafReturnG) (hConv : LeafConvG) (hPop : LeafPopG) (P : ProgState) (w : FixWit)
    (hst : w.start = none) : FixNLeafAt dm (chainDecisions F) Γ P defSn w := by
  have hd : DecI (P.ctx dm (chainDecisions F) Γ w.st₁).D := decI_chain w.st₁
  refine fixNLeaf_of hRet hConv hPop P defSn w hst (fun ρ φ => ?_) (fun Δa ρ φ a => ?_)
  · show fnErasedD (fbG (P.ctx dm (chainDecisions F) Γ w.st₁) ρ φ [.nat] .nat).2.2 = false ∧
      (∀ p ∈ psG (P.ctx dm (chainDecisions F) Γ w.st₁) ρ φ [.nat], p.isRef = false) ∧
      (outG (P.ctx dm (chainDecisions F) Γ w.st₁) ρ φ [.nat] .nat).isRef = false ∧
      ∀ a, (outG (P.ctx dm (chainDecisions F) Γ w.st₁) ρ φ [.nat] .nat).cod a ≠ TyM.err
    rw [fbG_I _ ρ φ hd, psG_I _ ρ φ hd, outG_I]
    exact ⟨rfl, fun p hp => by simp [psI] at hp; subst hp; rfl, rfl, fun a h => by
      have := congrArg TyM.level h; simp [outI, TyM.level, TyM.nat, TyM.err, Code0.level] at this⟩
  · show ((chainDecisions F w.st₁).flags
      (scopeOf (startU (P.ctx dm (chainDecisions F) Γ w.st₁) ρ φ [.nat] .nat a)) bodySn).2 = false
    unfold startU
    rw [psG_I _ ρ φ hd, fbG_I _ ρ φ hd]
    have hd' : DecI (chainDecisions F w.st₁) := hd
    rcases scopeOf_startI a with h | h <;> rw [h]
    · rw [hd'.2.2.2.2.1]
    · rw [hd'.2.2.2.2.2.2.2.1]

end

end Ochr.Meaning.Steps.Form.Top.ST
