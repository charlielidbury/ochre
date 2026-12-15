import Ochr.Meaning.Steps.TopLModel

/-!
# The acceptance test at `L`: the links read off the decisions and the model (lead56)

`FixNCongrAt` (the body holds no unknown), `FixFitsAt` (sort `0`: the codomain at every number is a proposition),
`FixPartsAt`, `FixClosedAt`, `FixFlagAt` (the sort is `0`), and the leaf `FixNLeafAt` PROVED OUTRIGHT at `L`: the body
`refl` is read as a proof (`DecLB`), so the reference's erased run returns `•` at `prop True` (whatever the checker
did), the pop is at the start (no label), and `•` is a member of the codomain `prop (a = a)` at every number `a`. No
leaf fact is used: neither `LeafReturnG` nor `LeafConvG` (nor `LeafPopG`). The conversion at `L`'s leaf compares `⊤`
with `⊤` (traced): `Eq(Nat, σ0, σ0)` computed to `⊤` when the GOAL was evaluated (`GoalLG`), not at the leaf.
-/

namespace Ochr.Meaning.Steps.Form.Top.LT

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master
open Ochr.Consistency Ochr.Meaning.Assembly
open Ochr.Meaning.Steps.Form.ColumnI (psI outI)

section
variable {dm : DataModel} {Γ : List IndDecl}

/-- **`FixNCongrAt` at `L`** (PROVED): the body holds no unknown, so its run reads neither the assignment nor Δ. -/
theorem fixNCongr_L (P : ProgState) (w : FixWit) : FixNCongrAt dm (chainDecisions F) Γ P defL w := by
  intro ρ ρa Δa φ h s
  exact (Ochr.Meaning.runT_congrA (P.ctx dm (chainDecisions F) Γ w.st₁) Δa ρ ρa φ true bodyL h s
    (fun σ hσ => by simp [bodyL, Term.anyAtom, Term.anyAtomList] at hσ)).symm

/-- **`FixFitsAt` at `L`** (PROVED at every state): sort `0`, no borrow, the codomain at every number `prop (a = a)`. -/
theorem fixFits_L (P : ProgState) (st : MState) : FixFitsAt dm (chainDecisions F) Γ P defL st := by
  intro ρ φ
  have hd : DecL (P.ctx dm (chainDecisions F) Γ st).D := decL_chain st
  show PiFits dm.read (lG (P.ctx dm (chainDecisions F) Γ st) [⟨"n"⟩] [.nat] codL)
    (psG (P.ctx dm (chainDecisions F) Γ st) ρ φ [.nat]) (outG (P.ctx dm (chainDecisions F) Γ st) ρ φ [.nat] codL)
    (fun _ => True)
  rw [lG_L _ hd, psG_L _ ρ φ hd]
  refine ⟨outL_isRef _ ρ φ, fun args ha _ => ?_⟩
  obtain ⟨m, rfl⟩ := ColumnR.domMembers_one ha
  exact ⟨_, codL_at _ ρ φ hd m⟩

/-- **`FixPartsAt` at `L`** (PROVED at every state): `Nat` has a level, and the codomain at every number. -/
theorem fixParts_L (P : ProgState) (st : MState) : FixPartsAt dm (chainDecisions F) Γ P defL st := by
  have hd : DecL (P.ctx dm (chainDecisions F) Γ st).D := decL_chain st
  show PiOk dm.read (psG (P.ctx dm (chainDecisions F) Γ st) (fun _ => .err) noFuture [.nat]) []
    (outG (P.ctx dm (chainDecisions F) Γ st) (fun _ => .err) noFuture [.nat] codL)
  rw [psG_L _ _ _ hd]
  refine ⟨rfl, fun a ha => ?_⟩
  obtain ⟨m, rfl⟩ := ha
  show ((outG _ _ _ [.nat] codL).cod [.el0 Nat m]).level.isSome = true
  rw [codL_at _ _ _ hd m]; rfl

/-- **`FixClosedAt` at `L`** (PROVED): its `fix` term is closed. -/
theorem fixClosed_L : FixClosedAt defL := rfl

/-- **`FixFlagAt` at `L`** (PROVED: the table reads `L`'s `fix` term as a proof, and its sort is `0`). -/
theorem fixFlag_L (P : ProgState) (st : MState) : FixFlagAt dm (chainDecisions F) Γ P defL st :=
  fun _ => lG_L _ (decL_chain st)

end

/-! ## The leaf, outright -/

/-- The closure's frame at a number: the slot and the parameter (`RIu`). -/
theorem scopeOf_startL (K : RunCtx) (hd : DecL K.D) (ρ : Assignment) (φ : Future) (m : Nat) :
    scopeOf (startU K ρ φ [.nat] codL [.el0 Nat m]) = RIu := by
  unfold startU
  rw [psG_L K ρ φ hd]
  unfold fbG
  rw [bindsOf_L K ρ φ hd]
  simp only [psI, List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil]
  rfl

/-- **The reference's run of `refl` read as a proof** (at a table meeting `DecLB`, at the frames `RIu`): `•` at
`prop True`, the state as it was, whenever it runs. -/
theorem runT_bodyL_proof (K : RunCtx) (hb : DecLB K.D) (ρ : Assignment) (φ : Future) (tl : Bool) (hint : TyS)
    (s : SState) (hs : scopeOf s = RIu) {r : Res} {s' : SState} (h : runT K ρ φ tl hint bodyL s = some (r, s')) :
    r = (.proof, .plain (TyM.prop True)) ∧ s' = s := by
  have hf : K.D.flags RIu (.ctor "True" 0 ⟨"I"⟩ [] []) = (true, true) := hb.1
  unfold bodyL at h
  rw [runT] at h
  change SM.erasedIf (K.D.flags (scopeOf s) _) _ s = _ at h
  rw [hs, hf] at h
  simp only [SM.erasedIf, if_true] at h
  split at h
  · cases h; exact ⟨rfl, rfl⟩
  · cases h
  · cases h

section
variable {dm : DataModel} {Γ : List IndDecl}

/-- **`FixNLeafAt` at `L`, OUTRIGHT** (PROVED, no named fact): at a witness whose end state has the library's
declarations (`DecLB` at its table), the erased form's run of the body (`TailOutE`) is the stage's (`heq`), which reads
`refl` as a proof, so it returned `•` at `prop True`; the body's run in the closure is a statement (`SM.bodyRun true`,
the codomain's reading `.prop`), the pop at the start, which holds no label; `•` is a member of `prop (a = a)`. -/
theorem fixNLeaf_L (P : ProgState) (w : FixWit) (hi1 : w.st₁.inds = libInds) :
    FixNLeafAt dm (chainDecisions F) Γ P defL w := by
  intro ρ ρa Δa φ π a ha _ _ _ hT heq _
  have hd : DecL (P.ctx dm (chainDecisions F) Γ w.st₁).D := decL_chain w.st₁
  have hb : DecLB (P.ctx dm (chainDecisions F) Γ w.st₁).D := decLB_chain hi1
  change DomMembers dm.read (psG (P.ctx dm (chainDecisions F) Γ w.st₁) ρ φ [.nat]) a at ha
  rw [psG_L _ ρ φ hd] at ha
  obtain ⟨m, rfl⟩ := ColumnR.domMembers_one ha
  obtain ⟨stl, v, T, -, ⟨ρ', Δ', π', r, s', -, hx, -⟩, -⟩ := hT.2
  rw [heq] at hx
  simp only [show defL.doms = [Term.nat] from rfl, show defL.cod = codL from rfl, show defL.body = bodyL from rfl] at hx
  have hsc := scopeOf_startL _ hd ρ φ m
  obtain ⟨rfl, -⟩ := runT_bodyL_proof _ hb ρ φ true _ _ hsc hx
  have hlive := LeafE.liveLabels_startU (P.ctx dm (chainDecisions F) Γ w.st₁) ρ φ [.nat] codL [.el0 Nat m]
    (by rw [psG_L _ ρ φ hd]; intro p hp; simp [psI] at hp; subst hp; rfl)
  unfold fixBodyU fixBodyWith
  dsimp only
  simp only [show defL.doms = [Term.nat] from rfl, show defL.cod = codL from rfl, show defL.body = bodyL from rfl]
  generalize hG : List.foldl (fixStep (fbG (P.ctx dm (chainDecisions F) Γ w.st₁) ρ φ [.nat] codL)) _
    ([Sem.el0 Nat m].zip (psG (P.ctx dm (chainDecisions F) Γ w.st₁) ρ φ [.nat])) = G
  have hs₂ : startU (P.ctx dm (chainDecisions F) Γ w.st₁) ρ φ [.nat] codL [.el0 Nat m] = G.1 := by rw [← hG]; rfl
  have hc₂ : G.2.2 = [] := by
    rw [← hG]
    exact Leaf.foldl_fixStep_cells _ _ _ [] [] (fun p hp => by
      rw [psG_L _ ρ φ hd] at hp; simp [psI] at hp; rw [hp])
  obtain ⟨s₂, acc, cells⟩ := G
  simp only at hs₂ hc₂
  subst hc₂
  have her : fnErasedD (fbG (P.ctx dm (chainDecisions F) Γ w.st₁) ρ φ [.nat] codL).2.2 = true := by
    unfold fbG; dsimp only; rw [codDecl_L _ hd]; rfl
  rw [her]
  simp only [SM.bodyRun, SM.stmtIf, if_true]
  rw [← hs₂, hx]
  simp only [Option.map_some]
  rw [hlive]
  simp only [List.filter_nil]
  have hE : EndsOk (P.ctx dm (chainDecisions F) Γ w.st₁) φ []
      (startU (P.ctx dm (chainDecisions F) Γ w.st₁) ρ φ [.nat] codL [.el0 Nat m]) := trivial
  simp only [hE, if_true]
  refine ⟨_, rfl, ⟨?_, fun i p hi hr => ?_⟩, fun h => ?_, ?_⟩
  · show Sem.proof ∈ₛ[dm.read] (outG _ ρ φ [.nat] codL).cod [.el0 Nat m]
    rw [codL_at _ ρ φ hd m]
    exact ⟨⟨rfl⟩, rfl⟩
  · rw [psG_L _ ρ φ hd] at hi
    rcases i with _ | i
    · simp [psI] at hi; subst hi; cases hr
    · simp [psI] at hi
  · cases h
  · rw [psG_L _ ρ φ hd]; rfl

end

/-! ## Stability: `L`'s parts are the same at every two tables deciding its code alike -/

section
variable (K : RunCtx) (D' : Decisions) (ρ : Assignment) (φ : Future)

/-- A read of a place decided data, as a move or a copy alike at two tables, runs alike. -/
theorem runT_place_D {sc : List DeclInfo} {p : Place} (hfl : K.D.flags sc (.place p) = (false, false))
    (hfl' : D'.flags sc (.place p) = (false, false)) (hc : K.D.copy (K.D.placeDecl sc p) = D'.copy (D'.placeDecl sc p))
    (tl : Bool) (hint : TyS) (s : SState) (hs : scopeOf s = sc) :
    runT K ρ φ tl hint (.place p) s = runT { K with D := D' } ρ φ tl hint (.place p) s := by
  rw [runT_place K ρ φ tl hint p s (by rw [hs]; exact hfl),
    runT_place { K with D := D' } ρ φ tl hint p s (by rw [hs]; exact hfl')]
  show SM.guarded _ (readPlace K φ p (K.D.copy (K.D.placeDecl (scopeOf s) p))) s =
    SM.guarded _ (readPlace { K with D := D' } φ p (D'.copy (D'.placeDecl (scopeOf s) p))) s
  rw [hs, hc]
  rfl

open Classical in
/-- The reference's `Eq` clause as a function of its three sub-runs. -/
noncomputable def eqRun (R : DataRead) (rA ra rb : SM Res) : SM Res := SM.onCopy do
  let (TA, _) ← rA
  let (va, _) ← SM.onCopy ra
  let (vb, _) ← SM.onCopy rb
  fun s => if EqOk R TA va vb then some ((.ty (TyM.prop (va = vb)), .plain (TyM.univ 0)), s) else none

theorem runT_eq_eqRun (tl : Bool) (hint : TyS) (A a b : Term) :
    runT K ρ φ tl hint (.eq A a b) = eqRun K.dm.read (runT K ρ φ false (.plain .err) A)
      (runT K ρ φ false (.plain .err) a) (runT K ρ φ false (.plain .err) b) := by
  funext s; rw [runT]; rfl

/-- `eqRun` at a state, from its sub-runs at that state (the type's run keeping the state). -/
theorem eqRun_congr {R : DataRead} {rA rA' ra ra' rb rb' : SM Res} {s : SState} (hA : rA s = rA' s)
    (ha : ra s = ra' s) (hb : rb s = rb' s) (hkeep : ∀ x s', rA s = some (x, s') → s' = s) :
    eqRun R rA ra rb s = eqRun R rA' ra' rb' s := by
  unfold eqRun SM.onCopy
  simp only [bind]
  rw [← hA]
  rcases h : rA s with _ | ⟨x, s'⟩
  · rfl
  · rw [hkeep x s' h]
    simp only [Option.map_some]
    rw [← ha]
    rcases h2 : ra s with _ | ⟨y, s''⟩
    · rfl
    · simp only [Option.map_some]
      rw [← hb]

/-- `Eq(Nat, n, n)` runs alike at two tables meeting `DecL` and `DecL0`, at the frames it is read in. -/
theorem runT_codL_D (h : DecL K.D) (h' : DecL D') (h0 : DecL0 K.D) (h0' : DecL0 D') (tl : Bool) (hint : TyS)
    (s : SState) (hs : scopeOf s = [] ∨ scopeOf s = [.other]) :
    runT K ρ φ tl hint codL s = runT { K with D := D' } ρ φ tl hint codL s := by
  have hp : runT K ρ φ false (.plain .err) (.place (.var 0)) s =
      runT { K with D := D' } ρ φ false (.plain .err) (.place (.var 0)) s := by
    rcases hs with hs | hs
    · exact runT_place_D K D' ρ φ h0.1 h0'.1 (by rw [h0.2, h0'.2, h.2.2.2.2.2.2, h'.2.2.2.2.2.2]) _ _ s hs
    · exact runT_place_D K D' ρ φ h.2.2.2.2.1 h'.2.2.2.2.1
        (by rw [h.2.2.2.2.2.1, h'.2.2.2.2.2.1, h.2.2.2.2.2.2, h'.2.2.2.2.2.2]) _ _ s hs
  unfold codL
  rw [runT_eq_eqRun, runT_eq_eqRun]
  exact eqRun_congr (by rw [ColumnI.runT_nat, ColumnI.runT_nat]) hp hp
    (fun x s' e => by rw [ColumnI.runT_nat] at e; cases e; rfl)

theorem outG_L_D (h : DecL K.D) (h' : DecL D') (h0 : DecL0 K.D) (h0' : DecL0 D') :
    outG K ρ φ [.nat] codL = outG { K with D := D' } ρ φ [.nat] codL := by
  unfold outG codOf
  rw [bindsOf_L K ρ φ h, bindsOf_L { K with D := D' } ρ φ h']
  simp only [codL]
  congr 1
  funext acc
  have hs : scopeOf (extendBy formG [(fun _ => .plain TyM.nat, .other)] ([Term.nat].map Term.isRefTy) acc) = [] ∨
      scopeOf (extendBy formG [(fun _ => .plain TyM.nat, .other)] ([Term.nat].map Term.isRefTy) acc) = [.other] := by
    rcases acc with _ | ⟨a, _ | ⟨b, rest⟩⟩
    · exact .inl rfl
    · exact .inr rfl
    · exact .inr rfl
  simp only [run]
  rw [show Term.eq Term.nat (.place (.var 0)) (.place (.var 0)) = codL from rfl,
    show codL.refBody = codL from rfl, runT_codL_D K D' ρ φ h h' h0 h0' false _ _ hs]

/-- The body's run alike at two tables meeting `DecLB`, at the frames the closure runs it in. -/
theorem runT_bodyL_D (hb : DecLB K.D) (hb' : DecLB D') (tl : Bool) (hint : TyS) (s : SState)
    (hs : scopeOf s = RIu ∨ scopeOf s = RU) :
    runT K ρ φ tl hint bodyL s = runT { K with D := D' } ρ φ tl hint bodyL s := by
  have e1 : K.D.flags (scopeOf s) (.ctor "True" 0 ⟨"I"⟩ [] []) = D'.flags (scopeOf s) (.ctor "True" 0 ⟨"I"⟩ [] []) := by
    rcases hs with hs | hs
    · rw [hs]; exact hb.1.trans hb'.1.symm
    · rw [hs]; exact hb.2.trans hb'.2.symm
  unfold bodyL
  rw [runT, runT]
  show SM.erasedIf (K.D.flags (scopeOf s) _) _ s = SM.erasedIf (D'.flags (scopeOf s) _) _ s
  rw [e1]
  simp only [runParams, runFields]  -- REFOUND (lead99): the parameters' and fields' runs at [] by their equations (closes; the old rfl dropped)

/-- The frames the closure runs `L`'s body in, at any argument list: the slot alone, or the slot and the parameter. -/
theorem scopeOf_startL_any (h : DecL K.D) (args : List Sem) :
    scopeOf ((args.zip (psG K ρ φ [.nat])).foldl (fixStep (fbG K ρ φ [.nat] codL)) (formG.under.pushBind unitSlot, [], [])).1 = RIu ∨
      scopeOf ((args.zip (psG K ρ φ [.nat])).foldl (fixStep (fbG K ρ φ [.nat] codL)) (formG.under.pushBind unitSlot, [], [])).1 = RU := by
  rw [psG_L K ρ φ h]
  unfold fbG
  rw [bindsOf_L K ρ φ h]
  rcases args with _ | ⟨x, rest⟩
  · exact .inr rfl
  · left
    simp only [psI, List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil]
    rfl

/-- **`L`'s closure function is the same at every two tables deciding its code alike** (PROVED). -/
theorem GG_L_D (h : DecL K.D) (h' : DecL D') (h0 : DecL0 K.D) (h0' : DecL0 D') (hb : DecLB K.D) (hb' : DecLB D') :
    GG K ρ φ [⟨"n"⟩] [.nat] codL none bodyL = GG { K with D := D' } ρ φ [⟨"n"⟩] [.nat] codL none bodyL := by
  have ho := outG_L_D K D' ρ φ h h' h0 h0'
  have hf : fbG K ρ φ [.nat] codL = fbG { K with D := D' } ρ φ [.nat] codL := by
    unfold fbG
    rw [bindsOf_L K ρ φ h, bindsOf_L { K with D := D' } ρ φ h', codDecl_L K h, codDecl_L { K with D := D' } h']
    congr 2
    funext acc
    unfold fixCod
    rw [show codOf K ρ φ formG [(fun _ => .plain TyM.nat, .other)] ([Term.nat].map Term.isRefTy) codL =
      outG K ρ φ [.nat] codL by unfold outG; rw [bindsOf_L K ρ φ h]]
    rw [show codOf { K with D := D' } ρ φ formG [(fun _ => .plain TyM.nat, .other)] ([Term.nat].map Term.isRefTy) codL =
      outG { K with D := D' } ρ φ [.nat] codL by unfold outG; rw [bindsOf_L { K with D := D' } ρ φ h'], ho]
  unfold GG
  rw [fixG_none, fixG_none, hf, psG_L K ρ φ h, psG_L { K with D := D' } ρ φ h', ho]
  funext args
  unfold fixBodyU fixBodyWith
  dsimp only
  have hsc := scopeOf_startL_any { K with D := D' } ρ φ h' args
  rw [psG_L { K with D := D' } ρ φ h'] at hsc
  have hsc' : scopeOf ((args.zip psI).foldl (fixStep (fbG { K with D := D' } ρ φ [.nat] codL))
      (formG.under.pushBind unitSlot, [], [])).1 = RIu ∨
      scopeOf ((args.zip psI).foldl (fixStep (fbG { K with D := D' } ρ φ [.nat] codL))
      (formG.under.pushBind unitSlot, [], [])).1 = RU := hsc
  have her : fnErasedD (fbG { K with D := D' } ρ φ [.nat] codL).2.2 = true := by
    unfold fbG; dsimp only; rw [codDecl_L { K with D := D' } h']; rfl
  rw [her]
  simp only [SM.bodyRun, SM.stmtIf, if_true]
  rw [runT_bodyL_D K D' ρ φ hb hb' _ _ _ hsc']
  rfl

end

section
variable {dm : DataModel} {Γ : List IndDecl}

/-- **`FixNStableAt` at `L`** (PROVED, at every witness and final state whose declarations are the library's: the
check's end state and the item's final state both are, `L_check_inv`): both tables are the chain's, meeting `DecL`,
`DecL0` (at every state) and `DecLB` (at the library's declarations); the parts are the same (`GG_L_D`). -/
theorem fixNStable_L (P : ProgState) (st' : MState) (w : FixWit) (hi1 : w.st₁.inds = libInds)
    (hi' : st'.inds = libInds) : FixNStableAt dm (chainDecisions F) Γ P defL st' w := by
  intro ρ φ
  have h1 : DecL (P.ctx dm (chainDecisions F) Γ w.st₁).D := decL_chain w.st₁
  have h2 : DecL (P.ctx dm (chainDecisions F) Γ st').D := decL_chain st'
  refine ⟨?_, ?_, ?_⟩
  · show psG (P.ctx dm (chainDecisions F) Γ w.st₁) ρ φ [.nat] = psG (P.ctx dm (chainDecisions F) Γ st') ρ φ [.nat]
    rw [psG_L _ ρ φ h1, psG_L _ ρ φ h2]
  · exact outG_L_D (P.ctx dm (chainDecisions F) Γ w.st₁) (chainDecisions F st') ρ φ h1 h2 (decL0_chain w.st₁)
      (decL0_chain st')
  · exact GG_L_D (P.ctx dm (chainDecisions F) Γ w.st₁) (chainDecisions F st') ρ φ h1 h2 (decL0_chain w.st₁)
      (decL0_chain st') (decLB_chain hi1) (decLB_chain hi')

end

end Ochr.Meaning.Steps.Form.Top.LT
