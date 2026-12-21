import Ochr.Meaning.Steps.TopIRetCE
import Ochr.Meaning.Steps.TopKeeps

/-!
# The acceptance test at `Idn`: the growth of the context by `Idn`'s meaning (`GlobGrowG`) and `hlinks_I` (lead51)

From `Idn`'s closure computed at every number (`fixBodyU_Id`): its function at every context with `DecI` is `m ↦ m`, so
its stored meaning is every later context's closure (`fn`, `accepted`), a member of its type, its fixpoint equation a
definition (no `by`), its result unlabelled at its data codomain (`retKind`, restated at `formG`, docs/31 D298).
-/

namespace Ochr.Meaning.Steps.Form.Top.IT

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master
open Ochr.Consistency Ochr.Surface Ochr.Meaning.Assembly Ochr.Meaning.Steps.Form.FixEqDesc
open Ochr.Meaning.Steps.Form.ColumnI (psI outI)
open Ochr.Meaning.Steps.Form.Top.RT (closureAt_nat_congr meanV_clo_nil)
open Ochr.Meaning.Steps.Form.Top.Leaf (LeafReturnG LeafConvG LeafPopG)

/-- **`Idn`'s function is the identity at every number** (PROVED at every context with `DecI`). -/
theorem GG_Id (K : RunCtx) (hd : DecI K.D) (ρ : Assignment) (φ : Future) (m : Nat) :
    GG K ρ φ [⟨"n"⟩] [.nat] .nat none bodyId [.el0 Nat m] = some ⟨.el0 Nat m, [], none⟩ := by
  unfold GG
  rw [fixG_none, fbG_I K ρ φ hd, psG_I K ρ φ hd, outG_I]
  exact fixBodyU_Id K hd ρ φ m

theorem outGood_Id (R : DataRead) (m : Nat) : OutGood' R psI outI [.el0 Nat m] ⟨.el0 Nat m, [], none⟩ :=
  ⟨⟨⟨m, rfl⟩, fun i p hi hr => by
    rcases i with _ | i
    · simp [psI] at hi; subst hi; cases hr
    · simp [psI] at hi⟩, fun h => absurd h (by simp [outI]), rfl⟩

/-- **`Idn`'s function is good** (PROVED at every context with `DecI`). -/
theorem fnGood_Id (K : RunCtx) (hd : DecI K.D) (ρ : Assignment) (φ : Future) :
    FnGoodAt K ρ φ [⟨"n"⟩] [.nat] .nat none bodyId := by
  unfold FnGoodAt
  rw [psG_I K ρ φ hd, outG_I, lG_I K hd]
  refine ⟨⟨by decide, fun _ _ _ => Nat.le_refl 1⟩, fun a ha => ?_⟩
  obtain ⟨m, rfl⟩ := ColumnR.domMembers_one ha
  exact ⟨_, GG_Id K hd ρ φ m, outGood_Id _ m⟩

theorem selfG_mem_Id (K : RunCtx) (hd : DecI K.D) (ρ : Assignment) (φ : Future) :
    selfG K ρ φ [⟨"n"⟩] [.nat] .nat none bodyId ∈ₛ[K.dm.read] piTG K ρ φ [⟨"n"⟩] [.nat] .nat := by
  have hg := fnGood_Id K hd ρ φ
  exact Steps.closure_mem_of_total K.dm.read _ φ _ _ _ hg.1 hg.2

theorem capOrder_fixId : capOrder fixId = [] := rfl

/-- **The run of `Idn`'s `fix` term at its forming state** (under `DecI`): its closure at its type. -/
theorem runT_fixId (K : RunCtx) (hd : DecI K.D) (ρ : Assignment) (φ : Future) (tl : Bool) :
    runT K ρ φ tl (.plain .err) fixId (stateOf 0 []) =
      some ((selfG K ρ φ [⟨"n"⟩] [.nat] .nat none bodyId, .plain (piTG K ρ φ [⟨"n"⟩] [.nat] .nat)), stateOf 0 []) := by
  show runT K ρ φ tl (.plain .err) (.fix ⟨"Idn"⟩ [⟨"n"⟩] [.nat] .nat none bodyId) (stateOf 0 []) = _
  rw [run_fix_def]
  have hfl : K.D.flags (scopeOf (stateOf 0 [])) (.fix ⟨"Idn"⟩ [⟨"n"⟩] [.nat] .nat none bodyId) = (false, false) :=
    hd.2.2.2.1
  have hfm : fixMoves K (.fix ⟨"Idn"⟩ [⟨"n"⟩] [.nat] .nat none bodyId) (stateOf 0 []) = stateOf 0 [] := by
    unfold fixMoves; rw [show capOrder (.fix ⟨"Idn"⟩ [⟨"n"⟩] [.nat] .nat none bodyId) = [] from capOrder_fixId]; rfl
  rw [hfl, hfm, show capOrder (.fix ⟨"Idn"⟩ [⟨"n"⟩] [.nat] .nat none bodyId) = [] from capOrder_fixId]
  -- lead94 (the `.fix` clause's `PiOk`, measured): `Nat → Nat` is well formed, by computation
  have hpk : PiOk K.dm.read (runDoms K ρ φ (stateOf 0 []) [.nat]) []
      (codOf K ρ φ (stateOf 0 []) (bindsOf K ρ φ (stateOf 0 []) [.nat]) ([Term.nat].map Term.isRefTy) .nat) :=
    -- REFOUND (lead99): runDoms/codOf by their equations first (as Strict.WitnessFix.run_fix_of_mem's default)
    by simp only [runDoms, bindsOf, codOf, runBinds, run, runT, Term.refBody, Term.isRefTy]
       repeat (first | exact rfl | refine ⟨rfl, fun _ _ => ?_⟩)
  simp only [SM.erasedIf, SM.stmtIf, FoldOk, hpk, and_true, true_and, Bool.false_eq_true, if_false, if_true, ↓reduceIte]
  exact strictS_some K.dm.read (selfG K ρ φ [⟨"n"⟩] [.nat] .nat none bodyId, .plain (piTG K ρ φ [⟨"n"⟩] [.nat] .nat)) _
    (selfG_mem_Id K hd ρ φ)

/-- `Idn`'s stored meaning at its stage. -/
theorem defMeaning_Id (K : RunCtx) (hd : DecI K.D) :
    defMeaning (fun _ => .err) K defId (.tPi [] (.pi [⟨"n"⟩] [.nat] .nat) []) =
      some (selfG K (fun _ => .err) noFuture [⟨"n"⟩] [.nat] .nat none bodyId,
        globalTyS (fun _ => .err) K (.tPi [] (.pi [⟨"n"⟩] [.nat] .nat) [])) := by
  unfold defMeaning
  simp only [defId, List.isEmpty_cons, Bool.false_eq_true, if_false]
  rw [show (emptyState 0 : SState) = stateOf 0 [] from rfl, run]
  rw [show (Term.fix ⟨"Idn"⟩ [⟨"n"⟩] [.nat] .nat none bodyId) = fixId from rfl, runT_fixId K hd]

/-- **`Idn`'s closure is the same at every context with `DecI`, assignment and future.** -/
theorem selfG_Id_eq (K K' : RunCtx) (hd : DecI K.D) (hd' : DecI K'.D) (hdm : K'.dm = K.dm) (ρ ρ' : Assignment)
    (φ φ' : Future) :
    selfG K ρ φ [⟨"n"⟩] [.nat] .nat none bodyId = selfG K' ρ' φ' [⟨"n"⟩] [.nat] .nat none bodyId := by
  unfold selfG
  rw [psG_I K ρ φ hd, outG_I, lG_I K hd, psG_I K' ρ' φ' hd', outG_I, lG_I K' hd', hdm]
  exact closureAt_nat_congr _ φ φ' _ _ (fun m => by rw [GG_Id K hd, GG_Id K' hd'])
    (fun m o h => by rw [GG_Id K hd] at h; cases h; rfl)

theorem piTG_Id (K : RunCtx) (hd : DecI K.D) (ρ : Assignment) (φ : Future) :
    piTG K ρ φ [⟨"n"⟩] [.nat] .nat = piTyAt K.dm.read 1 psI outI := by
  unfold piTG; rw [psG_I K ρ φ hd, outG_I, lG_I K hd]

theorem meanV_tPi_Id (K : RunCtx) (hd : DecI K.D) (ρ : Assignment) :
    (meanV K ρ noFuture (.plain .err) (.tPi [] (.pi [⟨"n"⟩] [.nat] .nat) [])).asTy = piTyAt K.dm.read 1 psI outI := by
  have h1 : meanV K ρ noFuture (.plain .err) (.tPi [] (.pi [⟨"n"⟩] [.nat] .nat) []) =
      (match run K ρ noFuture (.plain .err) (.pi [⟨"n"⟩] [.nat] .nat) (stateOf 0 []) with
        | some ((v, _), _) => Sem.ty v.asTy
        | none => .ty TyM.err) := by
    classical
    rw [meanV]  -- REFOUND (lead99): meanV at the Π-type value by its equation
    show (if CapsOk K.dm.read (capsVals K ρ noFuture []) (capsTys K ρ noFuture []) then
        match run K ρ noFuture (.plain .err) (.pi [⟨"n"⟩] [.nat] .nat)
          (stateOf 0 (capsState (capsVals K ρ noFuture []) (capsTys K ρ noFuture []))) with
        | some ((v, _), _) => Sem.ty v.asTy
        | none => .ty TyM.err
      else .ty TyM.err) = _
    rw [capsVals, capsTys, if_pos (show CapsOk K.dm.read [] [] from trivial)]
    rfl
  have hok' : PiOk K.dm.read (runDoms K ρ noFuture (stateOf 0 []) [.nat]) []
      (codOf K ρ noFuture (stateOf 0 []) (bindsOf K ρ noFuture (stateOf 0 []) [.nat]) ([Term.nat].map Term.isRefTy) .nat) := by
    show PiOk K.dm.read (psG K ρ noFuture [.nat]) [] (outG K ρ noFuture [.nat] .nat)
    rw [psG_I K ρ noFuture hd, outG_I]; exact ⟨rfl, fun _ _ => rfl⟩
  rw [h1, run, run_pi_def, if_pos hok']
  show piTyAt K.dm.read (lG K [⟨"n"⟩] [.nat] .nat) (psG K ρ noFuture [.nat]) (outG K ρ noFuture [.nat] .nat) = _
  rw [psG_I K ρ noFuture hd, outG_I, lG_I K hd]

theorem globalTyS_Id (K : RunCtx) (hd : DecI K.D) (ρ : Assignment) :
    (globalTyS ρ K (.tPi [] (.pi [⟨"n"⟩] [.nat] .nat) [])).m = piTyAt K.dm.read 1 psI outI := by
  unfold globalTyS Value.tyS
  rw [meanV_eq_mean]
  exact meanV_tPi_Id K hd ρ

theorem find_gId {n : String} {g : GDef} (h : ([gId] : List GDef).find? (·.name == n) = some g) : n = "Idn" ∧ g = gId := by
  simp only [List.find?_cons, List.find?_nil] at h
  split at h
  · rename_i hn; cases h; exact ⟨(beq_iff_eq.mp hn).symm, rfl⟩
  · cases h

/-- The stage after `Idn`: Σ `Idn`'s entry, `Idn`'s meaning its closure at its stored type's meaning. -/
noncomputable def stageI (dm : DataModel) (Γ : List IndDecl) (P : ProgState) (st' : MState) : ProgState :=
  { globals := [gId], inds := st'.inds,
    means := [("Idn", (selfG (P.ctx dm (chainDecisions F) Γ st') (fun _ => .err) noFuture [⟨"n"⟩] [.nat] .nat none bodyId,
      globalTyS (fun _ => .err) (P.ctx dm (chainDecisions F) Γ st') (.tPi [] (.pi [⟨"n"⟩] [.nat] .nat) [])))] }

section
variable {dm : DataModel} {items : List Item}

/-- **`GlobGrowG` at `Idn`'s program** (PROVED, no fact): after `Idn`'s check, at the context of every later check
(its decisions a later state's, `DecI` at every state), `Idn`'s entry meets every clause of `GlobalsOk`: its stored type
means `Π(n : Nat). Nat` (`ty`); its stored meaning is every later context's closure (`fn`, `accepted`: `selfG_Id_eq`,
the function the identity at every number); a member (`mem`); its fixpoint equation a definition (`fixEq`, no `by`:
`rfl`); `retKind` at `formG` (restated, docs/31 D298) from the closure computed; `memBelow`, `const` vacuous;
`codeValFree`. -/
theorem globGrow_I (dm : DataModel) (hr : ResolvesTo pq F items) :
    GlobGrowG dm (chainDecisions F) (indsOf {} F items) F items := by
  intro P d st' hin hrun _ _ _ _ hMM _ Dd cu hlater hcu
  obtain ⟨rfl, hPg, hPm⟩ := atStage_I hr hin
  have hrun' := hrun
  rw [hPg] at hrun'
  obtain ⟨-, -, -, -, -, -, -, -, hg', -⟩ := I_check_inv hrun'
  have hd0 : DecI (P.ctx dm (chainDecisions F) (indsOf {} F items) st').D := decI_chain st'
  have hstep : ProgState.step dm (chainDecisions F) (indsOf {} F items) (fun _ => .err) {} F P (.defn defId) =
      (stageI dm (indsOf {} F items) P st') := by
    unfold ProgState.step
    dsimp only
    rw [show ({ globals := P.globals, inds := P.inds, cfg := {} } : MState) = { globals := P.globals, inds := P.inds } from rfl,
      hrun]
    dsimp only
    have hT : ((st'.globals.find? (·.name == defId.name)).map (·.ty)).getD .bot = .tPi [] (.pi [⟨"n"⟩] [.nat] .nat) [] := by
      rw [hg']; rfl
    rw [hT, defMeaning_Id _ hd0, hg', hPm]
    rfl
  rw [hstep] at hMM hlater hcu ⊢
  obtain ⟨st'', rfl, -, -⟩ := hlater
  have hdK : DecI (chainDecisions F st'') := decI_chain st''
  have hRnot : ∀ x ∈ cu, x.1 ≠ "Idn" := fun x hx h => by
    have := hcu x hx
    rw [h] at this
    simp [ProgState.isGlobal, stageI] at this
  have hglob : (ctxAt dm (indsOf {} F items) (stageI dm (indsOf {} F items) P st')
        (chainDecisions F st'') cu).C.global "Idn" =
      (selfG (P.ctx dm (chainDecisions F) (indsOf {} F items) st') (fun _ => .err) noFuture [⟨"n"⟩] [.nat] .nat none bodyId,
        globalTyS (fun _ => .err) (P.ctx dm (chainDecisions F) (indsOf {} F items) st') (.tPi [] (.pi [⟨"n"⟩] [.nat] .nat) [])) := by
    rcases cu with _ | ⟨f, b, G⟩
    · rfl
    · have hf : f ≠ "Idn" := hRnot (f, b, G) rfl
      show (if "Idn" = f then G else _) = _
      rw [if_neg (Ne.symm hf)]
      rfl
  have hcur : ∀ n, n = "Idn" → (ctxAt dm (indsOf {} F items) (stageI dm (indsOf {} F items) P st')
        (chainDecisions F st'') cu).cur.map (·.1) ≠ some n := by
    intro n hn e
    subst hn
    rcases cu with _ | ⟨f, b, G⟩
    · cases e
    · simp only [ctxAt, Option.map_some, Option.some.injEq] at e
      exact hRnot (f, b, G) rfl e
  have hselfeq : ∀ (K : RunCtx), DecI K.D → K.dm = dm → ∀ ρ φ,
      selfG (P.ctx dm (chainDecisions F) (indsOf {} F items) st') (fun _ => .err) noFuture [⟨"n"⟩] [.nat] .nat none bodyId =
        selfG K ρ φ [⟨"n"⟩] [.nat] .nat none bodyId :=
    fun K hK hKdm ρ φ => selfG_Id_eq _ K hd0 hK hKdm _ ρ _ φ
  have hty : (globalTyS (fun _ => .err) (P.ctx dm (chainDecisions F) (indsOf {} F items) st')
      (.tPi [] (.pi [⟨"n"⟩] [.nat] .nat) [])).m = piTyAt dm.read 1 psI outI := globalTyS_Id _ hd0 _
  refine ⟨fun n g hf _ ρ => ?_, fun n g hf hn => ?_, fun n g t hf ht _ ρ φ => ?_, fun n g hf _ => ?_,
    fun n g b hf hc => ?_, fun n g b hf hc => ?_, fun n gd self hs ds c dec body hf hc hfn ρ φ args ha => ?_,
    fun n gd self hs ds c dec body hf hc hfn Δ ρ φ => ?_, fun n gd self hs ds c dec body hf hc hfn => ?_,
    fun n g t hf ht => ?_, fun n g hf => ?_⟩
  · obtain ⟨rfl, rfl⟩ := find_gId hf
    rw [hglob]
    show _ = (meanV _ ρ noFuture (.plain .err) (.tPi [] (.pi [⟨"n"⟩] [.nat] .nat) [])).asTy
    rw [meanV_tPi_Id _ hdK ρ, hty]
    rfl
  · obtain ⟨rfl, rfl⟩ := find_gId hf; cases hn
  · obtain ⟨rfl, rfl⟩ := find_gId hf
    simp only [gId, fnEntry, defId, Option.some.injEq] at ht; subst ht
    rw [hglob]
    refine ⟨?_, fun r s' hrun => ?_⟩
    · rw [meanV_clo_nil, show (Term.fix ⟨"Idn"⟩ [⟨"n"⟩] [.nat] .nat none bodyId) = fixId from rfl, runT_fixId _ hdK ρ φ false]
      exact hselfeq _ hdK rfl ρ φ
    · rw [run, show (Term.fix ⟨"Idn"⟩ [⟨"n"⟩] [.nat] .nat none bodyId) = fixId from rfl, runT_fixId _ hdK ρ φ false] at hrun
      injection hrun with hrun
      rw [← (Prod.mk.inj hrun).1]
      show piTG _ ρ φ [⟨"n"⟩] [.nat] .nat = _
      rw [piTG_Id _ hdK ρ φ, hty]
      rfl
  · obtain ⟨rfl, rfl⟩ := find_gId hf
    rw [hglob]
    exact hMM "Idn" _ _ (List.mem_singleton.2 rfl)
  · obtain ⟨rfl, rfl⟩ := find_gId hf
    exact absurd (by rw [hc]; rfl) (hcur "Idn" rfl)
  · obtain ⟨rfl, rfl⟩ := find_gId hf
    exact absurd (by rw [hc]; rfl) (hcur "Idn" rfl)
  · obtain ⟨rfl, rfl⟩ := find_gId hf
    simp only [gId, fnEntry, defId, Option.some.injEq, Term.fix.injEq] at hfn
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hfn
    rfl
  · obtain ⟨rfl, rfl⟩ := find_gId hf
    simp only [gId, fnEntry, defId, Option.some.injEq, Term.fix.injEq] at hfn
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hfn
    rw [hglob]
    refine ⟨hselfeq _ hdK rfl ρ φ, ?_, ?_⟩
    · rw [piTG_Id _ hdK ρ φ, hty]; rfl
    · exact hMM "Idn" _ _ (List.mem_singleton.2 rfl)
  · obtain ⟨rfl, rfl⟩ := find_gId hf
    simp only [gId, fnEntry, defId, Option.some.injEq, Term.fix.injEq] at hfn
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hfn
    intro ρ φ piT args o ha hrun
    have hdK' : DecI (ctxAt dm (indsOf {} F items) (stageI dm (indsOf {} F items) P st') (chainDecisions F st'') cu).D := hdK
    change DomMembers _ (psG _ ρ φ [.nat]) args at ha
    rw [psG_I _ ρ φ hdK'] at ha
    obtain ⟨m, rfl⟩ := ColumnR.domMembers_one ha
    change fixG _ ρ φ (fbG _ ρ φ [.nat] .nat) (lG _ [⟨"n"⟩] [.nat] .nat) formG (psG _ ρ φ [.nat]) (outG _ ρ φ [.nat] .nat)
      piT 0 none bodyId [.el0 Nat m] = some o at hrun
    rw [fixG_none, fbG_I _ ρ φ hdK', psG_I _ ρ φ hdK', outG_I, fixBodyU_Id _ hdK' ρ φ m] at hrun
    cases hrun
    show false = (outG _ ρ φ [.nat] .nat).isRef
    rw [outG_I]; rfl
  · obtain ⟨rfl, rfl⟩ := find_gId hf
    simp only [gId, fnEntry, defId, Option.some.injEq] at ht; subst ht; rfl
  · -- (e4): the function's type is its own Π as written (`fnEntry`)
    obtain ⟨rfl, rfl⟩ := find_gId hf
    exact ⟨fun self hs ds c dec body ht => (by cases ht; rfl), fun _ => ⟨_, _, _, _, _, rfl⟩⟩

/-- **`ConstG` at `Idn`'s program** (PROVED, vacuous: its only definition has a parameter). -/
theorem constG_I (dm : DataModel) (hr : ResolvesTo pq F items) :
    ConstG dm (chainDecisions F) (indsOf {} F items) F items := by
  intro P d st' hin hd
  obtain ⟨rfl, -, -⟩ := atStage_I hr hin
  cases hd

/-- `Idn` declares no `by`, so the knot's route is vacuous at its program. -/
theorem fixG_I (dm : DataModel) (hr : ResolvesTo pq F items) :
    FixG dm (chainDecisions F) (indsOf {} F items) F items := by
  intro P d st' hin _ _ _ _ _ _ hds
  obtain ⟨rfl, -, -⟩ := atStage_I hr hin
  cases hds

end

/-- **`checkFix`'s continuation keeps the tables' invariant at `Idn`'s name**: PROVED (`Top.keepsTab_fixCont`, from the
whole-machine fact `Machine.machineKeeps`, docs/31 D308). -/
theorem keepsTabFixI : KeepsTabFixI := fun n v T => keepsTab_fixCont n "Idn" none v T

/-- **The links of the top at `Idn`'s program, a function WITHOUT `by`** (`hlinks` exactly as `consistency_of_master`
takes it): PROVED but for FOUR facts, none about `Idn`: `MachineClean` (the checker keeps every value clean, docs/31
D311, about the checker alone; NOT proved; `KeepsCleanFix` is a theorem from it) and the general leaf facts `LeafReturnG`, `LeafConvG`, `LeafPopG` (docs/31 D286 to
D291); `KeepsTabFixI` PROVED (docs/31 D308). Its growth link needed `RetKindG` restated at `formG` (docs/31 D298). -/
theorem hlinks_I (hcl : MachineClean) (hRet : LeafReturnG) (hConv : LeafConvG) (hPop : LeafPopG) :
    ∀ items, ResolvesTo pq F items →
    ∀ dm, (∀ d' ∈ indsOf {} F items, dm.covers d') →
      (∀ k, k ≤ items.length → DataFaithful dm (chainDecisions F) (indsOf {} F items)
        (progMeaning dm (chainDecisions F) (indsOf {} F items) (fun _ => .err) {} F (items.take k))) →
      TopLinks dm (chainDecisions F) (indsOf {} F items) F items :=
  fun _ hr dm _ _ => ⟨constG_I dm hr, fixG_I dm hr, fixNG_I keepsTabFixI (keepsCleanFix hcl) hRet hConv hPop dm hr, globGrow_I dm hr⟩

end Ochr.Meaning.Steps.Form.Top.IT
