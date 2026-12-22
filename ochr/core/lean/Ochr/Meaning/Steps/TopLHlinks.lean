import Ochr.Meaning.Steps.TopLStart

/-!
# The acceptance test at `L`: the growth of the context by `L`'s meaning (`GlobGrowG`) and `hlinks_L` (lead56)

`L`'s `fix` term is read as a proof (`DecL`: the flags `(true, true)`, the sort `0`), so the program meaning stores
`•` for `L` (`defMeaning_L`: the reference's erased run of the closure), its type means `prop True` (the Π-type at sort
`0` is the proposition that the codomain holds at every number, here `a = a`: true, `piTyL_true`), and `•` is a member.
Every clause of `GlobalsOk` holds of `L`'s entry at every later context: `ty`, `fn` (the closure's run is the erased
one, `•` at `prop True`), `accepted` (`selfG` at sort `0` is `•`), `fixEq` (no `by`: a definition), `retKind` (an erased
body's result is label-free), `codeValFree`.
-/

namespace Ochr.Meaning.Steps.Form.Top.LT

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master
open Ochr.Consistency Ochr.Meaning.Assembly Ochr.Meaning.Steps.Form.FixEqDesc
open Ochr.Meaning.Steps.Form.ColumnI (psI outI stI unitB nB)

/-- `L`'s stored type. -/
abbrev piLt : Value := .tPi [] (.pi [⟨"n"⟩] [.nat] codL) []

section
variable (K : RunCtx) (ρ : Assignment) (φ : Future)

/-- **`L`'s type at sort `0` is `prop True`** at every table meeting `DecL`: the proposition that `a = a` at every
number `a`. -/
theorem piTyL_true (hd : DecL K.D) : piTyAt K.dm.read 0 psI (outG K ρ φ [.nat] codL) = TyM.prop True := by
  show TyM.prop (piProp K.dm.read psI [] _) = _
  congr 1
  refine propext ⟨fun _ => trivial, fun _ => ?_⟩
  refine piProp_of _ _ _ _ ?_
  intro rest hr
  obtain ⟨m, rfl⟩ := ColumnR.domMembers_one (show DomMembers K.dm.read psI rest from hr)
  show (if (outG K ρ φ [.nat] codL).isRef = true then False
    else ((outG K ρ φ [.nat] codL).cod ([] ++ [Sem.el0 Nat m])).true)
  rw [outL_isRef, List.nil_append, codL_at K ρ φ hd m]
  exact rfl

theorem piTG_L (hd : DecL K.D) : piTG K ρ φ [⟨"n"⟩] [.nat] codL = TyM.prop True := by
  unfold piTG; rw [psG_L K ρ φ hd, lG_L K hd, piTyL_true K ρ φ hd]

/-- At sort `0` the closure is `•`. -/
theorem selfG_L (hd : DecL K.D) : selfG K ρ φ [⟨"n"⟩] [.nat] codL none bodyL = .proof := by
  unfold selfG; rw [lG_L K hd]; rfl

/-- **The run of `L`'s `fix` term at its forming state**: erased (a proof), `•` at `prop True`. -/
theorem runT_fixL (hd : DecL K.D) (tl : Bool) :
    runT K ρ φ tl (.plain .err) fixL (stateOf 0 []) = some ((.proof, .plain (TyM.prop True)), stateOf 0 []) := by
  show runT K ρ φ tl (.plain .err) (.fix ⟨"L"⟩ [⟨"n"⟩] [.nat] codL none bodyL) (stateOf 0 []) = _
  rw [run_fix_def]
  have hfl : K.D.flags (scopeOf (stateOf 0 [])) (.fix ⟨"L"⟩ [⟨"n"⟩] [.nat] codL none bodyL) = (true, true) := hd.2.2.2.1
  have hfo : FoldOk (capStep K) (CapOk K φ) (capOrder (.fix ⟨"L"⟩ [⟨"n"⟩] [.nat] codL none bodyL)) (stateOf 0 []) := by
    rw [show capOrder (.fix ⟨"L"⟩ [⟨"n"⟩] [.nat] codL none bodyL) = [] from rfl]; exact trivial
  have hmem : closureAt K.dm.read (K.D.piSort (scopeOf (stateOf 0 [])) (.pi [⟨"n"⟩] [.nat] codL)) φ
      (runDoms K ρ φ (stateOf 0 []) [.nat])
      (codOf K ρ φ (stateOf 0 []) (bindsOf K ρ φ (stateOf 0 []) [.nat]) ([Term.nat].map Term.isRefTy) codL)
      (fixG K ρ φ (bindsOf K ρ φ (stateOf 0 []) [.nat],
        fixCod K ρ φ (stateOf 0 []) (bindsOf K ρ φ (stateOf 0 []) [.nat]) ([Term.nat].map Term.isRefTy) codL,
        K.D.typeDecl (K.D.teleDecls (scopeOf (stateOf 0 [])) [.nat]) codL) (K.D.piSort (scopeOf (stateOf 0 [])) (.pi [⟨"n"⟩] [.nat] codL))
        (stateOf 0 []) (runDoms K ρ φ (stateOf 0 []) [.nat])
        (codOf K ρ φ (stateOf 0 []) (bindsOf K ρ φ (stateOf 0 []) [.nat]) ([Term.nat].map Term.isRefTy) codL)
        (piTyAt K.dm.read (K.D.piSort (scopeOf (stateOf 0 [])) (.pi [⟨"n"⟩] [.nat] codL)) (runDoms K ρ φ (stateOf 0 []) [.nat])
          (codOf K ρ φ (stateOf 0 []) (bindsOf K ρ φ (stateOf 0 []) [.nat]) ([Term.nat].map Term.isRefTy) codL))
        (stateOf 0 []).nextLoan none bodyL) ∈ₛ[K.dm.read]
      piTyAt K.dm.read (K.D.piSort (scopeOf (stateOf 0 [])) (.pi [⟨"n"⟩] [.nat] codL)) (runDoms K ρ φ (stateOf 0 []) [.nat])
        (codOf K ρ φ (stateOf 0 []) (bindsOf K ρ φ (stateOf 0 []) [.nat]) ([Term.nat].map Term.isRefTy) codL) := by
    show closureAt K.dm.read (lG K [⟨"n"⟩] [.nat] codL) φ _ _ _ ∈ₛ[K.dm.read]
      piTyAt K.dm.read (lG K [⟨"n"⟩] [.nat] codL) (psG K ρ φ [.nat]) (outG K ρ φ [.nat] codL)
    rw [lG_L K hd, psG_L K ρ φ hd, piTyL_true K ρ φ hd]
    exact ⟨⟨trivial⟩, rfl⟩
  rw [hfl]
  simp only [SM.erasedIf, if_true]
  -- lead94 (the `.fix` clause's `PiOk`, measured): the lemma's type is well formed, by computation
  have hpk : PiOk K.dm.read (runDoms K ρ φ (stateOf 0 []) [.nat]) []
      (codOf K ρ φ (stateOf 0 []) (bindsOf K ρ φ (stateOf 0 []) [.nat]) ([Term.nat].map Term.isRefTy) codL) := by
    show PiOk K.dm.read (psG K ρ φ [.nat]) [] (outG K ρ φ [.nat] codL)
    rw [psG_L K ρ φ hd]
    refine ⟨rfl, fun a ha => ?_⟩
    obtain ⟨m, rfl⟩ := ha
    show ((outG K ρ φ [.nat] codL).cod ([] ++ [Sem.el0 Nat m])).level.isSome = true
    rw [List.nil_append, codL_at K ρ φ hd m]; rfl
  rw [if_pos ⟨hpk, hfo⟩, Steps.Form.Top.strictS_some K.dm.read _ _ hmem]
  have hcl : ∀ (ps : List PiDom) (out : PiCod) (g : List Sem → Option BodyOut),
      closureAt K.dm.read (K.D.piSort (scopeOf (stateOf 0 [])) (.pi [⟨"n"⟩] [.nat] codL)) φ ps out g = .proof := by
    intro ps out g
    rw [show K.D.piSort (scopeOf (stateOf 0 [])) (.pi [⟨"n"⟩] [.nat] codL) = 0 from hd.2.2.1]; rfl
  rw [hcl]

/-- `L`'s stored meaning at its stage: `•` at its stored type. -/
theorem defMeaning_L (hd : DecL K.D) :
    defMeaning (fun _ => .err) K defL piLt = some (.proof, globalTyS (fun _ => .err) K piLt) := by
  unfold defMeaning
  simp only [defL, List.isEmpty_cons, Bool.false_eq_true, if_false]
  rw [show (emptyState 0 : SState) = stateOf 0 [] from rfl, run]
  rw [show (Term.fix ⟨"L"⟩ [⟨"n"⟩] [.nat] codL none bodyL) = fixL from rfl, runT_fixL K _ _ hd]

theorem meanV_tPi_L (hd : DecL K.D) : (meanV K ρ noFuture (.plain .err) piLt).asTy = TyM.prop True := by
  have h1 : meanV K ρ noFuture (.plain .err) piLt =
      (match run K ρ noFuture (.plain .err) (.pi [⟨"n"⟩] [.nat] codL) (stateOf 0 []) with
        | some ((v, _), _) => Sem.ty v.asTy
        | none => .ty TyM.err) := by
    classical
    rw [piLt, meanV]  -- REFOUND (lead99): meanV at the Π-type value by its equation
    show (if CapsOk K.dm.read (capsVals K ρ noFuture []) (capsTys K ρ noFuture []) then
        match run K ρ noFuture (.plain .err) (.pi [⟨"n"⟩] [.nat] codL)
          (stateOf 0 (capsState (capsVals K ρ noFuture []) (capsTys K ρ noFuture []))) with
        | some ((v, _), _) => Sem.ty v.asTy
        | none => .ty TyM.err
      else .ty TyM.err) = _
    rw [capsVals, capsTys, if_pos (show CapsOk K.dm.read [] [] from trivial)]
    rfl
  have hok' : PiOk K.dm.read (runDoms K ρ noFuture (stateOf 0 []) [.nat]) []
      (codOf K ρ noFuture (stateOf 0 []) (bindsOf K ρ noFuture (stateOf 0 []) [.nat]) ([Term.nat].map Term.isRefTy) codL) := by
    show PiOk K.dm.read (psG K ρ noFuture [.nat]) [] (outG K ρ noFuture [.nat] codL)
    rw [psG_L K ρ noFuture hd]
    refine ⟨rfl, fun a ha => ?_⟩
    obtain ⟨m, rfl⟩ := ha
    show ((outG _ _ _ [.nat] codL).cod [.el0 Nat m]).level.isSome = true
    rw [codL_at _ _ _ hd m]; rfl
  rw [h1, run, run_pi_def, if_pos hok']
  show piTyAt K.dm.read (lG K [⟨"n"⟩] [.nat] codL) (psG K ρ noFuture [.nat]) (outG K ρ noFuture [.nat] codL) = _
  rw [psG_L K ρ noFuture hd, lG_L K hd, piTyL_true K ρ noFuture hd]

theorem globalTyS_L (hd : DecL K.D) : (globalTyS ρ K piLt).m = TyM.prop True := by
  unfold globalTyS Value.tyS
  rw [meanV_eq_mean]
  exact meanV_tPi_L K ρ hd

end

theorem find_gL {n : String} {g : GDef} (h : ([gL] : List GDef).find? (·.name == n) = some g) : n = "L" ∧ g = gL := by
  simp only [List.find?_cons, List.find?_nil] at h
  split at h
  · rename_i hn; cases h; exact ⟨(beq_iff_eq.mp hn).symm, rfl⟩
  · cases h

/-- The stage after `L`: Σ `L`'s entry, `L`'s meaning `•` at its stored type's meaning. -/
noncomputable def stageL (dm : DataModel) (Γ : List IndDecl) (P : ProgState) (st' : MState) : ProgState :=
  { globals := [gL], inds := st'.inds,
    means := [("L", (.proof, globalTyS (fun _ => .err) (P.ctx dm (chainDecisions F) Γ st') piLt))] }

/-- **An erased function's closure returns a label-free result** (`SM.bodyRun true`). -/
theorem fixBodyWith_label {K : RunCtx} {ρ : Assignment} {φ : Future} {fb : List PBind × PBind} {s : SState}
    {ps : List PiDom} {out : PiCod} {start : Nat} {body : Term} {sb : SBinding} {args : List Sem} {o : BodyOut}
    (her : fnErasedD fb.2.2 = true) (h : fixBodyWith K ρ φ fb s ps out start body sb args = some o) :
    o.retLabel = none := by
  unfold fixBodyWith at h
  dsimp only at h
  generalize hB : SM.bodyRun (fnErasedD fb.2.2) _ _ = B at h
  rcases B with _ | ⟨⟨r, R⟩, s₃⟩
  · cases h
  · obtain ⟨r₀, s₀, -, hcase⟩ := SM.bodyRun_some hB
    rcases hcase with ⟨hf, -⟩ | ⟨-, -, hR⟩
    · rw [her] at hf; cases hf
    · dsimp only at h
      simp only [Option.ite_none_right_eq_some] at h
      obtain ⟨-, h⟩ := h
      injection h with h
      rw [← h]
      simp only [Prod.mk.injEq] at hR
      show R.label = none
      rw [hR.2]

section
variable {dm : DataModel} {items : List Item}

/-- **`GlobGrowG` at `L`'s program** (PROVED from `GoalLG`, the goal's evaluation, which `L_check_inv` needs; no other
fact): after `L`'s check, at the context of every later check (its decisions a later state's: `DecL`, at every state),
`L`'s entry meets every clause of `GlobalsOk`. -/
theorem globGrow_L (hgoal : GoalLG) (dm : DataModel) (hr : ResolvesTo pq F items) :
    GlobGrowG dm (chainDecisions F) (indsOf {} F items) F items := by
  intro P d st' hin hrun _ _ _ _ hMM _ Dd cu hlater hcu
  obtain ⟨rfl, hPg, hPm, -⟩ := atStage_L hr hin
  have hrun' := hrun
  rw [hPg] at hrun'
  obtain ⟨-, -, -, -, -, -, -, -, hg', -⟩ := L_check_inv hgoal hrun'
  have hd0 : DecL (P.ctx dm (chainDecisions F) (indsOf {} F items) st').D := decL_chain st'
  have hstep : ProgState.step dm (chainDecisions F) (indsOf {} F items) (fun _ => .err) {} F P (.defn defL) =
      (stageL dm (indsOf {} F items) P st') := by
    unfold ProgState.step
    dsimp only
    rw [show ({ globals := P.globals, inds := P.inds, cfg := {} } : MState) = { globals := P.globals, inds := P.inds } from rfl,
      hrun]
    dsimp only
    have hT : ((st'.globals.find? (·.name == defL.name)).map (·.ty)).getD .bot = piLt := by
      rw [hg']; rfl
    rw [hT, defMeaning_L _ hd0, hg', hPm]
    rfl
  rw [hstep] at hMM hlater hcu ⊢
  obtain ⟨st'', rfl, -, -⟩ := hlater
  have hdK : DecL (chainDecisions F st'') := decL_chain st''
  have hRnot : ∀ x ∈ cu, x.1 ≠ "L" := fun x hx h => by
    have := hcu x hx
    rw [h] at this
    simp [ProgState.isGlobal, stageL] at this
  have hglob : (ctxAt dm (indsOf {} F items) (stageL dm (indsOf {} F items) P st')
        (chainDecisions F st'') cu).C.global "L" =
      (.proof, globalTyS (fun _ => .err) (P.ctx dm (chainDecisions F) (indsOf {} F items) st') piLt) := by
    rcases cu with _ | ⟨f, b, G⟩
    · rfl
    · have hf : f ≠ "L" := hRnot (f, b, G) rfl
      show (if "L" = f then G else _) = _
      rw [if_neg (Ne.symm hf)]
      rfl
  have hcur : ∀ n, n = "L" → (ctxAt dm (indsOf {} F items) (stageL dm (indsOf {} F items) P st')
        (chainDecisions F st'') cu).cur.map (·.1) ≠ some n := by
    intro n hn e
    subst hn
    rcases cu with _ | ⟨f, b, G⟩
    · cases e
    · simp only [ctxAt, Option.map_some, Option.some.injEq] at e
      exact hRnot (f, b, G) rfl e
  have hty : (globalTyS (fun _ => .err) (P.ctx dm (chainDecisions F) (indsOf {} F items) st') piLt).m = TyM.prop True :=
    globalTyS_L _ _ hd0
  refine ⟨fun n g hf _ ρ => ?_, fun n g hf hn => ?_, fun n g t hf ht _ ρ φ => ?_, fun n g hf _ => ?_,
    fun n g b hf hc => ?_, fun n g b hf hc => ?_, fun n gd self hs ds c dec body hf hc hfn ρ φ args ha => ?_,
    fun n gd self hs ds c dec body hf hc hfn Δ ρ φ => ?_, fun n gd self hs ds c dec body hf hc hfn => ?_,
    fun n g t hf ht => ?_, fun n g hf => ?_⟩
  · obtain ⟨rfl, rfl⟩ := find_gL hf
    rw [hglob]
    show _ = (meanV _ ρ noFuture (.plain .err) piLt).asTy
    rw [meanV_tPi_L _ ρ hdK, hty]
  · obtain ⟨rfl, rfl⟩ := find_gL hf; cases hn
  · obtain ⟨rfl, rfl⟩ := find_gL hf
    simp only [gL, fnEntry, defL, Option.some.injEq] at ht; subst ht
    rw [hglob]
    refine ⟨?_, fun r s' hrun => ?_⟩
    · rw [RT.meanV_clo_nil, show (Term.fix ⟨"L"⟩ [⟨"n"⟩] [.nat] codL none bodyL) = fixL from rfl, runT_fixL _ ρ φ hdK false]
    · rw [run, show (Term.fix ⟨"L"⟩ [⟨"n"⟩] [.nat] codL none bodyL) = fixL from rfl, runT_fixL _ ρ φ hdK false] at hrun
      injection hrun with hrun
      rw [← (Prod.mk.inj hrun).1, hty]
      rfl
  · obtain ⟨rfl, rfl⟩ := find_gL hf
    rw [hglob]
    exact hMM "L" _ _ (List.mem_singleton.2 rfl)
  · obtain ⟨rfl, rfl⟩ := find_gL hf
    exact absurd (by rw [hc]; rfl) (hcur "L" rfl)
  · obtain ⟨rfl, rfl⟩ := find_gL hf
    exact absurd (by rw [hc]; rfl) (hcur "L" rfl)
  · obtain ⟨rfl, rfl⟩ := find_gL hf
    simp only [gL, fnEntry, defL, Option.some.injEq, Term.fix.injEq] at hfn
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hfn
    rfl
  · obtain ⟨rfl, rfl⟩ := find_gL hf
    simp only [gL, fnEntry, defL, Option.some.injEq, Term.fix.injEq] at hfn
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hfn
    rw [hglob]
    refine ⟨(selfG_L _ ρ φ hdK).symm, ?_, ?_⟩
    · rw [piTG_L _ ρ φ hdK, hty]
    · exact hMM "L" _ _ (List.mem_singleton.2 rfl)
  · obtain ⟨rfl, rfl⟩ := find_gL hf
    simp only [gL, fnEntry, defL, Option.some.injEq, Term.fix.injEq] at hfn
    obtain ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩ := hfn
    intro ρ φ piT args o _ hrun
    rw [fixG_none] at hrun
    have her : fnErasedD ((ctxAt dm (indsOf {} F items) (stageL dm (indsOf {} F items) P st') (chainDecisions F st'') cu).D.typeDecl
        ((ctxAt dm (indsOf {} F items) (stageL dm (indsOf {} F items) P st') (chainDecisions F st'') cu).D.teleDecls
          (scopeOf formG) [.nat]) codL) = true := by
      rw [codDecl_L _ hdK]; rfl
    rw [fixBodyWith_label her hrun]
    rfl
  · obtain ⟨rfl, rfl⟩ := find_gL hf
    simp only [gL, fnEntry, defL, Option.some.injEq] at ht; subst ht; rfl
  · -- (e4): the function's type is its own Π as written (`fnEntry`)
    obtain ⟨rfl, rfl⟩ := find_gL hf
    exact ⟨fun self hs ds c dec body ht => (by cases ht; rfl), fun _ => ⟨_, _, _, _, _, rfl⟩⟩

/-- **`ConstG` at `L`'s program** (PROVED, vacuous: its only definition has a parameter). -/
theorem constG_L (dm : DataModel) (hr : ResolvesTo pq F items) :
    ConstG dm (chainDecisions F) (indsOf {} F items) F items := by
  intro P d st' hin hd
  obtain ⟨rfl, -, -, -⟩ := atStage_L hr hin
  cases hd

/-- `L` declares no `by`, so the knot's route is vacuous at its program. -/
theorem fixG_L (dm : DataModel) (hr : ResolvesTo pq F items) :
    FixG dm (chainDecisions F) (indsOf {} F items) F items := by
  intro P d st' hin _ _ _ _ _ _ hds
  obtain ⟨rfl, -, -, -⟩ := atStage_L hr hin
  cases hds

end

/-- `L`'s generic start state is clean (`StClean`): as `Idn`'s, the goal `⊤` closed. -/
theorem stClean_st0L (I : List IndDecl) (u : Nat) : StClean (st0L I u) := by
  have hnat : TyClean 1 .tNat := tyClean_of_closed (by decide) (by decide)
  have htop : TyClean 1 (.tInd "True" []) := tyClean_of_closed (by decide) (by decide)
  have hunit : TyClean 1 .tUnit := tyClean_of_closed (by decide) (by decide)
  have hu : TyClean 1 .unit := tyClean_of_closed (by decide) (by decide)
  have ha : ValClean 1 (.abs 0) :=
    ⟨fun σ h => by simp [Value.hasAbs, Value.anyAtom, BEq.beq, Value.beq] at h; omega, by decide⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro fr hfr
    simp [st0L, stI, Env.erase, Frame.erase] at hfr
    rcases hfr with rfl | rfl
    · simp
    · refine ⟨by simp, ?_⟩
      intro b hb
      simp [unitB, nB] at hb
      rcases hb with rfl | rfl
      · exact ⟨⟨hu.1, rfl⟩, fun T e => by cases e; exact hunit, fun P ws j e => by cases e⟩
      · exact ⟨⟨ha, rfl⟩, fun T e => by cases e; exact hnat, fun P ws j e => by cases e⟩
  · intro T hT; simp [st0L, stI] at hT; subst hT; exact hnat
  · intro G hG; simp [st0L, stI] at hG; subst hG; exact htop
  · intro σ r h; simp [st0L, stI] at h
  · intro σ r h; simp [st0L, stI] at h
  · intro m σ h; simp [st0L, stI] at h
  · exact ⟨fun g hg' => by simp [st0L, stI] at hg', by first | rfl | simp [CounterAligned, st0L, stI]⟩

section
variable {items : List Item}

/-- **`FixNG` at `L`'s program** (PROVED from `MachineClean` (the continuation's cleanliness, `keepsCleanFixFrom`, at
`start = some` the start's environment) and `GoalLG` (the goal's evaluation)): the witness of `L`'s check inverted
(`L_check_inv`, `start = some`: `L` returns proofs), and the nine links, the leaf OUTRIGHT. -/
theorem fixNG_L (hcl : MachineClean) (hgoal : GoalLG) (dm : DataModel) (hr : ResolvesTo pq F items) :
    FixNG dm (chainDecisions F) (indsOf {} F items) F items := by
  intro P d st' hin _ _ hrun _ hfaith hcov hΓP
  obtain ⟨rfl, hPg, hPm, hPi⟩ := atStage_L hr hin
  have hrun' := hrun
  rw [hPg] at hrun'
  obtain ⟨n, bh, u, st₁, pt, hct, hg1, hi1, hg', hi'⟩ := L_check_inv hgoal hrun'
  refine ⟨⟨n, st0L P.inds u, st₁, bh, false, some (st0L P.inds u).env⟩, ?_, fixFits_L P st',
    fixNStart_L hPg hPm hPi hfaith hcov hΓP _ u rfl hi1, fixNCongr_L P _, fixNLeaf_L P _ (hi1.trans hPi),
    fixNStable_L P st' _ (hi1.trans hPi) (hi'.trans hPi), fixParts_L P st', fixClosed_L, fixFlag_L P st'⟩
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, (by show 0 < 2; omega), rfl, by rw [hPg]; rfl, rfl, ⟨pt, hct⟩,
    fun v T => RT.grows_fixCont n "L" _ v T, fun v T => keepsTab_fixCont n "L" _ v T,
    keepsCleanFixFrom hcl (stClean_st0L P.inds u) (.inr rfl) n "L", stClean_st0L P.inds u,
    valsOk_of_valFree _ _ (by decide), by rw [hg', hPg]; rfl, by rw [hg']; rfl⟩

/-- **The links of the top at `L`'s program, a LEMMA (a function whose calls are erased), without `by`** (`hlinks`
exactly as `consistency_of_master` takes it): PROVED but for TWO facts: `MachineClean` (the checker keeps every value
clean, docs/31 D311, about the checker alone; as at every function so far) and `GoalLG` (`Eq(Nat, σ0, σ0)` evaluates
to `⊤` at `L`'s generic state, the state as it was: a fact about one run of the checker, guarded over a grid by
`native_decide`, `Guard.goalLG_guard`; not proved because the inversion exhausts the elaborator). No leaf fact: the
leaf at `L` is proved outright. -/
theorem hlinks_L (hcl : MachineClean) (hgoal : GoalLG) :
    ∀ items, ResolvesTo pq F items →
    ∀ dm, (∀ d' ∈ indsOf {} F items, dm.covers d') →
      (∀ k, k ≤ items.length → DataFaithful dm (chainDecisions F) (indsOf {} F items)
        (progMeaning dm (chainDecisions F) (indsOf {} F items) (fun _ => .err) {} F (items.take k))) →
      TopLinks dm (chainDecisions F) (indsOf {} F items) F items :=
  fun _ hr dm _ _ => ⟨constG_L dm hr, fixG_L dm hr, fixNG_L hcl hgoal dm hr, globGrow_L hgoal dm hr⟩

end

end Ochr.Meaning.Steps.Form.Top.LT
