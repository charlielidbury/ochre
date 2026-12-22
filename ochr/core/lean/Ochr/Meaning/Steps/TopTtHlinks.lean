import Ochr.Meaning.Steps.TopTtCheck

/-!
# The acceptance test at a PROOF CONSTANT, `def tt : True := refl`: the links of the top (lead57, 2026-11-30)

`hlinks_tt`: `consistency_of_master`'s links at the library and `tt`. The constant's four links at the witness the
check's inversion gives (`tt_check_inv`: the body's value `⋆` at `⊤`, the stored value `⋆`), the growth of the context
by `tt`'s entry, and the two function routes (vacuous: `tt` has no parameter).

What is new against `one` (a data constant): the checker's value is the proof token `⋆` and the goal a proposition, so
the leaf (`ConstLeafAt`) is "`•` is a member of `⟦⊤⟧`", true because the library's `True` has a member in a faithful model
(`trueD_inhabited`); the meaning (`ConstMeanAt`) is `•` (`constMean` at a proposition), whatever the body's reference
run returns, provided the run succeeds: the reference runs `refl` read as a proof (`SM.erasedIf`) and succeeds because the
constructor's value `•` is a member of `True`'s code (`proof_mem_tyR`, from faithfulness).
-/

namespace Ochr.Meaning.Steps.Form.Top.Tt

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master
open Ochr.Consistency Ochr.Surface Ochr.Meaning.Assembly
open Ochr.Meaning.Steps.Form.Top.LT (libInds trueD trueD_facts find_true tyM_top trueD_inhabited)

/-- `⊤` as a stored type means `True`'s code, at every context holding the library's `True`. -/
theorem globalTyS_top {K : RunCtx} {ρ : Assignment} (hT : K.Γ.find? (·.name == "True") = some trueD) :
    globalTyS ρ K (.tInd "True" []) = .plain (K.dm.tyM trueD []) := by
  unfold globalTyS Value.tyS
  rw [← tyM_top (C := codeMeaning K) (ρ := ρ) (φ := fun _ => .err) hT]
  rfl

/-- **`True`'s constructor `I` is a member of `True`'s code** in a faithful model (`proof_mem_tyR`: `I` has no field;
the record's leaves from faithfulness). -/
theorem trueD_proof_mem {K : RunCtx} (hf : DeclFaithful K trueD) :
    Sem.proof ∈ₛ[K.dm.read] K.dm.tyR trueD (K.dm.recOf trueD []) := by
  obtain ⟨hs, hp, hc⟩ := trueD_facts
  have hok : K.dm.RecLeafOk trueD (K.dm.recOf trueD []) :=
    (hf (fun _ => .plain .err) (fun _ => .err)).2.2.leafOk [] (by rw [hp]; rfl) (fun j h => by simp at h)
  exact K.dm.proof_mem_tyR trueD (K.dm.recOf trueD []) 0 [] (by rw [hs]; rfl) (by rw [hc]; decide)
    (by unfold DataLib.arity; rw [hc]; rfl) (fun i f h => by simp at h) hok

/-- **The reference's run of `refl` read as a proof** (at a table reading it as a proof at the state's scope, a context
holding the library's `True`, a model where `I` is a member of `True`'s code): `•` at `prop True`, the state kept. -/
theorem runT_bodyTt (K : RunCtx) (hT : K.Γ.find? (·.name == "True") = some trueD)
    (hm : Sem.proof ∈ₛ[K.dm.read] K.dm.tyR trueD (K.dm.recOf trueD [])) (ρ : Assignment) (φ : Future) (tl : Bool)
    (hint : TyS) (s : SState) (hfl : K.D.flags (scopeOf s) bodyTt = (true, true)) :
    runT K ρ φ tl hint bodyTt s = some ((.proof, .plain (TyM.prop True)), s) := by
  rw [runT]
  change SM.erasedIf (K.D.flags (scopeOf s) _) _ s = _
  rw [hfl]
  simp only [SM.erasedIf, if_true]
  have hp : trueD.params = [] := trueD_facts.2.1
  have hs : (trueD.sort == 0) = true := by rw [trueD_facts.1]; rfl
  rw [hT]
  simp only [runParams, runFields, hp, List.isEmpty_nil, Bool.not_true, Bool.false_or, if_true, true_or]
  simp only [bind, SM.strictS, ctorOut, hs, if_true]
  simp only [pure, HOrElse.hOrElse, OrElse.orElse, Option.orElse]
  rw [if_pos (by exact hm : Sem.proof ∈ₛ[K.dm.read] (TyS.plain (K.dm.tyR trueD (K.dm.recOf trueD []))).m)]

/-- **The table reads `refl` as a proof at the empty scope** at a state with the library's declarations (PROVED:
the decision at the shape, kernel). -/
theorem flags_bodyTt {D : Decisions} {st : MState} (hd : DecTab D st) (hI : st.inds = libInds) :
    D.flags [] bodyTt = (true, true) := by
  open Ochr.Meaning.Regress.GenNeutralContent in
  open Ochr.Meaning.Steps.Form.ColumnC.Aux in
  rw [LT.st_shape hI] at hd
  show D.flags [] LT.bodyL = (true, true)
  rw [hd.flags 100 [] LT.bodyL _ 1000 _ (runs_out (flagsRun LT.bodyL) _ 1000 (LT.Aux.ok_flags_body st _ _ _ _ [])),
    LT.Aux.val_flags_body]

/-- **`ConstG` at `tt`'s program** (PROVED, no named fact): the check inverted (`tt_check_inv`); the start as at `one`
(`stT = One.stB _ {}`); the leaf: the checker's value `⋆` means `•`, a member of `⟦⊤⟧ = dm.tyM True []`, a TRUE
proposition in a faithful model; the meaning: `defMeaning` runs `refl` at the empty state, read as a proof (`•`), and
records `•` at `⟦⊤⟧` (`constMean` at a proposition). -/
theorem constG_tt (dm : DataModel) {items : List Item} (hr : ResolvesTo pq F items) :
    ConstG dm (chainDecisions F) (indsOf {} F items) F items := by
  intro P d st' hin _ hrun _ hfaith hcov hΓP
  obtain ⟨rfl, hPg, hPm, hPi⟩ := atStage_tt' hr hin
  rw [hPg, hPi] at hrun
  obtain ⟨s₂, s₀, s₃, s₃', s₄, n, bh, at', ad, hev, hg2, hi2, hl0, ⟨fc, bc, hcv⟩, hl3, ⟨fb, bb, hbr⟩, hst', hi'⟩ :=
    tt_check_inv hrun
  have hT : (indsOf {} F items).find? (·.name == "True") = some trueD := find_true (hPi ▸ hΓP)
  have hf : DeclsFaithful (P.ctx dm (chainDecisions F) (indsOf {} F items) s₂) P.inds :=
    hfaith s₂ (hi2.trans hPi.symm) (by rw [hPg]; exact List.nil_prefix)
  have hfT : DeclFaithful (P.ctx dm (chainDecisions F) (indsOf {} F items) s₂) trueD :=
    hf trueD (by rw [hPi]; exact List.mem_of_find?_eq_some (find_true (List.prefix_refl libInds)))
  obtain ⟨Q, hQ, hq⟩ := trueD_inhabited hfT
  replace hQ : dm.tyM trueD [] = TyM.prop Q := hQ
  have hm : Sem.proof ∈ₛ[dm.read] dm.tyR trueD (dm.recOf trueD []) := trueD_proof_mem hfT
  refine ⟨⟨n, stT libInds, s₂, s₃, s₄, bh, .tInd "True" [], .proof, .tInd "True" []⟩, ?_, ?_, ?_, ?_⟩
  · exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, by show 0 < 1; omega, rfl, hPg.symm, rfl, hev, ⟨s₀, fc, bc, hl0, hcv⟩,
      ⟨s₃', fb, bb, hl3, hbr⟩, ⟨_, by rw [hst', hPg]; rfl, rfl, rfl⟩, by rw [hst']; rfl⟩
  · intro ρ φ
    rw [hPi] at hf hΓP
    refine ⟨One.pre_stB (hpt := ⟨F, _, rfl⟩) (hsl := fun d hd => sortLe_indsOf {} F items d (hΓP.subset hd)) libInds {} ρ hΓP hcov hf (fun d hd => noRef_indsOf {} F items d (hΓP.subset hd)) hPm, One.rel_stB _ ρ φ libInds {},
      One.sgood_stB (P.ctx dm (chainDecisions F) (indsOf {} F items) s₂) ρ φ libInds {}, ?_, ?_, ?_, ?_, ?_, ?_, rfl,
      One.decTab_chain F s₂⟩
    · simp [ttDef, Term.valsOk, Term.valsOkList]
    · intro σ h; simp [ttDef, Term.anyAtom, Term.anyAtomList] at h
    · exact .of_noAbs fun σ => by simp [ttDef, Term.anyAtom, Term.anyAtomList]
    · intro T hT σ hσ; cases hT; cases hσ
    · exact ⟨One.stClean_stB _ _, by simp [ttDef, Term.valsOk, Term.valsOkList],
        .of_optTyClean fun T hT => by cases hT; exact tyClean_of_closed (T := .tInd "True" []) (by decide) (by decide)⟩
    · exact fun T hT => by cases hT; exact tyClean_of_closed (T := .tInd "True" []) (by decide) (by decide)
  · intro ρ' Δ' π' r' _ hmv _ _
    rw [← hmv, globalTyS_top hT]
    rw [meanV]  -- REFOUND (lead99): meanV at the proof by its equation
    show Sem.proof ∈ₛ[dm.read] dm.tyM trueD []
    rw [hQ]; exact ⟨⟨hq⟩, rfl⟩
  · intro ρ φ r' s' _ _
    have hfl : ((P.ctx dm (chainDecisions F) (indsOf {} F items) st').D).flags [] bodyTt = (true, true) :=
      flags_bodyTt (One.decTab_chain F st') hi'
    refine ⟨(.proof, .plain (dm.tyM trueD [])), ?_, ?_⟩
    · unfold defMeaning
      simp only [ttDef, List.isEmpty_nil, if_true]
      rw [globalTyS_top hT]
      rw [show run _ _ _ _ _ _ = _ from runT_bodyTt (P.ctx dm (chainDecisions F) (indsOf {} F items) st') hT hm _ _ false _
        (emptyState 0) (by rw [show scopeOf (emptyState 0) = [] from rfl]; exact hfl)]
      show some (constMean (dm.tyM trueD []) .proof, TyS.plain (dm.tyM trueD [])) = _
      rw [show constMean (dm.tyM trueD []) .proof = .proof by rw [hQ]; rfl]
    · show Sem.proof ∈ₛ[dm.read] dm.tyM trueD []
      rw [hQ]; exact ⟨⟨hq⟩, rfl⟩

/-- **`tt`'s meaning** at a context whose decisions read `refl` as a proof: `•` at `⟦⊤⟧`. -/
theorem defMeaning_tt {dm : DataModel} {Γ : List IndDecl} {P : ProgState} {st : MState}
    (hT : Γ.find? (·.name == "True") = some trueD) (hi : st.inds = libInds) {Q : Prop}
    (hQ : dm.tyM trueD [] = TyM.prop Q) (hm : Sem.proof ∈ₛ[dm.read] dm.tyR trueD (dm.recOf trueD [])) :
    defMeaning (fun _ => .err) (P.ctx dm (chainDecisions F) Γ st) ttDef (.tInd "True" []) =
      some (.proof, .plain (dm.tyM trueD [])) := by
  have hfl : ((P.ctx dm (chainDecisions F) Γ st).D).flags [] bodyTt = (true, true) :=
    flags_bodyTt (One.decTab_chain F st) hi
  unfold defMeaning
  simp only [ttDef, List.isEmpty_nil, if_true]
  rw [globalTyS_top hT]
  rw [show run _ _ _ _ _ _ = _ from runT_bodyTt (P.ctx dm (chainDecisions F) Γ st) hT hm _ _ false _
    (emptyState 0) (by rw [show scopeOf (emptyState 0) = [] from rfl]; exact hfl)]
  show some (constMean (dm.tyM trueD []) .proof, TyS.plain (dm.tyM trueD [])) = _
  rw [show constMean (dm.tyM trueD []) .proof = .proof by rw [hQ]; rfl]

/-- `fix`-free: `tt` has no parameter, so the routes of a function are vacuous at its program. -/
theorem fixG_tt (dm : DataModel) {items : List Item} (hr : ResolvesTo pq F items) :
    FixG dm (chainDecisions F) (indsOf {} F items) F items := by
  intro P d st' hin hd
  obtain ⟨rfl, -, -⟩ := atStage_tt' hr hin
  exact absurd rfl hd

theorem fixNG_tt (dm : DataModel) {items : List Item} (hr : ResolvesTo pq F items) :
    FixNG dm (chainDecisions F) (indsOf {} F items) F items := by
  intro P d st' hin hd
  obtain ⟨rfl, -, -⟩ := atStage_tt' hr hin
  exact absurd rfl hd

/-- `tt`'s entry. -/
def gT (at' : List (Nat × Value)) (ad : List (Nat × DeclInfo)) : GDef :=
  { name := "tt", ty := .tInd "True" [], fn? := none, val := .proof, absTys := at', absDecls := ad }

theorem find_gT {at' ad} {n : String} {g : GDef} (h : ([gT at' ad] : List GDef).find? (·.name == n) = some g) :
    n = "tt" ∧ g = gT at' ad := by
  simp only [List.find?_cons, List.find?_nil] at h
  split at h
  · rename_i hn; cases h; exact ⟨(beq_iff_eq.mp hn).symm, rfl⟩
  · cases h

/-- The stage after `tt`: Σ `tt`'s entry, `tt`'s meaning `•` at `⟦⊤⟧`. -/
noncomputable def stageT (dm : DataModel) (at' : List (Nat × Value)) (ad : List (Nat × DeclInfo)) (I : List IndDecl) :
    ProgState :=
  { globals := [gT at' ad], inds := I, means := [("tt", (.proof, .plain (dm.tyM trueD [])))] }

section
variable {items : List Item}

/-- **`GlobGrowG` at `tt`'s program** (PROVED, no named fact): after `tt`'s check, at the context of every later check,
`tt`'s entry meets every clause of `GlobalsOk`: its type's meaning is `⟦⊤⟧` (the library's `True`, at every later
context, whose declarations are the program's), its meaning `•` is its stored value `⋆`'s, a member (`MeansMember`);
every clause about a function's code is vacuous (it has none); no function under check of a later context is `tt`. -/
theorem globGrow_tt (dm : DataModel) (hr : ResolvesTo pq F items) :
    GlobGrowG dm (chainDecisions F) (indsOf {} F items) F items := by
  intro P d st' hin hrun _ hfaith _ hΓP hMM _ Dd cu hlater hcu
  obtain ⟨rfl, hPg, hPm, hPi⟩ := atStage_tt' hr hin
  have hrun' := hrun
  rw [hPg, hPi] at hrun'
  obtain ⟨s₂, -, -, -, -, -, -, at', ad, -, -, hi2, -, -, -, -, hg', hi'⟩ := tt_check_inv hrun'
  have hT : (indsOf {} F items).find? (·.name == "True") = some trueD := find_true (hPi ▸ hΓP)
  have hf : DeclsFaithful (P.ctx dm (chainDecisions F) (indsOf {} F items) s₂) P.inds :=
    hfaith s₂ (hi2.trans hPi.symm) (by rw [hPg]; exact List.nil_prefix)
  have hfT : DeclFaithful (P.ctx dm (chainDecisions F) (indsOf {} F items) s₂) trueD :=
    hf trueD (by rw [hPi]; exact List.mem_of_find?_eq_some (find_true (List.prefix_refl libInds)))
  obtain ⟨Q, hQ, hq⟩ := trueD_inhabited hfT
  replace hQ : dm.tyM trueD [] = TyM.prop Q := hQ
  have hm : Sem.proof ∈ₛ[dm.read] dm.tyR trueD (dm.recOf trueD []) := trueD_proof_mem hfT
  have hstep : ProgState.step dm (chainDecisions F) (indsOf {} F items) (fun _ => .err) {} F P (.defn ttDef) =
      stageT dm at' ad st'.inds := by
    unfold ProgState.step
    dsimp only
    rw [show ({ globals := P.globals, inds := P.inds, cfg := {} } : MState) = { globals := P.globals, inds := P.inds } from rfl,
      hrun]
    dsimp only
    have hTy : ((st'.globals.find? (·.name == ttDef.name)).map (·.ty)).getD .bot = .tInd "True" [] := by rw [hg']; rfl
    rw [hTy, defMeaning_tt hT hi' hQ hm, hg', hPm]
    rfl
  rw [hstep] at hMM hlater hcu ⊢
  have hRnot : ∀ x ∈ cu, x.1 ≠ "tt" := fun x hx h => by
    have := hcu x hx
    rw [h] at this
    simp [ProgState.isGlobal, stageT, gT] at this
  have hglob : (ctxAt dm (indsOf {} F items) (stageT dm at' ad st'.inds) Dd cu).C.global "tt" =
      (.proof, .plain (dm.tyM trueD [])) := by
    rcases cu with _ | ⟨f, b, G⟩
    · rfl
    · have hf : f ≠ "tt" := hRnot (f, b, G) rfl
      show (if "tt" = f then G else _) = _
      rw [if_neg (Ne.symm hf)]
      rfl
  have hcur : ∀ n, n = "tt" → (ctxAt dm (indsOf {} F items) (stageT dm at' ad st'.inds) Dd cu).cur.map (·.1) ≠ some n := by
    intro n hn e
    subst hn
    rcases cu with _ | ⟨f, b, G⟩
    · cases e
    · simp only [ctxAt, Option.map_some, Option.some.injEq] at e
      exact hRnot (f, b, G) rfl e
  refine ⟨fun n g hf _ ρ => ?_, fun n g hf hn ρ φ => ?_, fun n g t hf ht _ ρ φ => ?_, fun n g hf _ => ?_,
    fun n g b hf hc => ?_, fun n g b hf hc => ?_, fun n gd self hs ds c dec body hf hc hfn ρ φ args ha => ?_,
    fun n gd self hs ds c dec body hf hc hfn Δ ρ φ => ?_, fun n gd self hs ds c dec body hf hc hfn => ?_,
    fun n g t hf ht => ?_, fun n g hf => ?_⟩
  · obtain ⟨rfl, rfl⟩ := find_gT hf
    rw [hglob]
    show dm.tyM trueD [] = (meanV _ ρ noFuture (TyS.plain TyM.err) (.tInd "True" [])).asTy
    rw [← meanV_eq_mean]
    exact (tyM_top hT).symm
  · obtain ⟨rfl, rfl⟩ := find_gT hf
    rw [hglob]
    show Sem.proof = constMean (dm.tyM trueD []) _
    rw [hQ]; rfl
  · obtain ⟨rfl, rfl⟩ := find_gT hf; cases ht
  · obtain ⟨rfl, rfl⟩ := find_gT hf
    rw [hglob]
    exact hMM "tt" _ _ (List.mem_singleton.2 rfl)
  · obtain ⟨rfl, rfl⟩ := find_gT hf
    exact absurd (by rw [hc]; rfl) (hcur "tt" rfl)
  · obtain ⟨rfl, rfl⟩ := find_gT hf
    exact absurd (by rw [hc]; rfl) (hcur "tt" rfl)
  · obtain ⟨rfl, rfl⟩ := find_gT hf; cases hfn
  · obtain ⟨rfl, rfl⟩ := find_gT hf; cases hfn
  · obtain ⟨rfl, rfl⟩ := find_gT hf; cases hfn
  · obtain ⟨rfl, rfl⟩ := find_gT hf; cases ht
  · -- (e4): `T` is a constant holding no function value
    obtain ⟨rfl, rfl⟩ := find_gT hf
    exact ⟨fun _ _ _ _ _ _ ht => (by cases ht), fun h => (by simp [gT] at h)⟩
end

/-- **The links of the top at `tt`'s program** (PROVED, NO named fact; standard axioms): `hlinks` exactly as
`consistency_of_master` takes it, at `def tt : True := refl` after the library and fuel `F`. The first proof
constant through the top: its check inverted by the kernel (`tt_check_inv`), its leaf and meaning from the library's
`True` having a member in a faithful model. -/
theorem hlinks_tt : ∀ items, ResolvesTo pq F items →
    ∀ dm, (∀ d' ∈ indsOf {} F items, dm.covers d') →
      (∀ k, k ≤ items.length → DataFaithful dm (chainDecisions F) (indsOf {} F items)
        (progMeaning dm (chainDecisions F) (indsOf {} F items) (fun _ => .err) {} F (items.take k))) →
      TopLinks dm (chainDecisions F) (indsOf {} F items) F items :=
  fun _ hr dm _ _ => ⟨constG_tt dm hr, fixG_tt dm hr, fixNG_tt dm hr, globGrow_tt dm hr⟩

set_option maxRecDepth 100000 in
theorem tt_ret_not_false : One.retIsFalse (q.getD 0 default) = false := by decide +kernel

theorem q_length : q.length = 1 := by decide +kernel

/-- **`FalseConstG` at `tt`'s program** (PROVED; vacuous: `tt`'s type is `True`). -/
theorem falseConst_tt : FalseConstG q F := by
  intro _ _ _ _ _ d hd hf
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hd
  have hi0 : i = 0 := by rw [q_length] at hi; omega
  subst hi0
  have h := tt_ret_not_false
  rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi, Option.getD_some] at h
  unfold One.retIsFalse at h
  rw [hf.2.2] at h
  cases h

end Ochr.Meaning.Steps.Form.Top.Tt
