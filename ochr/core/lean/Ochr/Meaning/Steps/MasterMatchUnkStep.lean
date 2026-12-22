import Ochr.Meaning.Steps.MasterMatchOneStep
import Ochr.Meaning.Steps.MasterMatchInd

/-!
# The one-constructor match not at tail on an UNKNOWN: the η in place, then the match again (lead91, job 2; RULING-91-3)

`evalMatchInd` at an unknown `σ` in a typed run reads the scrutinee's declaration (`scrutType`: the UNIFORM form, the
declaration it returns), refines `σ` in place at one constructor (`etaInPlace`) and re-enters one fuel down, where the
access ends at a constructor value (`EtaReaccessG`) and the constructor-value path runs (`matchOneVal_mi`). The class
is syntactic beyond the content: `scrutType`'s declaration is the match's own named one whenever the name is not `""`
(`runs_scrutType_decl`, PROVED by unfolding its own name test), so `oneCtor` of a non-empty name ties it.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

set_option pp.deepTerms false
set_option pp.deepTerms.threshold 6

/-- **`scrutType` returns the match's own declaration at a non-empty name** (PROVED, by unfolding: the stored type's
head must be the name, else an error; then `lookupInd` of it). At `""` it skips that test (`Regress/MatchOneEmptyName`). -/
theorem runs_scrutType_decl {n : Nat} {p : Place} {ty : String} {st st' : MState} {b : Nat} {d : IndDecl}
    {ps : List Value} (hty : ty ≠ "") (h : Runs (Ochr.scrutType n p ty) st b (d, ps) st') :
    st.inds.find? (·.name == ty) = some d := by
  cases n with
  | zero => unfold Ochr.scrutType at h; simp only [Machine.runs_exhausted_iff] at h
  | succ n =>
    unfold Ochr.scrutType at h
    obtain ⟨T, s₁, b₁, hpt, h₁⟩ := Runs.bind_inv h
    have hg : TablesGrow st s₁ := Machine.growsM_of_growsIn (fun _ => (Machine.machineGrows n).placeType p) st _ T s₁ hpt
    rw [← hg.inds]
    split at h₁
    · rename_i m ps'
      dsimp only at h₁
      rcases Machine.ite_inv h₁ with ⟨-, h₂⟩ | ⟨hc, h₂⟩
      · obtain ⟨_, _, _, -, h₃⟩ := Runs.bind_inv h₂
        exact (Machine.runs_err_bind_false h₃).elim
      have hm : m = ty := by
        rcases Classical.em (m = ty) with e | hne
        · exact e
        · exact absurd (by simp [hty, hne]) hc
      subst hm
      obtain ⟨d', s₂, b₂, hlk, h₃⟩ := Runs.bind_inv h₂
      obtain ⟨rfl, hd'⟩ := runs_lookupInd_inv hlk
      rcases Machine.ite_inv h₃ with ⟨-, h₄⟩ | ⟨-, h₄⟩
      · obtain ⟨_, _, _, -, h₅⟩ := Runs.bind_inv h₄
        exact (Machine.runs_err_bind_false h₅).elim
      · obtain ⟨he, -⟩ := runs_pure_inv h₄
        cases he
        exact hd'
    · obtain ⟨_, _, _, -, h₂⟩ := Runs.bind_inv h₁
      exact (runs_err_false h₂).elim

/-- `byTypeMatch` answers `false` wherever the name's declaration is not a proposition and there are arms. -/
theorem byTypeMatch_false_of {ty : String} {arms : List (Hint × Term)} {st : MState} {d : IndDecl}
    (hd : st.inds.find? (·.name == ty) = some d) (hs : d.sort ≠ 0) (harms : arms ≠ []) :
    ∀ b st₁ r, Runs (Ochr.byTypeMatch ty arms) st b r st₁ → r = false := by
  intro b st₁ r h
  unfold Ochr.byTypeMatch at h
  have hne : arms.isEmpty = false := by cases arms with | nil => exact absurd rfl harms | cons _ _ => rfl
  rw [hne] at h
  simp only [Bool.false_eq_true, if_false] at h
  obtain ⟨d', s₂, b₂, hlk, h₂⟩ := Runs.bind_inv h
  obtain ⟨rfl, hd'⟩ := runs_lookupInd_inv hlk
  rw [hd] at hd'
  cases hd'
  obtain ⟨rfl, -⟩ := runs_pure_inv h₂
  simpa using hs

/-- **After the η in place, the re-access ends at a constructor value** (CHECKER, NEW, lead91, RULING-91-3 (3); the
other lane's; row MI04): from a state where a direct scrutinee holds the unknown `σ`, `etaInPlace` (`σ := C(σ̄)` through
Ω, `refine`'s `substEnv`, and `renormAll` where a record mentions `σ`), then the match's access, ends with the scrutinee
holding a constructor value. ATTEMPTED BY UNFOLDING (RULING-91-3 (3)): not a short proof on this side; it is the content
of one place through `substEnv`'s walk of every position (`mapState`), `renormAll`'s re-runs of sealed programs, and the
access's two functions (ends of borrowers, `movedPlace`'s η-refinements), for none of which a content lemma exists. -/
def EtaReaccessG : Prop :=
  ∀ (n m : Nat) (p : Place) (ty : String) (σ : Nat) (d : IndDecl) (ps : List Value) (r : Value) (stS stE stA : MState)
    (bE bA : Nat), p.Direct → ckContent stS.env p = some (.abs σ) → d.ctors.length = 1 →
    Runs (Ochr.etaInPlace n σ d ps) stS bE r stE →
    Runs (do Ochr.abstractMatchCheck p ty; Ochr.accessPath m p; Ochr.accessNeutralHead m p) stE bA () stA →
    ∃ t c h ps' fs, ckContent stA.env p = some (.ind t c h ps' fs)

/-- **The class of the derived step**: not by type, and the access ends at an UNKNOWN, at every state with the same
kernel (MI00's "an unknown"; a premise about the run's content, as `MatchValAt`'s). The several-constructor branch
is excluded by the syntax (`ty ≠ ""`, `oneCtor`), not by a premise about a run. -/
def MatchUnkAt (p : Place) (ty : String) (arms : List (Hint × Term)) (st : MState) : Prop :=
  ∀ st₀, Kern st st₀ →
    (∀ b st₁ r, Runs (Ochr.byTypeMatch ty arms) st₀ b r st₁ → r = false) ∧
    ∀ m bA stA, Runs (do Ochr.abstractMatchCheck p ty; Ochr.accessPath m p; Ochr.accessNeutralHead m p) st₀ bA () stA →
      ∃ σ, ckContent stA.env p = some (.abs σ)

theorem MatchUnkAt.of_kern {p : Place} {ty : String} {arms : List (Hint × Term)} {a b : MState} (hk : Kern a b)
    (h : MatchUnkAt p ty arms a) : MatchUnkAt p ty arms b :=
  fun st₀ hk₀ => h st₀ (hk.trans hk₀)

section
variable {K : RunCtx} {φ : Future}

/-- **The one-constructor match not at tail on an UNKNOWN, `CoreSimK`** (DERIVED, lead91): the access and its tag
(`MatchIndTagG`), the scrutinee's type (`ScrutTypeG`; its declaration the match's own: `runs_scrutType_decl`), the η in
place (`EtaTailG`, its per-fact clause), then the match again one fuel down on the constructor value the re-access ends
at (`EtaReaccessG`), by the constructor-value path (`matchOneVal_mi`), from the reference's state after its tag
(`matchIndReaccessM`, PROVED: the reference's re-access changes nothing). -/
theorem matchOneUnk_coreK (hTag : MatchIndTagG) (hST : ScrutTypeG) (hE : EtaTailG) (hER : EtaReaccessG)
    (hTK : TypedKeptG) (hVC : ValsCongrA) (hcl : MachineClean) {ρ : Assignment} {m : Nat} {p : Place} {ty : String}
    {arms : List (Hint × Term)} (ih : IH K φ (m + 3)) (hdir : p.Direct) (hone : oneCtor K.Γ ty = true)
    (hty : ty ≠ "") :
    CoreSimK K ρ φ (m + 1) (.matchInd p ty arms) (fun st => 0 < st.env.size ∧ MatchUnkAt p ty arms st) := by
  intro st st' typed hint v T? s π hue hP _ hm hctl htn htd _ hp hrt hr hS hv hab het hcho hhb hec hnh hfl hok hD given _ bh h
  obtain ⟨hne, hcls⟩ := hP
  obtain ⟨hnb, hunk⟩ := hcls st (Kern.rfl' st)
  obtain ⟨b₀, h₀⟩ := Machine.runs_evalCore_matchInd hnb h
  clear h
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := by
    cases m with
    | zero => unfold Ochr.evalMatchInd at h₀; simp only [Machine.runs_exhausted_iff] at h₀
    | succ n => exact ⟨n, rfl⟩
  obtain ⟨d, stA, bA, hfind, hsort, hacc, hcases⟩ := Machine.matchValInv_gen hdir hnb h₀
  obtain ⟨σ, hσ⟩ := hunk n bA stA hacc
  rcases hcases with ⟨c, hh, ps₀, fs, -, -, -, -, -, hcon, -⟩ | ⟨htyp, u, -, hcu, hrest⟩
  · rw [hσ] at hcon; cases hcon
  rw [hσ] at hcu
  cases hcu
  subst htyp
  obtain ⟨dS, ps, stS, bS, hsc, hlA, hcase⟩ := hrest σ rfl
  -- the declaration `scrutType` returns is the match's own (a non-empty name), of one constructor
  have hgSA : TablesGrow st stA := Machine.growsM_of_growsIn (fun _ =>
      Machine.growsIn_bind (Machine.growsIn_abstractMatchCheck p ty) fun _ =>
        Machine.growsIn_bind ((Machine.machineGrows n).accessPath p) fun _ =>
          (Machine.machineGrows n).accessNeutralHead p) st _ () stA hacc
  have hgAS : TablesGrow stA stS :=
    Machine.growsM_of_growsIn (fun _ => (Machine.machineGrows n).scrutType p ty) stA _ (dS, ps) stS hsc
  have hdS := runs_scrutType_decl hty hsc
  rw [hgSA.inds, hfind] at hdS
  cases hdS
  have hlen : d.ctors.length = 1 := by
    have h1 := find_of_prefix' hp.ctx.inds hfind
    simp only [oneCtor, h1, beq_iff_eq] at hone
    exact hone
  rcases hcase with ⟨-, r, stE, stF, bE, bM, bR, E', heta, hmap, hre⟩ | hne1
  rotate_left
  · exact absurd hlen hne1
  -- typed: no hint to substitute
  obtain ⟨rfl, hFE⟩ : E' = none ∧ stF = stE := by
    simp only [Bool.not_true, if_true, Option.mapM] at hmap
    exact runs_pure_inv hmap
  subst stF
  obtain ⟨n', rfl⟩ : ∃ n', n = n' + 1 := by
    cases n with
    | zero => unfold Ochr.evalMatchInd at hre; simp only [Machine.runs_exhausted_iff] at hre
    | succ n' => exact ⟨n', rfl⟩
  -- the tables, from the end back
  have hgE' : TablesGrow stE st' :=
    Machine.growsM_of_growsIn (fun _ => (Machine.machineGrows (n' + 1)).evalMatchInd true p ty arms none st.curTail)
      stE _ (v, T?) st' hre
  have hDE : DecTab K.D stE := DecTab.back hD hgE'
  have hgSE : TablesGrow stS stE := Runs.grows (grows_etaInPlace _ _ _ _) heta
  have hDS : DecTab K.D stS := DecTab.back hDE hgSE
  have hDA : DecTab K.D stA := DecTab.back hDS hgAS
  -- the tag
  obtain ⟨hTok, tg, sA, ρA, ΔA, πA, htag, heA, hKA, htnA, htdA, hgA, hpA, hrA, hTA, hnp, cT, hcT, hcTlt, hcTk⟩ :=
    hTag K ρ φ π st stA s p ty d (n' + 1) bA (fun m' hm' => ih m' (by omega)) hm hne hp hr hS hDA hfind hsort hacc
      (.inr ⟨_, _, _, _, hσ, hsc⟩) -- lead138 (row 40): the access ended at an unknown; `scrutType`'s run at `d`
  have hSA : Strict.SGood K.dm K.Γ φ sA := Strict.sgood_tagOf hS hTok htag
  have hneA : 0 < stA.env.size := by rw [hKA.size]; exact hne
  have hetA := hTK.2.2.2.1 (n' + 1) p ty K ρ π st stA bA () ρA ΔA πA _ none none hp hacc heA hpA het
  have hclA : StClean stA := (indAccess_clean hcl hec.clean hacc).clean
  -- the scrutinee's type
  obtain ⟨ρS, ΔS, heS, hKS, henvS, htnS, htdS, hgS, hpS, hrS⟩ :=
    hST { K with Δ := ΔA } ρA φ πA stA stS sA p ty (d, ps) (n' + 1) bS (ih.lower (by omega) ΔA) hneA hpA hrA hSA hDS hsc
  have hetS := hTK.2.2.2.2.2.1 (n' + 1) p ty { K with Δ := ΔA } ρA πA stA stS bS (d, ps) ρS ΔS πA _ none none hpA hsc
    heS hpS hetA
  have hTS : TempsMean { K with Δ := ΔA } ρA φ πA stA stS ρS ΔS πA :=
    TempsMean.of_same hpA.ctx.noLabel heS (fun f i w hw => by unfold tempAtM at hw ⊢; rw [henvS]; exact hw)
      (tempBounds_of_pre hpA)
  have hσS : ckContent stS.env p = some (.abs σ) := by rw [henvS]; exact hσ
  have hneS : 0 < stS.env.size := by rw [hKS.size]; exact hneA
  have hclS := (hcl.scrutType (n' + 1) p ty stA).run hclA hsc
  -- the η in place (`EtaTailG`, the per-fact clause)
  obtain ⟨ρE, ΔE, heE, hKE, htnE, htdE, hgE, hpE, hrE, hTE⟩ :=
    hE { K with Δ := ΔS } ρS φ πA stS stE sA p d ps r σ (n' + 1) bE (ih.lower (by omega) ΔS) hneS hpS hrS hSA hσS hlen
      hDE heta
  have hetE := hTK.2.2.2.2.2.2 (n' + 1) σ d ps { K with Δ := ΔS } ρS πA stS stE bE r ρE ΔE πA _ none none hpS heta heE
    hpE hetS
  have hclE := ((hcl.etaInPlace (n' + 1) σ d ps stS (hclS.1.clean.absContent hσS) hclS.2).run hclS.1.clean heta).1.clean
  have heT : Ext K ρ π st stE ρE ΔE πA := (heA.trans heS).trans heE
  have hKSE : Kept st stE := (hKA.trans hKS).trans hKE
  have habE : st.absTy.size ≤ stE.absTy.size := heT.abs
  have hneE : 0 < stE.env.size := by rw [hKSE.size]; exact hne
  have hagree : ∀ σ', (Term.matchInd p ty arms).anyAtom (· == .abs σ') = true → AgreeA K ΔE ρ ρE σ' :=
    fun σ' hσ' => by obtain ⟨a', d'⟩ := heT.agree σ' (hab σ' hσ'); exact ⟨a'.symm, d'.symm⟩
  have hindsE : stE.inds = st.inds := (hgSE.inds.trans hgAS.inds).trans hgSA.inds
  have harms : arms ≠ [] := fun e => by rw [e] at hlA; rw [hlen] at hlA; cases hlA
  -- the match again, one fuel down, on the constructor value the re-access ends at (`EtaReaccessG`)
  obtain ⟨⟨ρ₂, Δ₂, π₂, r', s₂, he₂, hx₂, hm₂, ha₂, hl₂, hp₂, hr₂, hg₂, hT₂⟩, hK₂, hkind⟩ :=
    matchOneVal_mi (K := { K with Δ := ΔE }) (φ := φ) (ρ := ρE) (n := n') (N := n' + 2) hTag hST hTK hVC hcl
      (ih.lower (by omega) ΔE) (by omega) hdir hone (st := stE) (st' := st') (typed := true) (hint := hint)
      (tl := st.curTail) (s := sA) (π := πA)
      (byTypeMatch_false_of (by rw [hindsE]; exact hfind) hsort harms)
      (fun m' bA' stA' h' => hER (n' + 1) m' p ty σ d ps r stS stE stA' bE bA' hdir hσS hlen heta h')
      hneE (hue.mono (Nat.le_of_eq hKSE.size.symm)) (hm.of_modeEq hKSE.mode) hctl
      (by rw [htdE, htdS, htdA, htd]) hpE (hrt.move hKSE.stack habE fun σ hσ => (heT.agree σ hσ).1) hrE hSA
      (hVC K ΔE ρ ρE φ _ hagree hv) (absBelow_mono hab habE) hetE (hcho.of_cur rfl) (hhb.mono habE)
      ⟨hclE, hec.vals, hec.hintC.mono habE⟩ hnh (by rw [scopeOf_tagOf htag]; exact hfl) (fun e => by cases e) hD hre
  rw [hintM_congrA hhb (fun σ' hσ' => heT.agree σ' hσ')] at hx₂
  refine ⟨⟨ρ₂, Δ₂, π₂, r', s₂, heT.trans he₂, ?_, hm₂, ha₂, hl₂, hp₂, hr₂, hg₂.trans ((hgE.trans hgS).trans hgA),
    -- the twelfth change: the access's, the scrutinee's type (Ω as it was), the η's (per-fact), the match again
    hTA.trans' (hTS.trans' (hTE.trans' hT₂))⟩, hKSE.trans hK₂, hkind⟩
  rw [← matchIndReaccessM hfl hTok htag, runT_congrA K ΔE ρ ρE φ _ _ _ sA hagree]
  exact hx₂

end

/-- **The step for a one-constructor match not at tail on an UNKNOWN** (lead91, job 2; `EvalSimK`, the class
`MatchUnkAt` with the reading not `any` and not a proof), typed (an untyped run is stuck there: no successful run). The
match's name is not `""` (the syntax: `scrutType`'s declaration is then the name's, `runs_scrutType_decl`). ASSUMES 4
named facts: `MatchIndTagG`, `ScrutTypeG`, `EtaTailG` (MIXED), `EtaReaccessG` (CHECKER, NEW), with `TypedKeptG`,
`ValsCongrA`, `MachineClean`; the inversion (`Machine.matchValInv_gen`'s `UnkEtaRun`), the reference's re-access
(`matchIndReaccessM`) and the constructor-value path (`matchOneVal_mi`) PROVED or DERIVED beneath. -/
theorem stepMatchOne_unk (hTag : MatchIndTagG) (hST : ScrutTypeG) (hE : EtaTailG) (hER : EtaReaccessG)
    (hTK : TypedKeptG) (hVC : ValsCongrA) (hcl : MachineClean) {K : RunCtx} {φ : Future} :
    ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (p : Place) (ty : String) (arms : List (Hint × Term)),
      p.Direct → oneCtor K.Γ ty = true → ty ≠ "" →
      EvalSimK { K with Δ := Δ } ρ φ n (.matchInd p ty arms)
        (fun st => 0 < st.env.size ∧ MatchUnkAt p ty arms st ∧
          K.D.declOf (DecideScope.topReadings st) (.matchInd p ty arms) ≠ .any ∧
          (K.D.declOf (DecideScope.topReadings st) (.matchInd p ty arms)).isProof = false) := by
  intro n ih Δ ρ p ty arms hdir hone hty
  by_cases hn : n < 3
  · intro st st' typed hint v T? s π hue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ given _ bh h
    exact absurd h (Machine.evalLow n typed _ hint st st' bh _ hn (fun w e => by cases e))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 2 := ⟨n - 3, by omega⟩
  have hc' : CoreSimK { K with Δ := Δ } ρ φ (m + 1) (.matchInd p ty arms)
      (fun st => 0 < st.env.size ∧ MatchUnkAt p ty arms st ∧
        K.D.declOf (DecideScope.topReadings st) (.matchInd p ty arms) ≠ .any ∧
        (K.D.declOf (DecideScope.topReadings st) (.matchInd p ty arms)).isProof = false) :=
    fun st st' typed hint v T? s π hue hP => matchOneUnk_coreK (K := { K with Δ := Δ }) hTag hST hE hER hTK hVC hcl ih
      hdir hone hty st st' typed hint v T? s π hue ⟨hP.1, hP.2.1⟩
  exact eval_of_coreK (K := { K with Δ := Δ }) Machine.evalInvD
    (fun a b hk _ ha => ⟨by rw [← ColumnC.size_of_erase hk.env]; exact ha.1, ha.2.1.of_kern hk,
      by rw [← ColumnC.topReadings_kern hk]; exact ha.2.2⟩)
    (fun w e => by cases e) (fun f as h e => by cases e) (fun st hst => hst.2.2) hc'

end Ochr.Meaning.Steps.Form.Master
