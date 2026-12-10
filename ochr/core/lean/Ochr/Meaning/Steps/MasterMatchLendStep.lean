import Ochr.Meaning.Steps.MasterMatchSevStep
import Ochr.Meaning.Steps.MatchLend

/-!
# The match on several constructors not at tail, on a constructor value, THE LENDING PATH (lead91)

The declared type is a borrow: `joinEnds` runs, after the entry, the MARKING (`markReserved`), the arm and the join's
drops (`joinDrop`), the LENDING (`lendResult`); `Machine.runs_joinEnds_inv` exposes the run at those boundaries. The
reference lends after its join (`matchEntry`'s second half, `entryLend` at the result's label).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

set_option pp.deepTerms false
set_option pp.deepTerms.threshold 6

/-! ## The segments' tables and records (PROVED) -/

theorem grows_markReserved (m : Nat) (caps : Array (Place × Nat)) : GrowsM (markReserved m caps) :=
  Machine.growsM_of_growsIn fun _ => by
    unfold markReserved
    refine Machine.growsIn_bind Machine.growsIn_freshLoan fun g => ?_
    refine Machine.growsIn_bind (Machine.growsIn_forIn_array caps _ fun qm _ => ?_) fun _ => Machine.growsIn_pure _
    refine Machine.growsIn_ite (Machine.growsIn_bind (Machine.growsIn_content? _) fun c => ?_) (Machine.growsIn_pure _)
    split
    · exact Machine.growsIn_bind (Machine.growsIn_lendEnv _ _) fun _ => Machine.growsIn_pure _
    · exact Machine.growsIn_pure _

theorem grows_lendResult (m g : Nat) (caps : Array (Place × Nat)) (v : Value) (T : Option Value) :
    GrowsM (lendResult m g caps v T) :=
  Machine.growsM_of_growsIn fun _ => by
    unfold lendResult
    refine Machine.growsIn_bind (Machine.growsIn_pushTemp _ _ _) fun _ => ?_
    split
    · refine Machine.growsIn_bind (Machine.growsIn_forIn_array caps _ fun qm _ => ?_) fun _ => ?_
      · refine Machine.growsIn_ite (Machine.growsIn_bind (Machine.growsIn_content? _) fun c => ?_)
          (Machine.growsIn_pure _)
        split
        · exact Machine.growsIn_bind (Machine.growsIn_setPlace _ _) fun _ => Machine.growsIn_pure _
        · exact Machine.growsIn_pure _
      · exact Machine.growsIn_bind (Machine.growsIn_lendEnv _ _) fun _ =>
          Machine.growsIn_bind Machine.growsIn_popTemp fun _ => Machine.growsIn_pure _
    · exact Machine.growsIn_bind (Machine.growsIn_lendEnv _ _) fun _ =>
        Machine.growsIn_bind Machine.growsIn_popTemp fun _ => Machine.growsIn_pure _

theorem tkeeps_markReserved (m : Nat) (caps : Array (Place × Nat)) : Machine.TKeeps (markReserved m caps) := by
  intro s₀ F P; unfold markReserved; tin_go

/-- The arm and the join's drops keep the temporaries' role (`machineTemps`, the third whole-checker fact, PROVED). -/
theorem tkeeps_joinDropArm (j n : Nat) (mt : Term) (w tl typed : Bool) (a : Term) (e : Option Value) :
    Machine.TKeeps (Ochr.joinDrop j mt
      (do Ochr.demand w; modify fun s => { s with tailNext := tl }; Ochr.eval n typed a e)) :=
  fun s₀ F P => (Machine.machineTemps j).joinDrop mt _ (fun s₀ F₀ P₀ => by
    have he := (Machine.machineTemps n).eval typed a e none s₀ F₀ P₀
    tin_go) s₀ F P

/-- The tables grow along the arm and the join's drops. -/
theorem grows_joinDropArm (j n : Nat) (mt : Term) (w tl typed : Bool) (a : Term) (e : Option Value) :
    GrowsM (Ochr.joinDrop j mt
      (do Ochr.demand w; modify fun s => { s with tailNext := tl }; Ochr.eval n typed a e)) :=
  Machine.growsM_of_growsIn fun _ => (Machine.machineGrows j).joinDrop mt _
    (Machine.growsIn_bind (Machine.growsIn_demand _) fun _ =>
      Machine.growsIn_bind (Machine.growsIn_modify fun _ =>
          ⟨rfl, rfl, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, Nat.le_refl _⟩) fun _ =>
        (Machine.machineGrows n).eval typed a e none)

/-- The records stay loan-free across a run that keeps the temporaries' role. -/
theorem refsLF_of_tkeeps {α : Type} {x : M α} (hx : Machine.TKeeps x) {st st' : MState} {b : Nat} {a : α}
    (hRL : Machine.RefsLF st) (hr : Runs x st b a st') : Machine.RefsLF st' := by
  obtain ⟨f₀, l₀, f₁, l₁, e⟩ := Machine.runAll_of_runs hr
  exact Machine.refsLF_of_keeps hx hRL e

/-! ## The two sides' lending decided alike (PROVED) -/

/-- The checker's reading of the declared type at the entry's end is the table's (`DecTab`). -/
theorem declOf_eq_of_runs {D : Decisions} {k : Nat} {mt : Term} {st st' : MState} {b : Nat} {dd : DeclInfo}
    (hD : DecTab D st) (h : Runs (withLive true (Ochr.declOf k false [] [] mt)) st b dd st') :
    D.declOf (DecideScope.topReadings st) mt = dd := by
  obtain ⟨_, h'⟩ := runs_envRel (s₂ := scopeState st (DecideScope.topReadings st)) (DecideScope.sim_withLive true
    ((DecideScope.decideSim k).2.2.2.2.2.2.2.2.1 false [] [] mt)) (DecideScope.envRel_scopeState st).symm h
  exact hD.declOf _ _ _ _ _ _ h'

/-- The reference's entry lends after the join where the match's declared type is a borrow: `entryLend` at the
table's captures, the snapshot taken after the entry. -/
theorem matchEntry_lend_ref {K : RunCtx} {φ : Future} {mt : Term} {s : SState}
    (hr : isRefDecl (K.D.declOf (scopeOf (matchEntry K φ true mt s).1) mt) = true) (lab : Option Nat) (s₂ : SState) :
    (matchEntry K φ true mt s).2 lab s₂ = entryLend (K.D.blockCaps (scopeOf s) (movedPlaces φ s) mt)
      (entrySnapshot (K.D.blockCaps (scopeOf s) (movedPlaces φ s) mt) (matchEntry K φ true mt s).1) lab s₂ := by
  unfold matchEntry at hr ⊢
  simp only [if_true] at hr ⊢
  rw [hr]
  rfl

/-! ## The step's core (DERIVED) -/

section
variable {K : RunCtx} {φ : Future}

/-- **The match on several constructors not at tail, on a constructor value, THE LENDING PATH, `CoreSimK`** (DERIVED,
lead91): the declared type a borrow, out of tail position. The access, the scrutinee's type and the entry as
`sevVal_coreK`; then the MARKING (`JoinMarkG`; the clause by `QuietMarkReservedG`; the arm's entry by `MarkKeepsG`),
the arm (the induction hypothesis) and the drops (`JoinDropG`), the reserved label kept (`ReservedKeptG`), the LENDING
(`JoinLendG`; the clause by `QuietLendResultG`; the goal by `LendKeepsG`); the reference lends at `entryLend`. -/
theorem sevLend_coreK (hTag : MatchIndTagG) (hST : ScrutTypeG) (hEnt : MatchEntryG) (hJD : JoinDropG)
    (hEK : EntryKeepsG) (hJM : JoinMarkG) (hRK : ReservedKeptG) (hJL : JoinLendG) (hQM : QuietMarkReservedG)
    (hQL : QuietLendResultG) (hMK : MarkKeepsG) (hLK : LendKeepsG)
    (hTK : TypedKeptG) (hVC : ValsCongrA) (hcl : MachineClean)
    (hc : Strict.FundCtx K) {ρ : Assignment} {m : Nat}
    {p : Place} {ty : String} {arms : List (Hint × Term)} (ih : IH K φ (m + 3)) (hdir : p.Direct)
    (hone : oneCtor K.Γ ty = false) :
    CoreSimK K ρ φ (m + 1) (.matchInd p ty arms) (fun st => 0 < st.env.size ∧ MatchValAt p ty arms st ∧
      st.curTail = false ∧ ∃ x, K.D.declOf (DecideScope.topReadings st) (.matchInd p ty arms) = .ref x) := by
  -- mc14: `EvalRetLFG` is a projection of `MachineClean` (`evalRetLFG_of_machineClean`, Temps/Quiet/Discharge), no longer assumed
  have hRet : EvalRetLFG := evalRetLFG_of_machineClean hcl
  intro st st' typed hint v T? s π hue hP _ hm hctl htn htd _ hp hrt hr hS hv hab het hhb hec hnh hfl hok hD given _ bh h
  obtain ⟨hne, hcls, hct, x₀, hdx⟩ := hP
  obtain ⟨hnb, hval⟩ := hcls st (Kern.rfl' st)
  obtain ⟨b₀, h₀⟩ := Machine.runs_evalCore_matchInd hnb h
  clear h
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := by
    cases m with
    | zero => unfold Ochr.evalMatchInd at h₀; simp only [Machine.runs_exhausted_iff] at h₀
    | succ k => exact ⟨k, rfl⟩
  obtain ⟨d, stA, bA, hfind, hsort, hacc, hcases⟩ := Machine.matchValInv_gen hdir hnb h₀
  rcases hcases with ⟨c, hh, ps, fs, stS, h', a, bS, b₁, hcon, hscT, hscU, ⟨bC, hca⟩, hlA, hget, hrun⟩ |
      ⟨-, u, hu, hcu, -⟩
  rotate_left
  · obtain ⟨t, c, hh, ps, fs, hc'⟩ := hval k bA stA hacc
    rw [hc'] at hcu
    rcases hu with ⟨σ, rfl⟩ | ⟨t', rfl⟩ | ⟨l, rfl⟩ <;> cases hcu
  have hlen : d.ctors.length ≠ 1 := by
    have h1 := find_of_prefix' hp.ctx.inds hfind
    simp only [oneCtor, h1] at hone
    intro e; rw [e] at hone; simp at hone
  simp only [show (d.ctors.length == 1) = false from by simpa using hlen, Bool.false_eq_true, if_false] at hrun
  obtain ⟨k', rfl⟩ : ∃ k', k = k' + 1 := by
    cases k with
    | zero => unfold Ochr.joinEnds at hrun; simp only [Machine.runs_exhausted_iff] at hrun
    | succ k' => exact ⟨k', rfl⟩
  obtain ⟨j, rfl⟩ : ∃ j, k' = j + 1 := by
    cases k' with
    | succ j => exact ⟨j, rfl⟩
    | zero =>
      exfalso
      rcases Machine.runs_joinEnds_inv hrun with ⟨-, bJ, hj⟩ | ⟨-, caps, bE, stE, dd, bD, hbe, -, -⟩
      · unfold Ochr.joinDrop at hj; simp only [Machine.runs_exhausted_iff] at hj
      · unfold Ochr.blockEntry at hbe; simp only [Machine.runs_exhausted_iff] at hbe
  have hSS : stS = stA ∨ ∃ bS' dps, Runs (Ochr.scrutType (j + 2) p ty) stA bS' dps stS := by
    cases typed with
    | true => obtain ⟨dps, hsc⟩ := hscT rfl; exact .inr ⟨_, dps, hsc⟩
    | false => exact .inl (hscU rfl)
  -- the entry and the declared type's reading (out of tail position), then the segments
  rcases Machine.runs_joinEnds_inv hrun with ⟨htl, -⟩ | ⟨-, caps, bE, stE, dd, bD, hbe, hdo, hj⟩
  · rw [hct] at htl; cases htl
  clear hrun
  -- the tables at the entry's end, along either branch
  have hDE : DecTab K.D stE := by
    rcases hj with ⟨-, bJ, hjd⟩ | ⟨-, g, stM, bM, v₁, T₁, st₂, bJ, bL, hmk, hjd, hlr⟩
    · exact DecTab.back hD (Runs.grows (grows_joinDropArm _ _ _ _ _ _ _ _) hjd)
    · exact DecTab.back (DecTab.back (DecTab.back hD (Runs.grows (grows_lendResult _ _ _ _ _) hlr))
        (Runs.grows (grows_joinDropArm _ _ _ _ _ _ _ _) hjd)) (Runs.grows (grows_markReserved _ _) hmk)
  have hgSE : TablesGrow stS stE := Runs.grows (grows_blockEntry _ _) hbe
  have hDS : DecTab K.D stS := DecTab.back hDE hgSE
  have hgAS : TablesGrow stA stS := by
    rcases hSS with rfl | ⟨bS', dps, hsc⟩
    · exact TablesGrow.refl _
    · exact Machine.growsM_of_growsIn (fun _ => (Machine.machineGrows (j + 2)).scrutType p ty) stA _ dps stS hsc
  have hDA : DecTab K.D stA := DecTab.back hDS hgAS
  -- the tag
  obtain ⟨hTok, tg, sA, ρA, ΔA, πA, htag, heA, hKA, htnA, htdA, hgA, hpA, hrA, hTA, hnp, cT, hcT, hcTlt, hcTk⟩ :=
    hTag K ρ φ π st stA s p ty d (j + 2) bA (fun m' hm' => ih m' (by omega)) hm hne hp hr hS hDA hfind hsort hacc
  obtain rfl : c = cT := hcTk c hh ps fs hcon
  have hSA : Strict.SGood K.dm K.Γ φ sA := Strict.sgood_tagOf hS hTok htag
  have hneA : 0 < stA.env.size := by rw [hKA.size]; exact hne
  have hetA := hTK.2.2.2.1 (j + 2) p ty K ρ π st stA bA () ρA ΔA πA _ none none hp hacc heA hpA het
  have hclA : StClean stA := (indAccess_clean hcl hec.clean hacc).clean
  -- the scrutinee's type (typed)
  obtain ⟨ρS, ΔS, heS, hKS, htdS, hgS, hpS, hrS, hetS, hclS, hTS⟩ : ∃ (ρS : Assignment) (ΔS : Nat → TyS),
      Ext { K with Δ := ΔA } ρA πA stA stS ρS ΔS πA ∧ Kept stA stS ∧ stS.tailDecl = stA.tailDecl ∧
      hintM { K with Δ := ΔS } ρS stS.goal = hintM { K with Δ := ΔA } ρA stA.goal ∧
      Pre { K with Δ := ΔS } ρS stS ∧ Rel { K with Δ := ΔS } ρS φ πA stS sA ∧
      (Term.matchInd p ty arms).EmbTyped { K with Δ := ΔS } ρS stS ∧ StClean stS ∧
      TempsMean { K with Δ := ΔA } ρA φ πA stA stS ρS ΔS πA := by
    cases typed with
    | true =>
      obtain ⟨dps, hsc⟩ := hscT rfl
      obtain ⟨ρS, ΔS, heS, hKS, henvS, -, htdS, hgS, hpS, hrS⟩ :=
        hST { K with Δ := ΔA } ρA φ πA stA stS sA p ty dps (j + 2) bS (ih.lower (by omega) ΔA) hneA hpA hrA hSA hDS hsc
      exact ⟨ρS, ΔS, heS, hKS, htdS, hgS, hpS, hrS,
        hTK.2.2.2.2.2.1 (j + 2) p ty { K with Δ := ΔA } ρA πA stA stS bS dps ρS ΔS πA _ none none hpA hsc heS hpS hetA,
        ((hcl.scrutType (j + 2) p ty stA).run hclA hsc).1.clean,
        TempsMean.of_same hpA.ctx.noLabel heS (fun f i w hw => by unfold tempAtM at hw ⊢; rw [henvS]; exact hw)
          (tempBounds_of_pre hpA)⟩
    | false =>
      obtain rfl := hscU rfl
      exact ⟨ρA, ΔA, Ext.refl _ _ _ _, Kept.rfl' _, rfl, rfl, hpA, hrA, hetA, hclA, TempsMean.refl _ _ _ _ _⟩
  have hneS : 0 < stS.env.size := by rw [hKS.size]; exact hneA
  -- the entry (out of tail position; the captures aligned with the table's)
  obtain ⟨hme, hbc, ρE, ΔE, πE, heE, hKE, hpE, hrE, hgE, hTE⟩ :=
    hEnt { K with Δ := ΔS } ρS φ πA stS stE sA _ caps (j + 1) bE hneS hpS hrS hSA hDE hbe
  obtain ⟨htdE, htnE, -⟩ := hEK _ _ _ _ _ _ hbe
  have hetE : (Term.matchInd p ty arms).EmbTyped { K with Δ := ΔE } ρE stE :=
    keepsTyped_of_keepsOldTy (fun st₁ st₂ b₁ a₁ h₁ => (hEK _ _ _ _ _ _ h₁).2.2.1) { K with Δ := ΔS } ρS πA stS stE
      bE caps ρE ΔE πE _ none none hpS hbe heE hpE hetS
  have hclE : StClean stE := (hEK _ _ _ _ _ _ hbe).2.2.2 ⟨fun σ hσ => Nat.lt_of_lt_of_le (hab σ hσ) (heA.trans heS).abs,
    valsOk_mono (fun _ h => EmbOk.refOk h) _ hec.vals, embOk_bbr hec.vals⟩ hclS
  have hKSE : Kept st stE := (hKA.trans hKS).trans hKE
  -- the checker lends: its reading at the entry's end is the table's, a borrow
  have hdd : dd = .ref x₀ := by rw [← declOf_eq_of_runs hDE hdo, hKSE.top, hdx]
  rcases hj with ⟨hnr', -⟩ | ⟨-, g, stM, bM, v₁, T₁, st₂, bJ, bL, hmk, hjd, hlr⟩
  · exact absurd hdd (hnr' x₀)
  clear hdo
  -- the reference after the entry
  have hSE : Strict.SGood K.dm K.Γ φ (matchEntry K φ true (.matchInd p ty arms) sA).1 :=
    Strict.sgood_matchEntry hSA _ _ hme
  have hneE : 0 < stE.env.size := by rw [hKE.size]; exact hneS
  -- the marking (`JoinMarkG`; its clause by `QuietMarkReservedG`; the arm's entry by `MarkKeepsG`)
  obtain ⟨hpM, hrM, hKM, hresM, hmarksM⟩ :=
    hJM { K with Δ := ΔE } ρE φ πE stE stM (matchEntry K φ true (.matchInd p ty arms) sA).1 _ caps (j + 1) bM g
      hneE hpE hrE hSE hbc hmk
  obtain ⟨htdM, htnM, habsM, hgoalM, hclM'⟩ := hMK _ _ _ _ _ _ hmk
  have hclM : StClean stM := hclM' hclE
  have hRLE : Machine.RefsLF stE := refsLF_of_clean hclE
  have hgEM : TablesGrow stE stM := Runs.grows (grows_markReserved _ _) hmk
  have heM : Ext { K with Δ := ΔE } ρE πE stE stM ρE ΔE πE :=
    ⟨by rw [habsM]; exact Nat.le_refl _, hgEM.nextLoan, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
  have hTM : TempsMean { K with Δ := ΔE } ρE φ πE stE stM ρE ΔE πE :=
    tempsMeanBelow_of_quiet_pre (hQM _ _) hpE heM hRLE hmk
  -- the arm and the drops
  obtain ⟨drops, net, bSJ, v₀, T₀, st₁, b₂, hsj, harm, b₃, hja⟩ := Machine.runs_joinDrop_inv hjd
  have hRL₂ : Machine.RefsLF st₂ :=
    refsLF_of_tkeeps (tkeeps_joinDropArm _ _ _ _ _ _ _ _) (refsLF_of_tkeeps (tkeeps_markReserved _ _) hRLE hmk) hjd
  have hgL : TablesGrow st₂ st' := Runs.grows (grows_lendResult _ _ _ _ _) hlr
  have hD₂ : DecTab K.D st₂ := DecTab.back hD hgL
  have hD₁ : DecTab K.D st₁ := DecTab.back hD₂ (Runs.grows (grows_joinAfter j drops v₀ T₀) hja)
  unfold Ochr.demand at harm
  rw [Machine.runs_modify_bind, Machine.runs_modify_bind] at harm
  have harm' : Runs (Ochr.eval (j + 2) typed a (if typed then none else if st.curTail then hint else none))
      { stM with wantTy := stS.wantHere, tailNext := st.curTail } b₂ (v₀, T₀) st₁ := by
    cases typed <;> exact harm
  clear harm
  have hk₀ : Kern stM { stM with wantTy := stS.wantHere, tailNext := st.curTail } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hme₀ : ModeEq stM { stM with wantTy := stS.wantHere, tailNext := st.curTail } := ⟨rfl, rfl, rfl, rfl⟩
  have heT : Ext K ρ π st stM ρE ΔE πE := ((heA.trans heS).trans heE).trans heM
  have hK₀ : Kept st { stM with wantTy := stS.wantHere, tailNext := st.curTail } :=
    (hKSE.trans hKM).trans (Kept.of_kern hk₀ hme₀)
  have habE : st.absTy.size ≤ stM.absTy.size := heT.abs
  have hagree : ∀ σ, a.anyAtom (· == .abs σ) = true → AgreeA K ΔE ρ ρE σ := fun σ hσ => by
    obtain ⟨a', d'⟩ := heT.agree σ (hab σ (by simp only [Term.anyAtom]; exact arms_get_anyAtom hget hσ))
    exact ⟨a'.symm, d'.symm⟩
  have hvA : a.valsOk (Strict.ValsP K ρ φ) := arms_get_valsOk hget (by simpa [Term.valsOk] using hv)
  have hecA : a.valsOk (EmbOk K.Γ) := arms_get_valsOk hget (by simpa [Term.valsOk] using hec.vals)
  have hnhA : a.hasHolePrim = false := arms_get_hole hget (by simpa [Term.hasHolePrim] using hnh)
  have habA : a.absBelow st.absTy.size := fun σ hσ => hab σ (by simp only [Term.anyAtom]; exact arms_get_anyAtom hget hσ)
  have hhA := hintArm_eq (K := K) (ρ := ρ) (ρ' := ρE) (Δ' := ΔE) (typed := typed) (tl := st.curTail) hhb heT.agree hctl
  have hokA : typed = false → (runT { K with Δ := ΔE } ρE φ st.curTail
      (hintM { K with Δ := ΔE } ρE (if typed then none else if st.curTail then hint else none)) a
      (matchEntry K φ (!st.curTail) (.matchInd p ty arms) sA).1).isSome := fun e => by
    have h1 := hok e
    rw [hhA, ← runT_congrA K ΔE ρ ρE φ _ a _ _ hagree, ← runArm_get arms c h' a hget]
    rcases hra : runArm K ρ φ st.curTail (tailHint st.curTail (hintM K ρ hint)) c arms
        (matchEntry K φ (!st.curTail) (.matchInd p ty arms) sA).1 with _ | ⟨r, s₁⟩
    · rw [runT_matchSev_none hone hfl hTok htag hnp hcT (by rw [hct]; exact hme) hra] at h1; cases h1
    · rfl
  have hhbA : HintBelow (if typed then none else if st.curTail then hint else none) stM.absTy.size := by
    split
    · exact hintBelow_none _
    · split
      · exact hhb.mono habE
      · exact hintBelow_none _
  have hcA : HintClean stM.absTy.size (if typed then none else if st.curTail then hint else none) := by
    split
    · exact HintClean.none _
    · split
      · exact hec.hintC.mono habE
      · exact HintClean.none _
  have hetArm : a.EmbTyped { K with Δ := ΔE } ρE stE :=
    hetE.sub (fun σ hσ => by simp only [Term.anyAtom]; exact arms_get_anyAtom hget hσ)
  have hrM' : Rel { K with Δ := ΔE } ρE φ πE stM (matchEntry K φ (!st.curTail) (.matchInd p ty arms) sA).1 := by
    rw [hct]; exact hrM
  have hSE' : Strict.SGood K.dm K.Γ φ (matchEntry K φ (!st.curTail) (.matchInd p ty arms) sA).1 := by
    rw [hct]; exact hSE
  -- the arm, by the induction hypothesis
  have hO := (ih (j + 2) (by omega) ΔE ρE).1 K.uc a { stM with wantTy := stS.wantHere, tailNext := st.curTail } st₁
    typed (if typed then none else if st.curTail then hint else none) v₀ T₀
    (matchEntry K φ (!st.curTail) (.matchInd p ty arms) sA).1 πE
    (hue.mono (Nat.le_of_eq hK₀.size.symm)) (hm.of_modeEq hK₀.mode) hctl (by rw [hK₀.size]; exact hne)
    (.inl (show stM.tailDecl = none by rw [htdM, htdE, htdS, htdA, htd]))
    (hpM.of_kern hk₀) (hrt.move hK₀.stack habE fun σ hσ => (heT.agree σ hσ).1) (hrM'.of_kern hk₀) hSE'
    (hVC K ΔE ρ ρE φ a hagree hvA) (absBelow_mono habA habE)
    (Term.EmbTyped.of_absTy (st := stE) (st₀ := { stM with wantTy := stS.wantHere, tailNext := st.curTail }) habsM hetArm)
    hhbA ⟨hclM.of_kern hk₀, hecA, hcA⟩ hnhA hokA hD₁ none (optTyClean_none _) b₂ harm'
  obtain ⟨⟨ρ₂, Δ₂, π₂, r, s₁, he₂, hx₂, hm₂, ha₂, hl₂, hp₂, hr₂, hg₂, hT₂⟩, hK₂, hkind⟩ := outGK_of_outLK hO
  have hx' : runT K ρ φ st.curTail (tailHint st.curTail (hintM K ρ hint)) a
      (matchEntry K φ (!st.curTail) (.matchInd p ty arms) sA).1 = some (r, s₁) := by
    rw [← hhA, runT_congrA K ΔE ρ ρE φ _ a _ _ hagree]; exact hx₂
  obtain ⟨hgR, -, -, hS₁⟩ := Strict.fund_all hc a hvA st.curTail _ _ s₁ r hSE' hx'
  -- the join's drops (`JoinDropG`: the popped value's meaning from the clause)
  obtain ⟨hTT, hk₃, hjok, ρ₃, Δ₃, π₃, he₃, hK₃, hm₃, ha₃, hl₃, hp₃, hr₃, hg₃, hT₃⟩ :=
    hJD.val (K := { K with Δ := Δ₂ }) (ρ := ρ₂) (φ := φ) (π := π₂) (s₁ := s₁) hsj hp₂ hr₂ hS₁ hm₂ ha₂ hl₂ hkind hgR
      (hRet _ typed a _ none _ b₂ (v₀, T₀) st₁ (hclM.of_kern hk₀)
        ⟨absBelow_mono habA habE, valsOk_mono (fun _ hv => EmbOk.refOk hv) a hecA, embOk_bbr hecA⟩ hcA (optTyClean_none _) harm') hja
  subst hTT
  -- the reserved label untouched by the arm and the drops (`ReservedKeptG`): its marks still the snapshot
  obtain ⟨hres₂, hsites₂⟩ :=
    hRK K.Γ (j + 1) (j + 2) bJ g (.matchInd p ty arms) a typed st.curTail stS.wantHere _ stM st₂ _ hecA hresM hjd
  have hmarks₂ := fun x => (hmarksM x).trans (hsites₂ x).symm
  have hS₂ := Strict.sgood_joinDrop hS₁ _ _ hjok
  -- the lending (`JoinLendG`; its clause by `QuietLendResultG`; the goal and the unknowns' types by `LendKeepsG`)
  obtain ⟨hout, hKL, hpL, hrL⟩ :=
    hJL { K with Δ := Δ₃ } ρ₃ φ π₃ st₂ st' _ _ _ caps v₁ T₁ r (v, T?) (j + 1) bL g hbc hp₃ hr₃ hS₂ hm₃ ha₃ hl₃ hres₂
      hmarks₂ hlr
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj hout
  obtain ⟨hgoalL, habsL⟩ := hLK _ _ _ _ _ _ _ _ _ hlr
  have heL : Ext { K with Δ := Δ₃ } ρ₃ π₃ st₂ st' ρ₃ Δ₃ π₃ :=
    ⟨by rw [habsL]; exact Nat.le_refl _, hgL.nextLoan, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
  have hTL : TempsMean { K with Δ := Δ₃ } ρ₃ φ π₃ st₂ st' ρ₃ Δ₃ π₃ :=
    tempsMeanBelow_of_quiet (hQL _ _ _ _ _) hp₃.ctx.noLabel heL (tempBounds_of_pre_withTempT hp₃) hRL₂ hlr
  have hgM : hintM { K with Δ := ΔE } ρE stM.goal = hintM { K with Δ := ΔS } ρS stS.goal := by rw [hgoalM]; exact hgE
  -- the reference lends: its reading of the declared type after the entry is the table's at the match's start
  have hrefl : isRefDecl (K.D.declOf (scopeOf (matchEntry K φ true (.matchInd p ty arms) sA).1)
      (.matchInd p ty arms)) = true := by
    rw [show scopeOf (matchEntry K φ true (.matchInd p ty arms) sA).1 = DecideScope.topReadings stE from scopeOf_rel hrE,
      hKSE.top, hdx]
    rfl
  refine ⟨⟨ρ₃, Δ₃, π₃, r, entryLend (K.D.blockCaps (scopeOf sA) (movedPlaces φ sA) (.matchInd p ty arms))
      (entrySnapshot (K.D.blockCaps (scopeOf sA) (movedPlaces φ sA) (.matchInd p ty arms))
        (matchEntry K φ true (.matchInd p ty arms) sA).1) r.2.label
      (joinDrop K φ (movedPlaces φ (matchEntry K φ true (.matchInd p ty arms) sA).1) (.matchInd p ty arms) s₁),
    ((heT.trans (Ext.of_kern_left hk₀ he₂)).trans he₃).trans heL, ?_, hm₃, ha₃, hl₃, hpL, hrL,
    by rw [hgoalL]; exact hg₃.trans (hg₂.trans (hgM.trans (hgS.trans hgA))),
    -- the twelfth change: the access's, the scrutinee's type, the entry's, the marking's (quiet), the arm's, the
    -- join's (`JoinDropG`), the lending's (quiet)
    hTA.trans' (hTS.trans' (hTE.trans' (hTM.trans' ((TempsMean.of_kern (Kern.rfl' _) hk₀
      (TempsMean.refl _ _ _ _ _)).trans' (hT₂.trans' (hT₃.trans' hTL))))))⟩,
    ((hK₀.trans hK₂).trans hK₃).trans hKL, hk₃⟩
  rw [hct] at hx'
  rw [hct, runT_matchSev_val (tl := false) hone hfl hTok htag hnp hcT hme (by rw [runArm_get arms c h' a hget]; exact hx') hjok]
  simp only [Bool.not_false]
  rw [matchEntry_lend_ref hrefl]

/-- **The declared borrow at any core** (DERIVED): out of tail position the lending path (`sevLend_coreK`); in it neither
side lends (`sevVal_coreK`'s tail branch). -/
theorem sevRef_coreK (hTag : MatchIndTagG) (hST : ScrutTypeG) (hEnt : MatchEntryG) (hJD : JoinDropG)
    (hEK : EntryKeepsG) (hJM : JoinMarkG) (hRK : ReservedKeptG) (hJL : JoinLendG) (hQM : QuietMarkReservedG)
    (hQL : QuietLendResultG) (hMK : MarkKeepsG) (hLK : LendKeepsG)
    (hTK : TypedKeptG) (hVC : ValsCongrA) (hcl : MachineClean)
    (hc : Strict.FundCtx K) {ρ : Assignment} {m : Nat}
    {p : Place} {ty : String} {arms : List (Hint × Term)} (ih : IH K φ (m + 3)) (hdir : p.Direct)
    (hone : oneCtor K.Γ ty = false) :
    CoreSimK K ρ φ (m + 1) (.matchInd p ty arms) (fun st => 0 < st.env.size ∧ MatchValAt p ty arms st ∧
      ∃ x, K.D.declOf (DecideScope.topReadings st) (.matchInd p ty arms) = .ref x) := by
  -- mc14: `EvalRetLFG` is a projection of `MachineClean` (`evalRetLFG_of_machineClean`, Temps/Quiet/Discharge), no longer assumed
  have hRet : EvalRetLFG := evalRetLFG_of_machineClean hcl
  intro st st' typed hint v T? s π hue hP
  by_cases hct : st.curTail = true
  · exact sevVal_coreK hTag hST hEnt hJD hEK hTK hVC hcl hc ih hdir hone
      st st' typed hint v T? s π hue ⟨hP.1, hP.2.1, .inl hct⟩
  · exact sevLend_coreK hTag hST hEnt hJD hEK hJM hRK hJL hQM hQL hMK hLK hTK hVC hcl hc ih hdir hone
      st st' typed hint v T? s π hue ⟨hP.1, hP.2.1, by simpa using hct, hP.2.2⟩

end

/-- **The step for a match on several constructors not at tail, on a constructor value, its declared type A BORROW**
(lead91; `EvalSimK`), typed or untyped: the lending path. ASSUMES 12 named facts: `MatchIndTagG`, `ScrutTypeG`,
`MatchEntryG` (MIXED), `JoinDropG` (MIXED), `EntryKeepsG` (CHECKER), `JoinMarkG` (MIXED), `ReservedKeptG` (CHECKER),
`JoinLendG` (MIXED, model half PROVED), `QuietMarkReservedG`, `QuietLendResultG`, `MarkKeepsG`, `LendKeepsG` (CHECKER,
the other lane's), with `TypedKeptG`, `ValsCongrA`, `MachineClean`, `EvalRetLFG`, `Strict.FundCtx K`. -/
theorem stepMatchSev_lend (hTag : MatchIndTagG) (hST : ScrutTypeG) (hEnt : MatchEntryG) (hJD : JoinDropG)
    (hEK : EntryKeepsG) (hJM : JoinMarkG) (hRK : ReservedKeptG) (hJL : JoinLendG) (hQM : QuietMarkReservedG)
    (hQL : QuietLendResultG) (hMK : MarkKeepsG) (hLK : LendKeepsG)
    (hTK : TypedKeptG) (hVC : ValsCongrA) (hcl : MachineClean)
    {K : RunCtx} {φ : Future} (hc : Strict.FundCtx K) :
    ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (p : Place) (ty : String) (arms : List (Hint × Term)),
      p.Direct → oneCtor K.Γ ty = false →
      EvalSimK { K with Δ := Δ } ρ φ n (.matchInd p ty arms)
        (fun st => 0 < st.env.size ∧ MatchValAt p ty arms st ∧
          ∃ x, K.D.declOf (DecideScope.topReadings st) (.matchInd p ty arms) = .ref x) := by
  -- mc14: `EvalRetLFG` is a projection of `MachineClean` (`evalRetLFG_of_machineClean`, Temps/Quiet/Discharge), no longer assumed
  have hRet : EvalRetLFG := evalRetLFG_of_machineClean hcl
  intro n ih Δ ρ p ty arms hdir hone
  by_cases hn : n < 3
  · intro st st' typed hint v T? s π hue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ given _ bh h
    exact absurd h (Machine.evalLow n typed _ hint st st' bh _ hn (fun w e => by cases e))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 2 := ⟨n - 3, by omega⟩
  have hc' : CoreSimK { K with Δ := Δ } ρ φ (m + 1) (.matchInd p ty arms)
      (fun st => 0 < st.env.size ∧ MatchValAt p ty arms st ∧
        ∃ x, K.D.declOf (DecideScope.topReadings st) (.matchInd p ty arms) = .ref x) :=
    sevRef_coreK (K := { K with Δ := Δ }) hTag hST hEnt hJD hEK hJM hRK hJL hQM hQL hMK hLK hTK hVC hcl
      ⟨hc.globals, hc.sorts⟩ ih hdir hone
  exact eval_of_coreK (K := { K with Δ := Δ }) Machine.evalInvD
    (fun a b hk _ ha => ⟨by rw [← ColumnC.size_of_erase hk.env]; exact ha.1, ha.2.1.of_kern hk,
      by rw [← ColumnC.topReadings_kern hk]; exact ha.2.2⟩)
    (fun w e => by cases e) (fun f as h e => by cases e)
    (fun st hst => by
      obtain ⟨x, hx⟩ := hst.2.2
      refine ⟨?_, ?_⟩ <;> rw [hx]
      · intro e; cases e
      · rfl) hc'

end Ochr.Meaning.Steps.Form.Master
