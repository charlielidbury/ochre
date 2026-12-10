import Ochr.Meaning.Steps.MasterMatchOneStep
import Ochr.Meaning.Steps.Machine.Temps.Quiet.Discharge
import Ochr.Meaning.Steps.Machine.MatchSevInv

/-!
# The match on an inductive not at tail, SEVERAL constructors, a constructor value (lead86, RULING-86-5; lead87, job 2)

The class (`MatchValAt` and `NoLendAt`): not by type, the scrutinee's access ends at a constructor value, and the declared
type read at the entry's end is not a borrow (no lending), along the match's prefix from every state with the same kernel.
The checker: the access, `scrutType` where typed, then `joinEnds` (`Machine.matchValInv_gen`): out of tail position the
entry (`blockEntry`), the declared type read, then `joinDrop` (`Machine.runs_joinDrop_inv`): the arm, then the drops over
the list `staticJoin` gave at the arm's entry with the arm's value waiting, the POPPED value returned (`joinAfter`). The
reference: the tag, `matchEntry` out of tail position, the arm at `tailHint`, `JoinDropOk` and `joinDrop`
(`runT_matchSev_val`). The entry by `MatchEntryG`, the join by the restated `JoinDropG` at any list. Lead86 derived the
EMPTY-join class (`JoinEmptyAt`: the list empty); the derivation never used the emptiness but to identify the popped
value with the arm's: lead87 deleted the conjunct (`JoinDropG` concluding the popped value's kind, `Value.KindOf`).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

set_option pp.deepTerms false
set_option pp.deepTerms.threshold 6

/-- The reference's match at several constructors fails where its arm does. -/
theorem runT_matchSev_none {K : RunCtx} {ρ : Assignment} {φ : Future} {tl : Bool} {H : TyS} {p : Place} {ty : String}
    {arms : List (Hint × Term)} {s sA : SState} {tg : Sem} {c : Nat} (hone : oneCtor K.Γ ty = false)
    (hfl : K.D.flags (scopeOf s) (.matchInd p ty arms) = (false, false)) (hT : TagOk K φ p s)
    (htag : tagOf K φ p indTag s = some (tg, sA)) (hnp : tg ≠ .proof) (hc : tg.asNat = some c)
    (hme : MatchEntryOk K φ (!tl) (.matchInd p ty arms) sA)
    (harm : runArm K ρ φ tl (tailHint tl H) c arms (matchEntry K φ (!tl) (.matchInd p ty arms) sA).1 = none) :
    runT K ρ φ tl H (.matchInd p ty arms) s = none := by
  have hip : tg.isProof = false := by cases tg <;> first | exact absurd rfl hnp | rfl
  have hme' : optCheck (MatchEntryOk K φ (!tl && !tg.isProof && !oneCtor K.Γ ty) (.matchInd p ty arms) sA) = some ⟨⟩ := by
    unfold optCheck; rw [if_pos]; rw [hip, hone]; simpa using hme
  rw [runT]
  simp only [SM.erasedIf, SM.stmtIf, hfl, Bool.false_eq_true, if_false]
  rw [SM.guarded_of hT, htag]
  simp only [bind, Option.bind]
  rw [hme']
  have hb : (!tl && !tg.isProof && !oneCtor K.Γ ty) = !tl := by rw [hip, hone]; simp
  rw [hc]
  simp only [hb]
  rw [harm]

/-- **The class with no lending**: along every run of the match's prefix (the access, `scrutType` or not, the entry or
not) from every state with the same kernel, at the fuels `evalMatchInd` runs them: the declared type read at the entry's
end is not a borrow (no lending). Before (lead86, `JoinEmptyAt`) it also asked the join's list (`staticJoin`) empty; the
restated `JoinDropG` covers the drops, so the conjunct is DELETED (lead87, job 2, RULING-86-5). -/
def NoLendAt (p : Place) (ty : String) (arms : List (Hint × Term)) (st : MState) : Prop :=
  ∀ st₀, Kern st st₀ → ∀ (m bA : Nat) (stA stS stE : MState),
    Runs (do Ochr.abstractMatchCheck p ty; Ochr.accessPath (m + 2) p; Ochr.accessNeutralHead (m + 2) p) st₀ bA () stA →
    (stS = stA ∨ ∃ bS dps, Runs (Ochr.scrutType (m + 2) p ty) stA bS dps stS) →
    (stE = stS ∨ ∃ bE caps, Runs (Ochr.blockEntry (m + 1) (.matchInd p ty arms)) stS bE caps stE) →
    ∀ dd bD, Runs (withLive true (Ochr.declOf (m + 1) false [] [] (.matchInd p ty arms))) stE bD dd stE →
      ∀ x, dd ≠ .ref x

theorem NoLendAt.of_kern {p : Place} {ty : String} {arms : List (Hint × Term)} {a b : MState} (hk : Kern a b)
    (h : NoLendAt p ty arms a) : NoLendAt p ty arms b :=
  fun st₀ hk₀ => h st₀ (hk.trans hk₀)

/-- **The entry keeps the tail flags and the old types** (CHECKER, NEW, lead86; row EN02): `blockEntry` (the block's
captures accessed) leaves the tail flags and the old entries of the table of unknowns' types as they are, so the arm
starts with the match's tail flags and its embedded unknowns typed (`KeepsOldTy`, as `OldTyKeptM`'s accesses), and keeps
a clean state clean (`MachineClean` has no `blockEntry` field; the machine lane's `MachineCleanIH.blockEntry` will give
this clause, the term clean at the start). -/
def EntryKeepsG : Prop :=
  ∀ (m : Nat) (t : Term) (st st' : MState) (b : Nat) (caps : Array (Place × Nat)),
    Runs (Ochr.blockEntry m t) st b caps st' →
    st'.tailDecl = st.tailDecl ∧ st'.tailNext = st.tailNext ∧
      (∀ σ, σ < st.absTy.size → st'.absTy[σ]? = st.absTy[σ]?) ∧ (TermClean st.absTy.size t → StClean st → StClean st')

/-- The reference's entry lends nothing after the join where the match's declared type is not a borrow. -/
theorem matchEntry_lend_id {K : RunCtx} {φ : Future} {ent : Bool} {mt : Term} {s : SState}
    (hnr : isRefDecl (K.D.declOf (scopeOf (matchEntry K φ ent mt s).1) mt) = false) (lab : Option Nat) (s₂ : SState) :
    (matchEntry K φ ent mt s).2 lab s₂ = s₂ := by
  unfold matchEntry at hnr ⊢
  cases ent with
  | false => rfl
  | true => simp only [if_true] at hnr ⊢; rw [hnr]; rfl

section
variable {K : RunCtx} {φ : Future}

/-- The join's lines after the arm only grow the tables. -/
theorem grows_joinAfter (j : Nat) (drops : List Place) (v : Value) (T : Option Value) :
    GrowsM (joinAfter j drops v T) :=
  Machine.growsM_of_growsIn fun _ => by
    unfold joinAfter joinTail
    split
    · exact Machine.growsIn_pure _
    · refine Machine.growsIn_bind Machine.growsIn_getFlags fun fl => ?_
      refine Machine.growsIn_bind (Machine.growsIn_pushTemp _ _ _) fun _ => ?_
      refine Machine.growsIn_bind (Machine.growsIn_forIn_list drops _ fun q _ => ?_) fun _ => ?_
      · exact Machine.growsIn_bind ((Machine.machineGrows j).movedPlace q) fun q' =>
          Machine.growsIn_bind ((Machine.machineGrows j).dropAtJoin q') fun _ => Machine.growsIn_pure _
      · exact Machine.growsIn_bind Machine.growsIn_popTemp fun _ =>
          Machine.growsIn_bind (Machine.growsIn_setFlags fl) fun _ => Machine.growsIn_pure _

/-- **The match on several constructors not at tail, on a constructor value, `CoreSimK`**
(DERIVED; lead91: also at a core in tail position whatever the declared type, where neither side lends): ASSUMES `MatchIndTagG`, `ScrutTypeG`, `MatchEntryG`, `JoinDropG` (MIXED) with `TypedKeptG`, `ValsCongrA`,
`MachineClean`, `Strict.FundCtx K`; the inversions and the reference's clause PROVED. -/
theorem sevVal_coreK (hTag : MatchIndTagG) (hST : ScrutTypeG) (hEnt : MatchEntryG) (hJD : JoinDropG)
    (hEK : EntryKeepsG) (hTK : TypedKeptG) (hVC : ValsCongrA) (hcl : MachineClean)
    (hc : Strict.FundCtx K) {ρ : Assignment} {m : Nat}
    {p : Place} {ty : String} {arms : List (Hint × Term)} (ih : IH K φ (m + 3)) (hdir : p.Direct)
    (hone : oneCtor K.Γ ty = false) :
    CoreSimK K ρ φ (m + 1) (.matchInd p ty arms) (fun st => 0 < st.env.size ∧ MatchValAt p ty arms st ∧
      (st.curTail = true ∨
        NoLendAt p ty arms st ∧ ∀ x, K.D.declOf (DecideScope.topReadings st) (.matchInd p ty arms) ≠ .ref x)) := by
  -- mc14: `EvalRetLFG` is a projection of `MachineClean` (`evalRetLFG_of_machineClean`, Temps/Quiet/Discharge), no longer assumed
  have hRet : EvalRetLFG := evalRetLFG_of_machineClean hcl
  intro st st' typed hint v T? s π hue hP _ hm hctl htn htd _ hp hrt hr hS hv hab het hhb hec hnh hfl hok hD given _ bh h
  obtain ⟨hne, hcls, hnl⟩ := hP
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
  -- the entry (out of tail position) and the join's run, from `stE`
  obtain ⟨stE, hentE, hjd⟩ : ∃ stE : MState,
      ((st.curTail = true ∧ stE = stS) ∨ (st.curTail = false ∧ ∃ caps bE, Runs (Ochr.blockEntry (j + 1)
        (.matchInd p ty arms)) stS bE caps stE)) ∧
      ∃ bJ, Runs (Ochr.joinDrop (j + 1) (.matchInd p ty arms)
        (do Ochr.demand stS.wantHere; modify fun s => { s with tailNext := st.curTail }
            Ochr.eval (j + 2) typed a (if typed then none else if typed then none else if st.curTail then hint else none)))
        stE bJ (v, T?) st' := by
    rcases Machine.runs_joinEnds_inv hrun with ⟨htl, bJ, hj⟩ | ⟨htl, caps, bE, stE, dd, bD, hbe, hdo, hj⟩
    · exact ⟨stS, .inl ⟨htl, rfl⟩, bJ, hj⟩
    · rcases hj with ⟨-, bJ, hj⟩ | ⟨⟨x, rfl⟩, -⟩
      · exact ⟨stE, .inr ⟨htl, caps, bE, hbe⟩, bJ, hj⟩
      · rcases hnl with h1 | ⟨hje, -⟩
        · rw [h1] at htl; cases htl
        · exact absurd rfl ((hje st (Kern.rfl' st) j bA stA stS stE hacc hSS (.inr ⟨bE, caps, hbe⟩)) _ bD hdo x)
  clear hrun
  obtain ⟨bJ, hjd⟩ := hjd
  obtain ⟨drops, net, bSJ, v₀, T₀, st₁, b₂, hsj, harm, b₃, hja⟩ := Machine.runs_joinDrop_inv hjd
  clear hjd
  have hEE : stE = stS ∨ ∃ bE caps, Runs (Ochr.blockEntry (j + 1) (.matchInd p ty arms)) stS bE caps stE := by
    rcases hentE with ⟨-, rfl⟩ | ⟨-, caps, bE, hbe⟩
    · exact .inl rfl
    · exact .inr ⟨bE, caps, hbe⟩
  -- the join's drops (any list): the tables grow along them, so the table is aligned at the arm's exit
  have hD₁ : DecTab K.D st₁ := DecTab.back hD (Runs.grows (grows_joinAfter j drops v₀ T₀) hja)
  unfold Ochr.demand at harm
  rw [Machine.runs_modify_bind, Machine.runs_modify_bind] at harm
  have harm' : Runs (Ochr.eval (j + 2) typed a (if typed then none else if st.curTail then hint else none))
      { stE with wantTy := stS.wantHere, tailNext := st.curTail } b₂ (v₀, T₀) st₁ := by
    cases typed <;> exact harm
  clear harm
  -- the tables, from the end back
  have hk₀ : Kern stE { stE with wantTy := stS.wantHere, tailNext := st.curTail } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hme₀ : ModeEq stE { stE with wantTy := stS.wantHere, tailNext := st.curTail } := ⟨rfl, rfl, rfl, rfl⟩
  have hD₀ : DecTab K.D { stE with wantTy := stS.wantHere, tailNext := st.curTail } :=
    DecTab.back hD₁ (Runs.grows (grows_eval _ _ _ _) harm')
  have hDE : DecTab K.D stE := DecTab.of_kern hk₀.symm hD₀
  have hgSE : TablesGrow stS stE := by
    rcases hEE with rfl | ⟨bE, caps, hbe⟩
    · exact TablesGrow.refl _
    · exact Runs.grows (grows_blockEntry _ _) hbe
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
        -- the scrutinee's type leaves Ω as it was (`ScrutTypeG`): the clause by (α)
        TempsMean.of_same hpA.ctx.noLabel heS (fun f i w hw => by unfold tempAtM at hw ⊢; rw [henvS]; exact hw)
          (tempBounds_of_pre hpA)⟩
    | false =>
      obtain rfl := hscU rfl
      exact ⟨ρA, ΔA, Ext.refl _ _ _ _, Kept.rfl' _, rfl, rfl, hpA, hrA, hetA, hclA, TempsMean.refl _ _ _ _ _⟩
  have hneS : 0 < stS.env.size := by rw [hKS.size]; exact hneA
  -- the entry (out of tail position)
  obtain ⟨ρE, ΔE, πE, heE, hKE, htdE, htnE, hgE, hpE, hrE, hetE, hclE, hme, hTE⟩ : ∃ (ρE : Assignment) (ΔE : Nat → TyS)
      (πE : Nat → Nat), Ext { K with Δ := ΔS } ρS πA stS stE ρE ΔE πE ∧ Kept stS stE ∧ stE.tailDecl = stS.tailDecl ∧
      stE.tailNext = stS.tailNext ∧
      hintM { K with Δ := ΔE } ρE stE.goal = hintM { K with Δ := ΔS } ρS stS.goal ∧
      Pre { K with Δ := ΔE } ρE stE ∧
      Rel { K with Δ := ΔE } ρE φ πE stE (matchEntry K φ (!st.curTail) (.matchInd p ty arms) sA).1 ∧
      (Term.matchInd p ty arms).EmbTyped { K with Δ := ΔE } ρE stE ∧ StClean stE ∧
      MatchEntryOk K φ (!st.curTail) (.matchInd p ty arms) sA ∧
      TempsMean { K with Δ := ΔS } ρS φ πA stS stE ρE ΔE πE := by
    rcases hentE with ⟨htl, rfl⟩ | ⟨htl, caps, bE, hbe⟩
    · rw [htl]
      exact ⟨ρS, ΔS, πA, Ext.refl _ _ _ _, Kept.rfl' _, rfl, rfl, rfl, hpS, by simpa [matchEntry] using hrS, hetS, hclS,
        (fun e => by cases e), TempsMean.refl _ _ _ _ _⟩
    · rw [htl]
      obtain ⟨hme, -, ρE, ΔE, πE, heE, hKE, hpE, hrE, hgE, hTE⟩ :=
        hEnt { K with Δ := ΔS } ρS φ πA stS stE sA _ caps (j + 1) bE hneS hpS hrS hSA hDE hbe
      obtain ⟨htdE, htnE, hold⟩ := hEK _ _ _ _ _ _ hbe
      exact ⟨ρE, ΔE, πE, heE, hKE, htdE, htnE, hgE, hpE, hrE,
        keepsTyped_of_keepsOldTy (fun st₁ st₂ b₁ a₁ h₁ => (hEK _ _ _ _ _ _ h₁).2.2.1) { K with Δ := ΔS } ρS πA stS stE
          bE caps ρE ΔE πE _ none none hpS hbe heE hpE hetS,
        (hEK _ _ _ _ _ _ hbe).2.2.2 ⟨fun σ hσ => Nat.lt_of_lt_of_le (hab σ hσ) (heA.trans heS).abs,
          valsOk_mono (fun _ h => EmbOk.refOk h) _ hec.vals, embOk_bbr hec.vals⟩ hclS, hme, hTE⟩
  have heT : Ext K ρ π st stE ρE ΔE πE := (heA.trans heS).trans heE
  have hK₀ : Kept st { stE with wantTy := stS.wantHere, tailNext := st.curTail } :=
    ((hKA.trans hKS).trans hKE).trans (Kept.of_kern hk₀ hme₀)
  have habE : st.absTy.size ≤ stE.absTy.size := heT.abs
  have hagree : ∀ σ, a.anyAtom (· == .abs σ) = true → AgreeA K ΔE ρ ρE σ := fun σ hσ => by
    obtain ⟨a', d'⟩ := heT.agree σ (hab σ (by simp only [Term.anyAtom]; exact arms_get_anyAtom hget hσ))
    exact ⟨a'.symm, d'.symm⟩
  have hvA : a.valsOk (Strict.ValsP K ρ φ) := arms_get_valsOk hget (by simpa [Term.valsOk] using hv)
  have hecA : a.valsOk (EmbOk K.Γ) := arms_get_valsOk hget (by simpa [Term.valsOk] using hec.vals)
  have hnhA : a.hasHolePrim = false := arms_get_hole hget (by simpa [Term.hasHolePrim] using hnh)
  have habA : a.absBelow st.absTy.size := fun σ hσ => hab σ (by simp only [Term.anyAtom]; exact arms_get_anyAtom hget hσ)
  have hSE : Strict.SGood K.dm K.Γ φ (matchEntry K φ (!st.curTail) (.matchInd p ty arms) sA).1 :=
    Strict.sgood_matchEntry hSA _ _ hme
  have hlend : ∀ lab s₂, (matchEntry K φ (!st.curTail) (.matchInd p ty arms) sA).2 lab s₂ = s₂ := by
    rcases hnl with h1 | ⟨-, hnr⟩
    · intro lab s₂; rw [h1]; rfl
    refine matchEntry_lend_id ?_
    rw [scopeOf_rel hrE, ((hKA.trans hKS).trans hKE).top]
    cases hd : K.D.declOf (DecideScope.topReadings st) (.matchInd p ty arms) <;> first | rfl | exact absurd hd (hnr _)
  have hhA := hintArm_eq (K := K) (ρ := ρ) (ρ' := ρE) (Δ' := ΔE) (typed := typed) (tl := st.curTail) hhb heT.agree hctl
  have hokA : typed = false → (runT { K with Δ := ΔE } ρE φ st.curTail
      (hintM { K with Δ := ΔE } ρE (if typed then none else if st.curTail then hint else none)) a
      (matchEntry K φ (!st.curTail) (.matchInd p ty arms) sA).1).isSome := fun e => by
    have h1 := hok e
    rw [hhA, ← runT_congrA K ΔE ρ ρE φ _ a _ _ hagree, ← runArm_get arms c h' a hget]
    rcases hra : runArm K ρ φ st.curTail (tailHint st.curTail (hintM K ρ hint)) c arms
        (matchEntry K φ (!st.curTail) (.matchInd p ty arms) sA).1 with _ | ⟨r, s₁⟩
    · rw [runT_matchSev_none hone hfl hTok htag hnp hcT hme hra] at h1; cases h1
    · rfl
  have hhbA : HintBelow (if typed then none else if st.curTail then hint else none) stE.absTy.size := by
    split
    · exact hintBelow_none _
    · split
      · exact hhb.mono habE
      · exact hintBelow_none _
  have hcA : HintClean stE.absTy.size (if typed then none else if st.curTail then hint else none) := by
    split
    · exact HintClean.none _
    · split
      · exact hec.hintC.mono habE
      · exact HintClean.none _
  have hetArm : a.EmbTyped { K with Δ := ΔE } ρE stE :=
    hetE.sub (fun σ hσ => by simp only [Term.anyAtom]; exact arms_get_anyAtom hget hσ)
  -- the arm, by the induction hypothesis
  have hO := (ih (j + 2) (by omega) ΔE ρE).1 K.uc a { stE with wantTy := stS.wantHere, tailNext := st.curTail } st₁
    typed (if typed then none else if st.curTail then hint else none) v₀ T₀
    (matchEntry K φ (!st.curTail) (.matchInd p ty arms) sA).1 πE
    (hue.mono (Nat.le_of_eq hK₀.size.symm)) (hm.of_modeEq hK₀.mode) hctl (by rw [hK₀.size]; exact hne)
    (.inl (show stE.tailDecl = none by rw [htdE, htdS, htdA, htd]))
    (hpE.of_kern hk₀) (hrt.move hK₀.stack habE fun σ hσ => (heT.agree σ hσ).1) (hrE.of_kern hk₀) hSE
    (hVC K ΔE ρ ρE φ a hagree hvA) (absBelow_mono habA habE)
    (Term.EmbTyped.of_absTy (st := stE) (st₀ := { stE with wantTy := stS.wantHere, tailNext := st.curTail }) rfl hetArm)
    hhbA ⟨hclE.of_kern hk₀, hecA, hcA⟩ hnhA hokA hD₁ none (optTyClean_none _) b₂ harm'
  obtain ⟨⟨ρ₂, Δ₂, π₂, r, s₁, he₂, hx₂, hm₂, ha₂, hl₂, hp₂, hr₂, hg₂, hT₂⟩, hK₂, hkind⟩ := outGK_of_outLK hO
  have hx' : runT K ρ φ st.curTail (tailHint st.curTail (hintM K ρ hint)) a
      (matchEntry K φ (!st.curTail) (.matchInd p ty arms) sA).1 = some (r, s₁) := by
    rw [← hhA, runT_congrA K ΔE ρ ρE φ _ a _ _ hagree]; exact hx₂
  obtain ⟨hgR, -, -, hS₁⟩ := Strict.fund_all hc a hvA st.curTail _ _ s₁ r hSE hx'
  -- the join (its drops, the POPPED value returned), by `JoinDropG` (the popped value's meaning from the clause)
  obtain ⟨hTT, hk₃, hjok, ρ₃, Δ₃, π₃, he₃, hK₃, hm₃, ha₃, hl₃, hp₃, hr₃, hg₃, hT₃⟩ :=
    hJD.val (K := { K with Δ := Δ₂ }) (ρ := ρ₂) (φ := φ) (π := π₂) (s₁ := s₁) hsj hp₂ hr₂ hS₁ hm₂ ha₂ hl₂ hkind hgR
      (hRet _ typed a _ none _ b₂ (v₀, T₀) st₁ (hclE.of_kern hk₀)
        ⟨absBelow_mono habA habE, valsOk_mono (fun _ hv => EmbOk.refOk hv) a hecA, embOk_bbr hecA⟩ hcA (optTyClean_none _) harm') hja
  subst hTT
  refine ⟨⟨ρ₃, Δ₃, π₃, r, joinDrop K φ (movedPlaces φ (matchEntry K φ (!st.curTail) (.matchInd p ty arms) sA).1)
      (.matchInd p ty arms) s₁, (heT.trans (Ext.of_kern_left hk₀ he₂)).trans he₃, ?_, hm₃, ha₃, hl₃, hp₃, hr₃,
    hg₃.trans (hg₂.trans (hgE.trans (hgS.trans hgA))),
    -- the twelfth change: the access's (per-fact), the scrutinee's type (Ω as it was), the entry's (per-fact), the
    -- arm's, the join's (`JoinDropG`)
    hTA.trans' (hTS.trans' (hTE.trans' ((TempsMean.of_kern (Kern.rfl' _) hk₀ (TempsMean.refl _ _ _ _ _)).trans'
      (hT₂.trans' hT₃))))⟩,
    (hK₀.trans hK₂).trans hK₃, hk₃⟩
  rw [runT_matchSev_val hone hfl hTok htag hnp hcT hme (by rw [runArm_get arms c h' a hget]; exact hx') hjok, hlend]

/-- **The step for a match on several constructors not at tail, on a constructor value** (any join list; `EvalSimK`;
the declared type not a borrow, not `any`, not a proof), typed or untyped. ASSUMES 5 named facts: `MatchIndTagG`,
`ScrutTypeG`, `MatchEntryG`, `JoinDropG` (MIXED; `JoinDropG` restated to the popped value, RULING-86-5), `EntryKeepsG`
(CHECKER), with `TypedKeptG`, `ValsCongrA`, `MachineClean`, `Strict.FundCtx K`. -/
theorem stepMatchSev_val (hTag : MatchIndTagG) (hST : ScrutTypeG) (hEnt : MatchEntryG) (hJD : JoinDropG)
    (hEK : EntryKeepsG) (hTK : TypedKeptG) (hVC : ValsCongrA) (hcl : MachineClean)
    (hc : Strict.FundCtx K) :
    ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (p : Place) (ty : String) (arms : List (Hint × Term)),
      p.Direct → oneCtor K.Γ ty = false →
      EvalSimK { K with Δ := Δ } ρ φ n (.matchInd p ty arms)
        (fun st => 0 < st.env.size ∧ MatchValAt p ty arms st ∧ NoLendAt p ty arms st ∧
          (∀ x, K.D.declOf (DecideScope.topReadings st) (.matchInd p ty arms) ≠ .ref x) ∧
          K.D.declOf (DecideScope.topReadings st) (.matchInd p ty arms) ≠ .any ∧
          (K.D.declOf (DecideScope.topReadings st) (.matchInd p ty arms)).isProof = false) := by
  -- mc14: `EvalRetLFG` is a projection of `MachineClean` (`evalRetLFG_of_machineClean`, Temps/Quiet/Discharge), no longer assumed
  have hRet : EvalRetLFG := evalRetLFG_of_machineClean hcl
  intro n ih Δ ρ p ty arms hdir hone
  by_cases hn : n < 3
  · intro st st' typed hint v T? s π hue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ given _ bh h
    exact absurd h (Machine.evalLow n typed _ hint st st' bh _ hn (fun w e => by cases e))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 2 := ⟨n - 3, by omega⟩
  have hc' : CoreSimK { K with Δ := Δ } ρ φ (m + 1) (.matchInd p ty arms)
      (fun st => 0 < st.env.size ∧ MatchValAt p ty arms st ∧ NoLendAt p ty arms st ∧
        (∀ x, K.D.declOf (DecideScope.topReadings st) (.matchInd p ty arms) ≠ .ref x) ∧
        K.D.declOf (DecideScope.topReadings st) (.matchInd p ty arms) ≠ .any ∧
        (K.D.declOf (DecideScope.topReadings st) (.matchInd p ty arms)).isProof = false) :=
    fun st st' typed hint v T? s π hue hP => sevVal_coreK (K := { K with Δ := Δ }) hTag hST hEnt hJD hEK hTK hVC hcl
      ⟨hc.globals, hc.sorts⟩ ih hdir hone st st' typed hint v T? s π hue ⟨hP.1, hP.2.1, .inr ⟨hP.2.2.1, hP.2.2.2.1⟩⟩
  exact eval_of_coreK (K := { K with Δ := Δ }) Machine.evalInvD
    (fun a b hk _ ha => ⟨by rw [← ColumnC.size_of_erase hk.env]; exact ha.1, ha.2.1.of_kern hk, ha.2.2.1.of_kern hk,
      by rw [← ColumnC.topReadings_kern hk]; exact ha.2.2.2.1, by rw [← ColumnC.topReadings_kern hk]; exact ha.2.2.2.2⟩)
    (fun w e => by cases e) (fun f as h e => by cases e) (fun st hst => hst.2.2.2.2) hc'

end

end Ochr.Meaning.Steps.Form.Master