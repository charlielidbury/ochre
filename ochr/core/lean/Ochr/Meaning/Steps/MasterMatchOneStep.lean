import Ochr.Meaning.Steps.Machine.MatchOneInv

/-!
# The match on an inductive not at tail, one constructor, a constructor value: the step DERIVED (lead86, RULING-86-2)

The class (`MatchValAt`): the match is not by type, and the scrutinee's access ends at a constructor value, from every
state with the same kernel (so the class is closed under `Kern`, as `eval_of_coreK` asks). On it, `evalCore`'s
`.matchInd` clause is `evalMatchInd` from the entry (`Machine.runs_evalCore_matchInd`), whose run is the access, then
(typed) `scrutType`, then the one arm (`Machine.matchOneInvD`, PROVED); the reference's clause is the tag's access, then
the arm at `tailHint` (`runT_matchInd_one`, PROVED). No entry and no join on either side (D93). The access is related by
`MatchIndTagG`, the type by `ScrutTypeG` (MIXED, reused as they stand), the arm by the induction hypothesis (`EvalAt`
at the arm's hint: none typed, the match's own untyped in tail position, none untyped out of it; the reference's
`tailHint` agrees, `hintArm_eq`).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

set_option pp.deepTerms false
set_option pp.deepTerms.threshold 6

/-- **The class of the derived step**: not by type, and the access ends at a constructor value, at every state with the
same kernel (MI00's "a constructor value"). -/
def MatchValAt (p : Place) (ty : String) (arms : List (Hint × Term)) (st : MState) : Prop :=
  ∀ st₀, Kern st st₀ →
    (∀ b st₁ r, Runs (Ochr.byTypeMatch ty arms) st₀ b r st₁ → r = false) ∧
    ∀ m bA stA, Runs (do Ochr.abstractMatchCheck p ty; Ochr.accessPath m p; Ochr.accessNeutralHead m p) st₀ bA () stA →
      ∃ t c h ps fs, ckContent stA.env p = some (.ind t c h ps fs)

theorem MatchValAt.of_kern {p : Place} {ty : String} {arms : List (Hint × Term)} {a b : MState} (hk : Kern a b)
    (h : MatchValAt p ty arms a) : MatchValAt p ty arms b :=
  fun st₀ hk₀ => h st₀ (hk.trans hk₀)

/-- One arm at index `c`: the list is that arm and `c` is `0`. -/
theorem arms_one {arms : List (Hint × Term)} {c : Nat} {h : Hint} {a : Term} (hl : arms.length = 1)
    (hg : arms[c]? = some (h, a)) : arms = [(h, a)] ∧ c = 0 := by
  match arms, hl with
  | [x], _ =>
    cases c with
    | zero => simp only [List.getElem?_cons_zero, Option.some.injEq] at hg; exact ⟨by rw [hg], rfl⟩
    | succ c => simp at hg

/-- **The reference's match at one constructor on a data tag `0`**: its arm at `tailHint`, from the tag's end. -/
theorem runT_matchOne_val {K : RunCtx} {ρ : Assignment} {φ : Future} {tl : Bool} {H : TyS} {p : Place} {ty : String}
    {h : Hint} {a : Term} {s sA : SState} {tg : Sem} (hone : oneCtor K.Γ ty = true)
    (hfl : K.D.flags (scopeOf s) (.matchInd p ty [(h, a)]) = (false, false)) (hT : TagOk K φ p s)
    (htag : tagOf K φ p indTag s = some (tg, sA)) (hnp : tg ≠ .proof) (hc : tg.asNat = some 0) :
    runT K ρ φ tl H (.matchInd p ty [(h, a)]) s = runT K ρ φ tl (tailHint tl H) a sA := by
  rw [runT_matchInd_one tl H p ty h a s hone]
  simp only [SM.erasedIf, hfl, Bool.false_eq_true, if_false, SM.stmtIf]
  rw [SM.guarded_of hT, htag]
  simp only
  split
  · rfl
  · rename_i hne; exact absurd hc hne

/-- **The reference's match at several constructors on a data tag** (the model, PROVED by unfolding): the tag's
access, [Entry] where not in tail position (`MatchEntryOk`, `matchEntry`), the arm the tag selects at `tailHint` from
the entry's end, the join's strict test and drop (`JoinDropOk`, `joinDrop` at the places moved after the entry), and the
entry's lending at the result's label (none unless the match's declared type is a borrow). -/
theorem runT_matchSev_val {K : RunCtx} {ρ : Assignment} {φ : Future} {tl : Bool} {H : TyS} {p : Place} {ty : String}
    {arms : List (Hint × Term)} {s sA s₁ : SState} {tg : Sem} {c : Nat} {r : Res} (hone : oneCtor K.Γ ty = false)
    (hfl : K.D.flags (scopeOf s) (.matchInd p ty arms) = (false, false)) (hT : TagOk K φ p s)
    (htag : tagOf K φ p indTag s = some (tg, sA)) (hnp : tg ≠ .proof) (hc : tg.asNat = some c)
    (hme : MatchEntryOk K φ (!tl) (.matchInd p ty arms) sA)
    (harm : runArm K ρ φ tl (tailHint tl H) c arms (matchEntry K φ (!tl) (.matchInd p ty arms) sA).1 = some (r, s₁))
    (hj : JoinDropOk K φ (movedPlaces φ (matchEntry K φ (!tl) (.matchInd p ty arms) sA).1) (.matchInd p ty arms) s₁) :
    runT K ρ φ tl H (.matchInd p ty arms) s =
      some (r, (matchEntry K φ (!tl) (.matchInd p ty arms) sA).2 r.2.label
        (joinDrop K φ (movedPlaces φ (matchEntry K φ (!tl) (.matchInd p ty arms) sA).1) (.matchInd p ty arms) s₁)) := by
  have hip : tg.isProof = false := by cases tg <;> first | exact absurd rfl hnp | rfl
  have hme' : optCheck (MatchEntryOk K φ (!tl && !tg.isProof && !oneCtor K.Γ ty) (.matchInd p ty arms) sA) = some ⟨⟩ := by
    unfold optCheck; rw [if_pos]; rw [hip, hone]; simpa using hme
  have hjo : optCheck (tg.isProof = true ∨ oneCtor K.Γ ty = true ∨
      JoinDropOk K φ (movedPlaces φ (matchEntry K φ (!tl) (.matchInd p ty arms) sA).1) (.matchInd p ty arms) s₁) =
      some ⟨⟩ := by
    unfold optCheck; rw [if_pos]; exact Or.inr (Or.inr hj)
  rw [runT]
  simp only [SM.erasedIf, SM.stmtIf, hfl, Bool.false_eq_true, if_false]
  rw [SM.guarded_of hT, htag]
  simp only [bind, Option.bind]
  rw [hme']
  have hb : (!tl && !tg.isProof && !oneCtor K.Γ ty) = !tl := by rw [hip, hone]; simp
  rw [hc]
  simp only [hb]
  rw [harm]
  simp only
  rw [hjo]
  simp only [hone, hip, Bool.false_eq_true, if_false]

/-- **The arm's hint is the reference's** (`evalMatchInd` hands the arm none typed, the match's own expected type
untyped, which `evalCore` makes the hint in tail position and none out of it; the reference runs the arm at `tailHint`),
under an extension that agrees below the hint's unknowns. -/
theorem hintArm_eq {K : RunCtx} {ρ ρ' : Assignment} {Δ' : Nat → TyS} {typed tl : Bool} {hint : Option Value} {n : Nat}
    (hhb : HintBelow hint n) (hag : ∀ σ, σ < n → ρ' σ = ρ σ ∧ Δ' σ = K.Δ σ) (htl : typed = true → tl = false) :
    hintM { K with Δ := Δ' } ρ' (if typed then none else if tl then hint else none) = tailHint tl (hintM K ρ hint) := by
  cases typed with
  | true => rw [htl rfl]; rfl
  | false =>
    cases tl with
    | true => simp only [Bool.false_eq_true, if_false, if_true, tailHint]; exact hintM_congrA hhb hag
    | false => rfl

section
variable {K : RunCtx} {φ : Future}

/-- **The one-constructor match on a constructor value, from `evalMatchInd`'s run** (DERIVED; lead91, factored out of
`matchOneVal_coreK` so that the η path's re-entry, which calls `evalMatchInd` directly, reuses it): at any tail flag
`tl`, the class at the run's own start (`byTypeMatch` false, the access ending at a constructor value), the induction
hypothesis above the fuel. -/
theorem matchOneVal_mi (hTag : MatchIndTagG) (hST : ScrutTypeG) (hTK : TypedKeptG) (hVC : ValsCongrA)
    (hcl : MachineClean) {ρ : Assignment} {n N : Nat} {p : Place} {ty : String} {arms : List (Hint × Term)}
    (ih : IH K φ N) (hN : n + 1 < N) (hdir : p.Direct) (hone : oneCtor K.Γ ty = true)
    {st st' : MState} {typed : Bool} {hint : Option Value} {tl : Bool} {v : Value} {T? : Option Value} {s : SState}
    {π : Nat → Nat}
    (hnb : ∀ b st₁ r, Runs (Ochr.byTypeMatch ty arms) st b r st₁ → r = false)
    (hval : ∀ m bA stA, Runs (do Ochr.abstractMatchCheck p ty; Ochr.accessPath m p; Ochr.accessNeutralHead m p) st bA () stA →
      ∃ t c h ps fs, ckContent stA.env p = some (.ind t c h ps fs))
    (hne : 0 < st.env.size) (hue : UcEntry K typed st) (hm : ModeR st) (hctl : typed = true → tl = false)
    (htd : st.tailDecl = none) (hp : Pre K ρ st) (hrt : RecTie K ρ st) (hr : Rel K ρ φ π st s)
    (hS : Strict.SGood K.dm K.Γ φ s) (hv : (Term.matchInd p ty arms).valsOk (Strict.ValsP K ρ φ))
    (hab : (Term.matchInd p ty arms).absBelow st.absTy.size) (het : (Term.matchInd p ty arms).EmbTyped K ρ st)
    (hhb : HintBelow hint st.absTy.size) (hec : EvalClean K.Γ st (.matchInd p ty arms) hint)
    (hnh : (Term.matchInd p ty arms).hasHolePrim = false)
    (hfl : K.D.flags (scopeOf s) (.matchInd p ty arms) = (false, false))
    (hok : typed = false → (runT K ρ φ tl (hintM K ρ hint) (.matchInd p ty arms) s).isSome)
    (hD : DecTab K.D st') {b₀ : Nat}
    -- merge2 (D188): untyped, the match is handed its hint at every tail flag (`runs_evalCore_matchInd`)
    (h₀ : Runs (Ochr.evalMatchInd (n + 1) typed p ty arms (if typed then none else hint) tl)
      st b₀ (v, T?) st') :
    OutG K ρ φ π st st' s (runT K ρ φ tl (hintM K ρ hint) (.matchInd p ty arms)) v T? ∧ Kept st st' ∧ v.KindOf T? := by
  have hone' : ∀ d, st.inds.find? (·.name == ty) = some d → d.ctors.length = 1 := fun d hd => by
    have h1 := find_of_prefix' hp.ctx.inds hd
    simp only [oneCtor, h1, beq_iff_eq] at hone
    exact hone
  obtain ⟨d, stA, bA, hfind, hsort, hlen, hacc, hcases⟩ :=
    Machine.matchOneInvD n typed p ty arms _ tl st st' b₀ v T? hone' hdir hnb h₀
  rcases hcases with ⟨c, hh, ps, fs, stS, carms, h', a, bS, b₁, hcon, hscT, hscU, ⟨bC, hca⟩, hget, harm⟩ |
      ⟨-, u, hu, hcu⟩
  rotate_left
  · obtain ⟨t, c, hh, ps, fs, hc⟩ := hval n bA stA hacc
    rw [hc] at hcu
    rcases hu with ⟨σ, rfl⟩ | ⟨t', rfl⟩ | ⟨l, rfl⟩ <;> cases hcu
  obtain ⟨rfl, -, hlA⟩ := Machine.runs_ctorArms_inv hca
  obtain ⟨rfl, rfl⟩ := arms_one (hlA.trans hlen) hget
  -- the arm's entry: `scrutType`'s end (typed) or the access's (untyped), its want flag and tail flag set
  have harm' : Runs (Ochr.eval n typed a (if typed then none else if tl then hint else none))
      { stS with wantTy := stS.wantHere, tailNext := tl } b₁ (v, T?) st' := by
    cases typed <;> cases tl <;> exact harm
  clear harm
  have hk₀ : Kern stS { stS with wantTy := stS.wantHere, tailNext := tl } :=
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  have hme₀ : ModeEq stS { stS with wantTy := stS.wantHere, tailNext := tl } := ⟨rfl, rfl, rfl, rfl⟩
  have hD₀ : DecTab K.D { stS with wantTy := stS.wantHere, tailNext := tl } :=
    DecTab.back hD (Runs.grows (grows_eval _ _ _ _) harm')
  have hDS : DecTab K.D stS := DecTab.of_kern hk₀.symm hD₀
  have hgS₀ : TablesGrow stA stS := by
    cases typed with
    | true =>
      obtain ⟨dps, hsc⟩ := hscT rfl
      exact Machine.growsM_of_growsIn (fun _ => (Machine.machineGrows n).scrutType p ty) stA _ dps stS hsc
    | false => rw [hscU rfl]; exact TablesGrow.refl _
  have hDA : DecTab K.D stA := DecTab.back hDS hgS₀
  -- the tag
  obtain ⟨hTok, tg, sA, ρA, ΔA, πA, htag, heA, hKA, htnA, htdA, hgA, hpA, hrA, hTA, hnp, cT, hcT, hcTlt, hcTk⟩ :=
    hTag K ρ φ π st stA s p ty d n bA (fun m' hm' => ih m' (by omega)) hm hne hp hr hS hDA hfind hsort hacc
  obtain rfl : cT = 0 := by omega
  have hSA : Strict.SGood K.dm K.Γ φ sA := Strict.sgood_tagOf hS hTok htag
  have hneA : 0 < stA.env.size := by rw [hKA.size]; exact hne
  have hetA := hTK.2.2.2.1 n p ty K ρ π st stA bA () ρA ΔA πA _ none none hp hacc heA hpA het
  have hclA : StClean stA := (indAccess_clean hcl hec.clean hacc).clean
  -- the scrutinee's type (typed); untyped, nothing between the access and the arm
  obtain ⟨ρS, ΔS, heS, hKS, htdS, hgS, hpS, hrS, hetS, hclS, hTS⟩ : ∃ (ρS : Assignment) (ΔS : Nat → TyS),
      Ext { K with Δ := ΔA } ρA πA stA stS ρS ΔS πA ∧ Kept stA stS ∧ stS.tailDecl = stA.tailDecl ∧
      hintM { K with Δ := ΔS } ρS stS.goal = hintM { K with Δ := ΔA } ρA stA.goal ∧
      Pre { K with Δ := ΔS } ρS stS ∧ Rel { K with Δ := ΔS } ρS φ πA stS sA ∧
      (Term.matchInd p ty [(h', a)]).EmbTyped { K with Δ := ΔS } ρS stS ∧ StClean stS ∧
      TempsMean { K with Δ := ΔA } ρA φ πA stA stS ρS ΔS πA := by
    cases typed with
    | true =>
      obtain ⟨dps, hsc⟩ := hscT rfl
      obtain ⟨ρS, ΔS, heS, hKS, henvS, -, htdS, hgS, hpS, hrS⟩ :=
        hST { K with Δ := ΔA } ρA φ πA stA stS sA p ty dps n bS (ih.lower (by omega) ΔA) hneA hpA hrA hSA hDS hsc
      exact ⟨ρS, ΔS, heS, hKS, htdS, hgS, hpS, hrS,
        hTK.2.2.2.2.2.1 n p ty { K with Δ := ΔA } ρA πA stA stS bS dps ρS ΔS πA _ none none hpA hsc heS hpS hetA,
        ((hcl.scrutType n p ty stA).run hclA hsc).1.clean,
        -- the scrutinee's type leaves Ω as it was (`ScrutTypeG`): the clause by (α)
        TempsMean.of_same hpA.ctx.noLabel heS (fun f i w hw => by unfold tempAtM at hw ⊢; rw [henvS]; exact hw)
          (tempBounds_of_pre hpA)⟩
    | false =>
      obtain rfl := hscU rfl
      exact ⟨ρA, ΔA, Ext.refl _ _ _ _, Kept.rfl' _, rfl, rfl, hpA, hrA, hetA, hclA, TempsMean.refl _ _ _ _ _⟩
  have heT : Ext K ρ π st stS ρS ΔS πA := heA.trans heS
  have hK₀ : Kept st { stS with wantTy := stS.wantHere, tailNext := tl } :=
    (hKA.trans hKS).trans (Kept.of_kern hk₀ hme₀)
  have habS : st.absTy.size ≤ stS.absTy.size := heT.abs
  have hagree : ∀ σ, a.anyAtom (· == .abs σ) = true → AgreeA K ΔS ρ ρS σ := fun σ hσ => by
    obtain ⟨a', d'⟩ := heT.agree σ (hab σ (by simp only [Term.anyAtom]; exact arms_get_anyAtom hget hσ))
    exact ⟨a'.symm, d'.symm⟩
  have hvA : a.valsOk (Strict.ValsP K ρ φ) := arms_get_valsOk hget (by simpa [Term.valsOk] using hv)
  have hecA : a.valsOk (EmbOk K.Γ) := arms_get_valsOk hget (by simpa [Term.valsOk] using hec.vals)
  have hnhA : a.hasHolePrim = false := arms_get_hole hget (by simpa [Term.hasHolePrim] using hnh)
  have habA : a.absBelow st.absTy.size := fun σ hσ => hab σ (by simp only [Term.anyAtom]; exact arms_get_anyAtom hget hσ)
  -- the reference: the tag, then the arm at `tailHint`; the arm's hint is the reference's
  have hmatch : ∀ H, runT K ρ φ tl H (.matchInd p ty [(h', a)]) s =
      runT K ρ φ tl (tailHint tl H) a sA := fun H => runT_matchOne_val hone hfl hTok htag hnp hcT
  have hhA := hintArm_eq (K := K) (ρ := ρ) (ρ' := ρS) (Δ' := ΔS) (typed := typed) (tl := tl) hhb heT.agree hctl
  have hokA : typed = false → (runT { K with Δ := ΔS } ρS φ tl
      (hintM { K with Δ := ΔS } ρS (if typed then none else if tl then hint else none)) a sA).isSome := fun e => by
    have h1 := hok e
    rw [hmatch, ← hhA, runT_congrA K ΔS ρ ρS φ _ a _ _ hagree] at h1
    exact h1
  have hhbA : HintBelow (if typed then none else if tl then hint else none) stS.absTy.size := by
    split
    · exact hintBelow_none _
    · split
      · exact hhb.mono habS
      · exact hintBelow_none _
  have hcA : HintClean stS.absTy.size (if typed then none else if tl then hint else none) := by
    split
    · exact HintClean.none _
    · split
      · exact hec.hintC.mono habS
      · exact HintClean.none _
  have hetArm : a.EmbTyped { K with Δ := ΔS } ρS stS :=
    hetS.sub (fun σ hσ => by simp only [Term.anyAtom]; exact arms_get_anyAtom hget hσ)
  -- the arm, by the induction hypothesis
  have hO := (ih n (by omega) ΔS ρS).1 K.uc a { stS with wantTy := stS.wantHere, tailNext := tl } st' typed
    (if typed then none else if tl then hint else none) v T? sA πA
    (hue.mono (Nat.le_of_eq hK₀.size.symm)) (hm.of_modeEq hK₀.mode) hctl (by rw [hK₀.size]; exact hne)
    (.inl (show stS.tailDecl = none by rw [htdS, htdA, htd]))
    (hpS.of_kern hk₀) (hrt.move hK₀.stack habS fun σ hσ => (heT.agree σ hσ).1) (hrS.of_kern hk₀) hSA
    (hVC K ΔS ρ ρS φ a hagree hvA) (absBelow_mono habA habS)
    (Term.EmbTyped.of_absTy (st := stS) (st₀ := { stS with wantTy := stS.wantHere, tailNext := tl }) rfl hetArm) hhbA
    ⟨hclS.of_kern hk₀, hecA, hcA⟩ hnhA hokA hD none (optTyClean_none _) b₁ harm'
  obtain ⟨⟨ρ₂, Δ₂, π₂, r, s₂, he₂, hx₂, hm₂, ha₂, hl₂, hp₂, hr₂, hg₂, hT₂⟩, hK₂, hkind⟩ := outGK_of_outLK hO
  refine ⟨⟨ρ₂, Δ₂, π₂, r, s₂, heT.trans (Ext.of_kern_left hk₀ he₂), ?_, hm₂, ha₂, hl₂, hp₂, hr₂,
    hg₂.trans (hgS.trans hgA),
    -- the twelfth change: the access's clause (`MatchIndTagG`, per-fact), the scrutinee's type (Ω as it was), the arm's
    hTA.trans' (hTS.trans' ((TempsMean.of_kern (Kern.rfl' _) hk₀ (TempsMean.refl _ _ _ _ _)).trans' hT₂))⟩,
    hK₀.trans hK₂, hkind⟩
  rw [hmatch, ← hhA, runT_congrA K ΔS ρ ρS φ _ a _ _ hagree]
  exact hx₂

/-- **The one-constructor match not at tail on a constructor value, `CoreSimK`** (DERIVED): ASSUMES `MatchIndTagG`,
`ScrutTypeG` (MIXED), `TypedKeptG`, `ValsCongrA`, `MachineClean`; the inversion and the reference's clause PROVED. -/
theorem matchOneVal_coreK (hTag : MatchIndTagG) (hST : ScrutTypeG) (hTK : TypedKeptG) (hVC : ValsCongrA)
    (hcl : MachineClean) {ρ : Assignment} {m : Nat} {p : Place} {ty : String} {arms : List (Hint × Term)}
    (ih : IH K φ (m + 3)) (hdir : p.Direct) (hone : oneCtor K.Γ ty = true) :
    CoreSimK K ρ φ (m + 1) (.matchInd p ty arms) (fun st => 0 < st.env.size ∧ MatchValAt p ty arms st) := by
  intro st st' typed hint v T? s π hue hP _ hm hctl htn htd _ hp hrt hr hS hv hab het hhb hec hnh hfl hok hD given _ bh h
  obtain ⟨hne, hcls⟩ := hP
  obtain ⟨hnb, hval⟩ := hcls st (Kern.rfl' st)
  obtain ⟨b₀, h₀⟩ := Machine.runs_evalCore_matchInd hnb h
  clear h
  obtain ⟨n, rfl⟩ : ∃ n, m = n + 1 := by
    cases m with
    | zero => unfold Ochr.evalMatchInd at h₀; simp only [Machine.runs_exhausted_iff] at h₀
    | succ n => exact ⟨n, rfl⟩
  exact matchOneVal_mi hTag hST hTK hVC hcl ih (by omega) hdir hone hnb hval hne hue hm hctl htd hp hrt hr hS hv hab het
    hhb hec hnh hfl hok hD h₀

/-- **The step for a one-constructor match not at tail on a constructor value** (`EvalSimK`, the class `MatchValAt`
with the reading not `any` and not a proof, as `eval_of_coreK` asks), typed or untyped. ASSUMES 2 named facts,
`MatchIndTagG` and `ScrutTypeG` (MIXED), with `TypedKeptG`, `ValsCongrA`, `MachineClean` (as every derived step); the
inversion (`Machine.matchOneInvD`), `evalCore`'s prefix (`Machine.runs_evalCore_matchInd`) and the reference's clause
(`runT_matchInd_one`) PROVED. -/
theorem stepMatchOne_val (hTag : MatchIndTagG) (hST : ScrutTypeG) (hTK : TypedKeptG) (hVC : ValsCongrA)
    (hcl : MachineClean) :
    ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (p : Place) (ty : String) (arms : List (Hint × Term)),
      p.Direct → oneCtor K.Γ ty = true →
      EvalSimK { K with Δ := Δ } ρ φ n (.matchInd p ty arms)
        (fun st => 0 < st.env.size ∧ MatchValAt p ty arms st ∧
          K.D.declOf (DecideScope.topReadings st) (.matchInd p ty arms) ≠ .any ∧
          (K.D.declOf (DecideScope.topReadings st) (.matchInd p ty arms)).isProof = false) := by
  intro n ih Δ ρ p ty arms hdir hone
  by_cases hn : n < 3
  · intro st st' typed hint v T? s π hue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ given _ bh h
    exact absurd h (Machine.evalLow n typed _ hint st st' bh _ hn (fun w e => by cases e))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 2 := ⟨n - 3, by omega⟩
  have hc' : CoreSimK { K with Δ := Δ } ρ φ (m + 1) (.matchInd p ty arms)
      (fun st => 0 < st.env.size ∧ MatchValAt p ty arms st ∧
        K.D.declOf (DecideScope.topReadings st) (.matchInd p ty arms) ≠ .any ∧
        (K.D.declOf (DecideScope.topReadings st) (.matchInd p ty arms)).isProof = false) :=
    fun st st' typed hint v T? s π hue hP => matchOneVal_coreK (K := { K with Δ := Δ }) hTag hST hTK hVC hcl ih hdir
      hone st st' typed hint v T? s π hue ⟨hP.1, hP.2.1⟩
  exact eval_of_coreK (K := { K with Δ := Δ }) Machine.evalInvD
    (fun a b hk _ ha => ⟨by rw [← ColumnC.size_of_erase hk.env]; exact ha.1, ha.2.1.of_kern hk,
      by rw [← ColumnC.topReadings_kern hk]; exact ha.2.2⟩)
    (fun w e => by cases e) (fun f as h e => by cases e) (fun st hst => hst.2.2) hc'

end

end Ochr.Meaning.Steps.Form.Master