import Ochr.Meaning.RunCongr

/-!
# The run at two assignments and two Δs (the assignment congruence)

The run reads the assignment at an unknown's meaning (`meanV`'s `.abs σ`) and Δ at an unknown's
hint (`valT`'s `.abs σ`), nothing else: its state holds meanings, not values. So two assignments,
and two Δs, that agree at the unknowns a term holds give it the same run, and two that agree at
the unknowns a value holds give it the same meaning (`run_congrA`, `meanV_congrA`). This is what
extends an assignment at a fresh unknown without changing any old meaning (`freshAbs_sim`, and
every step that creates unknowns). The proof follows `RunCongr.lean` (the futures' congruence),
without its state invariant.
-/

namespace Ochr.Meaning
open Classical

section
variable (K : RunCtx) (Δ' : Nat → TyS) (ρ ρ' : Assignment) (φ : Future)

/-- The two assignments and Δs agree at `σ`. -/
def AgreeA (σ : Nat) : Prop := ρ σ = ρ' σ ∧ K.Δ σ = Δ' σ

/-- The context with the other Δ. -/
abbrev KA : RunCtx := { K with Δ := Δ' }

theorem fixBodyWith_congrA {body : Term} {fb : List PBind × PBind}
    (hb : ∀ hint s₂, runT K ρ φ true hint body s₂ = runT (KA K Δ') ρ' φ true hint body s₂)
    (s : SState) (ps : List PiDom) (out : PiCod) (start : Nat) (sb : SBinding) (args : List Sem) :
    fixBodyWith K ρ φ fb s ps out start body sb args = fixBodyWith (KA K Δ') ρ' φ fb s ps out start body sb args := by
  unfold fixBodyWith
  dsimp only
  generalize (args.zip ps).foldl (fixStep fb) (s.under.pushBind sb, [], []) = F
  obtain ⟨s₂, acc, cells⟩ := F
  dsimp only
  rw [SM.bodyRun_congr (hb _ s₂)]
  rfl

theorem fixBodyAt_congrA {body : Term} {fb : List PBind × PBind}
    (hb : ∀ hint s₂, runT K ρ φ true hint body s₂ = runT (KA K Δ') ρ' φ true hint body s₂)
    (s : SState) (ps : List PiDom) (out : PiCod) (piT : TyM) (start : Nat) (selfM : Sem) (args : List Sem) :
    fixBodyAt K ρ φ fb s ps out piT start body selfM args = fixBodyAt (KA K Δ') ρ' φ fb s ps out piT start body selfM args :=
  fixBodyWith_congrA K Δ' ρ ρ' φ hb s ps out start _ args

theorem fixStage_congrA {body : Term} {fb : List PBind × PBind}
    (hb : ∀ hint s₂, runT K ρ φ true hint body s₂ = runT (KA K Δ') ρ' φ true hint body s₂)
    (l : Nat) (s : SState) (ps : List PiDom) (out : PiCod) (dec : Option Nat) (start : Nat) :
    ∀ k, fixStage K ρ φ fb l s ps out dec start body k = fixStage (KA K Δ') ρ' φ fb l s ps out dec start body k
  | 0 => rfl
  | k + 1 => by
    show fixBodyAt K ρ φ fb s ps out _ start body
        (closureAt K.dm.read l φ ps _ (stageFn l ps (fixRank dec) k (fixStage K ρ φ fb l s ps out dec start body k)))
      = fixBodyAt (KA K Δ') ρ' φ fb s ps out _ start body
        (closureAt K.dm.read l φ ps _ (stageFn l ps (fixRank dec) k (fixStage (KA K Δ') ρ' φ fb l s ps out dec start body k)))
    rw [fixStage_congrA hb l s ps out dec start k]
    funext args
    exact fixBodyAt_congrA K Δ' ρ ρ' φ hb s ps out _ start _ args

theorem fixG_congrA {body : Term} {fb : List PBind × PBind}
    (hb : ∀ hint s₂, runT K ρ φ true hint body s₂ = runT (KA K Δ') ρ' φ true hint body s₂)
    (l : Nat) (s : SState) (ps : List PiDom) (out : PiCod) (piT : TyM) (start : Nat) (dec : Option Nat) :
    fixG K ρ φ fb l s ps out piT start dec body = fixG (KA K Δ') ρ' φ fb l s ps out piT start dec body := by
  cases dec with
  | none => funext args; exact fixBodyWith_congrA K Δ' ρ ρ' φ hb s ps out start unitSlot args
  | some j =>
    funext args
    exact congrFun (fixStage_congrA K Δ' ρ ρ' φ hb l s ps out (some j) start (fixRank (some j) args + 1)) args

end

section
variable (K : RunCtx) (Δ' : Nat → TyS) (ρ ρ' : Assignment) (φ : Future)

/-- The block's pop reads no `Δ`: at `KA` it is the pop at `K` (lead101). -/
theorem dropBinds_KA : ∀ (n : Nat) (s : SState), dropBinds (KA K Δ') φ n s = dropBinds K φ n s
  | 0, _ => rfl
  | n + 1, s => by
    simp only [dropBinds]
    rw [dropBinds_KA n]
    rfl

theorem blockCall_KA (isRef : Bool) (ds : List DeclInfo) (argsRun : SM (List Res)) (bodyRun : SM Res) :
    SM.blockCall (KA K Δ') φ isRef ds argsRun bodyRun = SM.blockCall K φ isRef ds argsRun bodyRun := by
  funext s
  unfold SM.blockCall popBlockFrame
  simp only [dropBinds_KA]
  rfl

theorem entryAccessOk_KA (bc : List Place × List (Place × Nat)) (s : SState) :
    EntryAccessOk (KA K Δ') φ bc s = EntryAccessOk K φ bc s := rfl

theorem entryAccess_KA (bc : List Place × List (Place × Nat)) (s : SState) :
    entryAccess (KA K Δ') φ bc s = entryAccess K φ bc s := rfl

mutual
/-- **The run at two assignments and two Δs** that agree at the unknowns the term holds. -/
theorem runT_congrA : ∀ (tl : Bool) (t : Term) (hint : TyS) (s : SState),
    (∀ σ, t.anyAtom (· == .abs σ) = true → AgreeA K Δ' ρ ρ' σ) →
    runT K ρ φ tl hint t s = runT (KA K Δ') ρ' φ tl hint t s
  | tl, .place p, hint, s, ha => by rw [runT, runT]; rfl
  | tl, .borrow p, hint, s, ha => by rw [runT, runT]; rfl
  | tl, .seq u w, hint, s, ha => by
    rw [runT, runT]
    refine SM.erasedIf_congr ?_
    apply SM.bind_congr (runT_congrA false u _ s fun σ h => ha σ (by simp [Term.anyAtom, h]))
    intro a s₁ _
    apply SM.bind_congr rfl
    intro _ s₂ _
    exact runT_congrA tl w (tailHint tl hint) _ fun σ h => ha σ (by simp [Term.anyAtom, h])
  | tl, .succ u, hint, s, ha => by
    rw [runT, runT]
    refine SM.erasedIf_congr ?_
    refine SM.strictS_congr ?_
    apply SM.bind_congr (runT_congrA false u _ s fun σ h => ha σ (by simp [Term.anyAtom, h]))
    intro a s₁ _; rfl
  | tl, .ref A, hint, s, ha => by
    rw [runT, runT]
    refine SM.erasedIf_congr ?_
    refine SM.strictS_congr ?_
    apply SM.bind_congr (runT_congrA false A _ s fun σ h => ha σ (by simp [Term.anyAtom, h]))
    intro a s₁ _; rfl
  | tl, .const n, hint, s, ha => by rw [runT, runT]
  | tl, .sort l, hint, s, ha => by rw [runT, runT]
  | tl, .nat, hint, s, ha => by rw [runT, runT]
  | tl, .unit, hint, s, ha => by rw [runT, runT]
  | tl, .zero, hint, s, ha => by rw [runT, runT]
  | tl, .tt, hint, s, ha => by rw [runT, runT]
  | tl, .cong f g, hint, s, ha => by
    rw [runT, runT]
    have hg : ∀ s, runT K ρ φ false (.plain .err) g s = runT (KA K Δ') ρ' φ false (.plain .err) g s :=
      fun s => runT_congrA false g _ s fun σ h => ha σ (by simp [Term.anyAtom, h])
    exact SM.onCopy_congr (premises_congr_all [g] (fun y hy => by rw [List.mem_singleton.mp hy]; exact hg) s)
  | tl, .val v, hint, s, ha => by
    have hv : ∀ σ, v.anyAtom (· == .abs σ) = true → AgreeA K Δ' ρ ρ' σ := fun σ h => ha σ h
    by_cases hc : K.curVal v = true
    · rw [runT_val_cur _ _ _ _ _ _ hc, runT_val_cur (KA K Δ') _ _ _ _ _ hc]
    replace hc : K.curVal v = false := by simpa using hc
    rw [runT_val_def' (hv := hc), runT_val_def' (K := KA K Δ') (hv := hc), meanV_congrA v hint hv]
    cases v with
    | clo caps t rd =>
      simp only [valT]
      rw [capsVals_congrA caps fun σ h => hv σ (by simp [Value.anyAtom, h]),
        capsTys_congrA rd fun σ h => hv σ (by simp [Value.anyAtom, h]),
        runT_congrA false t _ _ fun σ h => hv σ (by simp [Value.anyAtom, h])]
    | sealed t =>
      simp only [valT]
      rw [runT_congrA false t hint _ fun σ h => hv σ (by simp [Value.anyAtom, h])]
    | abs σ =>
      simp only [valT]
      rw [(hv σ (by simp [Value.anyAtom, BEq.beq, Value.beq])).2]
    | ind ty c h ps fs =>
      have hP : ∀ d, meanParams K ρ φ d 0 [] ps = meanParams (KA K Δ') ρ' φ d 0 [] ps := fun d =>
        meanParams_congrA d ps 0 [] (fun σ h => hv σ (by simp [Value.anyAtom, h]))
      simp only [valT, hP]
    | tNat | tUnit | tEq | tRef | tPi | sort | tInd =>
      simp only [valT]
      rw [meanV_congrA _ hint hv]
    | _ => rfl
  | tl, .ascribe u A, hint, s, ha => by
    rw [runT, runT]
    refine SM.erasedIf_congr ?_
    refine SM.strictS_congr ?_
    apply SM.bind_congr (SM.onCopy_congr (runT_congrA false A _ s fun σ h => ha σ (by simp [Term.anyAtom, h])))
    rintro ⟨TA, _⟩ s₁ h1
    have e := SM.onCopy_state h1
    subst e
    apply SM.bind_congr (runT_congrA false u _ _ fun σ h => ha σ (by simp [Term.anyAtom, h]))
    intro _ _ _; rfl
  | tl, .eq A a b, hint, s, ha => by
    rw [runT, runT]
    apply SM.onCopy_congr
    apply SM.bind_congr (runT_congrA false A _ s fun σ h => ha σ (by simp [Term.anyAtom, h]))
    rintro ⟨TA, _⟩ s₁ _
    apply SM.bind_congr (SM.onCopy_congr (runT_congrA false a _ s₁ fun σ h => ha σ (by simp [Term.anyAtom, h])))
    rintro ⟨va, _⟩ s₂ h2
    have e := SM.onCopy_state h2
    subst e
    apply SM.bind_congr (SM.onCopy_congr (runT_congrA false b _ _ fun σ h => ha σ (by simp [Term.anyAtom, h])))
    intro _ _ _; rfl
  | tl, .id A t u, hint, s, ha => by
    rw [runT, runT]
    apply Option.bind_congr' (SM.onCopy_congr (runT_congrA false A _ s fun σ h => ha σ (by simp [Term.anyAtom, h])))
    rintro ⟨⟨TA, _⟩, s₁⟩ _
    apply Option.bind_congr' (runT_congrA false t _ s fun σ h => ha σ (by simp [Term.anyAtom, h]))
    rintro ⟨r₁, s₁'⟩ _
    apply Option.bind_congr' (runT_congrA false u _ s fun σ h => ha σ (by simp [Term.anyAtom, h]))
    rintro ⟨r₂, s₂'⟩ _
    rfl
  | tl, .tind n args, hint, s, ha => by
    rw [runT, runT]
    cases hd : K.Γ.find? (·.name == n) with
    | none => rfl
    | some d =>
      apply SM.bind_congr (runParams_congrA d args 0 [] s fun σ h => ha σ (by simp [Term.anyAtom, h]))
      intro _ _ _; rfl
  | tl, .call f args hd, hint, s, ha => by
    rw [runT, runT]
    dsimp only
    refine SM.erasedIf_congr ?_
    rcases hbh : blockHead? f with _ | ⟨⟨body, c, ds⟩, hw⟩ <;> try dsimp only
    rotate_left
    · -- a sealed block's call (lead101): its arguments (`runArgs_congrA`), its codomain and body (the IH)
      have hfa : ∀ σ, f.anyAtom (· == .abs σ) = true → AgreeA K Δ' ρ ρ' σ := fun σ h => ha σ (by simp [Term.anyAtom, h])
      have _hc : wt c < wt f := hw.2
      have _hb : wt body < wt f := hw.1
      have hA : runArgs K ρ φ (K.D.flags (scopeOf s) (.call f args hd)).1 TyM.err [] args =
          runArgs (KA K Δ') ρ' φ (K.D.flags (scopeOf s) (.call f args hd)).1 TyM.err [] args :=
        funext fun s => runArgs_congrA _ _ args [] s (fun σ h => ha σ (by simp [Term.anyAtom, h]))
      have hc : ∀ s, runT K ρ φ false (.plain .err) c s = runT (KA K Δ') ρ' φ false (.plain .err) c s :=
        fun s => runT_congrA false c _ s (fun σ h => hfa σ ((blockHead?_anyAtom hbh _).2 h))
      have hb : ∀ hint s, runT K ρ φ true hint body s = runT (KA K Δ') ρ' φ true hint body s :=
        fun hint s => runT_congrA true body hint s (fun σ h => hfa σ ((blockHead?_anyAtom hbh _).1 h))
      simp only [hA, hc, hb, blockCall_KA]
    have hhead : SM.headOf f (fun p => SM.guarded (ContentOk K φ p) (readPlace K φ p true))
          (K.headRun f (runT K ρ φ false (.plain .err) f)) s
        = SM.headOf f (fun p => SM.guarded (ContentOk (KA K Δ') φ p) (readPlace (KA K Δ') φ p true))
          ((KA K Δ').headRun f (runT (KA K Δ') ρ' φ false (.plain .err) f)) s :=
      SM.headOf_congr (fun p => rfl) (RunCtx.headRun_congr rfl rfl
        (runT_congrA false f _ s fun σ h => ha σ (by simp [Term.anyAtom, h])))
    apply SM.bind_congr hhead
    intro fv s₁ _
    apply SM.bind_congr (runArgs_congrA _ _ args [] s₁ fun σ h => ha σ (by simp [Term.anyAtom, h]))
    intro _ _ _; rfl
  | tl, .matchNat p z u, hint, s, ha => by
    rw [runT, runT]
    refine SM.erasedIf_congr ?_
    dsimp only
    apply Option.bind_congr' rfl
    rintro ⟨tg, s₁⟩ _
    dsimp only
    by_cases hb : tl = false
    · -- the block's call (lead101): the same parts at both contexts (`KA` changes `Δ` only), the arguments' and the
      -- body's runs by the IH (the measure)
      simp only [if_pos hb]
      split
      · have hR : ∀ qk, runT K ρ φ false (.plain .err) (blockArg qk) = runT (KA K Δ') ρ' φ false (.plain .err) (blockArg qk) :=
          fun qk => by
            have _ha := wt_blockArg_le qk
            exact funext fun s => runT_congrA false (blockArg qk) _ s (fun σ h => by rw [anyAtom_blockArg] at h; cases h)
        have _hw : wt (blockBodyOf K φ s₁ (.matchNat p z u)) ≤ wt z + wt u + 4 := wt_blockBodyOf_le K φ s₁ _
        have hB : runT K ρ φ true hint (blockBodyOf K φ s₁ (.matchNat p z u)) = runT (KA K Δ') ρ' φ true hint (blockBodyOf K φ s₁ (.matchNat p z u)) :=
          funext fun s => runT_congrA true _ hint s (fun σ h => ha σ (anyAtom_blockBodyOf K h))
        simp only [hR, hB, blockCall_KA, entryAccessOk_KA, entryAccess_KA]
        rfl
      · rfl
    simp only [if_neg hb]
    split
    · apply Option.bind_congr' (runT_congrA tl z (tailHint tl hint) s₁ fun σ h => ha σ (by simp [Term.anyAtom, h]))
      intro _ _; rfl
    · apply Option.bind_congr' (runT_congrA tl u (tailHint tl hint) s₁ fun σ h => ha σ (by simp [Term.anyAtom, h]))
      intro _ _; rfl
    · rfl
  | tl, .matchInd p n arms, hint, s, ha => by
    rw [runT, runT]
    refine SM.erasedIf_congr ?_
    dsimp only
    apply Option.bind_congr' rfl
    rintro ⟨tg, s₁⟩ _
    dsimp only
    by_cases hb : tl = false ∧ tg.isProof = false ∧ oneCtor K.Γ n = false
    · -- the block's call (lead101): the same parts at both contexts (`KA` changes `Δ` only), the arguments' and the
      -- body's runs by the IH (the measure)
      have _htl := hb.1
      simp only [show (KA K Δ').Γ = K.Γ from rfl, if_pos hb]
      split
      · have hR : ∀ qk, runT K ρ φ false (.plain .err) (blockArg qk) = runT (KA K Δ') ρ' φ false (.plain .err) (blockArg qk) :=
          fun qk => by
            have _ha := wt_blockArg_le qk
            exact funext fun s => runT_congrA false (blockArg qk) _ s (fun σ h => by rw [anyAtom_blockArg] at h; cases h)
        have _hw : wt (blockBodyOf K φ s₁ (.matchInd p n arms)) ≤ wtA arms + 4 := wt_blockBodyOf_le K φ s₁ _
        have hB : runT K ρ φ true hint (blockBodyOf K φ s₁ (.matchInd p n arms)) = runT (KA K Δ') ρ' φ true hint (blockBodyOf K φ s₁ (.matchInd p n arms)) :=
          funext fun s => runT_congrA true _ hint s (fun σ h => ha σ (anyAtom_blockBodyOf K h))
        simp only [hR, hB, blockCall_KA, entryAccessOk_KA, entryAccess_KA]
        rfl
      · rfl
    simp only [if_neg hb]
    rw [show (KA K Δ').D.subsingleton n = K.D.subsingleton n from rfl]
    split
    · rename_i c _
      apply Option.bind_congr' (runArm_congrA tl arms (tailHint tl hint) c s₁ fun σ h => ha σ (by simp [Term.anyAtom, h]))
      intro _ _; rfl
    · split
      · split
        · exact SM.anyArm_congr fun c => runArm_congrA tl arms (tailHint tl hint) c s₁ fun σ h => ha σ (by simp [Term.anyAtom, h])
        · rfl
      · rfl
  | tl, .letIn x u w, hint, s, ha => by
    rw [runT, runT]
    refine SM.erasedIf_congr ?_
    apply Option.bind_congr' (runT_congrA false u _ s fun σ h => ha σ (by simp [Term.anyAtom, h]))
    rintro ⟨⟨v, T⟩, s₁⟩ _
    dsimp only
    apply Option.bind_congr' (runT_congrA tl w (tailHint tl hint) _ fun σ h => ha σ (by simp [Term.anyAtom, h]))
    intro _ _; rfl
  | tl, .assign p u, hint, s, ha => by
    rw [runT, runT]
    refine SM.erasedIf_congr ?_
    rw [show contentOf (KA K Δ') φ p s = contentOf K φ p s from rfl]
    dsimp only
    apply Option.bind_congr' (runT_congrA false u _ _ fun σ h => ha σ (by simp [Term.anyAtom, h]))
    intro _ _; rfl
  | tl, .pi hs ds c, hint, s, ha => by
    rw [runT, runT]
    have hbs := runBinds_congrA s (K.D.paramDecls (scopeOf s) ds) ds [] [] fun σ h => ha σ (by simp [Term.anyAtom, h])
    have hc : ∀ bs rs acc, runT K ρ φ false (.plain .err) c (extendBy s bs rs acc) = runT (KA K Δ') ρ' φ false (.plain .err) c (extendBy s bs rs acc) :=
      fun bs rs acc => runT_congrA false c _ _ fun σ h => ha σ (by simp [Term.anyAtom, h])
    dsimp only
    rw [hbs]
    cases c with
    | ref U =>
      have hU : ∀ bs rs acc, runT K ρ φ false (.plain .err) U (extendBy s bs rs acc) = runT (KA K Δ') ρ' φ false (.plain .err) U (extendBy s bs rs acc) :=
        fun bs rs acc => runT_congrA false U _ _ fun σ h => ha σ (by simp [Term.anyAtom, h])
      simp only [Term.refBody, Term.isRefTy, hU] <;> rfl
    | _ => simp only [Term.refBody, Term.isRefTy, hc] <;> rfl
  | tl, .ctor ty c hh ps args, hint, s, ha => by
    rw [runT, runT]
    refine SM.erasedIf_congr ?_
    cases hd : K.Γ.find? (·.name == ty) with
    | none => rfl
    | some d =>
      apply SM.bind_congr (runParams_congrA d ps 0 [] s fun σ h => ha σ (by simp [Term.anyAtom, h]))
      intro psM s₁ h1
      have e := runParams_state K ρ φ d ps 0 [] s s₁ psM h1
      subst e
      dsimp only
      exact SM.bind_congr (runFields_congrA _ d c args 0 _ _ [] s₁ fun σ h => ha σ (by simp [Term.anyAtom, h]))
        (fun _ _ _ => rfl)

  | tl, .prim n args, hint, s, ha => by
    have hallT : ∀ t ∈ args, ∀ (tl' : Bool) (hint : TyS) (s : SState),
        runT K ρ φ tl' hint t s = runT (KA K Δ') ρ' φ tl' hint t s := fun t hm tl' hint s =>
      runAll_congrA args t hm tl' hint s
        (fun σ h => ha σ (by simp only [Term.anyAtom]; exact anyAtomList_of_mem hm h))
    have hall : ∀ t ∈ args, ∀ (hint : TyS) (s : SState),
        run K ρ φ hint t s = run (KA K Δ') ρ' φ hint t s := fun t hm hint s => hallT t hm false hint s
    have hprem : ∀ xs : List Term, (∀ x ∈ xs, x ∈ args) →
        SM.onCopy (xs.foldr (fun t k => runT K ρ φ false (.plain TyM.err) t >>= fun _ => k)
          (pure ((.proof, .plain (TyM.prop True)) : Res))) s =
        SM.onCopy (xs.foldr (fun t k => runT (KA K Δ') ρ' φ false (.plain TyM.err) t >>= fun _ => k)
          (pure ((.proof, .plain (TyM.prop True)) : Res))) s := fun xs hxs =>
      SM.onCopy_congr (premises_congr_all xs (fun x hx s' => hall x (hxs x hx) _ s') s)
    by_cases e1 : ∃ h, n = "symm" ∧ args = [h]
    · obtain ⟨h0, rfl, hargs⟩ := e1; subst hargs; rw [runT, runT]; exact hprem [h0] (by simp)
    by_cases e2 : ∃ h k, n = "trans" ∧ args = [h, k]
    · obtain ⟨h0, k0, rfl, hargs⟩ := e2; subst hargs; rw [runT, runT]; exact hprem [h0, k0] (by simp)
    by_cases e3 : ∃ h u, n = "rewrite" ∧ args = [h, u]
    · obtain ⟨h0, u0, rfl, hargs⟩ := e3; subst hargs; rw [runT, runT]; exact hprem [h0, u0] (by simp)
    by_cases e4 : ∃ h u, n = "rewriteR" ∧ args = [h, u]
    · obtain ⟨h0, u0, rfl, hargs⟩ := e4; subst hargs; rw [runT, runT]; exact hprem [h0, u0] (by simp)
    by_cases hJ : ∃ A a b P h t, n = "J" ∧ args = [A, a, b, P, h, t]
    · obtain ⟨A, a, b, P, h', t, rfl, hargs⟩ := hJ
      have hm : ∀ x, x ∈ [A, a, b, P, h', t] → x ∈ args := fun x hx => by rw [hargs]; exact hx
      rw [hargs, runT, runT]
      refine SM.erasedIf_congr ?_
      apply SM.bind_congr (SM.onCopy_congr (hall A (hm A (by simp)) _ s))
      intro _ s₁ e1; have e := SM.onCopy_state e1; subst e
      apply SM.bind_congr (SM.onCopy_congr (hall a (hm a (by simp)) _ _))
      intro _ s₂ e2; have e := SM.onCopy_state e2; subst e
      apply SM.bind_congr (SM.onCopy_congr (hall b (hm b (by simp)) _ _))
      intro _ s₃ e3; have e := SM.onCopy_state e3; subst e
      apply SM.bind_congr (SM.onCopy_congr (hall P (hm P (by simp)) _ _))
      intro _ s₄ e4; have e := SM.onCopy_state e4; subst e
      apply SM.bind_congr (SM.onCopy_congr (hall h' (hm h' (by simp)) _ _))
      intro _ s₅ e5; have e := SM.onCopy_state e5; subst e
      apply SM.bind_congr rfl
      intro _ s₆ e6; have e := SM.onCopy_state e6; subst e
      dsimp only
      -- `J`'s block's call (D184; lead101), as the match's block
      have hR : ∀ qk, runT K ρ φ false (.plain .err) (blockArg qk) = runT (KA K Δ') ρ' φ false (.plain .err) (blockArg qk) :=
        fun qk => by
          have _ha := wt_blockArg_le qk
          exact funext fun s => runT_congrA false (blockArg qk) _ s (fun σ h => by rw [anyAtom_blockArg] at h; cases h)
      have _hw := wt_blockBodyOf_le K φ s₆ t
      have hB : ∀ hint, runT K ρ φ true hint (blockBodyOf K φ s₆ t) = runT (KA K Δ') ρ' φ true hint (blockBodyOf K φ s₆ t) :=
        fun hint => funext fun s => runT_congrA true _ hint s (fun σ h => ha σ (by
          simp only [Term.anyAtom]; exact anyAtomList_of_mem (hm t (by simp)) (anyAtom_blockBodyOf K h)))
      simp only [hR, hB, blockCall_KA, entryAccessOk_KA, entryAccess_KA]
      rfl
    by_cases hc : ∃ u, (n = "clone" ∨ n = "peek" ∨ n = "inplace") ∧ args = [u]
    · obtain ⟨u, hn, hargs⟩ := hc
      have hu : u ∈ args := by rw [hargs]; simp
      rcases hn with rfl | rfl | rfl <;>
        (rw [hargs, runT, runT]
         exact SM.erasedIf_congr (SM.headOf_congr (fun p => rfl) (hall u hu _ _)))
    by_cases hsp : ∃ f u, n = "split" ∧ args = [.const f, u]
    · obtain ⟨f, u, rfl, hargs⟩ := hsp
      have hu : u ∈ args := by rw [hargs]; simp
      rw [hargs, runT, runT]
      exact SM.erasedIf_congr (hallT u hu tl hint s)
    have hs' : ∀ f u, n = "split" → args = [.const f, u] → False := fun f u e1 e2 => hsp ⟨f, u, e1, e2⟩
    have hJ' : ∀ (A a b P h t : Term), n = "J" → args = [A, a, b, P, h, t] → False :=
      fun A a b P h t e1 e2 => hJ ⟨A, a, b, P, h, t, e1, e2⟩
    have hc1 : ∀ u, n = "clone" → args = [u] → False := fun u e1 e2 => hc ⟨u, .inl e1, e2⟩
    have hc2 : ∀ u, n = "peek" → args = [u] → False := fun u e1 e2 => hc ⟨u, .inr (.inl e1), e2⟩
    have hc3 : ∀ u, n = "inplace" → args = [u] → False := fun u e1 e2 => hc ⟨u, .inr (.inr e1), e2⟩
    have f1 : ∀ h, n = "symm" → args = [h] → False := fun h0 a b => e1 ⟨h0, a, b⟩
    have f2 : ∀ h k, n = "trans" → args = [h, k] → False := fun h0 k0 a b => e2 ⟨h0, k0, a, b⟩
    have f3 : ∀ h u, n = "rewrite" → args = [h, u] → False := fun h0 u0 a b => e3 ⟨h0, u0, a, b⟩
    have f4 : ∀ h u, n = "rewriteR" → args = [h, u] → False := fun h0 u0 a b => e4 ⟨h0, u0, a, b⟩
    rw [runT, runT]
    all_goals first | rfl | exact f1 | exact f2 | exact f3 | exact f4 | exact hJ' | exact hc1 | exact hc2 | exact hc3 | exact hs'
  | tl, .fix self hs ds c dec body, hint, s, ha => by
    have hbs : bindsOf K ρ φ s ds = bindsOf (KA K Δ') ρ' φ s ds :=
      runBinds_congrA s (K.D.paramDecls (scopeOf s) ds) ds [] [] (fun σ h => ha σ (by simp [Term.anyAtom, h]))
    have hds : runDoms K ρ φ s ds = runDoms (KA K Δ') ρ' φ s ds := by unfold runDoms; rw [hbs]
    have hc : ∀ bs rs acc, runT K ρ φ false (.plain .err) c (extendBy s bs rs acc) = runT (KA K Δ') ρ' φ false (.plain .err) c (extendBy s bs rs acc) :=
      fun bs rs acc => runT_congrA false c _ _ fun σ h => ha σ (by simp [Term.anyAtom, h])
    have hb : ∀ (hint : TyS) (s₂ : SState), runT K ρ φ true hint body s₂ = runT (KA K Δ') ρ' φ true hint body s₂ :=
      fun hint s₂ => runT_congrA true body hint s₂ fun σ h => ha σ (by simp [Term.anyAtom, h])
    have hout : ∀ bs rs, codOf K ρ φ s bs rs c = codOf (KA K Δ') ρ' φ s bs rs c := by
      intro bs rs
      cases c with
      | ref U =>
        have hU : ∀ bs rs acc, runT K ρ φ false (.plain .err) U (extendBy s bs rs acc) = runT (KA K Δ') ρ' φ false (.plain .err) U (extendBy s bs rs acc) :=
          fun bs rs acc => runT_congrA false U _ _ fun σ h => ha σ (by simp [Term.anyAtom, h])
        simp only [codOf, Term.refBody, Term.isRefTy, hU] <;> rfl
      | _ => simp only [codOf, Term.refBody, Term.isRefTy, hc] <;> rfl
    have hcod : ∀ bs rs, fixCod K ρ φ s bs rs c = fixCod (KA K Δ') ρ' φ s bs rs c := fun bs rs => by unfold fixCod; rw [hout]
    rw [run_fix_def, run_fix_def, hds, hbs, hout, hcod]
    rw [fixG_congrA K Δ' ρ ρ' φ hb]
    rfl
termination_by tl t _ _ _ => 2 * wt t + (if tl then 0 else 1)
decreasing_by all_goals (try subst_vars); all_goals (simp only [wt, wtL, wtA, wtV, wtVL, wtRd, Bool.false_eq_true, ↓reduceIte]; first | omega | (split <;> omega))

theorem meanV_congrA : ∀ (v : Value) (hint : TyS),
    (∀ σ, v.anyAtom (· == .abs σ) = true → AgreeA K Δ' ρ ρ' σ) → meanV K ρ φ hint v = meanV (KA K Δ') ρ' φ hint v
  | .abs σ, hint, hv => by rw [meanV, meanV]; exact (hv σ (by simp [Value.anyAtom, BEq.beq, Value.beq])).1
  | .succ w, hint, hv => by
    rw [meanV, meanV]
    show (meanV K ρ φ _ w).succ = (meanV (KA K Δ') ρ' φ _ w).succ
    rw [meanV_congrA w _ fun σ h => hv σ (by simp [Value.anyAtom, h])]
  | .borrow _ w, hint, hv => by
    rw [meanV, meanV]
    show meanV K ρ φ hint w = meanV (KA K Δ') ρ' φ hint w
    exact meanV_congrA w hint fun σ h => hv σ (by simp [Value.anyAtom, h])
  | .gloan _ w, hint, hv => by
    rw [meanV, meanV]
    show meanV K ρ φ hint w = meanV (KA K Δ') ρ' φ hint w
    exact meanV_congrA w hint fun σ h => hv σ (by simp [Value.anyAtom, h])
  | .tRef A, hint, hv => by
    rw [meanV, meanV]
    show meanV K ρ φ _ A = meanV (KA K Δ') ρ' φ _ A
    exact meanV_congrA A _ fun σ h => hv σ (by simp [Value.anyAtom, h])
  | .tEq A a b, hint, hv => by
    rw [meanV, meanV]
    rw [meanV_congrA A _ fun σ h => hv σ (by simp [Value.anyAtom, h]),
      meanV_congrA a _ fun σ h => hv σ (by simp [Value.anyAtom, h]),
      meanV_congrA b _ fun σ h => hv σ (by simp [Value.anyAtom, h])]
  | .clo caps t rd, hint, hv => by
    rw [meanV, meanV]
    rw [capsVals_congrA caps fun σ h => hv σ (by simp [Value.anyAtom, h]),
      capsTys_congrA rd fun σ h => hv σ (by simp [Value.anyAtom, h]),
      runT_congrA false t _ _ fun σ h => hv σ (by simp [Value.anyAtom, h])]
  | .tPi caps t rd, hint, hv => by
    rw [meanV, meanV]
    rw [capsVals_congrA caps fun σ h => hv σ (by simp [Value.anyAtom, h]),
      capsTys_congrA rd fun σ h => hv σ (by simp [Value.anyAtom, h]),
      runT_congrA false t _ _ fun σ h => hv σ (by simp [Value.anyAtom, h])]
  | .sealed t, hint, hv => by
    rw [meanV, meanV]
    rw [runT_congrA false t _ _ fun σ h => hv σ (by simp [Value.anyAtom, h])]
  | .ind ty c h ps fs, hint, hv => by
    rw [meanV, meanV]
    dsimp only
    split
    · rename_i d _
      rw [meanParams_congrA d ps _ _ fun σ h => hv σ (by simp [Value.anyAtom, h])]
      split
      · rename_i r' _
        rw [meanFields_congrA d r' c fs _ _ fun σ h => hv σ (by simp [Value.anyAtom, h])]
      · rfl
    · rfl
  | .tInd n args, hint, hv => by
    rw [meanV, meanV]
    dsimp only
    split
    · rename_i d _
      rw [meanParams_congrA d args _ _ fun σ h => hv σ (by simp [Value.anyAtom, h])]
    · rfl
  | .zero, _, _ => by simp only [meanV]
  | .unit, _, _ => by simp only [meanV]
  | .gfn _, _, _ => by simp only [meanV]
  | .bot, _, _ => by simp only [meanV]
  | .loan _, _, _ => by simp only [meanV]
  | .proof, _, _ => by simp only [meanV]
  | .tNat, _, _ => by simp only [meanV]
  | .tUnit, _, _ => by simp only [meanV]
  | .sort _, _, _ => by simp only [meanV]
termination_by v _ _ => 2 * wtV v + 1
decreasing_by all_goals (try subst_vars); all_goals (simp only [wt, wtL, wtA, wtV, wtVL, wtRd, Bool.false_eq_true, ↓reduceIte]; first | omega | (split <;> omega))

theorem runAll_congrA : ∀ (ts : List Term) (t : Term), t ∈ ts → ∀ (tl : Bool) (hint : TyS) (s : SState),
    (∀ σ, t.anyAtom (· == .abs σ) = true → AgreeA K Δ' ρ ρ' σ) →
    runT K ρ φ tl hint t s = runT (KA K Δ') ρ' φ tl hint t s
  | [], t, h, _, _, _, _ => absurd h List.not_mem_nil
  | a :: as, t, h, tl, hint, s, ha => by
    rw [List.mem_cons] at h
    rcases h with e | h
    · rw [e] at ha ⊢; exact runT_congrA tl a hint s ha
    · exact runAll_congrA as t h tl hint s ha
termination_by ts _ _ _ _ _ _ => 2 * wtL ts + 1
decreasing_by all_goals (try subst_vars); all_goals (simp only [wt, wtL, wtA, wtV, wtVL, wtRd, Bool.false_eq_true, ↓reduceIte]; first | omega | (split <;> omega))

theorem runBinds_congrA (s : SState) (dcs : List DeclInfo) : ∀ (ds : List Term) (pre : List PBind) (rs : List Bool),
    (∀ σ, Term.anyAtomList (· == .abs σ) ds = true → AgreeA K Δ' ρ ρ' σ) →
    runBinds K ρ φ s dcs pre rs ds = runBinds (KA K Δ') ρ' φ s dcs pre rs ds
  | [], _, _, _ => by simp only [runBinds]
  | d :: ds, pre, rs, ha => by
    have hds := fun pre' rs' => runBinds_congrA s dcs ds pre' rs' (fun σ h => ha σ (by simp [Term.anyAtomList, h]))
    have hd : (fun acc => runT K ρ φ false (.plain .err) d (extendBy s pre rs acc))
        = (fun acc => runT (KA K Δ') ρ' φ false (.plain .err) d (extendBy s pre rs acc)) :=
      funext fun acc => runT_congrA false d _ _ (fun σ h => ha σ (by simp [Term.anyAtomList, h]))
    cases d with
    | ref A =>
      have hA : (fun acc => runT K ρ φ false (.plain .err) A (extendBy s pre rs acc))
          = (fun acc => runT (KA K Δ') ρ' φ false (.plain .err) A (extendBy s pre rs acc)) :=
        funext fun acc => runT_congrA false A _ _ (fun σ h => ha σ (by simp [Term.anyAtomList, Term.anyAtom, h]))
      simp only [runBinds, hA, hds]
    | _ => simp only [runBinds, hd, hds]
termination_by ds _ _ _ => 2 * wtL ds + 1
decreasing_by all_goals (try subst_vars); all_goals (simp only [wt, wtL, wtA, wtV, wtVL, wtRd, Bool.false_eq_true, ↓reduceIte]; first | omega | (split <;> omega))

theorem runArgs_congrA (stmt : Bool) (fT : TyM) :
    ∀ (args : List Term) (earlier : List Sem) (s : SState),
    (∀ σ, Term.anyAtomList (· == .abs σ) args = true → AgreeA K Δ' ρ ρ' σ) →
    runArgs K ρ φ stmt fT earlier args s = runArgs (KA K Δ') ρ' φ stmt fT earlier args s
  | [], _, _, _ => by simp only [runArgs]
  | a :: as, earlier, s, ha => by
    simp only [runArgs]
    apply SM.bind_congr (SM.stmtIf_congr (runT_congrA false a _ s (fun σ h => ha σ (by simp [Term.anyAtomList, h]))))
    intro r s₁ _
    apply SM.bind_congr (runArgs_congrA stmt fT as _ s₁ (fun σ h => ha σ (by simp [Term.anyAtomList, h])))
    intro _ _ _; rfl
termination_by args _ _ _ => 2 * wtL args + 1
decreasing_by all_goals (try subst_vars); all_goals (simp only [wt, wtL, wtA, wtV, wtVL, wtRd, Bool.false_eq_true, ↓reduceIte]; first | omega | (split <;> omega))

theorem runFields_congrA (stmt : Bool) (d : IndDecl) (c : Nat) :
    ∀ (args : List Term) (i : Nat) (rh : Option Rec) (sol : List (Option Sem)) (earlier : List Sem) (s : SState),
    (∀ σ, Term.anyAtomList (· == .abs σ) args = true → AgreeA K Δ' ρ ρ' σ) →
    runFields K ρ φ stmt d c i rh sol earlier args s = runFields (KA K Δ') ρ' φ stmt d c i rh sol earlier args s
  | [], _, _, _, _, _, _ => by simp only [runFields]
  | a :: as, i, rh, sol, earlier, s, ha => by
    rw [runFields.eq_def, runFields.eq_def]; simp only
    apply SM.bind_congr (SM.stmtIf_congr (runT_congrA false a _ s (fun σ h => ha σ (by simp [Term.anyAtomList, h]))))
    intro r s₁ _
    refine SM.ite_fail_congr (fun _ => ?_)
    apply SM.bind_congr (runFields_congrA stmt d c as _ _ _ _ s₁ (fun σ h => ha σ (by simp [Term.anyAtomList, h])))
    intro _ _ _; rfl
termination_by args _ _ _ _ _ _ => 2 * wtL args + 1
decreasing_by all_goals (try subst_vars); all_goals (simp only [wt, wtL, wtA, wtV, wtVL, wtRd, Bool.false_eq_true, ↓reduceIte]; first | omega | (split <;> omega))

theorem runParams_congrA (d : IndDecl) :
    ∀ (args : List Term) (i : Nat) (earlier : List Sem) (s : SState),
    (∀ σ, Term.anyAtomList (· == .abs σ) args = true → AgreeA K Δ' ρ ρ' σ) →
    runParams K ρ φ d i earlier args s = runParams (KA K Δ') ρ' φ d i earlier args s
  | [], _, _, _, _ => by simp only [runParams]
  | a :: as, i, earlier, s, ha => by
    simp only [runParams]
    apply SM.bind_congr (SM.onCopy_congr (runT_congrA false a _ s (fun σ h => ha σ (by simp [Term.anyAtomList, h]))))
    intro r s₁ h1
    have e := SM.onCopy_state h1
    subst e
    apply SM.bind_congr (runParams_congrA d as _ _ _ (fun σ h => ha σ (by simp [Term.anyAtomList, h])))
    intro _ _ _; rfl
termination_by args _ _ _ _ => 2 * wtL args + 1
decreasing_by all_goals (try subst_vars); all_goals (simp only [wt, wtL, wtA, wtV, wtVL, wtRd, Bool.false_eq_true, ↓reduceIte]; first | omega | (split <;> omega))

theorem runArm_congrA : ∀ (tl : Bool) (arms : List (Hint × Term)) (hint : TyS) (c : Nat) (s : SState),
    (∀ σ, Term.anyAtomArms (· == .abs σ) arms = true → AgreeA K Δ' ρ ρ' σ) →
    runArm K ρ φ tl hint c arms s = runArm (KA K Δ') ρ' φ tl hint c arms s
  | _, [], _, _, _, _ => by simp only [runArm]
  | tl, (_, t) :: rest, hint, c, s, ha => by
    simp only [runArm]
    split
    · exact runT_congrA tl t hint s (fun σ h => ha σ (by simp [Term.anyAtomArms, h]))
    · exact runArm_congrA tl rest hint (c - 1) s (fun σ h => ha σ (by simp [Term.anyAtomArms, h]))
termination_by tl arms _ _ _ _ => 2 * wtA arms + (if tl then 0 else 1) + 1
decreasing_by all_goals (try subst_vars); all_goals (simp only [wt, wtL, wtA, wtV, wtVL, wtRd, Bool.false_eq_true, ↓reduceIte]; first | omega | (split <;> omega))

theorem capsVals_congrA : ∀ (vs : List Value),
    (∀ σ, Value.anyAtomList (· == .abs σ) vs = true → AgreeA K Δ' ρ ρ' σ) →
    capsVals K ρ φ vs = capsVals (KA K Δ') ρ' φ vs
  | [], _ => by simp only [capsVals]
  | v :: vs, hv => by
    simp only [capsVals]
    rw [meanV_congrA v _ (fun σ h => hv σ (by simp [Value.anyAtomList, h])),
      capsVals_congrA vs (fun σ h => hv σ (by simp [Value.anyAtomList, h]))]
termination_by vs _ => 2 * wtVL vs + 1
decreasing_by all_goals (try subst_vars); all_goals (simp only [wt, wtL, wtA, wtV, wtVL, wtRd, Bool.false_eq_true, ↓reduceIte]; first | omega | (split <;> omega))

theorem capsTys_congrA : ∀ (rd : List (DeclInfo × Value)),
    (∀ σ, Value.anyAtomRd (· == .abs σ) rd = true → AgreeA K Δ' ρ ρ' σ) →
    capsTys K ρ φ rd = capsTys (KA K Δ') ρ' φ rd
  | [], _ => by simp only [capsTys]
  | (d, T) :: rest, hv => by
    simp only [capsTys]
    rw [meanV_congrA T _ (fun σ h => hv σ (by simp [Value.anyAtomRd, h])),
      capsTys_congrA rest (fun σ h => hv σ (by simp [Value.anyAtomRd, h]))]
termination_by rd _ => 2 * wtRd rd + 1
decreasing_by all_goals (try subst_vars); all_goals (simp only [wt, wtL, wtA, wtV, wtVL, wtRd, Bool.false_eq_true, ↓reduceIte]; first | omega | (split <;> omega))

theorem meanFields_congrA (d : IndDecl) (r : Rec) (c : Nat) :
    ∀ (vs : List Value) (i : Nat) (earlier : List Sem),
    (∀ σ, Value.anyAtomList (· == .abs σ) vs = true → AgreeA K Δ' ρ ρ' σ) →
    meanFields K ρ φ d r c i earlier vs = meanFields (KA K Δ') ρ' φ d r c i earlier vs
  | [], _, _, _ => by simp only [meanFields]
  | v :: vs, i, earlier, hv => by
    simp only [meanFields]
    rw [meanV_congrA v _ (fun σ h => hv σ (by simp [Value.anyAtomList, h])),
      meanFields_congrA d r c vs _ _ (fun σ h => hv σ (by simp [Value.anyAtomList, h]))]
termination_by vs _ _ _ => 2 * wtVL vs + 1
decreasing_by all_goals (try subst_vars); all_goals (simp only [wt, wtL, wtA, wtV, wtVL, wtRd, Bool.false_eq_true, ↓reduceIte]; first | omega | (split <;> omega))

theorem meanParams_congrA (d : IndDecl) :
    ∀ (vs : List Value) (i : Nat) (earlier : List Sem),
    (∀ σ, Value.anyAtomList (· == .abs σ) vs = true → AgreeA K Δ' ρ ρ' σ) →
    meanParams K ρ φ d i earlier vs = meanParams (KA K Δ') ρ' φ d i earlier vs
  | [], _, _, _ => by simp only [meanParams]
  | v :: vs, i, earlier, hv => by
    simp only [meanParams]
    rw [meanV_congrA v _ (fun σ h => hv σ (by simp [Value.anyAtomList, h])),
      meanParams_congrA d vs _ _ (fun σ h => hv σ (by simp [Value.anyAtomList, h]))]
termination_by vs _ _ _ => 2 * wtVL vs + 1
decreasing_by all_goals (try subst_vars); all_goals (simp only [wt, wtL, wtA, wtV, wtVL, wtRd, Bool.false_eq_true, ↓reduceIte]; first | omega | (split <;> omega))

end

/-- `runT_congrA` at a position that is not a tail. -/
theorem run_congrA (t : Term) (hint : TyS) (s : SState)
    (ha : ∀ σ, t.anyAtom (· == .abs σ) = true → AgreeA K Δ' ρ ρ' σ) :
    run K ρ φ hint t s = run (KA K Δ') ρ' φ hint t s :=
  runT_congrA K Δ' ρ ρ' φ false t hint s ha

theorem valAnyAtomList_of_mem {P : Value → Bool} {w : Value} : ∀ {ws : List Value}, w ∈ ws → w.anyAtom P = true →
    Value.anyAtomList P ws = true
  | [], hw, _ => absurd hw List.not_mem_nil
  | a :: as, hw, h => by
    rw [List.mem_cons] at hw
    rcases hw with rfl | hw
    · simp [Value.anyAtomList, h]
    · simp [Value.anyAtomList, valAnyAtomList_of_mem hw h]

/-- **A deferred type at two assignments and two Δs** (`CodeMeaning.paramTy`: a binding's deferred type, a deferred call's
type, D124's deferred hint) that agree at the unknowns of the function type and of the arguments: the same. -/
theorem paramTy_congrA (P : Value) (ws : List Value) (j : Nat)
    (hP : ∀ σ, P.anyAtom (· == .abs σ) = true → AgreeA K Δ' ρ ρ' σ)
    (hws : ∀ σ, Value.anyAtomList (· == .abs σ) ws = true → AgreeA K Δ' ρ ρ' σ) :
    (codeMeaning K).paramTy ρ P ws j = (codeMeaning (KA K Δ')).paramTy ρ' P ws j := by
  cases P with
  | tPi caps t rd =>
    have hcv := capsVals_congrA K Δ' ρ ρ' noFuture caps (fun σ h => hP σ (by simp [Value.anyAtom, h]))
    have hct := capsTys_congrA K Δ' ρ ρ' noFuture rd (fun σ h => hP σ (by simp [Value.anyAtom, h]))
    have hacc : ws.map (meanV K ρ noFuture (.plain TyM.err)) = ws.map (meanV (KA K Δ') ρ' noFuture (.plain TyM.err)) := by
      apply List.map_congr_left
      intro w hw
      apply meanV_congrA
      intro σ h
      exact hws σ (valAnyAtomList_of_mem hw h)
    have ht : ∀ σ, t.anyAtom (· == .abs σ) = true → AgreeA K Δ' ρ ρ' σ :=
      fun σ h => hP σ (by simp [Value.anyAtom, h])
    cases t with
    | pi hs ds c =>
      show (match (bindsOf K ρ noFuture (stateOf 0 (capsState (capsVals K ρ noFuture caps) (capsTys K ρ noFuture rd))) ds)[j]? with
          | some b => b.1 ((ws.map (meanV K ρ noFuture (.plain TyM.err))).take j)
          | none => fixCod K ρ noFuture (stateOf 0 (capsState (capsVals K ρ noFuture caps) (capsTys K ρ noFuture rd)))
              (bindsOf K ρ noFuture (stateOf 0 (capsState (capsVals K ρ noFuture caps) (capsTys K ρ noFuture rd))) ds)
              (ds.map Term.isRefTy) c (ws.map (meanV K ρ noFuture (.plain TyM.err)))) =
        (match (bindsOf (KA K Δ') ρ' noFuture (stateOf 0 (capsState (capsVals (KA K Δ') ρ' noFuture caps) (capsTys (KA K Δ') ρ' noFuture rd))) ds)[j]? with
          | some b => b.1 ((ws.map (meanV (KA K Δ') ρ' noFuture (.plain TyM.err))).take j)
          | none => fixCod (KA K Δ') ρ' noFuture (stateOf 0 (capsState (capsVals (KA K Δ') ρ' noFuture caps) (capsTys (KA K Δ') ρ' noFuture rd)))
              (bindsOf (KA K Δ') ρ' noFuture (stateOf 0 (capsState (capsVals (KA K Δ') ρ' noFuture caps) (capsTys (KA K Δ') ρ' noFuture rd))) ds)
              (ds.map Term.isRefTy) c (ws.map (meanV (KA K Δ') ρ' noFuture (.plain TyM.err))))
      rw [← hcv, ← hct, ← hacc]
      generalize stateOf 0 (capsState (capsVals K ρ noFuture caps) (capsTys K ρ noFuture rd)) = s
      have hbs : bindsOf K ρ noFuture s ds = bindsOf (KA K Δ') ρ' noFuture s ds :=
        runBinds_congrA K Δ' ρ ρ' noFuture s _ ds [] [] (fun σ h => ht σ (by simp [Term.anyAtom, h]))
      have hc : ∀ bs rs acc, runT K ρ noFuture false (.plain .err) c (extendBy s bs rs acc)
          = runT (KA K Δ') ρ' noFuture false (.plain .err) c (extendBy s bs rs acc) :=
        fun bs rs acc => runT_congrA K Δ' ρ ρ' noFuture false c _ _ fun σ h => ht σ (by simp [Term.anyAtom, h])
      have hout : ∀ bs rs, codOf K ρ noFuture s bs rs c = codOf (KA K Δ') ρ' noFuture s bs rs c := by
        intro bs rs
        cases c with
        | ref U =>
          have hU : ∀ bs rs acc, runT K ρ noFuture false (.plain .err) U (extendBy s bs rs acc)
              = runT (KA K Δ') ρ' noFuture false (.plain .err) U (extendBy s bs rs acc) :=
            fun bs rs acc => runT_congrA K Δ' ρ ρ' noFuture false U _ _ fun σ h => ht σ (by simp [Term.anyAtom, h])
          simp only [codOf, Term.refBody, Term.isRefTy, hU] <;> rfl
        | _ => simp only [codOf, Term.refBody, Term.isRefTy, hc] <;> rfl
      have hcod : ∀ bs rs, fixCod K ρ noFuture s bs rs c = fixCod (KA K Δ') ρ' noFuture s bs rs c :=
        fun bs rs => by unfold fixCod; rw [hout]
      rw [hbs, hcod]
    | fix self hs ds c dec body =>
      show (match (bindsOf K ρ noFuture (stateOf 0 (capsState (capsVals K ρ noFuture caps) (capsTys K ρ noFuture rd))) ds)[j]? with
          | some b => b.1 ((ws.map (meanV K ρ noFuture (.plain TyM.err))).take j)
          | none => fixCod K ρ noFuture (stateOf 0 (capsState (capsVals K ρ noFuture caps) (capsTys K ρ noFuture rd)))
              (bindsOf K ρ noFuture (stateOf 0 (capsState (capsVals K ρ noFuture caps) (capsTys K ρ noFuture rd))) ds)
              (ds.map Term.isRefTy) c (ws.map (meanV K ρ noFuture (.plain TyM.err)))) =
        (match (bindsOf (KA K Δ') ρ' noFuture (stateOf 0 (capsState (capsVals (KA K Δ') ρ' noFuture caps) (capsTys (KA K Δ') ρ' noFuture rd))) ds)[j]? with
          | some b => b.1 ((ws.map (meanV (KA K Δ') ρ' noFuture (.plain TyM.err))).take j)
          | none => fixCod (KA K Δ') ρ' noFuture (stateOf 0 (capsState (capsVals (KA K Δ') ρ' noFuture caps) (capsTys (KA K Δ') ρ' noFuture rd)))
              (bindsOf (KA K Δ') ρ' noFuture (stateOf 0 (capsState (capsVals (KA K Δ') ρ' noFuture caps) (capsTys (KA K Δ') ρ' noFuture rd))) ds)
              (ds.map Term.isRefTy) c (ws.map (meanV (KA K Δ') ρ' noFuture (.plain TyM.err))))
      rw [← hcv, ← hct, ← hacc]
      generalize stateOf 0 (capsState (capsVals K ρ noFuture caps) (capsTys K ρ noFuture rd)) = s
      have hbs : bindsOf K ρ noFuture s ds = bindsOf (KA K Δ') ρ' noFuture s ds :=
        runBinds_congrA K Δ' ρ ρ' noFuture s _ ds [] [] (fun σ h => ht σ (by simp [Term.anyAtom, h]))
      have hc : ∀ bs rs acc, runT K ρ noFuture false (.plain .err) c (extendBy s bs rs acc)
          = runT (KA K Δ') ρ' noFuture false (.plain .err) c (extendBy s bs rs acc) :=
        fun bs rs acc => runT_congrA K Δ' ρ ρ' noFuture false c _ _ fun σ h => ht σ (by simp [Term.anyAtom, h])
      have hout : ∀ bs rs, codOf K ρ noFuture s bs rs c = codOf (KA K Δ') ρ' noFuture s bs rs c := by
        intro bs rs
        cases c with
        | ref U =>
          have hU : ∀ bs rs acc, runT K ρ noFuture false (.plain .err) U (extendBy s bs rs acc)
              = runT (KA K Δ') ρ' noFuture false (.plain .err) U (extendBy s bs rs acc) :=
            fun bs rs acc => runT_congrA K Δ' ρ ρ' noFuture false U _ _ fun σ h => ht σ (by simp [Term.anyAtom, h])
          simp only [codOf, Term.refBody, Term.isRefTy, hU] <;> rfl
        | _ => simp only [codOf, Term.refBody, Term.isRefTy, hc] <;> rfl
      have hcod : ∀ bs rs, fixCod K ρ noFuture s bs rs c = fixCod (KA K Δ') ρ' noFuture s bs rs c :=
        fun bs rs => by unfold fixCod; rw [hout]
      rw [hbs, hcod]
    | _ => rfl
  | _ => rfl

end

end Ochr.Meaning
