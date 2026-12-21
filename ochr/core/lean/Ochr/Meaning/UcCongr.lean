import Ochr.Meaning.AssignCongr
/-!
# The run does not read the boundary of the unchecked suffix (lead64, RULING-64-CONGR, docs/31 D358)

`RunCtx.uc` (the boundary of the unchecked suffix, lead63) is read only by the simulation's relation (`Steps.skelAt`),
the guard on the agreement of types (`Steps.Form.AgreeOwed`) and the entry condition (`Steps.Form.UcEntry`). The
reference run, the meaning of values and every definition built on them take the context WHOLE, so they are not
definitionally the same at `{ K with uc := u }` and at `K` (probed: `runT` is not `rfl`). This file proves that they
are equal: the mutual block (`runT`, `meanV` and the rest) at the two contexts, by the proof of `AssignCongr` (the
assignment congruence) with nothing to agree on (the agreement `AgreeU` holds by `rfl`), then the code meaning.

THE ALTERNATIVE NOT TAKEN (the orchestrator's ruling RULING-64-CONGR): the boundary as a separate parameter of the
relation, outside the context, so that the reference side cannot see it by its type. That is the cleaner design; it was
not taken because the port was forty files in when the need appeared. It stays open as a later refactor if this
congruence turns out to be consumed in many places.
-/

namespace Ochr.Meaning

open Classical

/-- The context with another boundary of the unchecked suffix. -/
abbrev KU (K : RunCtx) (u : Option Nat) : RunCtx := { K with uc := u }

/-- The two contexts agree at `σ` (trivially: they differ only in the boundary). -/
def AgreeU (K : RunCtx) (u : Option Nat) (ρ : Assignment) (σ : Nat) : Prop := ρ σ = ρ σ ∧ K.Δ σ = (KU K u).Δ σ

section
variable (K : RunCtx) (bnd : Option Nat) (ρ : Assignment) (φ : Future)


theorem fixBodyWith_congrU {body : Term} {fb : List PBind × PBind}
    (hb : ∀ hint s₂, runT K ρ φ true hint body s₂ = runT (KU K bnd) ρ φ true hint body s₂)
    (s : SState) (ps : List PiDom) (out : PiCod) (start : Nat) (sb : SBinding) (args : List Sem) :
    fixBodyWith K ρ φ fb s ps out start body sb args = fixBodyWith (KU K bnd) ρ φ fb s ps out start body sb args := by
  unfold fixBodyWith
  dsimp only
  generalize (args.zip ps).foldl (fixStep fb) (s.under.pushBind sb, [], []) = F
  obtain ⟨s₂, acc, cells⟩ := F
  dsimp only
  rw [SM.bodyRun_congr (hb _ s₂)]
  rfl

theorem fixBodyAt_congrU {body : Term} {fb : List PBind × PBind}
    (hb : ∀ hint s₂, runT K ρ φ true hint body s₂ = runT (KU K bnd) ρ φ true hint body s₂)
    (s : SState) (ps : List PiDom) (out : PiCod) (piT : TyM) (start : Nat) (selfM : Sem) (args : List Sem) :
    fixBodyAt K ρ φ fb s ps out piT start body selfM args = fixBodyAt (KU K bnd) ρ φ fb s ps out piT start body selfM args :=
  fixBodyWith_congrU K bnd ρ φ hb s ps out start _ args

theorem fixStage_congrU {body : Term} {fb : List PBind × PBind}
    (hb : ∀ hint s₂, runT K ρ φ true hint body s₂ = runT (KU K bnd) ρ φ true hint body s₂)
    (l : Nat) (s : SState) (ps : List PiDom) (out : PiCod) (dec : Option Nat) (start : Nat) :
    ∀ k, fixStage K ρ φ fb l s ps out dec start body k = fixStage (KU K bnd) ρ φ fb l s ps out dec start body k
  | 0 => rfl
  | k + 1 => by
    show fixBodyAt K ρ φ fb s ps out _ start body
        (closureAt K.dm.read l φ ps _ (stageFn l ps (fixRank dec) k (fixStage K ρ φ fb l s ps out dec start body k)))
      = fixBodyAt (KU K bnd) ρ φ fb s ps out _ start body
        (closureAt K.dm.read l φ ps _ (stageFn l ps (fixRank dec) k (fixStage (KU K bnd) ρ φ fb l s ps out dec start body k)))
    rw [fixStage_congrU hb l s ps out dec start k]
    funext args
    exact fixBodyAt_congrU K bnd ρ φ hb s ps out _ start _ args

theorem fixG_congrU {body : Term} {fb : List PBind × PBind}
    (hb : ∀ hint s₂, runT K ρ φ true hint body s₂ = runT (KU K bnd) ρ φ true hint body s₂)
    (l : Nat) (s : SState) (ps : List PiDom) (out : PiCod) (piT : TyM) (start : Nat) (dec : Option Nat) :
    fixG K ρ φ fb l s ps out piT start dec body = fixG (KU K bnd) ρ φ fb l s ps out piT start dec body := by
  cases dec with
  | none => funext args; exact fixBodyWith_congrU K bnd ρ φ hb s ps out start unitSlot args
  | some j =>
    funext args
    exact congrFun (fixStage_congrU K bnd ρ φ hb l s ps out (some j) start (fixRank (some j) args + 1)) args

end

section
variable (K : RunCtx) (bnd : Option Nat) (ρ : Assignment) (φ : Future)

mutual
/-- **The run at two assignments and two Δs** that agree at the unknowns the term holds. -/
theorem runT_congrU : ∀ (tl : Bool) (t : Term) (hint : TyS) (s : SState),
    (∀ σ, t.anyAtom (· == .abs σ) = true → AgreeU K bnd ρ σ) →
    runT K ρ φ tl hint t s = runT (KU K bnd) ρ φ tl hint t s
  | tl, .place p, hint, s, ha => by rw [runT, runT]; rfl
  | tl, .borrow p, hint, s, ha => by rw [runT, runT]; rfl
  | tl, .seq u w, hint, s, ha => by
    rw [runT, runT]
    refine SM.erasedIf_congr ?_
    apply SM.bind_congr (runT_congrU false u _ s fun σ h => ha σ (by simp [Term.anyAtom, h]))
    intro a s₁ _
    apply SM.bind_congr rfl
    intro _ s₂ _
    exact runT_congrU tl w (tailHint tl hint) _ fun σ h => ha σ (by simp [Term.anyAtom, h])
  | tl, .succ u, hint, s, ha => by
    rw [runT, runT]
    refine SM.erasedIf_congr ?_
    refine SM.strictS_congr ?_
    apply SM.bind_congr (runT_congrU false u _ s fun σ h => ha σ (by simp [Term.anyAtom, h]))
    intro a s₁ _; rfl
  | tl, .ref A, hint, s, ha => by
    rw [runT, runT]
    refine SM.erasedIf_congr ?_
    refine SM.strictS_congr ?_
    apply SM.bind_congr (runT_congrU false A _ s fun σ h => ha σ (by simp [Term.anyAtom, h]))
    intro a s₁ _; rfl
  | tl, .const n, hint, s, ha => by rw [runT, runT]
  | tl, .sort l, hint, s, ha => by rw [runT, runT]
  | tl, .nat, hint, s, ha => by rw [runT, runT]
  | tl, .unit, hint, s, ha => by rw [runT, runT]
  | tl, .zero, hint, s, ha => by rw [runT, runT]
  | tl, .tt, hint, s, ha => by rw [runT, runT]
  | tl, .cong f g, hint, s, ha => by
    rw [runT, runT]
    have hg : ∀ s, runT K ρ φ false (.plain .err) g s = runT (KU K bnd) ρ φ false (.plain .err) g s :=
      fun s => runT_congrU false g _ s fun σ h => ha σ (by simp [Term.anyAtom, h])
    exact SM.onCopy_congr (premises_congr_all [g] (fun y hy => by rw [List.mem_singleton.mp hy]; exact hg) s)
  | tl, .val v, hint, s, ha => by
    have hv : ∀ σ, v.anyAtom (· == .abs σ) = true → AgreeU K bnd ρ σ := fun σ h => ha σ h
    rw [runT_val_def, runT_val_def, meanV_congrU v hint hv]
    cases v with
    | clo caps t rd =>
      simp only [valT]
      rw [capsVals_congrU caps fun σ h => hv σ (by simp [Value.anyAtom, h]),
        capsTys_congrU rd fun σ h => hv σ (by simp [Value.anyAtom, h]),
        runT_congrU false t _ _ fun σ h => hv σ (by simp [Value.anyAtom, h])]
    | sealed t =>
      simp only [valT]
      rw [runT_congrU false t hint _ fun σ h => hv σ (by simp [Value.anyAtom, h])]
    | abs σ =>
      simp only [valT]
    | ind ty c h ps fs =>
      have hP : ∀ d, meanParams K ρ φ d 0 [] ps = meanParams (KU K bnd) ρ φ d 0 [] ps := fun d =>
        meanParams_congrU d ps 0 [] (fun σ h => hv σ (by simp [Value.anyAtom, h]))
      simp only [valT, hP]
    | tNat | tUnit | tEq | tRef | tPi | sort | tInd =>
      simp only [valT]
      rw [meanV_congrU _ hint hv]
    | _ => rfl
  | tl, .ascribe u A, hint, s, ha => by
    rw [runT, runT]
    refine SM.erasedIf_congr ?_
    refine SM.strictS_congr ?_
    apply SM.bind_congr (SM.onCopy_congr (runT_congrU false A _ s fun σ h => ha σ (by simp [Term.anyAtom, h])))
    rintro ⟨TA, _⟩ s₁ h1
    have e := SM.onCopy_state h1
    subst e
    apply SM.bind_congr (runT_congrU false u _ _ fun σ h => ha σ (by simp [Term.anyAtom, h]))
    intro _ _ _; rfl
  | tl, .eq A a b, hint, s, ha => by
    rw [runT, runT]
    apply SM.onCopy_congr
    apply SM.bind_congr (runT_congrU false A _ s fun σ h => ha σ (by simp [Term.anyAtom, h]))
    rintro ⟨TA, _⟩ s₁ _
    apply SM.bind_congr (SM.onCopy_congr (runT_congrU false a _ s₁ fun σ h => ha σ (by simp [Term.anyAtom, h])))
    rintro ⟨va, _⟩ s₂ h2
    have e := SM.onCopy_state h2
    subst e
    apply SM.bind_congr (SM.onCopy_congr (runT_congrU false b _ _ fun σ h => ha σ (by simp [Term.anyAtom, h])))
    intro _ _ _; rfl
  | tl, .id A t u, hint, s, ha => by
    rw [runT, runT]
    apply Option.bind_congr' (SM.onCopy_congr (runT_congrU false A _ s fun σ h => ha σ (by simp [Term.anyAtom, h])))
    rintro ⟨⟨TA, _⟩, s₁⟩ _
    apply Option.bind_congr' (runT_congrU false t _ s fun σ h => ha σ (by simp [Term.anyAtom, h]))
    rintro ⟨r₁, s₁'⟩ _
    apply Option.bind_congr' (runT_congrU false u _ s fun σ h => ha σ (by simp [Term.anyAtom, h]))
    rintro ⟨r₂, s₂'⟩ _
    rfl
  | tl, .tind n args, hint, s, ha => by
    rw [runT, runT]
    cases hd : K.Γ.find? (·.name == n) with
    | none => rfl
    | some d =>
      apply SM.bind_congr (runParams_congrU d args 0 [] s fun σ h => ha σ (by simp [Term.anyAtom, h]))
      intro _ _ _; rfl
  | tl, .call f args hd, hint, s, ha => by
    rw [runT, runT]
    dsimp only
    refine SM.erasedIf_congr ?_
    rcases hbh : blockHead? f with _ | ⟨⟨body, c, ds⟩, hw⟩ <;> try dsimp only
    rotate_left
    · -- BLOCK(D187): a sealed block's call, as the match's block (its arguments by `runArgs_congrU`)
      sorry
    have hhead : SM.headOf f (fun p => SM.guarded (ContentOk K φ p) (readPlace K φ p true))
          (K.headRun f (runT K ρ φ false (.plain .err) f)) s
        = SM.headOf f (fun p => SM.guarded (ContentOk (KU K bnd) φ p) (readPlace (KU K bnd) φ p true))
          ((KU K bnd).headRun f (runT (KU K bnd) ρ φ false (.plain .err) f)) s :=
      SM.headOf_congr (fun p => rfl) (RunCtx.headRun_congr rfl rfl
        (runT_congrU false f _ s fun σ h => ha σ (by simp [Term.anyAtom, h])))
    apply SM.bind_congr hhead
    intro fv s₁ _
    apply SM.bind_congr (runArgs_congrU _ _ args [] s₁ fun σ h => ha σ (by simp [Term.anyAtom, h]))
    intro _ _ _; rfl
  | tl, .matchNat p z u, hint, s, ha => by
    rw [runT, runT]
    refine SM.erasedIf_congr ?_
    dsimp only
    apply Option.bind_congr' rfl
    rintro ⟨tg, s₁⟩ _
    dsimp only
    by_cases hb : tl = false
    · -- BLOCK(D187): the block's call, as RunCongr's (its parts by their congruences; the IH at `blockArg` and
      -- `blockBodyOf`, not subterms: the induction moves to the measure)
      sorry
    simp only [if_neg hb]
    split
    · apply Option.bind_congr' (runT_congrU tl z (tailHint tl hint) s₁ fun σ h => ha σ (by simp [Term.anyAtom, h]))
      intro _ _; rfl
    · apply Option.bind_congr' (runT_congrU tl u (tailHint tl hint) s₁ fun σ h => ha σ (by simp [Term.anyAtom, h]))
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
    · -- BLOCK(D187): the block's call, as RunCongr's (its parts by their congruences; the IH at `blockArg` and
      -- `blockBodyOf`, not subterms: the induction moves to the measure)
      sorry
    simp only [if_neg hb]
    rw [show (KU K bnd).D.subsingleton n = K.D.subsingleton n from rfl]
    split
    · rename_i c _
      apply Option.bind_congr' (runArm_congrU tl arms (tailHint tl hint) c s₁ fun σ h => ha σ (by simp [Term.anyAtom, h]))
      intro _ _; rfl
    · split
      · split
        · exact SM.anyArm_congr fun c => runArm_congrU tl arms (tailHint tl hint) c s₁ fun σ h => ha σ (by simp [Term.anyAtom, h])
        · rfl
      · rfl
  | tl, .letIn x u w, hint, s, ha => by
    rw [runT, runT]
    refine SM.erasedIf_congr ?_
    apply Option.bind_congr' (runT_congrU false u _ s fun σ h => ha σ (by simp [Term.anyAtom, h]))
    rintro ⟨⟨v, T⟩, s₁⟩ _
    dsimp only
    apply Option.bind_congr' (runT_congrU tl w (tailHint tl hint) _ fun σ h => ha σ (by simp [Term.anyAtom, h]))
    intro _ _; rfl
  | tl, .assign p u, hint, s, ha => by
    rw [runT, runT]
    refine SM.erasedIf_congr ?_
    rw [show contentOf (KU K bnd) φ p s = contentOf K φ p s from rfl]
    dsimp only
    apply Option.bind_congr' (runT_congrU false u _ _ fun σ h => ha σ (by simp [Term.anyAtom, h]))
    intro _ _; rfl
  | tl, .pi hs ds c, hint, s, ha => by
    rw [runT, runT]
    have hbs := runBinds_congrU s (K.D.paramDecls (scopeOf s) ds) ds [] [] fun σ h => ha σ (by simp [Term.anyAtom, h])
    have hc : ∀ bs rs acc, runT K ρ φ false (.plain .err) c (extendBy s bs rs acc) = runT (KU K bnd) ρ φ false (.plain .err) c (extendBy s bs rs acc) :=
      fun bs rs acc => runT_congrU false c _ _ fun σ h => ha σ (by simp [Term.anyAtom, h])
    dsimp only
    rw [hbs]
    cases c with
    | ref U =>
      have hU : ∀ bs rs acc, runT K ρ φ false (.plain .err) U (extendBy s bs rs acc) = runT (KU K bnd) ρ φ false (.plain .err) U (extendBy s bs rs acc) :=
        fun bs rs acc => runT_congrU false U _ _ fun σ h => ha σ (by simp [Term.anyAtom, h])
      simp only [Term.refBody, Term.isRefTy, hU] <;> rfl
    | _ => simp only [Term.refBody, Term.isRefTy, hc] <;> rfl
  | tl, .ctor ty c hh ps args, hint, s, ha => by
    rw [runT, runT]
    refine SM.erasedIf_congr ?_
    cases hd : K.Γ.find? (·.name == ty) with
    | none => rfl
    | some d =>
      apply SM.bind_congr (runParams_congrU d ps 0 [] s fun σ h => ha σ (by simp [Term.anyAtom, h]))
      intro psM s₁ h1
      have e := runParams_state K ρ φ d ps 0 [] s s₁ psM h1
      subst e
      dsimp only
      exact SM.bind_congr (runFields_congrU _ d c args 0 _ _ [] s₁ fun σ h => ha σ (by simp [Term.anyAtom, h]))
        (fun _ _ _ => rfl)

  | tl, .prim n args, hint, s, ha => by
    have hallT : ∀ t ∈ args, ∀ (tl' : Bool) (hint : TyS) (s : SState),
        runT K ρ φ tl' hint t s = runT (KU K bnd) ρ φ tl' hint t s := fun t hm tl' hint s =>
      runAll_congrU args t hm tl' hint s
        (fun σ h => ha σ (by simp only [Term.anyAtom]; exact anyAtomList_of_mem hm h))
    have hall : ∀ t ∈ args, ∀ (hint : TyS) (s : SState),
        run K ρ φ hint t s = run (KU K bnd) ρ φ hint t s := fun t hm hint s => hallT t hm false hint s
    have hprem : ∀ xs : List Term, (∀ x ∈ xs, x ∈ args) →
        SM.onCopy (xs.foldr (fun t k => runT K ρ φ false (.plain TyM.err) t >>= fun _ => k)
          (pure ((.proof, .plain (TyM.prop True)) : Res))) s =
        SM.onCopy (xs.foldr (fun t k => runT (KU K bnd) ρ φ false (.plain TyM.err) t >>= fun _ => k)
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
      -- BLOCK(D187): `J`'s block's call (D184), as the match's block
      sorry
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
    have hbs : bindsOf K ρ φ s ds = bindsOf (KU K bnd) ρ φ s ds :=
      runBinds_congrU s (K.D.paramDecls (scopeOf s) ds) ds [] [] (fun σ h => ha σ (by simp [Term.anyAtom, h]))
    have hds : runDoms K ρ φ s ds = runDoms (KU K bnd) ρ φ s ds := by unfold runDoms; rw [hbs]
    have hc : ∀ bs rs acc, runT K ρ φ false (.plain .err) c (extendBy s bs rs acc) = runT (KU K bnd) ρ φ false (.plain .err) c (extendBy s bs rs acc) :=
      fun bs rs acc => runT_congrU false c _ _ fun σ h => ha σ (by simp [Term.anyAtom, h])
    have hb : ∀ (hint : TyS) (s₂ : SState), runT K ρ φ true hint body s₂ = runT (KU K bnd) ρ φ true hint body s₂ :=
      fun hint s₂ => runT_congrU true body hint s₂ fun σ h => ha σ (by simp [Term.anyAtom, h])
    have hout : ∀ bs rs, codOf K ρ φ s bs rs c = codOf (KU K bnd) ρ φ s bs rs c := by
      intro bs rs
      cases c with
      | ref U =>
        have hU : ∀ bs rs acc, runT K ρ φ false (.plain .err) U (extendBy s bs rs acc) = runT (KU K bnd) ρ φ false (.plain .err) U (extendBy s bs rs acc) :=
          fun bs rs acc => runT_congrU false U _ _ fun σ h => ha σ (by simp [Term.anyAtom, h])
        simp only [codOf, Term.refBody, Term.isRefTy, hU] <;> rfl
      | _ => simp only [codOf, Term.refBody, Term.isRefTy, hc] <;> rfl
    have hcod : ∀ bs rs, fixCod K ρ φ s bs rs c = fixCod (KU K bnd) ρ φ s bs rs c := fun bs rs => by unfold fixCod; rw [hout]
    rw [run_fix_def, run_fix_def, hds, hbs, hout, hcod]
    rw [fixG_congrU K bnd ρ φ hb]
    rfl

theorem meanV_congrU : ∀ (v : Value) (hint : TyS),
    (∀ σ, v.anyAtom (· == .abs σ) = true → AgreeU K bnd ρ σ) → meanV K ρ φ hint v = meanV (KU K bnd) ρ φ hint v
  | .abs σ, hint, hv => by simp only [meanV]
  | .succ w, hint, hv => by
    rw [meanV, meanV]
    show (meanV K ρ φ _ w).succ = (meanV (KU K bnd) ρ φ _ w).succ
    rw [meanV_congrU w _ fun σ h => hv σ (by simp [Value.anyAtom, h])]
  | .borrow _ w, hint, hv => by
    rw [meanV, meanV]
    show meanV K ρ φ hint w = meanV (KU K bnd) ρ φ hint w
    exact meanV_congrU w hint fun σ h => hv σ (by simp [Value.anyAtom, h])
  | .gloan _ w, hint, hv => by
    rw [meanV, meanV]
    show meanV K ρ φ hint w = meanV (KU K bnd) ρ φ hint w
    exact meanV_congrU w hint fun σ h => hv σ (by simp [Value.anyAtom, h])
  | .tRef A, hint, hv => by
    rw [meanV, meanV]
    show meanV K ρ φ _ A = meanV (KU K bnd) ρ φ _ A
    exact meanV_congrU A _ fun σ h => hv σ (by simp [Value.anyAtom, h])
  | .tEq A a b, hint, hv => by
    rw [meanV, meanV]
    rw [meanV_congrU A _ fun σ h => hv σ (by simp [Value.anyAtom, h]),
      meanV_congrU a _ fun σ h => hv σ (by simp [Value.anyAtom, h]),
      meanV_congrU b _ fun σ h => hv σ (by simp [Value.anyAtom, h])]
  | .clo caps t rd, hint, hv => by
    rw [meanV, meanV]
    rw [capsVals_congrU caps fun σ h => hv σ (by simp [Value.anyAtom, h]),
      capsTys_congrU rd fun σ h => hv σ (by simp [Value.anyAtom, h]),
      runT_congrU false t _ _ fun σ h => hv σ (by simp [Value.anyAtom, h])]
  | .tPi caps t rd, hint, hv => by
    rw [meanV, meanV]
    rw [capsVals_congrU caps fun σ h => hv σ (by simp [Value.anyAtom, h]),
      capsTys_congrU rd fun σ h => hv σ (by simp [Value.anyAtom, h]),
      runT_congrU false t _ _ fun σ h => hv σ (by simp [Value.anyAtom, h])]
  | .sealed t, hint, hv => by
    rw [meanV, meanV]
    rw [runT_congrU false t _ _ fun σ h => hv σ (by simp [Value.anyAtom, h])]
  | .ind ty c h ps fs, hint, hv => by
    rw [meanV, meanV]
    dsimp only
    split
    · rename_i d _
      rw [meanParams_congrU d ps _ _ fun σ h => hv σ (by simp [Value.anyAtom, h])]
      split
      · rename_i r' _
        rw [meanFields_congrU d r' c fs _ _ fun σ h => hv σ (by simp [Value.anyAtom, h])]
      · rfl
    · rfl
  | .tInd n args, hint, hv => by
    rw [meanV, meanV]
    dsimp only
    split
    · rename_i d _
      rw [meanParams_congrU d args _ _ fun σ h => hv σ (by simp [Value.anyAtom, h])]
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

theorem runAll_congrU : ∀ (ts : List Term) (t : Term), t ∈ ts → ∀ (tl : Bool) (hint : TyS) (s : SState),
    (∀ σ, t.anyAtom (· == .abs σ) = true → AgreeU K bnd ρ σ) →
    runT K ρ φ tl hint t s = runT (KU K bnd) ρ φ tl hint t s
  | [], t, h, _, _, _, _ => absurd h List.not_mem_nil
  | a :: as, t, h, tl, hint, s, ha => by
    rw [List.mem_cons] at h
    rcases h with e | h
    · rw [e] at ha ⊢; exact runT_congrU tl a hint s ha
    · exact runAll_congrU as t h tl hint s ha

theorem runBinds_congrU (s : SState) (dcs : List DeclInfo) : ∀ (ds : List Term) (pre : List PBind) (rs : List Bool),
    (∀ σ, Term.anyAtomList (· == .abs σ) ds = true → AgreeU K bnd ρ σ) →
    runBinds K ρ φ s dcs pre rs ds = runBinds (KU K bnd) ρ φ s dcs pre rs ds
  | [], _, _, _ => by simp only [runBinds]
  | d :: ds, pre, rs, ha => by
    have hds := fun pre' rs' => runBinds_congrU s dcs ds pre' rs' (fun σ h => ha σ (by simp [Term.anyAtomList, h]))
    have hd : (fun acc => runT K ρ φ false (.plain .err) d (extendBy s pre rs acc))
        = (fun acc => runT (KU K bnd) ρ φ false (.plain .err) d (extendBy s pre rs acc)) :=
      funext fun acc => runT_congrU false d _ _ (fun σ h => ha σ (by simp [Term.anyAtomList, h]))
    cases d with
    | ref A =>
      have hA : (fun acc => runT K ρ φ false (.plain .err) A (extendBy s pre rs acc))
          = (fun acc => runT (KU K bnd) ρ φ false (.plain .err) A (extendBy s pre rs acc)) :=
        funext fun acc => runT_congrU false A _ _ (fun σ h => ha σ (by simp [Term.anyAtomList, Term.anyAtom, h]))
      simp only [runBinds, hA, hds]
    | _ => simp only [runBinds, hd, hds]

theorem runArgs_congrU (stmt : Bool) (fT : TyM) :
    ∀ (args : List Term) (earlier : List Sem) (s : SState),
    (∀ σ, Term.anyAtomList (· == .abs σ) args = true → AgreeU K bnd ρ σ) →
    runArgs K ρ φ stmt fT earlier args s = runArgs (KU K bnd) ρ φ stmt fT earlier args s
  | [], _, _, _ => by simp only [runArgs]
  | a :: as, earlier, s, ha => by
    simp only [runArgs]
    apply SM.bind_congr (SM.stmtIf_congr (runT_congrU false a _ s (fun σ h => ha σ (by simp [Term.anyAtomList, h]))))
    intro r s₁ _
    apply SM.bind_congr (runArgs_congrU stmt fT as _ s₁ (fun σ h => ha σ (by simp [Term.anyAtomList, h])))
    intro _ _ _; rfl

theorem runFields_congrU (stmt : Bool) (d : IndDecl) (c : Nat) :
    ∀ (args : List Term) (i : Nat) (rh : Option Rec) (sol : List (Option Sem)) (earlier : List Sem) (s : SState),
    (∀ σ, Term.anyAtomList (· == .abs σ) args = true → AgreeU K bnd ρ σ) →
    runFields K ρ φ stmt d c i rh sol earlier args s = runFields (KU K bnd) ρ φ stmt d c i rh sol earlier args s
  | [], _, _, _, _, _, _ => by simp only [runFields]
  | a :: as, i, rh, sol, earlier, s, ha => by
    rw [runFields.eq_def, runFields.eq_def]; simp only
    apply SM.bind_congr (SM.stmtIf_congr (runT_congrU false a _ s (fun σ h => ha σ (by simp [Term.anyAtomList, h]))))
    intro r s₁ _
    refine SM.ite_fail_congr (fun _ => ?_)
    apply SM.bind_congr (runFields_congrU stmt d c as _ _ _ _ s₁ (fun σ h => ha σ (by simp [Term.anyAtomList, h])))
    intro _ _ _; rfl

theorem runParams_congrU (d : IndDecl) :
    ∀ (args : List Term) (i : Nat) (earlier : List Sem) (s : SState),
    (∀ σ, Term.anyAtomList (· == .abs σ) args = true → AgreeU K bnd ρ σ) →
    runParams K ρ φ d i earlier args s = runParams (KU K bnd) ρ φ d i earlier args s
  | [], _, _, _, _ => by simp only [runParams]
  | a :: as, i, earlier, s, ha => by
    simp only [runParams]
    apply SM.bind_congr (SM.onCopy_congr (runT_congrU false a _ s (fun σ h => ha σ (by simp [Term.anyAtomList, h]))))
    intro r s₁ h1
    have e := SM.onCopy_state h1
    subst e
    apply SM.bind_congr (runParams_congrU d as _ _ _ (fun σ h => ha σ (by simp [Term.anyAtomList, h])))
    intro _ _ _; rfl

theorem runArm_congrU : ∀ (tl : Bool) (arms : List (Hint × Term)) (hint : TyS) (c : Nat) (s : SState),
    (∀ σ, Term.anyAtomArms (· == .abs σ) arms = true → AgreeU K bnd ρ σ) →
    runArm K ρ φ tl hint c arms s = runArm (KU K bnd) ρ φ tl hint c arms s
  | _, [], _, _, _, _ => by simp only [runArm]
  | tl, (_, t) :: rest, hint, c, s, ha => by
    simp only [runArm]
    split
    · exact runT_congrU tl t hint s (fun σ h => ha σ (by simp [Term.anyAtomArms, h]))
    · exact runArm_congrU tl rest hint (c - 1) s (fun σ h => ha σ (by simp [Term.anyAtomArms, h]))

theorem capsVals_congrU : ∀ (vs : List Value),
    (∀ σ, Value.anyAtomList (· == .abs σ) vs = true → AgreeU K bnd ρ σ) →
    capsVals K ρ φ vs = capsVals (KU K bnd) ρ φ vs
  | [], _ => by simp only [capsVals]
  | v :: vs, hv => by
    simp only [capsVals]
    rw [meanV_congrU v _ (fun σ h => hv σ (by simp [Value.anyAtomList, h])),
      capsVals_congrU vs (fun σ h => hv σ (by simp [Value.anyAtomList, h]))]

theorem capsTys_congrU : ∀ (rd : List (DeclInfo × Value)),
    (∀ σ, Value.anyAtomRd (· == .abs σ) rd = true → AgreeU K bnd ρ σ) →
    capsTys K ρ φ rd = capsTys (KU K bnd) ρ φ rd
  | [], _ => by simp only [capsTys]
  | (d, T) :: rest, hv => by
    simp only [capsTys]
    rw [meanV_congrU T _ (fun σ h => hv σ (by simp [Value.anyAtomRd, h])),
      capsTys_congrU rest (fun σ h => hv σ (by simp [Value.anyAtomRd, h]))]

theorem meanFields_congrU (d : IndDecl) (r : Rec) (c : Nat) :
    ∀ (vs : List Value) (i : Nat) (earlier : List Sem),
    (∀ σ, Value.anyAtomList (· == .abs σ) vs = true → AgreeU K bnd ρ σ) →
    meanFields K ρ φ d r c i earlier vs = meanFields (KU K bnd) ρ φ d r c i earlier vs
  | [], _, _, _ => by simp only [meanFields]
  | v :: vs, i, earlier, hv => by
    simp only [meanFields]
    rw [meanV_congrU v _ (fun σ h => hv σ (by simp [Value.anyAtomList, h])),
      meanFields_congrU d r c vs _ _ (fun σ h => hv σ (by simp [Value.anyAtomList, h]))]

theorem meanParams_congrU (d : IndDecl) :
    ∀ (vs : List Value) (i : Nat) (earlier : List Sem),
    (∀ σ, Value.anyAtomList (· == .abs σ) vs = true → AgreeU K bnd ρ σ) →
    meanParams K ρ φ d i earlier vs = meanParams (KU K bnd) ρ φ d i earlier vs
  | [], _, _, _ => by simp only [meanParams]
  | v :: vs, i, earlier, hv => by
    simp only [meanParams]
    rw [meanV_congrU v _ (fun σ h => hv σ (by simp [Value.anyAtomList, h])),
      meanParams_congrU d vs _ _ (fun σ h => hv σ (by simp [Value.anyAtomList, h]))]

end

end

/-! ## The run, the meaning and the code meaning ignore the boundary (`_uc`: `KU K u` against `K`) -/

section
variable (K : RunCtx) (u : Option Nat)

theorem runT_uc : runT (KU K u) = runT K := by
  funext ρ φ tl hint t s; exact (runT_congrU K u ρ φ tl t hint s fun _ _ => ⟨rfl, rfl⟩).symm

theorem meanV_uc : meanV (KU K u) = meanV K := by
  funext ρ φ hint v; exact (meanV_congrU K u ρ φ v hint fun _ _ => ⟨rfl, rfl⟩).symm

theorem capsVals_uc : capsVals (KU K u) = capsVals K := by
  funext ρ φ vs; exact (capsVals_congrU K u ρ φ vs fun _ _ => ⟨rfl, rfl⟩).symm

theorem capsTys_uc : capsTys (KU K u) = capsTys K := by
  funext ρ φ rd; exact (capsTys_congrU K u ρ φ rd fun _ _ => ⟨rfl, rfl⟩).symm

theorem runBinds_uc : runBinds (KU K u) = runBinds K := by
  funext ρ φ s dcs pre rs ds; exact (runBinds_congrU K u ρ φ s dcs ds pre rs fun _ _ => ⟨rfl, rfl⟩).symm

theorem run_uc : run (KU K u) = run K := by
  funext ρ φ hint t s; exact congrFun (congrFun (congrFun (congrFun (congrFun (congrFun (runT_uc K u) ρ) φ) false) hint) t) s

theorem bindsOf_uc : bindsOf (KU K u) = bindsOf K := by
  funext ρ φ s ds; unfold bindsOf; rw [runBinds_uc]

theorem codOf_uc : codOf (KU K u) = codOf K := by
  funext ρ φ s bs rs c; unfold codOf; rw [run_uc]

theorem fixCod_uc : fixCod (KU K u) = fixCod K := by
  funext ρ φ s bs rs c; unfold fixCod; rw [codOf_uc]

/-- **The code meaning ignores the boundary.** -/
theorem codeMeaning_uc : codeMeaning (KU K u) = codeMeaning K := by
  unfold codeMeaning
  rw [meanV_uc, capsVals_uc, capsTys_uc, bindsOf_uc, fixCod_uc]

theorem M_uc : (KU K u).M = K.M := codeMeaning_uc K u

theorem runDoms_uc : runDoms (KU K u) = runDoms K := by
  funext ρ φ s ds; unfold runDoms; rw [bindsOf_uc]

theorem fixBodyWith_uc : fixBodyWith (KU K u) = fixBodyWith K := by
  funext ρ φ fb s ps out start body sb args
  exact (fixBodyWith_congrU K u ρ φ (fun hint s₂ => (runT_congrU K u ρ φ true body hint s₂ fun _ _ => ⟨rfl, rfl⟩))
    s ps out start sb args).symm

theorem fixG_uc : fixG (KU K u) = fixG K := by
  funext ρ φ fb l s ps out piT start dec body
  exact (fixG_congrU K u ρ φ (fun hint s₂ => (runT_congrU K u ρ φ true body hint s₂ fun _ _ => ⟨rfl, rfl⟩))
    l s ps out piT start dec).symm

end

end Ochr.Meaning
