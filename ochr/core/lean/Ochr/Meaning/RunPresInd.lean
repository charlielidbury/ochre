import Ochr.Meaning.BlockPop

/-!
# Part (P) of the locality induction: the run keeps the invariant

`run_rinv`: a successful run from a state with `RInv L` ends in one, its result's label is live or
unread (`LoU`), the frames keep their bindings, only gaining temporaries (`EnvLe`, so an
assignment's target is still a position after its right-hand side runs), and every temporary
ordered at a bound below the counter stays so (`OrdKeep`, for a closure's cells: `RunOrd.lean`). By induction on the
term, mutually with the arms, the fields, the arguments and a primitive's arguments; each clause
composes the primitives' lemmas of `RunPres.lean` and `RunEnv.lean`. A statement position
(`SM.onCopy`) leaves the state as it was. The globals carry no label (`hK`).
-/

namespace Ochr.Meaning

open SState

section
variable (K : RunCtx) (ρ : Assignment) (φ : Future) (L : Nat → Prop)

/-- A statement position (`onCopy`) leaves the state as it was. -/
theorem SM.onCopy_state {α : Type 3} {x : SM α} {s s' : SState} {a : α} (h : SM.onCopy x s = some (a, s')) :
    s' = s := by
  unfold SM.onCopy at h
  cases hx : x s with
  | none => rw [hx] at h; cases h
  | some p => rw [hx] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h; exact h.2.symm

theorem run_val_eq (hint : TyS) (v : Value) (s : SState) {tl : Bool} (hv : K.curVal v = false := by rfl) :
    ∃ T : TyS, runT K ρ φ tl hint (.val v) s = strictVal K.dm.read v (meanV K ρ φ hint v, T) s ∧ T.label = none := by
  rw [runT]
  simp only [hv, Bool.false_eq_true, if_false]
  cases v <;> exact ⟨_, rfl, rfl⟩

/-- A strict `.val`'s run: the value and the state unchanged, or a failure. -/
theorem strictVal_some {R : DataRead} {v : Value} {x r : Res} {s s' : SState} (h : strictVal R v x s = some (r, s')) :
    r = x ∧ s' = s := by
  cases v
  case ind =>
    unfold strictVal SM.strictS at h
    simp only [pure] at h
    split at h
    · cases h
    · split at h
      · cases h; exact ⟨rfl, rfl⟩
      · cases h
  case clo =>
    simp only [strictVal] at h
    by_cases he : x.1 = Sem.err
    · rw [if_pos he] at h; cases h
    · rw [if_neg he] at h; cases h; exact ⟨rfl, rfl⟩
  case sealed =>
    simp only [strictVal] at h
    by_cases he : x.1 = Sem.err
    · rw [if_pos he] at h; cases h
    · rw [if_neg he] at h; split at h
      · cases h; exact ⟨rfl, rfl⟩
      · cases h
  all_goals
    simp only [strictVal, pure] at h
    try (split at h; rotate_left; cases h)
    cases h; exact ⟨rfl, rfl⟩

/-- An inductive's parameters are statements: the state is unchanged. -/
theorem runParams_state (d : IndDecl) : ∀ (args : List Term) (i : Nat) (earlier : List Sem) (s s' : SState)
    (ps : List Sem), runParams K ρ φ d i earlier args s = some (ps, s') → s' = s
  | [], i, earlier, s, s', ps, h => by
    simp only [runParams] at h
    have := SM.pure_some h
    simp only [Prod.mk.injEq] at this
    exact this.2
  | a :: as, i, earlier, s, s', ps, h => by
    simp only [runParams] at h
    obtain ⟨x, s₁, h1, h2⟩ := SM.bind_some h
    have e1 := SM.onCopy_state h1
    subst e1
    obtain ⟨y, s₂, h3, h4⟩ := SM.bind_some h2
    have e2 := runParams_state d as _ _ _ _ _ h3
    subst e2
    have := SM.pure_some h4
    simp only [Prod.mk.injEq] at this
    exact this.2

theorem SM.onCopy_result {α : Type 3} {x : SM α} {s s' : SState} {a : α} (h : SM.onCopy x s = some (a, s')) :
    ∃ s₁, x s = some (a, s₁) := by
  unfold SM.onCopy at h
  cases hx : x s with
  | none => rw [hx] at h; cases h
  | some p => rw [hx] at h; simp only [Option.map_some, Option.some.injEq, Prod.mk.injEq] at h
              exact ⟨p.2, by rw [← h.1]⟩

theorem rinv_ret {s s₁ : SState} (hi : RInv L s₁) (he : EnvLe s s₁) (ho : OrdKeep L s s₁) {r : Res}
    (hl : r.2.label = none) : RInv L s₁ ∧ LoU s₁ r.2.label ∧ EnvLe s s₁ ∧ OrdKeep L s s₁ :=
  ⟨hi, (fun l h' => by rw [hl] at h'; cases h'), he, ho⟩

/-- The [Drop] of a discarded value keeps the invariant, the environment's order and the
temporaries' order. -/
theorem discardEnd_props {s : SState} (hi : RInv L s) (R : TyS) :
    RInv L (discardEnd R s) ∧ EnvLe s (discardEnd R s) ∧ OrdKeep L s (discardEnd R s) := by
  unfold discardEnd
  split
  · exact ⟨endLabel_rinv hi _, envLe_endLabel _ _, ordKeep_endLabel hi.2.1 _⟩
  · exact ⟨hi, EnvLe.refl _, OrdKeep.refl _⟩

theorem SM.modify_some {f : SState → SState} {s : SState} {r : PUnit × SState} (h : SM.modify f s = some r) :
    r.2 = f s := by
  cases h; rfl

theorem rinv_pure {s : SState} (hi : RInv L s) {r : Res} (hl : r.2.label = none) :
    RInv L s ∧ LoU s r.2.label ∧ EnvLe s s ∧ OrdKeep L s s :=
  rinv_ret L hi (EnvLe.refl s) (OrdKeep.refl s) hl

theorem SM.strictS_some {R : DataRead} {x : SM Res} {s s' : SState} {r : Res}
    (h : SM.strictS R x s = some (r, s')) : x s = some (r, s') ∧ r.1 ∈ₛ[R] r.2.m := by
  unfold SM.strictS at h
  cases hx : x s with
  | none => rw [hx] at h; cases h
  | some p =>
    rw [hx] at h
    obtain ⟨r0, s0⟩ := p
    simp only at h
    by_cases hm : r0.1 ∈ₛ[R] r0.2.m
    · rw [if_pos hm] at h; cases h; exact ⟨rfl, hm⟩
    · rw [if_neg hm] at h; cases h

theorem ite_none_some {α : Type _} {p : Prop} [Decidable p] {a : Option α} {b : α}
    (h : (if p then a else none) = some b) : p ∧ a = some b := by
  by_cases hp : p
  · rw [if_pos hp] at h; exact ⟨hp, h⟩
  · rw [if_neg hp] at h; cases h

theorem foldr_premises_label : ∀ (xs : List Term) {s s₁ : SState} {r : Res},
    (xs.foldr (fun t k => runT K ρ φ false (.plain TyM.err) t >>= fun _ => k)
      (pure (.proof, .plain (TyM.prop True)))) s = some (r, s₁) → r.2.label = none
  | [], _, _, _, h => by obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SM.pure_some h); rfl
  | _ :: ts, _, _, _, h => by
    obtain ⟨_, s₂, -, h2⟩ := SM.bind_some h
    exact foldr_premises_label ts h2

/-- The four equality rules' run (premises on a copy, `⋆` at `prop True`): the state unchanged, the
result label-free. -/
theorem premises_some (xs : List Term) {s s' : SState} {r : Res}
    (h : (SM.onCopy (xs.foldr (fun t k => runT K ρ φ false (.plain TyM.err) t >>= fun _ => k)
      (pure (.proof, .plain (TyM.prop True))))) s = some (r, s')) : s' = s ∧ r.2.label = none := by
  refine ⟨SM.onCopy_state h, ?_⟩
  obtain ⟨s₁, h1⟩ := SM.onCopy_result h
  exact foldr_premises_label K ρ φ xs h1

/-- A primitive's run: a proof (no state change, no label), one of its arguments' runs (`J`,
`clone`/`peek` of a non-place, `inplace`, `split f in u` at the form's tail flag: docs/31 D175), or a copying read. -/
theorem run_prim_cases (K : RunCtx) (ρ : Assignment) (φ : Future) {tl : Bool} {hint : TyS} {n : String} {args : List Term}
    {s s' : SState} {r : Res} (h : runT K ρ φ tl hint (.prim n args) s = some (r, s')) :
    (s' = s ∧ r.2.label = none) ∨
    (∃ t tl', t ∈ args ∧ runT K ρ φ tl' hint t s = some (r, s')) ∨
    (∃ p, readPlace K φ p true s = some (r, s')) ∨
    -- `J`: its transported term's block's call (D184; the block's own facts are owed, `BLOCK-HANDOFF.md`)
    (∃ A a b P h t, n = "J" ∧ args = [A, a, b, P, h, t]) := by
  have prem : ∀ (xs : List Term), (SM.onCopy (xs.foldr (fun t k => runT K ρ φ false (.plain TyM.err) t >>= fun _ => k)
      (pure (.proof, .plain (TyM.prop True))))) s = some (r, s') → s' = s ∧ r.2.label = none :=
    fun xs h => premises_some K ρ φ xs h
  by_cases e1 : ∃ h, n = "symm" ∧ args = [h]
  · obtain ⟨h0, rfl, rfl⟩ := e1; rw [runT] at h; exact .inl (prem [h0] h)
  by_cases e2 : ∃ h k, n = "trans" ∧ args = [h, k]
  · obtain ⟨h0, k0, rfl, rfl⟩ := e2; rw [runT] at h; exact .inl (prem [h0, k0] h)
  by_cases e3 : ∃ h u, n = "rewrite" ∧ args = [h, u]
  · obtain ⟨h0, u0, rfl, rfl⟩ := e3; rw [runT] at h; exact .inl (prem [h0, u0] h)
  by_cases e4 : ∃ h u, n = "rewriteR" ∧ args = [h, u]
  · obtain ⟨h0, u0, rfl, rfl⟩ := e4; rw [runT] at h; exact .inl (prem [h0, u0] h)
  have fail : ∀ (hJ : ∀ (A a b P h t : Term), n = "J" → args = [A, a, b, P, h, t] → False)
      (hc : ∀ u, n = "clone" → args = [u] → False) (hp : ∀ u, n = "peek" → args = [u] → False)
      (hi : ∀ u, n = "inplace" → args = [u] → False) (hs : ∀ f u, n = "split" → args = [.const f, u] → False),
      False := by
    intro hJ hc hp hi hs
    rw [runT] at h
    · cases h
    · exact fun h0 a b => e1 ⟨h0, a, b⟩
    · exact fun h0 k0 a b => e2 ⟨h0, k0, a, b⟩
    · exact fun h0 u0 a b => e3 ⟨h0, u0, a, b⟩
    · exact fun h0 u0 a b => e4 ⟨h0, u0, a, b⟩
    · exact hJ
    · exact hc
    · exact hp
    · exact hi
    · exact hs
  by_cases hsp : ∃ f u, n = "split" ∧ args = [.const f, u]
  · obtain ⟨f, u, rfl, rfl⟩ := hsp
    rw [runT] at h
    rcases SM.erasedIf_some h with h | ⟨rfl, hl⟩
    · exact .inr (.inl ⟨u, tl, by simp, h⟩)
    · exact .inl ⟨rfl, hl⟩
  by_cases hJ : ∃ A a b P h t, n = "J" ∧ args = [A, a, b, P, h, t]
  · obtain ⟨A, a, b, P, h', t, rfl, rfl⟩ := hJ
    rw [runT] at h
    rcases SM.erasedIf_some h with h | ⟨rfl, hl⟩
    · exact .inr (.inr (.inr ⟨A, a, b, P, h', t, rfl, rfl⟩))
    · exact .inl ⟨rfl, hl⟩
  by_cases hc : ∃ u, (n = "clone" ∨ n = "peek" ∨ n = "inplace") ∧ args = [u]
  · obtain ⟨u, hn, rfl⟩ := hc
    have key : ∀ b : Bool × Bool, SM.erasedIf b (SM.headOf u (fun p => SM.guarded (ContentOk K φ p) (readPlace K φ p true)) (run K ρ φ hint u)) s = some (r, s') →
        (s' = s ∧ r.2.label = none) ∨ (∃ t tl', t ∈ [u] ∧ runT K ρ φ tl' hint t s = some (r, s')) ∨
        (∃ p, readPlace K φ p true s = some (r, s')) := by
      intro b h
      rcases SM.erasedIf_some h with h | ⟨rfl, hl⟩
      · rcases SM.headOf_some h with ⟨p, h⟩ | h
        · exact .inr (.inr ⟨p, (SM.guarded_some h).2⟩)
        · exact .inr (.inl ⟨u, false, by simp, h⟩)
      · exact .inl ⟨rfl, hl⟩
    have key' : ∀ b : Bool × Bool, SM.erasedIf b (SM.headOf u (fun p => SM.guarded (ContentOk K φ p) (readPlace K φ p true)) (run K ρ φ hint u)) s = some (r, s') →
        (s' = s ∧ r.2.label = none) ∨ (∃ t tl', t ∈ [u] ∧ runT K ρ φ tl' hint t s = some (r, s')) ∨
        (∃ p, readPlace K φ p true s = some (r, s')) ∨
        (∃ A a b P h t, n = "J" ∧ [u] = [A, a, b, P, h, t]) :=
      fun b h => (key b h).imp_right (Or.imp_right Or.inl)
    rcases hn with rfl | rfl | rfl <;> (rw [runT] at h; exact key' _ h)
  exfalso
  exact fail (fun A a b P h t e1 e2 => hJ ⟨A, a, b, P, h, t, e1, e2⟩)
    (fun u e1 e2 => hc ⟨u, .inl e1, e2⟩) (fun u e1 e2 => hc ⟨u, .inr (.inl e1), e2⟩)
    (fun u e1 e2 => hc ⟨u, .inr (.inr e1), e2⟩) (fun f u e1 e2 => hsp ⟨f, u, e1, e2⟩)

/-- The position a `let`'s drop removes is the same after a pointwise change of the values. -/
theorem dropped_mapVals (s : SState) (g : Pos → SVal → SVal) : (s.mapVals g).dropped = s.dropped := by
  unfold dropped
  simp only [SState.mapVals, topIdx, List.length_map, List.length_zipIdx, List.getLast?_eq_getElem?,
    List.getElem?_map, List.getElem?_zipIdx]
  cases s.env[s.env.length - 1]? <;> simp [SState.topIdx]

theorem dropped_endLabel (s : SState) (l : Nat) : (s.endLabel l).dropped = s.dropped := by
  cases e : s.holderOf l with
  | none => rw [endLabel_of_none e]
  | some r => rw [endLabel_eq e]; unfold endAt; rw [dropped_mapVals]; rfl

/-- **The `let`'s drop**: the borrow the binding holds now ends, then the binding is forgotten;
the invariant is kept and the body's result label stays live or unread. -/
theorem dropped_foldl_endLabel : ∀ (ls : List Nat) (s : SState), (ls.foldl endLabel s).dropped = s.dropped
  | [], _ => rfl
  | l :: ls, s => by rw [List.foldl_cons, dropped_foldl_endLabel ls, dropped_endLabel]

theorem dropped_access (s : SState) (p : Pos) (hit : List Step → Bool) : (s.access p hit).dropped = s.dropped := by
  rw [access_eq, foldl_range_iterR]
  generalize s.liveLabels.length = k
  induction k with
  | zero => rfl
  | succ k ih => exact (dropped_foldl_endLabel _ _).trans ih

/-- The D65 ends at a `let`'s drop keep the invariant, results' labels live or unread, the
temporaries' order and the frames; they end only (the position dropped and the holders stay). -/
theorem letLenders_props {s : SState} (hi : RInv L s) :
    RInv L (letLenders s) ∧ (∀ lab, LoU s lab → LoU (letLenders s) lab) ∧ OrdKeep L s (letLenders s) ∧
      EnvLe s (letLenders s) ∧ (letLenders s).dropped = s.dropped ∧
      ∀ p x, (letLenders s).shape p = some x → s.shape p = some x := by
  unfold letLenders
  split
  · exact ⟨access_rinv hi _ _, fun lab hy y hl => lou_access L hi (hy y hl) _ _, ordKeep_access hi _ _,
      envLe_access _ _ _, dropped_access _ _ _, fun p x h => (SState.shapeSub_access s _ _).1 p x h⟩
  · exact ⟨hi, fun _ h => h, OrdKeep.refl s, EnvLe.refl s, rfl, fun _ _ h => h⟩

theorem letDrop_rinv {s : SState} (hi : RInv L s) {lab : Option Nat} (hy : LoU s lab) (held : Option Nat)
    (hheld : held = match s.dropped with | some r => s.shape r | none => none) :
    RInv L (match held with | some l => s.endLabel l | none => letLenders s).dropLast ∧
    LoU (match held with | some l => s.endLabel l | none => letLenders s).dropLast lab ∧
    OrdKeep L s (match held with | some l => s.endLabel l | none => letLenders s).dropLast := by
  have hind : ∀ r x, (match held with | some l => s.endLabel l | none => letLenders s).dropped = some r →
      (match held with | some l => s.endLabel l | none => letLenders s).shape r = some x →
      ∀ p, Indep x ((match held with | some l => s.endLabel l | none => letLenders s).valAt p) := by
    intro r x hr hx
    cases held with
    | none =>
      simp only at hr hx ⊢
      rw [(letLenders_props L hi).2.2.2.2.1] at hr
      rw [hr] at hheld; simp only at hheld
      rw [(letLenders_props L hi).2.2.2.2.2 r x hx] at hheld; cases hheld
    | some l =>
      simp only at hr hx ⊢
      rw [dropped_endLabel] at hr
      rw [hr] at hheld; simp only at hheld
      have hrpos : r ∈ s.positions := (hi.2.2 r l hheld.symm).1
      obtain ⟨r', hr'⟩ := holderOf_of_live (live_of_shape hrpos hheld.symm)
      obtain ⟨hr'pos, hr'shape⟩ := holderOf_spec hr'
      rw [endLabel_eq hr'] at hx ⊢
      rw [endAt_shape] at hx
      simp only at hx
      split at hx
      · cases hx
      · rw [← hheld] at hx; cases hx
        exact endAt_indep hi.2.1 hr'pos hr'shape
  have hi₄ : RInv L (match held with | some l => s.endLabel l | none => letLenders s) := by
    cases held with
    | none => exact (letLenders_props L hi).1
    | some l => exact endLabel_rinv hi l
  have hy₄ : LoU (match held with | some l => s.endLabel l | none => letLenders s) lab := by
    intro y hl
    cases held with
    | none => exact (letLenders_props L hi).2.1 lab hy y hl
    | some l => exact lou_endLabel L hi.2.1 (hy y hl) l
  have ho₄ : OrdKeep L s (match held with | some l => s.endLabel l | none => letLenders s) ∧
      EnvLe s (match held with | some l => s.endLabel l | none => letLenders s) := by
    cases held with
    | none => exact ⟨(letLenders_props L hi).2.2.1, (letLenders_props L hi).2.2.2.1⟩
    | some l => exact ⟨ordKeep_endLabel hi.2.1 l, envLe_endLabel s l⟩
  exact ⟨dropLast_rinv hi₄ hind, fun y hl => lou_dropLast (hy₄ y hl) hind,
    ho₄.1.trans ho₄.2 (ordKeep_dropLast hind)⟩

/-- **An assignment's hold**: the borrow written at a root makes the place its holder (the label
taken from its old holder). The place's meaning is constant, any label it held is read by no one,
and the label is live or read by no one. -/
theorem hold_rinv {s : SState} (hi : RInv L s) (pos : Pos) (hpos : pos ∈ s.positions)
    (hc : ∀ ψ ψ', s.valAt pos ψ = s.valAt pos ψ') {l : Nat} (hl : LoU1 s l)
    (hold : ∀ x, s.shape pos = some x → ∀ q, Indep x (s.valAt q)) :
    RInv L { s.takeLabel l with shape := fun q => if q = pos then some l else (s.takeLabel l).shape q } := by
  obtain ⟨h1, h2, hsa⟩ := hi
  generalize hF : ({ s.takeLabel l with shape := fun q => if q = pos then some l else (s.takeLabel l).shape q }
    : SState) = F
  have hposF : F.positions = s.positions := by rw [← hF, ← takeLabel_positions s l]; rfl
  have hvalF : ∀ q, F.valAt q = s.valAt q ∨ F.valAt q = fun _ => .moved := by
    intro q; rw [← hF]; exact takeLabel_valAt s l q
  have hshF : ∀ q, F.shape q = if q = pos then some l else (s.takeLabel l).shape q := by
    intro q; rw [← hF]
  have hnlF : F.nextLoan = s.nextLoan := by rw [← hF]; exact (shapeSub_takeLabel s l).2
  have hlF : F.Live l := (live_iff F l).mpr ⟨pos, by rw [hposF]; exact hpos, by rw [hshF]; simp⟩
  have hliveF_rev : ∀ y, F.Live y → s.Live y ∨ y = l := by
    intro y hy
    obtain ⟨q, hq, hs⟩ := (live_iff F y).mp hy
    rw [hshF] at hs
    split at hs
    · cases hs; exact .inr rfl
    · exact .inl (live_of_shape (by rw [← hposF]; exact hq) (takeLabel_shape_some hs))
  have hliveF : ∀ y, s.Live y → (∀ x, s.shape pos = some x → y ≠ x) → F.Live y := by
    intro y hy hX
    by_cases hyl : y = l
    · rw [hyl]; exact hlF
    obtain ⟨q, hq, hs⟩ := (live_iff _ y).mp (takeLabel_live hy hyl)
    by_cases hqp : q = pos
    · subst hqp; exact absurd rfl (hX y (takeLabel_shape_some hs))
    · refine (live_iff F y).mpr ⟨q, by rw [hposF, ← takeLabel_positions s l]; exact hq, ?_⟩
      rw [hshF, if_neg hqp]; exact hs
  -- the label the place held, and `l` if not live, are read by no one: a reading of them is dropped
  have hremX : ∀ q (S : Nat → Prop), FT S (s.valAt q) →
      FT (fun y => S y ∧ ∀ x, s.shape pos = some x → y ≠ x) (s.valAt q) := by
    intro q S hf
    cases hX : s.shape pos with
    | none => exact hf.mono fun y hy => ⟨hy, fun x hx => by cases hx⟩
    | some x =>
      exact (hf.remove (hold x hX q)).mono fun y ⟨hy, hne⟩ =>
        ⟨hy, fun x' hx' => by cases hx'; exact hne⟩
  have hremL : ∀ q (S : Nat → Prop), FT S (s.valAt q) → FT (fun y => S y ∧ (¬ s.Live l → y ≠ l)) (s.valAt q) := by
    intro q S hf
    by_cases hL : s.Live l
    · exact hf.mono fun y hy => ⟨hy, fun h => absurd hL h⟩
    · exact (hf.remove ((hl.1.resolve_left hL) q)).mono fun y ⟨hy, hne⟩ => ⟨hy, fun _ => hne⟩
  refine ⟨fun q => ?_, fun r x hr hs => ?_, fun q x hq => ?_⟩
  · rcases hvalF q with e | e
    · rw [e]
      exact (hremX q _ (h1 q)).mono fun y ⟨hy, hX⟩ => hy.imp_right fun h => hliveF y h hX
    · rw [e]; exact FT.const _ _
  · rw [hshF] at hs
    rw [hposF] at hr
    split at hs
    · rename_i hrp
      subst hrp
      rcases hvalF r with e | e
      · rw [e]; exact fun ψ ψ' _ => hc ψ ψ'
      · rw [e]; exact FT.const _ _
    · rename_i hrp
      rcases hvalF r with e | e
      · rw [e]
        exact (hremL r _ (hremX r _ (h2 r x hr (takeLabel_shape_some hs)))).mono fun y ⟨⟨hy, hX⟩, hL⟩ => by
          rcases hy with ⟨hLy, hn⟩ | ⟨hy, hxy⟩
          · by_cases hF' : F.Live y
            · rcases hliveF_rev y hF' with h' | h'
              · exact absurd h' hn
              · subst h'; exact absurd rfl (hL hn)
            · exact .inl ⟨hLy, hF'⟩
          · exact .inr ⟨hliveF y hy hX, hxy⟩
      · rw [e]; exact FT.const _ _
  · rw [hshF] at hq
    rw [hposF, hnlF]
    split at hq
    · rename_i hqp
      cases hq; exact ⟨by rw [hqp]; exact hpos, hl.2⟩
    · obtain ⟨hq1, hq2⟩ := takeLabel_shapeAt hsa l q x hq
      rw [takeLabel_positions] at hq1
      exact ⟨hq1, by rw [← (shapeSub_takeLabel s l).2]; exact hq2⟩

/-- Forming a closure moves its non-copy captures: a fold of writes of the constant `moved`. -/
theorem fixMoves_rinv (g : SState → Nat → SState)
    (hg : ∀ s i, g s i = s ∨ ∃ pos, g s i = s.setAt pos fun _ => .moved) :
    ∀ (vs : List Nat) {s : SState}, RInv L s → RInv L (vs.foldl g s)
  | [], _, hi => hi
  | v :: vs, s, hi => by
    simp only [List.foldl_cons]
    apply fixMoves_rinv g hg vs
    rcases hg s v with e | ⟨pos, e⟩
    · rw [e]; exact hi
    · rw [e]; exact setAt_rinv hi pos _ (FT.const _ _) (fun _ _ => FT.const _ _)

/-- Forming a closure accesses each capture and moves the non-copy ones: a fold of accesses, each
maybe followed by a write of the constant `moved` at the accessed position. -/
theorem capMoves_props (g : SState → Nat → SState)
    (hg : ∀ s i, g s i = s ∨ ∃ pos, g s i = s.access pos (dataHit []) ∨
      g s i = (s.access pos (dataHit [])).setAt pos fun _ => .moved) :
    ∀ (vs : List Nat) {s : SState}, RInv L s →
      RInv L (vs.foldl g s) ∧ EnvLe s (vs.foldl g s) ∧ OrdKeep L s (vs.foldl g s)
  | [], s, hi => ⟨hi, EnvLe.refl _, OrdKeep.refl _⟩
  | v :: vs, s, hi => by
    simp only [List.foldl_cons]
    have h1 : RInv L (g s v) ∧ EnvLe s (g s v) ∧ OrdKeep L s (g s v) := by
      rcases hg s v with e | ⟨pos, e | e⟩ <;> rw [e]
      · exact ⟨hi, EnvLe.refl _, OrdKeep.refl _⟩
      · exact ⟨access_rinv hi pos _, envLe_access _ _ _, ordKeep_access hi pos _⟩
      · have ha := access_rinv hi pos (dataHit [])
        exact ⟨setAt_rinv ha pos _ (FT.const _ _) (fun _ _ => FT.const _ _),
          (envLe_access _ _ _).trans (envLe_setAt _ _ _),
          (ordKeep_access hi pos _).trans (envLe_access _ _ _) (ordKeep_setAt_const pos _)⟩
    obtain ⟨hi₁, e₁, o₁⟩ := h1
    obtain ⟨hi₂, e₂, o₂⟩ := capMoves_props g hg vs hi₁
    exact ⟨hi₂, e₁.trans e₂, o₁.trans e₁ o₂⟩

/-- **An assignment's middle**: the borrow the target root held ends (at a root), then the content
is written. The target stays a position; at a root, its meaning is then the constant written, and
a label it still records (another holder was found first) is read by no one. -/
theorem assign_mid {s₂ s₄ : SState} (hi₂ : RInv L s₂) {pos : Pos} (hpos₂ : pos ∈ s₂.positions)
    (hp : IsTop s₂ pos) {lab : Option Nat} (hy₂ : LoU s₂ lab) {steps : List Step} {v : Sem}
    (h3 : setContent K φ pos steps v (if steps.isEmpty = true then
        (match s₂.shape pos with | some l => s₂.endLabel l | none => s₂) else s₂) = some (⟨⟩, s₄)) :
    RInv L s₄ ∧ EnvLe s₂ s₄ ∧ OrdKeep L s₂ s₄ ∧ pos ∈ s₄.positions ∧ LoU s₄ lab ∧
      (steps = [] → (∀ ψ ψ', s₄.valAt pos ψ = s₄.valAt pos ψ') ∧
        ∀ x, s₄.shape pos = some x → ∀ q, Indep x (s₄.valAt q)) := by
  have gen : ∀ s₃ : SState, RInv L s₃ → EnvLe s₂ s₃ → OrdKeep L s₂ s₃ → pos ∈ s₃.positions → LoU s₃ lab →
      setContent K φ pos steps v s₃ = some (⟨⟩, s₄) →
      RInv L s₄ ∧ EnvLe s₂ s₄ ∧ OrdKeep L s₂ s₄ ∧ pos ∈ s₄.positions ∧ LoU s₄ lab ∧ s₄.shape = s₃.shape ∧
        (∀ q, q ≠ pos → s₄.valAt q = s₃.valAt q) ∧ (steps = [] → ∀ ψ, s₄.valAt pos ψ = v) := by
    intro s₃ hi₃ e₃ o₃ hpos₃ hy₃ h3
    obtain ⟨hi₄, hsh, hps⟩ := setContent_rinv K φ L h3 hi₃
    have e := setContent_eq K φ h3
    refine ⟨hi₄, e₃.trans (setContent_envLe K φ h3), o₃.trans e₃ (setContent_ordKeep K φ (hp.envLe e₃).notCell h3),
      by rw [hps]; exact hpos₃, fun y hy => ?_, hsh,
      fun q hq => by rw [e]; exact valAt_setAt_ne _ _ _ _ (fun e' => hq e'.symm), fun hnil ψ => ?_⟩
    · rw [e]
      exact lou_setAt (hy₃ y hy) pos _ fun hu ψ c => by
        show (Sem.updAt K.dm K.Γ (s₃.tyAt pos) (fun _ => v) steps (s₃.valAt pos (ψ.upd y c))).getD .err
          = (Sem.updAt K.dm K.Γ (s₃.tyAt pos) (fun _ => v) steps (s₃.valAt pos ψ)).getD .err
        rw [hu pos ψ c]
    · subst hnil
      rw [e, valAt_setAt_self _ _ _ hpos₃]; rfl
  by_cases hst : steps.isEmpty = true
  · rw [if_pos hst] at h3
    cases hsh : s₂.shape pos with
    | none =>
      rw [hsh] at h3
      dsimp only at h3
      obtain ⟨hi₄, e₄, o₄, hpos₄, hy₄, hsh₄, _, hc₄⟩ := gen s₂ hi₂ (EnvLe.refl _) (OrdKeep.refl _) hpos₂ hy₂ h3
      refine ⟨hi₄, e₄, o₄, hpos₄, hy₄, fun hn => ⟨fun ψ ψ' => by rw [hc₄ hn, hc₄ hn], fun x hx => ?_⟩⟩
      rw [hsh₄, hsh] at hx; cases hx
    | some l₀ =>
      rw [hsh] at h3
      dsimp only at h3
      obtain ⟨r', hr'⟩ := holderOf_of_live (live_of_shape hpos₂ hsh)
      obtain ⟨hr'pos, hr'sh⟩ := holderOf_spec hr'
      obtain ⟨hi₄, e₄, o₄, hpos₄, hy₄, hsh₄, hval₄, hc₄⟩ := gen (s₂.endLabel l₀) (endLabel_rinv hi₂ l₀)
        (envLe_endLabel _ _) (ordKeep_endLabel hi₂.2.1 l₀) (by rw [endLabel_positions]; exact hpos₂)
        (fun y hy => lou_endLabel L hi₂.2.1 (hy₂ y hy) l₀) h3
      refine ⟨hi₄, e₄, o₄, hpos₄, hy₄, fun hn => ⟨fun ψ ψ' => by rw [hc₄ hn, hc₄ hn], fun x hx q => ?_⟩⟩
      rw [hsh₄, endLabel_eq hr', endAt_shape] at hx
      simp only at hx
      split at hx
      · cases hx
      · rw [hsh] at hx; cases hx
        by_cases hq : q = pos
        · rw [hq]; intro ψ c; rw [hc₄ hn, hc₄ hn]
        · rw [hval₄ q hq, endLabel_eq hr']; exact endAt_indep hi₂.2.1 hr'pos hr'sh q
  · rw [if_neg hst] at h3
    obtain ⟨hi₄, e₄, o₄, hpos₄, hy₄, -, -, -⟩ := gen s₂ hi₂ (EnvLe.refl _) (OrdKeep.refl _) hpos₂ hy₂ h3
    exact ⟨hi₄, e₄, o₄, hpos₄, hy₄, fun hn => absurd (by rw [hn]; rfl) hst⟩

/-- [Access] keeps a label live or unread (`lou_access`): for the right-hand side's label across the
access an assignment makes after it (the run evaluates the right-hand side first, D19 R5). -/
theorem contentOf_lou {p : Place} {s s' : SState} {x : Sem × TyS × Pos × List Step}
    (h : contentOf K φ p s = some (x, s')) (hi : RInv L s) {lab : Option Nat} (hy : LoU s lab) : LoU s' lab := by
  unfold contentOf at h
  cases hr : resolve s p with
  | none => rw [hr] at h; cases h
  | some ps =>
    obtain ⟨pos, steps⟩ := ps
    rw [hr] at h
    dsimp only at h
    split at h
    · simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      exact fun l hl => lou_access L hi (hy l hl) pos _
    · cases h

/-- A match's [Access] for the tag: the state after is the accessed one. -/
theorem tagOf_some {p : Place} {tag : Sem → TyS → Sem} {s s' : SState} {tg : Sem}
    (h : tagOf K φ p tag s = some (tg, s')) :
    ∃ pos steps, resolve s p = some (pos, steps) ∧ s' = s.access pos (tagHit steps) := by
  unfold tagOf at h
  cases hr : resolve s p with
  | none => rw [hr] at h; cases h
  | some ps =>
    obtain ⟨pos, steps⟩ := ps
    rw [hr] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    exact ⟨pos, steps, rfl, h.2.symm⟩

theorem tagOf_rinv {p : Place} {tag : Sem → TyS → Sem} {s s' : SState} {tg : Sem}
    (h : tagOf K φ p tag s = some (tg, s')) (hi : RInv L s) : RInv L s' ∧ EnvLe s s' ∧ OrdKeep L s s' := by
  obtain ⟨pos, steps, -, rfl⟩ := tagOf_some K φ h
  exact ⟨access_rinv hi pos _, envLe_access s pos _, ordKeep_access hi pos _⟩

/-- A fold whose every step is nothing or an access keeps the invariant. -/
theorem foldAccess_props {α : Type} (g : SState → α → SState)
    (hg : ∀ s a, g s a = s ∨ ∃ pos hit, g s a = s.access pos hit) :
    ∀ (xs : List α) {s : SState}, RInv L s →
      RInv L (xs.foldl g s) ∧ EnvLe s (xs.foldl g s) ∧ OrdKeep L s (xs.foldl g s)
  | [], s, hi => ⟨hi, EnvLe.refl _, OrdKeep.refl _⟩
  | x :: xs, s, hi => by
    simp only [List.foldl_cons]
    have h1 : RInv L (g s x) ∧ EnvLe s (g s x) ∧ OrdKeep L s (g s x) := by
      rcases hg s x with e | ⟨pos, hit, e⟩ <;> rw [e]
      · exact ⟨hi, EnvLe.refl _, OrdKeep.refl _⟩
      · exact ⟨access_rinv hi pos _, envLe_access _ _ _, ordKeep_access hi pos _⟩
    obtain ⟨hi₁, e₁, o₁⟩ := h1
    obtain ⟨hi₂, e₂, o₂⟩ := foldAccess_props g hg xs hi₁
    exact ⟨hi₂, e₁.trans e₂, o₁.trans e₁ o₂⟩

/-- D112's invalidation keeps the invariant: each step an access and a write of `⊥`. -/
theorem invalidateOne_props (q : Place) {s : SState} (hi : RInv L s) :
    RInv L (invalidateOne K φ s q) ∧ EnvLe s (invalidateOne K φ s q) ∧ OrdKeep L s (invalidateOne K φ s q) := by
  unfold invalidateOne
  split
  · rename_i pos steps hr
    have hia := access_rinv hi pos (dataHit steps)
    have hea := envLe_access s pos (dataHit steps)
    have hoa := ordKeep_access hi pos (dataHit steps)
    have hpb : IsTop (s.access pos (dataHit steps)) pos := (resolve_top hr).envLe hea
    dsimp only
    split
    · rename_i u s'' hs
      obtain ⟨hi₂, -, -⟩ := setContent_rinv K φ L hs hia
      exact ⟨hi₂, hea.trans (setContent_envLe K φ hs), hoa.trans hea (setContent_ordKeep K φ hpb.notCell hs)⟩
    · exact ⟨hia, hea, hoa⟩
  · exact ⟨hi, EnvLe.refl _, OrdKeep.refl _⟩

theorem invalidate_props (p : Place) {s : SState} (hi : RInv L s) :
    RInv L (invalidate K φ p s) ∧ EnvLe s (invalidate K φ p s) ∧ OrdKeep L s (invalidate K φ p s) := by
  unfold invalidate
  generalize K.D.invalidated (scopeOf s) p = qs
  induction qs generalizing s with
  | nil => exact ⟨hi, EnvLe.refl _, OrdKeep.refl _⟩
  | cons q qs ih =>
    simp only [List.foldl_cons]
    obtain ⟨hi₁, e₁, o₁⟩ := invalidateOne_props K φ L q hi
    obtain ⟨hi₂, e₂, o₂⟩ := ih hi₁
    exact ⟨hi₂, e₁.trans e₂, o₁.trans e₁ o₂⟩

theorem lou_setContent {pos : Pos} {steps : List Step} {v : Sem} {s s' : SState}
    (h : setContent K φ pos steps v s = some (⟨⟩, s')) {y : Nat} (hy : LoU1 s y) : LoU1 s' y := by
  unfold setContent at h
  simp only at h
  split at h
  · simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨_, rfl⟩ := h
    exact lou_setAt hy pos _ fun hu ψ x => by simp only [hu pos ψ x]
  · cases h

theorem lou_invalidateOne (q : Place) {s : SState} (hi : RInv L s) {y : Nat} (hy : LoU1 s y) :
    LoU1 (invalidateOne K φ s q) y := by
  unfold invalidateOne
  split
  · rename_i pos steps _
    have hya := lou_access L hi hy pos (dataHit steps)
    dsimp only
    split
    · rename_i u s'' hs
      exact lou_setContent K φ hs hya
    · exact hya
  · exact hy

theorem lou_invalidate (p : Place) {s : SState} (hi : RInv L s) {y : Nat} (hy : LoU1 s y) :
    LoU1 (invalidate K φ p s) y := by
  unfold invalidate
  generalize K.D.invalidated (scopeOf s) p = qs
  induction qs generalizing s with
  | nil => exact hy
  | cons q qs ih =>
    simp only [List.foldl_cons]
    exact ih (invalidateOne_props K φ L q hi).1 (lou_invalidateOne K φ L q hi hy)

/-- [Assign]'s write keeps the invariant (the `.assign` clause's tail before D112's invalidation). -/
theorem assignAt_rinv {p : Place} {v : Sem} {lab : Option Nat} {s₁ s' : SState} {r : Res}
    (h : assignAt K φ p v lab s₁ = some (r, s')) (hi₁ : RInv L s₁) (hy₁ : LoU s₁ lab) :
    RInv L s' ∧ r.2.label = none ∧ EnvLe s₁ s' ∧ OrdKeep L s₁ s' := by
    unfold assignAt at h
    cases hr : resolve s₁ p with
    | none => rw [hr] at h; cases h
    | some ps =>
    obtain ⟨pos, steps⟩ := ps
    rw [hr] at h
    dsimp only at h
    have mid : ∀ s₂ : SState, s₂ = s₁ ∨ s₂ = s₁.access pos (dataHit steps) →
        RInv L s₂ ∧ pos ∈ s₂.positions ∧ EnvLe s₁ s₂ ∧ OrdKeep L s₁ s₂ ∧ LoU s₂ lab := by
      rintro s₂ (rfl | rfl)
      · exact ⟨hi₁, resolve_mem hr, EnvLe.refl _, OrdKeep.refl _, hy₁⟩
      · exact ⟨access_rinv hi₁ pos _, by rw [access_positions]; exact resolve_mem hr, envLe_access _ _ _,
          ordKeep_access hi₁ pos _, fun l hl => lou_access L hi₁ (hy₁ l hl) pos _⟩
    generalize hs₂ : (if (steps.isEmpty && (s₁.shape pos).isSome) = true then s₁
      else s₁.access pos (dataHit steps)) = s₂ at h
    obtain ⟨hi₂, hpos₂, e₂, o₂, hy₂⟩ := mid s₂ (by rw [← hs₂]; split <;> simp)
    have hpb : IsTop s₂ pos := (resolve_top hr).envLe e₂
    split at h
    · cases h
    rename_i s₄ h3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    dsimp only
    obtain ⟨hi₄, e₄, o₄, hpos₄, hy₄, hroot⟩ := assign_mid K φ L hi₂ hpos₂ hpb hy₂ h3
    split
    · rename_i l
      obtain ⟨hc, hold⟩ := hroot rfl
      refine ⟨hold_rinv L hi₄ pos hpos₄ hc (hy₄ l rfl) hold, rfl, ?_, ?_⟩
      · exact e₂.trans (e₄.trans (envLe_hold _ _ _))
      · exact o₂.trans e₂ (o₄.trans e₄ (ordKeep_hold hpos₄ (hy₄ l rfl) hold))
    · exact ⟨hi₄, rfl, e₂.trans e₄, o₂.trans e₂ o₄⟩

/-- A fold whose every step keeps the invariant. -/
theorem fold_props {α : Type} (g : SState → α → SState)
    (hg : ∀ s a, RInv L s → RInv L (g s a) ∧ EnvLe s (g s a) ∧ OrdKeep L s (g s a)) :
    ∀ (xs : List α) (s : SState), RInv L s → RInv L (xs.foldl g s) ∧ EnvLe s (xs.foldl g s) ∧ OrdKeep L s (xs.foldl g s)
  | [], s, hi => ⟨hi, EnvLe.refl _, OrdKeep.refl _⟩
  | x :: xs, s, hi => by
    simp only [List.foldl_cons]
    obtain ⟨hi₁, e₁, o₁⟩ := hg s x hi
    obtain ⟨hi₂, e₂, o₂⟩ := fold_props g hg xs _ hi₁
    exact ⟨hi₂, e₁.trans e₂, o₁.trans e₁ o₂⟩

/-- One capture at a block's entry: its access, and D112's invalidation for a capture by `&`. -/
theorem entryCap_props (s : SState) (qk : Place × Nat) (hi : RInv L s) :
    RInv L (entryCap K φ s qk) ∧ EnvLe s (entryCap K φ s qk) ∧ OrdKeep L s (entryCap K φ s qk) := by
  have hacc : ∀ (o : Option (Pos × List Step)),
      RInv L (match o with | some (pos, steps) => s.access pos (dataHit steps) | none => s) ∧
      EnvLe s (match o with | some (pos, steps) => s.access pos (dataHit steps) | none => s) ∧
      OrdKeep L s (match o with | some (pos, steps) => s.access pos (dataHit steps) | none => s) := by
    intro o
    rcases o with _ | ⟨pos, steps⟩
    · exact ⟨hi, EnvLe.refl _, OrdKeep.refl _⟩
    · exact ⟨access_rinv hi pos _, envLe_access _ _ _, ordKeep_access hi pos _⟩
  unfold entryCap
  dsimp only
  obtain ⟨hi₁, e₁, o₁⟩ := hacc (resolve s qk.1)
  split
  · obtain ⟨hi₂, e₂, o₂⟩ := invalidate_props K φ L qk.1 hi₁
    exact ⟨hi₂, e₁.trans e₂, o₁.trans e₁ o₂⟩
  · exact ⟨hi₁, e₁, o₁⟩

/-- [Entry]'s accesses keep the invariant. -/
theorem entryAccess_props (bc : List Place × List (Place × Nat)) {s : SState} (hi : RInv L s) :
    RInv L (entryAccess K φ bc s) ∧ EnvLe s (entryAccess K φ bc s) ∧ OrdKeep L s (entryAccess K φ bc s) := by
  unfold entryAccess
  obtain ⟨hi₁, e₁, o₁⟩ := foldAccess_props L entryReroot (fun s q => by
    unfold entryReroot
    split
    · rename_i pos steps _
      unfold accessLentPrefix
      split
      · exact .inr ⟨pos, _, rfl⟩
      · exact .inl rfl
    · exact .inl rfl) bc.1 hi
  obtain ⟨hi₂, e₂, o₂⟩ := fold_props L (entryCap K φ) (fun s qk hi => entryCap_props K φ L s qk hi) bc.2 _ hi₁
  exact ⟨hi₂, e₁.trans e₂, o₁.trans e₁ o₂⟩

/-- [Lend] of a block's call only adds sites. -/
theorem lendSites_eq (sites : List Site) (lab : Option Nat) (s : SState) :
    lendSites sites lab s = s ∨ ∃ k xs, lendSites sites lab s = s.setLent k xs := by
  unfold lendSites
  split
  · split
    · exact .inl rfl
    · split
      · exact .inr ⟨_, _, rfl⟩
      · exact .inl rfl
  · exact .inl rfl

/-- A lending that only adds sites keeps what the run's invariant says of a state. -/
theorem lend_post {s₀ s₂ : SState} {lab : Option Nat} (x : SState)
    (hx : x = s₂ ∨ ∃ k xs, x = s₂.setLent k xs)
    (h : RInv L s₂ ∧ (∀ y, lab = some y → LoU1 s₂ y) ∧ EnvLe s₀ s₂ ∧ OrdKeep L s₀ s₂) :
    RInv L x ∧ (∀ y, lab = some y → LoU1 x y) ∧ EnvLe s₀ x ∧ OrdKeep L s₀ x := by
  rcases hx with rfl | ⟨k, xs, rfl⟩
  · exact h
  · exact h

/-! ## The block's call keeps the run's invariant (lead101)

`SM.blockCall` pushes a frame on the current state, runs the body there and pops it (`popBlockFrame`). The pop's
drops are a `let`'s (`letDrop_rinv`), its ends leave every live label but the kept one held below the frame
(`SState.ends_hno`), so the frame's removal keeps the invariant (`dropBlockFrame_rinv`). What the caller's frames
held is kept: `OrdBelow`, `OrdKeep` without the top frame's cells, which the pop removes. -/

/-- `OrdKeep` for the meanings below the top frame. -/
def OrdBelow (s s' : SState) : Prop :=
  s.nextLoan ≤ s'.nextLoan ∧ ∀ (b : Nat) (c : Pos), b ≤ s.nextLoan → c ∈ s.positions → c.frameOf < s.topIdx →
    Ordered L s b (s.valAt c) → Ordered L s' b (s'.valAt c)

theorem OrdKeep.below {s s' : SState} (h : OrdKeep L s s') : OrdBelow L s s' :=
  ⟨h.1, fun b c hb hc hf ho => h.2 b c hb (.inr hf) hc ho⟩

theorem OrdBelow.trans {a b c : SState} (h₁ : OrdBelow L a b)
    (hm : ∀ q ∈ a.positions, q.frameOf < a.topIdx → q ∈ b.positions) (ht : a.topIdx ≤ b.topIdx)
    (h₂ : OrdBelow L b c) : OrdBelow L a c :=
  ⟨Nat.le_trans h₁.1 h₂.1, fun x q hx hq hf ho =>
    h₂.2 x q (Nat.le_trans hx h₁.1) (hm q hq hf) (Nat.lt_of_lt_of_le hf ht) (h₁.2 x q hx hq hf ho)⟩

theorem topHeld_eq (s : SState) : topHeld s = match s.dropped with | some r => s.shape r | none => none := by
  unfold topHeld dropped; cases s.env.getLast? <;> rfl

/-- One [Drop] of the pop (`dropTop`) is a `let`'s drop. -/
theorem dropTop_props {s : SState} (hi : RInv L s) :
    RInv L (dropTop s) ∧ OrdKeep L s (dropTop s) ∧ (dropTop s).env.length = s.env.length ∧
      EnvBelow s.topIdx s (dropTop s) := by
  have h := letDrop_rinv L hi (lab := none) (fun _ h => by cases h) (topHeld s) (topHeld_eq s)
  have e : EnvLe s (match topHeld s with | some l => s.endLabel l | none => letLenders s) := by
    cases topHeld s with
    | some l => exact envLe_endLabel s l
    | none => exact envLe_letLenders s
  have ht := topIdx_envLe e
  obtain ⟨b, hl⟩ := envBelow_dropLast (match topHeld s with | some l => s.endLabel l | none => letLenders s)
  exact ⟨h.1, h.2.2, hl.trans e.1, (e.below _).trans (ht ▸ b)⟩

/-- The frame's bindings dropped. -/
theorem dropBinds_props : ∀ (n : Nat) {s s' : SState}, RInv L s → dropBinds K φ n s = some s' →
    RInv L s' ∧ OrdBelow L s s' ∧ s'.env.length = s.env.length ∧ EnvBelow s.topIdx s s'
  | 0, s, s', hi, h => by
    simp only [dropBinds, Option.some.injEq] at h
    subst h
    exact ⟨hi, (OrdKeep.refl _).below L, rfl, EnvBelow.refl _ _⟩
  | n + 1, s, s', hi, h => by
    simp only [dropBinds] at h
    split at h
    · obtain ⟨hi₁, o₁, l₁, b₁⟩ := dropTop_props L hi
      have ht : (dropTop s).topIdx = s.topIdx := by unfold SState.topIdx; rw [l₁]
      obtain ⟨hi₂, o₂, l₂, b₂⟩ := dropBinds_props n hi₁ h
      exact ⟨hi₂, (o₁.below L).trans L (fun q hq hf => b₁.mem hq hf) (Nat.le_of_eq ht.symm) o₂, l₂.trans l₁,
        b₁.trans (ht ▸ b₂)⟩
    · cases h

/-- **The pop keeps the invariant**: the kept label is live or unread, and the caller's frames keep their bindings
and the order of their meanings. -/
theorem popBlockFrame_props {isRef : Bool} {start n : Nat} {r : Sem} {lab : Option Nat} {s s' : SState}
    {keep : Option Nat} (hi : RInv L s) (h : popBlockFrame K φ isRef start n r lab s = some (s', keep)) :
    RInv L s' ∧ LoU s' keep ∧ s'.env.length = s.env.length - 1 ∧ EnvBelow s.topIdx s s' ∧ OrdBelow L s s' := by
  unfold popBlockFrame at h
  obtain ⟨s₆, h6, h⟩ := Option.bind_eq_some_iff.mp h
  dsimp only at h
  split at h
  rotate_left
  · cases h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
  obtain ⟨hi₆, ob₆, l₆, eb₆⟩ := dropBinds_props K φ L n hi h6
  have ht₆ : s₆.topIdx = s.topIdx := by unfold SState.topIdx; rw [l₆]
  obtain ⟨hk₇, hno₇⟩ := SState.ends_hno s₆ (fun l => decide ((l ≥ start ∨ (s₆.holderOf l).map Pos.frameOf = some s₆.topIdx) ∧
      some l ≠ blockKeep isRef lab s₆)) (blockKeep isRef lab s₆) (fun k hk => by
        refine ⟨?_, by simp [hk]⟩
        unfold blockKeep at hk
        split at hk
        · split at hk
          · rename_i h'; cases hk; exact h'.2
          · cases hk
        · cases hk)
      (fun x h hPx hkx hh => by
        simp only [hh, Option.map_some, Option.some.injEq, decide_eq_false_iff_not, not_and] at hPx
        exact fun hf => hPx (.inr hf) (fun e => hkx e.symm))
  generalize List.filter (fun l => decide ((l ≥ start ∨ (s₆.holderOf l).map Pos.frameOf = some s₆.topIdx) ∧
      some l ≠ blockKeep isRef lab s₆)) s₆.liveLabels = ends at hk₇ hno₇ ⊢
  generalize blockKeep isRef lab s₆ = keep at hk₇ hno₇ ⊢
  obtain ⟨hi₇, e₇, o₇⟩ := fold_props L SState.endLabel (fun s l hi => ⟨endLabel_rinv hi l, envLe_endLabel s l,
    ordKeep_endLabel hi.2.1 l⟩) ends s₆ hi₆
  have ht₇ : (ends.foldl SState.endLabel s₆).topIdx = s₆.topIdx := topIdx_envLe e₇
  have ob₇ : OrdBelow L s (ends.foldl SState.endLabel s₆) :=
    ob₆.trans L (fun q hq hf => eb₆.mem hq hf) (Nat.le_of_eq ht₆.symm) (o₇.below L)
  have eb₇ : EnvBelow s.topIdx s (ends.foldl SState.endLabel s₆) := eb₆.trans (e₇.below _)
  have hl₇ : (ends.foldl SState.endLabel s₆).env.length = s.env.length := e₇.1.trans l₆
  have hn₇ : ∀ k, keep = some k → k < (ends.foldl SState.endLabel s₆).nextLoan := fun k hk =>
    (lou_live hi₇.2.2 (hk₇ k hk)).2
  by_cases h0 : 0 < (ends.foldl SState.endLabel s₆).topIdx
  · obtain ⟨hi₈, hlive⟩ := dropBlockFrame_rinv hi₇ r keep h0 hk₇ (fun x hx hkx => by
      obtain ⟨p, hp, hf, hs⟩ := hno₇ x hx hkx
      exact ⟨p, hp, by rw [ht₇]; exact hf, hs⟩)
    obtain ⟨hl₈, eb₈⟩ := SState.dropBlockFrame_env r keep (ends.foldl SState.endLabel s₆)
    rw [ht₇, ht₆] at eb₈
    refine ⟨hi₈, fun k hk => ⟨.inl ((hlive k).mpr (hk₇ k hk)), by rw [SState.nextLoan_dropBlockFrame]; exact hn₇ k hk⟩,
      by rw [hl₈, hl₇], eb₇.trans eb₈, ?_⟩
    exact ob₇.trans L (fun q hq hf => eb₇.mem hq hf) (Nat.le_of_eq (ht₇.trans ht₆).symm)
      ⟨by rw [SState.nextLoan_dropBlockFrame]; exact Nat.le_refl _, fun b c _ hc hf ho => SState.ordered_dropBlockFrame r keep hlive hc hf ho⟩
  · have h0' : (ends.foldl SState.endLabel s₆).topIdx = 0 := by omega
    obtain ⟨hi₈, he₈⟩ := SState.dropBlockFrame_rinv0 hi₇ r keep h0'
    have hs0 : s.topIdx = 0 := by rw [← ht₆, ← ht₇]; exact h0'
    refine ⟨hi₈, fun k hk => ⟨.inr fun q => ?_, by rw [SState.nextLoan_dropBlockFrame]; exact hn₇ k hk⟩, ?_,
      fun f _ hf _ => absurd hf (by omega), ⟨?_, fun _ _ _ _ hf => absurd hf (by omega)⟩⟩
    · rw [valAt_of_not_mem _ _ (by rw [positions_eq, he₈]; simp)]; intro _ _; rfl
    · rw [he₈]; unfold SState.topIdx at hs0; simp; omega
    · rw [SState.nextLoan_dropBlockFrame]; exact ob₇.1

/-- **A block's call keeps the run's invariant** (`SM.blockCall`): given that its arguments' run does, leaving every
argument's label live or unread, and that its body's run does from any state. -/
theorem blockCall_props {isRef : Bool} {ds : List DeclInfo} {argsRun : SM (List Res)} {bodyRun : SM Res}
    {s s' : SState} {r : Res} (hi : RInv L s)
    (hA : ∀ args s₁, argsRun s = some (args, s₁) → RInv L s₁ ∧ EnvLe s s₁ ∧ OrdKeep L s s₁ ∧
      ∀ a ∈ args, ∀ y, a.2.label = some y → (s₁.Live y ∨ ∀ q, Indep y (s₁.valAt q)) ∧ y < s₁.nextLoan)
    (hB : ∀ s₁ r s₂, RInv L s₁ → bodyRun s₁ = some (r, s₂) → RInv L s₂ ∧ EnvLe s₁ s₂ ∧ OrdKeep L s₁ s₂)
    (h : SM.blockCall K φ isRef ds argsRun bodyRun s = some (r, s')) :
    RInv L s' ∧ LoU s' r.2.label ∧ EnvLe s s' ∧ OrdKeep L s s' := by
  unfold SM.blockCall at h
  simp only [Bind.bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨args, s₃⟩, h3, ⟨⟨rv, R⟩, s₅⟩, h5, ⟨s₈, keep⟩, h8, h⟩ := h
  simp only [Pure.pure, Option.some.injEq] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  obtain ⟨hi₃, e₃, o₃, ha₃⟩ := hA args s₃ h3
  obtain ⟨hi₄, o₄, l₄, eb₄, p₄, -⟩ := SState.pushBlockFrame_props hi₃ ds args ha₃
  obtain ⟨hi₅, e₅, o₅⟩ := hB _ _ _ hi₄ h5
  obtain ⟨hi₈, hy₈, l₈, eb₈, ob₈⟩ := popBlockFrame_props K φ L hi₅ h8
  have ht₄ : (pushBlockFrame ds args s₃).topIdx = s₃.env.length := by unfold SState.topIdx; rw [l₄]; rfl
  have ht₅ : s₅.topIdx = s₃.env.length := (topIdx_envLe e₅).trans ht₄
  have o₃₅ := o₄.trans' p₄ (by rw [ht₄]; unfold SState.topIdx; omega) o₅
  have e₃₈ : EnvLe s₃ s₈ := SState.envLe_of_below (eb₄.trans ((e₅.below _).trans (ht₅ ▸ eb₈)))
    (by rw [l₈, e₅.1, l₄]; rfl)
  have o₃₈ : OrdKeep L s₃ s₈ := ⟨Nat.le_trans o₃₅.1 ob₈.1, fun b c hb hcell hc ho =>
    ob₈.2 b c (Nat.le_trans hb o₃₅.1) (e₅.mem (p₄ c hc)) (by rw [ht₅]; exact SState.frameOf_lt_of_mem hc)
      (o₃₅.2 b c hb hcell hc ho)⟩
  have hpost : RInv L s₈ ∧ LoU s₈ keep ∧ EnvLe s s₈ ∧ OrdKeep L s s₈ :=
    ⟨hi₈, hy₈, e₃.trans e₃₈, o₃.trans e₃ o₃₈⟩
  rcases lendSites_eq (if isRef then ((args.filterMap (·.2.label)).flatMap s₃.lent).map fun x => { x with fill := true } else [])
    keep s₈ with e | ⟨k, xs, e⟩ <;> rw [e] <;> exact hpost

/-- **A block's arguments** (`SM.blockArgs`) keep the invariant and leave each argument's label live or unread: an
argument's label is so when it is made (`LoU`), and a later argument's run keeps it so, since that run keeps the
invariant at `L` without the label (`rinv_erase`, `lou1_of_rinv_erase`). -/
theorem blockArgs_props {run1 : Place × Nat → SM Res}
    (h1 : ∀ qk (L' : Nat → Prop) s s' r, RInv L' s → run1 qk s = some (r, s') →
      RInv L' s' ∧ LoU s' r.2.label ∧ EnvLe s s' ∧ OrdKeep L' s s') :
    ∀ (caps : List (Place × Nat)) {L : Nat → Prop} {s s₁ : SState} {args : List Res}, RInv L s →
      SM.blockArgs run1 caps s = some (args, s₁) →
      RInv L s₁ ∧ EnvLe s s₁ ∧ OrdKeep L s s₁ ∧
        ∀ a ∈ args, ∀ y, a.2.label = some y → (s₁.Live y ∨ ∀ q, Indep y (s₁.valAt q)) ∧ y < s₁.nextLoan
  | [], L, s, s₁, args, hi, h => by
    simp only [SM.blockArgs] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SM.pure_some h)
    exact ⟨hi, EnvLe.refl _, OrdKeep.refl _, fun a ha => by cases ha⟩
  | qk :: qs, L, s, s₁, args, hi, h => by
    simp only [SM.blockArgs] at h
    obtain ⟨x, s₂, h2, h⟩ := SM.bind_some h
    obtain ⟨rs, s₃, h3, h⟩ := SM.bind_some h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SM.pure_some h)
    obtain ⟨hi₂, hy₂, e₂, o₂⟩ := h1 qk L s s₂ x hi h2
    obtain ⟨hi₃, e₃, o₃, ha₃⟩ := blockArgs_props h1 qs hi₂ h3
    refine ⟨hi₃, e₂.trans e₃, o₂.trans e₂ o₃, fun a ha y hy => ?_⟩
    rcases List.mem_cons.mp ha with rfl | ha
    · have hl := hy₂ y hy
      obtain ⟨hi', -, o', -⟩ := blockArgs_props h1 qs (SState.rinv_erase hi₂ hl.1) h3
      exact SState.lou1_of_rinv_erase hi' (Nat.lt_of_lt_of_le hl.2 o'.1)
    · exact ha₃ a ha y hy

mutual
/-- **Part (P)**: the run keeps `RInv L`, its result's label is live or unread, and it keeps the
frames' bindings, only adding temporaries (`EnvLe`). -/
theorem runT_rinvG (hK : ∀ n, (K.C.global n).2.label = none) : ∀ (tl : Bool) (t : Term) (hint : TyS) (s s' : SState) (r : Res), ∀ {L : Nat → Prop}, RInv L s →
    runT K ρ φ tl hint t s = some (r, s') → RInv L s' ∧ LoU s' r.2.label ∧ EnvLe s s' ∧ OrdKeep L s s'
  | tl, .place p, hint, s, s', r, L, hi, h => by
    rw [runT] at h
    rcases SM.erasedIf_some h with h | ⟨rfl, hl⟩
    rotate_left
    · exact rinv_pure L hi hl
    have h := (SM.guarded_some h).2
    exact ⟨(readPlace_rinv K φ L h hi).1, (readPlace_rinv K φ L h hi).2, readPlace_envLe K φ h,
      readPlace_ordKeep K φ h hi⟩
  | tl, .borrow p, hint, s, s', r, L, hi, h => by
    rw [runT] at h
    rcases SM.erasedIf_some h with h | ⟨rfl, hl⟩
    rotate_left
    · exact rinv_pure L hi hl
    cases hb : SM.strictS K.dm.read (SM.guarded (ContentOk K φ p) (borrowPlace K φ p)) s with
    | none => rw [hb] at h; cases h
    | some y =>
      obtain ⟨r₀, s₁⟩ := y
      rw [hb] at h
      dsimp only at h
      obtain ⟨-, h⟩ := open Classical in ite_none_some h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      have hb' := (SM.guarded_some (SM.strictS_some hb).1).2
      obtain ⟨hi₁, hy₁⟩ := borrowPlace_rinv K φ L hb' hi
      obtain ⟨hi₂, e₂, o₂⟩ := invalidate_props K φ L p hi₁
      refine ⟨hi₂, fun l hl => ?_, (borrowPlace_envLe K φ hb').trans e₂,
        (borrowPlace_ordKeep K φ hb' hi).trans (borrowPlace_envLe K φ hb') o₂⟩
      exact lou_invalidate K φ L p hi₁ (hy₁ l hl)
  | tl, .val v, hint, s, s', r, L, hi, h => by
    obtain ⟨T, e, hT⟩ := run_val_eq K ρ φ hint v s (curVal_of_runT_val (by rw [h]; rfl))
    rw [e] at h
    obtain ⟨rfl, rfl⟩ := strictVal_some h
    exact rinv_pure L hi hT
  | tl, .const n, hint, s, s', r, L, hi, h => by
    rw [runT] at h
    split at h
    · cases h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SM.pure_some h)
    exact rinv_pure L hi (hK n)
  | tl, .sort l, hint, s, s', r, L, hi, h => by
    rw [runT] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SM.pure_some h)
    exact rinv_pure L hi rfl
  | tl, .nat, hint, s, s', r, L, hi, h => by
    rw [runT] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SM.pure_some h)
    exact rinv_pure L hi rfl
  | tl, .unit, hint, s, s', r, L, hi, h => by
    rw [runT] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SM.pure_some h)
    exact rinv_pure L hi rfl
  | tl, .zero, hint, s, s', r, L, hi, h => by
    rw [runT] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SM.pure_some h)
    exact rinv_pure L hi rfl
  | tl, .tt, hint, s, s', r, L, hi, h => by
    rw [runT] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SM.pure_some h)
    exact rinv_pure L hi rfl
  | tl, .cong f g, hint, s, s', r, L, hi, h => by
    rw [runT] at h
    obtain ⟨rfl, hl⟩ := premises_some K ρ φ [g] h
    exact rinv_pure L hi hl
  | tl, .seq u w, hint, s, s', r, L, hi, h => by
    rw [runT] at h
    rcases SM.erasedIf_some h with h | ⟨rfl, hl⟩
    rotate_left
    · exact rinv_pure L hi hl
    obtain ⟨x, s₁, h1, h2⟩ := SM.bind_some h
    obtain ⟨hi₁, _, e₁, o₁⟩ := runT_rinvG hK false u _ s s₁ x hi h1
    obtain ⟨u', s₂, h2a, h2⟩ := SM.bind_some h2
    have es : s₂ = discardEnd x.2 s₁ := (SM.guardMod_some h2a).2
    subst es
    obtain ⟨hi₁', e₁', o₁'⟩ := discardEnd_props L hi₁ x.2
    obtain ⟨hi₂, hy₂, e₂, o₂⟩ := runT_rinvG hK tl w (tailHint tl hint) _ s' r hi₁' h2
    exact ⟨hi₂, hy₂, e₁.trans (e₁'.trans e₂), o₁.trans e₁ (o₁'.trans e₁' o₂)⟩
  | tl, .succ u, hint, s, s', r, L, hi, h => by
    rw [runT] at h
    rcases SM.erasedIf_some h with h | ⟨rfl, hl⟩
    rotate_left
    · exact rinv_pure L hi hl
    obtain ⟨⟨v, R⟩, s₁, h1, h2⟩ := SM.bind_some (SM.strictS_some h).1
    dsimp only at h2
    cases hl : R.label with
    | some _ => rw [hl] at h2; cases h2
    | none =>
      rw [hl] at h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SM.pure_some h2)
      obtain ⟨hi₁, _, e₁, o₁⟩ := runT_rinvG hK false u _ s _ (v, R) hi h1
      exact rinv_ret L hi₁ e₁ o₁ rfl
  | tl, .ref A, hint, s, s', r, L, hi, h => by
    rw [runT] at h
    rcases SM.erasedIf_some h with h | ⟨rfl, hl⟩
    rotate_left
    · exact rinv_pure L hi hl
    obtain ⟨x, s₁, h1, h2⟩ := SM.bind_some (SM.strictS_some h).1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SM.pure_some h2)
    obtain ⟨hi₁, _, e₁, o₁⟩ := runT_rinvG hK false A _ s _ x hi h1
    exact rinv_ret L hi₁ e₁ o₁ rfl
  | tl, .eq A a b, hint, s, s', r, L, hi, h => by
    rw [runT] at h
    have e := SM.onCopy_state h
    subst e
    obtain ⟨s₁, h1⟩ := SM.onCopy_result h
    obtain ⟨x, s₂, _, h2⟩ := SM.bind_some h1
    obtain ⟨y, s₃, _, h3⟩ := SM.bind_some h2
    obtain ⟨z, s₄, _, h4⟩ := SM.bind_some h3
    obtain ⟨-, h4⟩ := open Classical in ite_none_some h4
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h4)
    exact rinv_pure L hi rfl
  | tl, .id A t u, hint, s, s', r, L, hi, h => by
    rw [runT] at h
    simp only [Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨_, _, _, _, _, _, h⟩ := h
    obtain ⟨-, h⟩ := open Classical in ite_none_some h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    obtain ⟨rfl, rfl⟩ := h
    exact rinv_pure L hi rfl
  | tl, .ascribe u A, hint, s, s', r, L, hi, h => by
    rw [runT] at h
    rcases SM.erasedIf_some h with h | ⟨rfl, hl⟩
    rotate_left
    · exact rinv_pure L hi hl
    obtain ⟨x, s₁, h1, h2⟩ := SM.bind_some (SM.strictS_some h).1
    have e := SM.onCopy_state h1
    subst e
    obtain ⟨y, s₂, h3, h4⟩ := SM.bind_some h2
    obtain ⟨-, h4⟩ := open Classical in ite_none_some h4
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h4)
    exact runT_rinvG hK false u _ _ _ y hi h3
  | tl, .letIn x u w, hint, s, s', r, L, hi, h => by
    rw [runT] at h
    rcases SM.erasedIf_some h with h | ⟨rfl, hl⟩
    rotate_left
    · exact rinv_pure L hi hl
    simp only [Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨⟨v, T⟩, s₁⟩, h1, ⟨⟨r', R⟩, s₃⟩, h2, h3⟩ := h
    obtain ⟨-, h3⟩ := open Classical in ite_none_some h3
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h3)
    obtain ⟨hi₁, hy₁, e₁, o₁⟩ := runT_rinvG hK false u _ s s₁ (v, T) hi h1
    have hi₂ := pushBindShaped_rinv hi₁ { ty := T, val := fun _ => v, decl := K.D.declOf (scopeOf s) u } v rfl
      fun l hl => by
        rcases hy₁ l hl with ⟨h' | h', hn⟩
        · exact ⟨.inl h', hn⟩
        · exact ⟨.inr (.inr h'), hn⟩
    have o₂ := ordKeep_pushBindShaped hi₁ { ty := T, val := fun _ => v, decl := K.D.declOf (scopeOf s) u } hy₁
    obtain ⟨hi₃, hy₃, e₃, o₃⟩ := runT_rinvG hK tl w (tailHint tl hint) _ s₃ (r', R) hi₂ h2
    dsimp only
    refine ⟨(letDrop_rinv L hi₃ hy₃ _ ?_).1, (letDrop_rinv L hi₃ hy₃ _ ?_).2.1,
      e₁.trans (envLe_letDrop ((envPush_pushBindShaped _ _).trans_le e₃) _),
      o₁.trans e₁ (o₂.trans' (fun _ hq => mem_positions_pushBindShaped _ hq)
        (Nat.le_of_eq (by unfold SState.topIdx; rw [(envPush_pushBindShaped _ _).1]))
        (o₃.trans' (fun _ hq => e₃.mem hq) (Nat.le_of_eq (topIdx_envLe e₃).symm) (letDrop_rinv L hi₃ hy₃ _ ?_).2.2))⟩
    all_goals (unfold dropped; cases s₃.env.getLast? <;> rfl)
  | tl, .matchNat p z u, hint, s, s', r, L, hi, h => by
    rw [runT] at h
    rcases SM.erasedIf_some h with h | ⟨rfl, hl⟩
    rotate_left
    · exact rinv_pure L hi hl
    simp only [Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨tg, s₁⟩, h1, h⟩ := h
    have h1 := (SM.guarded_some h1).2
    obtain ⟨hi₁, e₁, o₁⟩ := tagOf_rinv K φ L h1 hi
    split at h
    · -- the block's call (D183, D187; lead101): [Entry] (`entryAccess_props`), the arguments (`blockArgs_props`, the
      -- IH at `blockArg` and at `L` without an earlier argument's label), the frame, the body (the IH at `blockBodyOf`),
      -- the pop and [Lend] (`blockCall_props`)
      rename_i htl
      split at h
      · simp only [Bind.bind, Option.bind_eq_some_iff] at h
        obtain ⟨_u, _hu, h⟩ := h
        have _hw := wt_blockBodyOf_le K φ s₁ (.matchNat p z u)
        obtain ⟨hi₂, e₂, o₂⟩ := entryAccess_props K φ L (blockCapsOf K φ s₁ (.matchNat p z u)) hi₁
        obtain ⟨hi', hy', e', o'⟩ := blockCall_props K φ L hi₂
          (fun args s₃ h3 => blockArgs_props (fun qk L' s s' r hi h => by
              have _ha := wt_blockArg_le qk
              exact runT_rinvG hK false (blockArg qk) _ s s' r hi h) _ hi₂ h3)
          (fun s₄ r s₅ hi₄ h5 => by
              obtain ⟨a, -, b, c⟩ := runT_rinvG hK true (blockBodyOf K φ s₁ (.matchNat p z u)) hint s₄ s₅ r hi₄ h5
              exact ⟨a, b, c⟩) h
        exact ⟨hi', hy', e₁.trans (e₂.trans e'), o₁.trans e₁ (o₂.trans e₂ o')⟩
      · cases h
    split at h
    · try dsimp only at h
      cases h2 : runT K ρ φ tl (tailHint tl hint) z s₁ with
      | none => rw [h2] at h; cases h
      | some a =>
        rw [h2] at h
        obtain ⟨⟨r', R⟩, s₂⟩ := a
        simp only [Option.bind_some, Option.bind_eq_some_iff] at h
        obtain ⟨_, -, h⟩ := h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        obtain ⟨hi₂, hy₂, e₂, o₂⟩ := runT_rinvG hK tl z (tailHint tl hint) _ s₂ (r', R) hi₁ h2
        exact ⟨joinDrop_rinv K φ L _ _ hi₂, fun y hl => joinDrop_lou K φ L _ _ hi₂ (hy₂ y hl),
          e₁.trans (e₂.trans (joinDrop_envLe K φ _ _ _)),
          o₁.trans e₁ (o₂.trans e₂ (joinDrop_ordKeep K φ _ _ hi₂))⟩
    · try dsimp only at h
      cases h2 : runT K ρ φ tl (tailHint tl hint) u s₁ with
      | none => rw [h2] at h; cases h
      | some a =>
        rw [h2] at h
        obtain ⟨⟨r', R⟩, s₂⟩ := a
        simp only [Option.bind_some, Option.bind_eq_some_iff] at h
        obtain ⟨_, -, h⟩ := h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        obtain ⟨hi₂, hy₂, e₂, o₂⟩ := runT_rinvG hK tl u (tailHint tl hint) _ s₂ (r', R) hi₁ h2
        exact ⟨joinDrop_rinv K φ L _ _ hi₂, fun y hl => joinDrop_lou K φ L _ _ hi₂ (hy₂ y hl),
          e₁.trans (e₂.trans (joinDrop_envLe K φ _ _ _)),
          o₁.trans e₁ (o₂.trans e₂ (joinDrop_ordKeep K φ _ _ hi₂))⟩
    · cases h
  | tl, .matchInd p n arms, hint, s, s', r, L, hi, h => by
    rw [runT] at h
    rcases SM.erasedIf_some h with h | ⟨rfl, hl⟩
    rotate_left
    · exact rinv_pure L hi hl
    simp only [Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨tg, s₁⟩, h1, h⟩ := h
    have h1 := (SM.guarded_some h1).2
    obtain ⟨hi₁, e₁, o₁⟩ := tagOf_rinv K φ L h1 hi
    split at h
    · -- the block's call (D183, D187; lead101): [Entry] (`entryAccess_props`), the arguments (`blockArgs_props`, the
      -- IH at `blockArg` and at `L` without an earlier argument's label), the frame, the body (the IH at `blockBodyOf`),
      -- the pop and [Lend] (`blockCall_props`)
      rename_i htl; obtain ⟨htl, -, -⟩ := htl
      split at h
      · simp only [Bind.bind, Option.bind_eq_some_iff] at h
        obtain ⟨_u, _hu, h⟩ := h
        have _hw := wt_blockBodyOf_le K φ s₁ (.matchInd p n arms)
        obtain ⟨hi₂, e₂, o₂⟩ := entryAccess_props K φ L (blockCapsOf K φ s₁ (.matchInd p n arms)) hi₁
        obtain ⟨hi', hy', e', o'⟩ := blockCall_props K φ L hi₂
          (fun args s₃ h3 => blockArgs_props (fun qk L' s s' r hi h => by
              have _ha := wt_blockArg_le qk
              exact runT_rinvG hK false (blockArg qk) _ s s' r hi h) _ hi₂ h3)
          (fun s₄ r s₅ hi₄ h5 => by
              obtain ⟨a, -, b, c⟩ := runT_rinvG hK true (blockBodyOf K φ s₁ (.matchInd p n arms)) hint s₄ s₅ r hi₄ h5
              exact ⟨a, b, c⟩) h
        exact ⟨hi', hy', e₁.trans (e₂.trans e'), o₁.trans e₁ (o₂.trans e₂ o')⟩
      · cases h
    split at h
    · rename_i c _
      try dsimp only at h
      cases h2 : runArm K ρ φ tl (tailHint tl hint) c arms s₁ with
      | none => rw [h2] at h; cases h
      | some a =>
        rw [h2] at h
        obtain ⟨⟨r', R⟩, s₂⟩ := a
        simp only [Option.bind_some, Option.bind_eq_some_iff] at h
        obtain ⟨_, -, h⟩ := h
        obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
        obtain ⟨hi₂, hy₂, e₂, o₂⟩ := runArm_rinvG hK tl arms (tailHint tl hint) _ _ s₂ (r', R) hi₁ h2
        have hj : ∀ sj, sj = joinDrop K φ (movedPlaces φ s₁) (.matchInd p n arms) s₂ ∨ sj = s₂ →
            RInv L sj ∧ (∀ y, R.label = some y → LoU1 sj y) ∧ EnvLe s sj ∧ OrdKeep L s sj := by
          rintro sj (rfl | rfl)
          · exact ⟨joinDrop_rinv K φ L _ _ hi₂, fun y hl => joinDrop_lou K φ L _ _ hi₂ (hy₂ y hl),
              e₁.trans (e₂.trans (joinDrop_envLe K φ _ _ _)),
              o₁.trans e₁ (o₂.trans e₂ (joinDrop_ordKeep K φ _ _ hi₂))⟩
          · exact ⟨hi₂, hy₂, e₁.trans e₂, o₁.trans e₁ o₂⟩
        refine hj _ ?_
        cases tg <;> first | exact .inr rfl | (dsimp only; split; exact .inr rfl; exact .inl rfl)
    · -- an erased match on a proof with other than one arm, or on a proof of a non-subsingleton (docs/31 D229):
      -- the state as it was, no label
      split at h
      · split at h
        · obtain ⟨c, R, s₂, -, -, hr, hs'⟩ := SM.anyArm_some h
          subst hr hs'
          refine ⟨hi₁, ?_, e₁, o₁⟩
          intro y hl
          cases hl
        · obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
          refine ⟨hi₁, ?_, e₁, o₁⟩
          intro y hl
          cases hl
      · cases h
  | tl, .call f args hd, hint, s, s', r, L, hi, h => by
    rw [runT] at h
    dsimp only at h
    rcases SM.erasedIf_some h with h | ⟨rfl, hl⟩
    rotate_left
    · exact rinv_pure L hi hl
    rcases hbh : blockHead? f with _ | ⟨⟨body, c, ds⟩, hw⟩ <;> rw [hbh] at h <;> dsimp only at h
    rotate_left
    · -- a sealed block's call (D183, D187; lead101): `SM.blockCall` at its arguments (`runArgs_rinvG`, which leaves
      -- each argument's label live or unread), its body at its codomain (the IH)
      obtain ⟨hi', hy', e', o'⟩ := blockCall_props K φ L hi
        (fun as s₁ h1 => runArgs_rinvG hK _ _ args [] s s₁ as hi h1)
        (fun s₄ r s₅ hi₄ h5 => by
            have _hw' := hw.1
            obtain ⟨a, -, b, c⟩ := runT_rinvG hK true body _ s₄ s₅ r hi₄ h5
            exact ⟨a, b, c⟩) h
      exact ⟨hi', hy', e', o'⟩
    obtain ⟨fv, s₁, h1, h2⟩ := SM.bind_some h
    obtain ⟨as, s₂, h3, h4⟩ := SM.bind_some h2
    have hf : RInv L s₁ ∧ EnvLe s s₁ ∧ OrdKeep L s s₁ := by
      rcases SM.headOf_some h1 with ⟨p, h1⟩ | h1
      · have h1 := (SM.guarded_some h1).2
        exact ⟨(readPlace_rinv K φ L h1 hi).1, readPlace_envLe K φ h1, readPlace_ordKeep K φ h1 hi⟩
      · rcases RunCtx.headRun_some h1 with h1 | ⟨e, -⟩
        · obtain ⟨hi₁, _, e₁, o₁⟩ := runT_rinvG hK false f _ s s₁ fv hi h1
          exact ⟨hi₁, e₁, o₁⟩
        · rw [e]; exact ⟨hi, EnvLe.refl _, OrdKeep.refl _⟩
    obtain ⟨hi₁, e₁, o₁⟩ := hf
    obtain ⟨hi₂, e₂, o₂, -⟩ := runArgs_rinvG hK _ _ args [] s₁ s₂ as hi₁ h3
    obtain ⟨-, h4⟩ := open Classical in ite_none_some h4
    unfold callOf at h4
    split at h4 <;> first
      | exact ⟨(callOfL_rinv L _ _ _ _ hi₂ h4).1, (callOfL_rinv L _ _ _ _ hi₂ h4).2,
          e₁.trans (e₂.trans (callOfL_envLe _ _ _ _ h4)),
          o₁.trans e₁ (o₂.trans e₂ (callOfL_ordKeep _ _ _ _ hi₂ h4))⟩
      | (cases h4; exact (fun h => ⟨h.1, h.2.1, e₁.trans e₂, o₁.trans e₁ o₂⟩)
          (rinv_pure (r := ((Sem.proof, TyS.plain (TyM.prop True)) : Res)) L hi₂ rfl))
      | cases h4
  | tl, .pi hs ds c, hint, s, s', r, L, hi, h => by
    rw [runT] at h
    obtain ⟨-, h⟩ := open Classical in ite_none_some h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
    exact rinv_pure L hi rfl
  | tl, .tind n args, hint, s, s', r, L, hi, h => by
    rw [runT] at h
    cases hd : K.Γ.find? (·.name == n) with
    | none => rw [hd] at h; cases h
    | some d =>
      rw [hd] at h
      obtain ⟨ps, s₁, h1, h2⟩ := SM.bind_some h
      have e := runParams_state K ρ φ d args 0 [] s s₁ ps h1
      subst e
      obtain ⟨-, h2⟩ := open Classical in ite_none_some h2
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h2)
      exact rinv_pure L hi rfl
  | tl, .ctor ty c hh ps args, hint, s, s', r, L, hi, h => by
    rw [runT] at h
    rcases SM.erasedIf_some h with h | ⟨rfl, hl⟩
    rotate_left
    · exact rinv_pure L hi hl
    cases hd : K.Γ.find? (·.name == ty) with
    | none => rw [hd] at h; cases h
    | some d =>
      rw [hd] at h
      obtain ⟨psM, s₁, h1, h2⟩ := SM.bind_some h
      have e := runParams_state K ρ φ d ps 0 [] s s₁ psM h1
      subst e
      dsimp only at h2
      obtain ⟨⟨fs, sol⟩, s₂, h3, h4⟩ := SM.bind_some h2
      obtain ⟨hi₂, e₂, o₂⟩ := runFields_rinvG hK _ d c args 0 _ _ [] _ _ _ hi h3
      obtain ⟨-, h4⟩ := open Classical in ite_none_some h4
      obtain ⟨rfl, _, -, rfl⟩ := ctorOut_inv (SM.strictS_some h4).1
      exact rinv_ret L hi₂ e₂ o₂ rfl
  | tl, .fix self hs ds c dec body, hint, s, s', r, L, hi, h => by
    rw [runT] at h
    rcases SM.erasedIf_some h with h | ⟨rfl, hl⟩
    rotate_left
    · exact rinv_pure L hi hl
    dsimp only at h
    obtain ⟨-, h⟩ := open Classical in ite_none_some h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj (SM.strictS_some h).1)
    obtain ⟨hi', e', o'⟩ := capMoves_props L (capStep K) (fun s i => by
      unfold capStep
      split
      · rename_i pos _
        dsimp only
        split
        · exact .inr ⟨pos, .inl rfl⟩
        · exact .inr ⟨pos, .inr rfl⟩
      · exact .inl rfl) _ hi
    exact ⟨hi', (fun l hl => by cases hl), e', o'⟩
  | tl, .prim n args, hint, s, s', r, L, hi, h => by
    rcases run_prim_cases K ρ φ h with ⟨rfl, hl⟩ | ⟨t, tl', ht, h'⟩ | ⟨p, h'⟩ | ⟨A, a, b, P, hJ, t, rfl, rfl⟩
    · exact rinv_pure L hi hl
    · exact runAll_rinvTG hK args t ht tl' hint s s' r hi h'
    · exact ⟨(readPlace_rinv K φ L h' hi).1, (readPlace_rinv K φ L h' hi).2, readPlace_envLe K φ h',
        readPlace_ordKeep K φ h' hi⟩
    · -- `J`'s block's call (D184; lead101): its premises on copies, then the block's call as the match's
      rw [runT] at h
      rcases SM.erasedIf_some h with h | ⟨rfl, hl⟩
      rotate_left
      · exact rinv_pure L hi hl
      obtain ⟨_, s₁, h1, hA⟩ := SM.bind_some h; rw [SM.onCopy_state h1] at hA
      obtain ⟨_, s₂, h2, hB⟩ := SM.bind_some hA; rw [SM.onCopy_state h2] at hB
      obtain ⟨_, s₃, h3, hC⟩ := SM.bind_some hB; rw [SM.onCopy_state h3] at hC
      obtain ⟨_, s₄, h4, hD⟩ := SM.bind_some hC; rw [SM.onCopy_state h4] at hD
      obtain ⟨_, s₅, h5, hE⟩ := SM.bind_some hD; rw [SM.onCopy_state h5] at hE
      obtain ⟨rPa, s₆, h6, hF⟩ := SM.bind_some hE; rw [SM.onCopy_state h6] at hF
      revert hF; generalize rPa = rPa; intro h
      simp only [Bind.bind, Option.bind_eq_some_iff] at h
      obtain ⟨_u, _hu, h⟩ := h
      have _hw := wt_blockBodyOf_le K φ s t
      obtain ⟨hi₂, e₂, o₂⟩ := entryAccess_props K φ L (blockCapsOf K φ s t) hi
      obtain ⟨hi', hy', e', o'⟩ := blockCall_props K φ L hi₂
        (fun args s₃ h3 => blockArgs_props (fun qk L' s s' r hi h => by
            have _ha := wt_blockArg_le qk
            exact runT_rinvG hK false (blockArg qk) _ s s' r hi h) _ hi₂ h3)
        (fun s₄ r s₅ hi₄ h5 => by
            obtain ⟨a, -, b, c⟩ := runT_rinvG hK true (blockBodyOf K φ s t) _ s₄ s₅ r hi₄ h5
            exact ⟨a, b, c⟩) h
      exact ⟨hi', hy', e₂.trans e', o₂.trans e₂ o'⟩
  | tl, .assign p u, hint, s, s', r, L, hi, h => by
    rw [runT] at h
    rcases SM.erasedIf_some h with h | ⟨rfl, hl⟩
    rotate_left
    · exact rinv_pure L hi hl
    simp only [Bind.bind, Option.bind_eq_some_iff] at h
    obtain ⟨⟨⟨v, R⟩, s₁⟩, h2, h⟩ := h
    dsimp only at h
    obtain ⟨-, h⟩ := open Classical in ite_none_some h   -- a labelled result only at a root (lead72)
    obtain ⟨hi₁, hy₁, e₁, o₁⟩ := runT_rinvG hK false u _ s s₁ (v, R) hi h2
    cases ha : SM.guarded (AssignOk K φ p) (assignAt K φ p v R.label) s₁ with
    | none => rw [ha] at h; cases h
    | some y =>
      obtain ⟨r₀, s₃⟩ := y
      rw [ha] at h
      dsimp only at h
      obtain ⟨-, h⟩ := open Classical in ite_none_some h   -- the value a member of the type after the write (D425)
      obtain ⟨-, h⟩ := open Classical in ite_none_some h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨rfl, rfl⟩ := h
      obtain ⟨hi₃, hl₃, e₃, o₃⟩ := assignAt_rinv K φ L (SM.guarded_some ha).2 hi₁ hy₁
      obtain ⟨hi₄, e₄, o₄⟩ := invalidate_props K φ L p hi₃
      exact ⟨hi₄, (fun l hl => by rw [hl₃] at hl; cases hl), e₁.trans (e₃.trans e₄),
        o₁.trans e₁ (o₃.trans e₃ o₄)⟩
termination_by tl t _ _ _ _ _ _ _ => 2 * wt t + (if tl then 0 else 1)
decreasing_by all_goals first
  | (simp only [wt, wtL, wtA, wtV, wtVL, wtRd]; first | omega | (split <;> omega))
  | (subst_vars; simp only [wt, wtL, wtA, wtV, wtVL, wtRd, Bool.false_eq_true, ↓reduceIte] at *; omega)


theorem runAll_rinvTG (hK : ∀ n, (K.C.global n).2.label = none) : ∀ (ts : List Term) (t : Term), t ∈ ts →
    ∀ (tl' : Bool) (hint : TyS) (s s' : SState) (r : Res), ∀ {L : Nat → Prop}, RInv L s → runT K ρ φ tl' hint t s = some (r, s') →
      RInv L s' ∧ LoU s' r.2.label ∧ EnvLe s s' ∧ OrdKeep L s s'
  | [], t, ht, _, _, _, _, _, _, _, _ => absurd ht List.not_mem_nil
  | a :: as, t, ht, tl', hint, s, s', r, L, hi, h => by
    rw [List.mem_cons] at ht
    rcases ht with e | ht'
    · rw [e] at h; exact runT_rinvG hK tl' a hint s s' r hi h
    · exact runAll_rinvTG hK as t ht' tl' hint s s' r hi h
termination_by ts _ _ _ _ _ _ _ _ _ _ => 2 * wtL ts + 1
decreasing_by all_goals (simp only [wt, wtL, wtA, wtV, wtVL, wtRd]; first | omega | (split <;> omega))


theorem runAll_rinvG (hK : ∀ n, (K.C.global n).2.label = none) : ∀ (ts : List Term) (t : Term), t ∈ ts →
    ∀ (hint : TyS) (s s' : SState) (r : Res), ∀ {L : Nat → Prop}, RInv L s → run K ρ φ hint t s = some (r, s') →
      RInv L s' ∧ LoU s' r.2.label ∧ EnvLe s s' ∧ OrdKeep L s s'
  | [], t, ht, _, _, _, _, _, _, _ => absurd ht List.not_mem_nil
  | a :: as, t, ht, hint, s, s', r, L, hi, h => by
    rw [List.mem_cons] at ht
    rcases ht with e | ht'
    · rw [e] at h; exact runT_rinvG hK false a hint s s' r hi h
    · exact runAll_rinvG hK as t ht' hint s s' r hi h
termination_by ts _ _ _ _ _ _ _ _ _ => 2 * wtL ts + 1
decreasing_by all_goals (simp only [wt, wtL, wtA, wtV, wtVL, wtRd]; first | omega | (split <;> omega))


theorem runArgs_rinvG (hK : ∀ n, (K.C.global n).2.label = none) (stmt : Bool) (fT : TyM) :
    ∀ (args : List Term) (earlier : List Sem) (s s' : SState) (rs : List Res), ∀ {L : Nat → Prop}, RInv L s →
      runArgs K ρ φ stmt fT earlier args s = some (rs, s') → RInv L s' ∧ EnvLe s s' ∧ OrdKeep L s s' ∧
        ∀ a ∈ rs, ∀ y, a.2.label = some y → (s'.Live y ∨ ∀ q, Indep y (s'.valAt q)) ∧ y < s'.nextLoan
  | [], earlier, s, s', rs, L, hi, h => by
    simp only [runArgs] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SM.pure_some h)
    exact ⟨hi, EnvLe.refl _, OrdKeep.refl _, fun a ha => by cases ha⟩
  | a :: as, earlier, s, s', rs, L, hi, h => by
    simp only [runArgs] at h
    obtain ⟨x, s₁, h1, h2⟩ := SM.bind_some h
    obtain ⟨y, s₂, h3, h4⟩ := SM.bind_some h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SM.pure_some h4)
    -- a statement argument runs on its own copy: the state is as it was, the result label-free
    have hx : RInv L s₁ ∧ EnvLe s s₁ ∧ OrdKeep L s s₁ ∧ LoU s₁ x.2.label := by
      rcases SM.stmtIf_some h1 with ⟨-, h1⟩ | ⟨-, rfl, hn, -⟩
      · obtain ⟨hi₁, hy₁, e₁, o₁⟩ := runT_rinvG hK false a _ s s₁ x hi h1
        exact ⟨hi₁, e₁, o₁, hy₁⟩
      · exact ⟨hi, EnvLe.refl _, OrdKeep.refl _, fun l hl => by rw [hn] at hl; cases hl⟩
    obtain ⟨hi₁, e₁, o₁, hy₁⟩ := hx
    obtain ⟨hi₂, e₂, o₂, ha₂⟩ := runArgs_rinvG hK stmt fT as _ s₁ _ y hi₁ h3
    refine ⟨hi₂, e₁.trans e₂, o₁.trans e₁ o₂, fun b hb l hl => ?_⟩
    rcases List.mem_cons.mp hb with rfl | hb
    · have hl₁ := hy₁ l hl
      obtain ⟨hi', -, o', -⟩ := runArgs_rinvG hK stmt fT as _ s₁ _ y (SState.rinv_erase hi₁ hl₁.1) h3
      exact SState.lou1_of_rinv_erase hi' (Nat.lt_of_lt_of_le hl₁.2 o'.1)
    · exact ha₂ b hb l hl
termination_by args _ _ _ _ _ _ _ => 2 * wtL args + 1
decreasing_by all_goals (simp only [wt, wtL, wtA, wtV, wtVL, wtRd]; first | omega | (split <;> omega))


theorem runFields_rinvG (hK : ∀ n, (K.C.global n).2.label = none) (stmt : Bool) (d : IndDecl) (c : Nat) :
    ∀ (args : List Term) (i : Nat) (rh : Option Rec) (sol : List (Option Sem)) (earlier : List Sem) (s s' : SState)
      (fs : List Sem × List (Option Sem)), ∀ {L : Nat → Prop}, RInv L s →
      runFields K ρ φ stmt d c i rh sol earlier args s = some (fs, s') → RInv L s' ∧ EnvLe s s' ∧ OrdKeep L s s'
  | [], i, rh, sol, earlier, s, s', fs, L, hi, h => by
    simp only [runFields] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SM.pure_some h)
    exact ⟨hi, EnvLe.refl _, OrdKeep.refl _⟩
  | a :: as, i, rh, sol, earlier, s, s', fs, L, hi, h => by
    rw [runFields.eq_def] at h; simp only at h
    obtain ⟨x, s₁, h1, h2⟩ := SM.bind_some h
    obtain ⟨h2, -⟩ := SM.ite_fail_some h2
    obtain ⟨y, s₂, h3, h4⟩ := SM.bind_some h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SM.pure_some h4)
    have hx : RInv L s₁ ∧ EnvLe s s₁ ∧ OrdKeep L s s₁ := by
      rcases SM.stmtIf_some h1 with ⟨-, h1⟩ | ⟨-, rfl, -, -⟩
      · obtain ⟨hi₁, _, e₁, o₁⟩ := runT_rinvG hK false a _ s s₁ x hi h1
        exact ⟨hi₁, e₁, o₁⟩
      · exact ⟨hi, EnvLe.refl _, OrdKeep.refl _⟩
    obtain ⟨hi₁, e₁, o₁⟩ := hx
    obtain ⟨hi₂, e₂, o₂⟩ := runFields_rinvG hK stmt d c as _ _ _ _ s₁ _ y hi₁ h3
    exact ⟨hi₂, e₁.trans e₂, o₁.trans e₁ o₂⟩
termination_by args _ _ _ _ _ _ _ _ _ _ => 2 * wtL args + 1
decreasing_by all_goals (simp only [wt, wtL, wtA, wtV, wtVL, wtRd]; first | omega | (split <;> omega))


theorem runArm_rinvG (hK : ∀ n, (K.C.global n).2.label = none) : ∀ (tl : Bool) (arms : List (Hint × Term)) (hint : TyS) (c : Nat)
    (s s' : SState) (r : Res), ∀ {L : Nat → Prop}, RInv L s → runArm K ρ φ tl hint c arms s = some (r, s') →
      RInv L s' ∧ LoU s' r.2.label ∧ EnvLe s s' ∧ OrdKeep L s s'
  | _, [], hint, c, s, s', r, L, hi, h => by
    simp only [runArm, SM.fail] at h; cases h
  | tl, (_, t) :: rest, hint, c, s, s', r, L, hi, h => by
    simp only [runArm] at h
    split at h
    · exact runT_rinvG hK tl t hint s s' r hi h
    · exact runArm_rinvG hK tl rest hint (c - 1) s s' r hi h
termination_by tl arms _ _ _ _ _ _ _ _ => 2 * wtA arms + (if tl then 0 else 1) + 1
decreasing_by all_goals (simp only [wt, wtL, wtA, wtV, wtVL, wtRd]; first | omega | (split <;> omega))

end

/-! The mutual block above is stated for every `L` (lead101: the block's call reads it at `L` without an argument's
label, `rinv_erase`); the theorems below are its statements at the section's `L`, the names the model uses. -/

theorem runT_rinv (hK : ∀ n, (K.C.global n).2.label = none) : ∀ (tl : Bool) (t : Term) (hint : TyS) (s s' : SState) (r : Res), RInv L s →
    runT K ρ φ tl hint t s = some (r, s') → RInv L s' ∧ LoU s' r.2.label ∧ EnvLe s s' ∧ OrdKeep L s s' :=
  fun tl t hint s s' r => runT_rinvG K ρ φ hK tl t hint s s' r

theorem runAll_rinvT (hK : ∀ n, (K.C.global n).2.label = none) : ∀ (ts : List Term) (t : Term), t ∈ ts →
    ∀ (tl' : Bool) (hint : TyS) (s s' : SState) (r : Res), RInv L s → runT K ρ φ tl' hint t s = some (r, s') →
      RInv L s' ∧ LoU s' r.2.label ∧ EnvLe s s' ∧ OrdKeep L s s' :=
  fun ts t ht tl' hint s s' r => runAll_rinvTG K ρ φ hK ts t ht tl' hint s s' r

theorem runAll_rinv (hK : ∀ n, (K.C.global n).2.label = none) : ∀ (ts : List Term) (t : Term), t ∈ ts →
    ∀ (hint : TyS) (s s' : SState) (r : Res), RInv L s → run K ρ φ hint t s = some (r, s') →
      RInv L s' ∧ LoU s' r.2.label ∧ EnvLe s s' ∧ OrdKeep L s s' :=
  fun ts t ht hint s s' r => runAll_rinvG K ρ φ hK ts t ht hint s s' r

theorem runArgs_rinv (hK : ∀ n, (K.C.global n).2.label = none) (stmt : Bool) (fT : TyM) :
    ∀ (args : List Term) (earlier : List Sem) (s s' : SState) (rs : List Res), RInv L s →
      runArgs K ρ φ stmt fT earlier args s = some (rs, s') → RInv L s' ∧ EnvLe s s' ∧ OrdKeep L s s' :=
  fun args earlier s s' rs hi h => (fun x => ⟨x.1, x.2.1, x.2.2.1⟩) (runArgs_rinvG K ρ φ hK stmt fT args earlier s s' rs hi h)

theorem runFields_rinv (hK : ∀ n, (K.C.global n).2.label = none) (stmt : Bool) (d : IndDecl) (c : Nat) :
    ∀ (args : List Term) (i : Nat) (rh : Option Rec) (sol : List (Option Sem)) (earlier : List Sem) (s s' : SState)
      (fs : List Sem × List (Option Sem)), RInv L s →
      runFields K ρ φ stmt d c i rh sol earlier args s = some (fs, s') → RInv L s' ∧ EnvLe s s' ∧ OrdKeep L s s' :=
  fun args i rh sol earlier s s' fs => runFields_rinvG K ρ φ hK stmt d c args i rh sol earlier s s' fs

theorem runArm_rinv (hK : ∀ n, (K.C.global n).2.label = none) : ∀ (tl : Bool) (arms : List (Hint × Term)) (hint : TyS) (c : Nat)
    (s s' : SState) (r : Res), RInv L s → runArm K ρ φ tl hint c arms s = some (r, s') →
      RInv L s' ∧ LoU s' r.2.label ∧ EnvLe s s' ∧ OrdKeep L s s' :=
  fun tl arms hint c s s' r => runArm_rinvG K ρ φ hK tl arms hint c s s' r

/-- `runT_rinv` at a position that is not a tail. -/
theorem run_rinv (hK : ∀ n, (K.C.global n).2.label = none) (t : Term) (hint : TyS) (s s' : SState) (r : Res)
    (hi : RInv L s) (h : run K ρ φ hint t s = some (r, s')) :
    RInv L s' ∧ LoU s' r.2.label ∧ EnvLe s s' ∧ OrdKeep L s s' :=
  runT_rinv K ρ φ L hK false t hint s s' r hi h

end

end Ochr.Meaning
