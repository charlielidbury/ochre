import Ochr.Meaning.Strict.Match

/-!
# A block's call keeps the fundamental lemma (lead102)

`SM.blockCall` (D183, D187: a non-tail match on a number or on several constructors, `J`'s transported term, a sealed
block's call) runs its arguments, pushes the block's frame (the own-name slot, then each parameter holding its argument
at the argument's type), runs the body in tail position, pops the frame (the parameters' drops, the ends of the borrows
made in the frame, the frame's removal with the result's kept borrow parked below) and lends ([Lend]).
`fund_blockCall` composes the lemma at each: the arguments' (`ArgsGood`, from the caller), the push
(`sgood_pushBlockFrame`), the body's (the induction), the pop (`fund_popBlockFrame`), [Lend] (`sgood_setLent`).

THE ATTACK (why the frame cannot break the clause; lead102). The push binds each parameter to a result some run made
good, at that result's own type, its label recording that type (`LabOk`) and live or unread (`LoU`), which is exactly
what a `let` binds (`sgood_pushBindShaped`); the own-name slot holds `()` at `Unit`. The body is the induction. The pop
first drops the parameters as a `let` drops (`sgood_letDrop`, its ends checked, `DropTopOk`), then ends every borrow made
since the push or held in the frame (`EndsOk`, `sgood_foldOk`), so that, by holder counting (`SState.ends_hno`), the only
live label the frame still holds is the result's kept one; removing the frame then removes no other holder, so the live
labels, the typed futures and every position below the frame are as they were; the kept label's holder moves to a
temporary of the frame below holding the result, a member of the label's recorded type (the body's `LabOk`, `GoodRes`),
as `sgood_transfer` moves a holder. [Lend] changes only the lent sites. No state breaks it: a temporary of the frame
holding a borrow is ended with the frame; a result borrowing a by-move parameter has its label ended by the parameter's
drop, so nothing is kept (`blockKeep` reads liveness after the drops).
-/

namespace Ochr.Meaning.Strict
open Ochr.Meaning

section
variable {K : RunCtx} {ρ : Assignment} {φ : Future}

variable (K φ) in
/-- What a block's arguments leave: a good state, and each argument good, its label recording its type and live or
unread there. -/
def ArgsGood (s : SState) (args : List Res) : Prop :=
  SGood K.dm K.Γ φ s ∧ ∀ a ∈ args, GoodRes K.dm.read a ∧ LabOk K.dm s a ∧ LoU s a.2.label

/-- **A run keeps every existing label's recorded type and record** (BLOCK(D187), NEEDS A LEMMA: a whole-run induction
on `runT`'s measure, as `RunPresInd`'s; by reading, only a fresh label's `heldTy`/`heldMem` is ever written:
`SState.freshLoan`, `CallRef`'s copy at the fresh label). It carries an earlier argument's `LabOk` across a later
argument's run. -/
theorem runT_heldKeep {tl : Bool} {hint : TyS} {t : Term} {s s' : SState} {r : Res}
    (h : runT K ρ φ tl hint t s = some (r, s')) :
    ∀ l, l < s.nextLoan → s'.heldTy l = s.heldTy l ∧ s'.heldMem l = s.heldMem l := by
  sorry

/-- `pushBindShaped` keeps every label's record. -/
theorem held_pushBindShaped (s : SState) (b : SBinding) :
    (pushBindShaped s b).heldTy = s.heldTy ∧ (pushBindShaped s b).heldMem = s.heldMem := by
  unfold pushBindShaped
  split
  · simp only []
    split
    · simp [SState.pushBind, heldTy_takeLabel, heldMem_takeLabel]
    · simp [SState.pushBind, heldTy_takeLabel, heldMem_takeLabel]
  · simp [SState.pushBind]

/-- A new empty frame keeps the invariant: no position, value, type, holder or label changes. -/
theorem sgood_pushFrame {s : SState} (hs : SGood K.dm K.Γ φ s) : SGood K.dm K.Γ φ s.pushFrame := by
  have hlive : ∀ y, y ∈ s.pushFrame.liveLabels ↔ y ∈ s.liveLabels := fun y => SState.live_pushFrameB s y
  have hTF : ∀ ψ, TypedF K.dm K.Γ φ s.pushFrame ψ ↔ TypedF K.dm K.Γ φ s ψ := typedF_congr hlive rfl
  have hty : s.pushFrame.tyAt = s.tyAt := by
    funext p
    have e : s.pushFrame.env = s.env ++ [({} : SFrame)] := rfl
    cases p with
    | bind f i =>
      simp only [SState.tyAt, e]
      by_cases h : f < s.env.length
      · rw [List.getElem?_append_left h]
      · rw [List.getElem?_append_right (Nat.le_of_not_lt h), List.getElem?_eq_none (Nat.le_of_not_lt h)]
        cases f - s.env.length <;> simp
    | temp f i => rfl
  refine ⟨fun ψ hψ f i hp => ?_, fun ψ hψ p l hl => ?_, fun l hl => hs.held l ((hlive l).mp hl),
    fun f i l hl => ?_, SState.rinv_pushFrameB hs.acyc, fun p l h => hs.fresh p l ?_, fun p q l => hs.uniq p q l⟩
  · rw [hTF] at hψ; rw [SState.valAt_pushFrameB, hty]
    exact hs.bind ψ hψ f i ((SState.mem_positions_pushFrameB s _).mp hp)
  · rw [hTF] at hψ; rw [SState.valAt_pushFrameB]; exact hs.holder ψ hψ p l hl
  · rw [hty]; exact hs.holderTy f i l hl
  · obtain ⟨ψ, v, hne⟩ := h
    exact ⟨ψ, v, by simpa [SState.toMean, SState.valAt_pushFrameB] using hne⟩

/-- Pushing bindings, each of a value good at its type whose label records that type and is live or unread, keeps the
invariant. -/
theorem foldl_sgood_push : ∀ (bl : List SBinding) {s : SState}, SGood K.dm K.Γ φ s → s.env ≠ [] →
    (∀ b ∈ bl, ∃ v, b.val = (fun _ => v) ∧ GoodRes K.dm.read (v, b.ty) ∧ LabOk K.dm s (v, b.ty) ∧
      ∀ l, b.ty.label = some l → (s.Live l ∨ ∀ q, Indep l (s.valAt q)) ∧ l < s.nextLoan) →
    SGood K.dm K.Γ φ (bl.foldl pushBindShaped s)
  | [], _, hs, _, _ => hs
  | b :: bl, s, hs, hne, hb => by
    obtain ⟨v, hv, hg, hl, hlou⟩ := hb b (List.mem_cons_self ..)
    have hs' := sgood_pushBindShaped hs b hv hg hl hlou hne
    have hne' : (pushBindShaped s b).env ≠ [] := SState.env_ne_of_envPush (envPush_pushBindShaped s b) hne
    have hk := held_pushBindShaped s b
    refine foldl_sgood_push bl hs' hne' (fun b' hb' => ?_)
    obtain ⟨v', hv', hg', hl', hlou'⟩ := hb b' (List.mem_cons_of_mem _ hb')
    refine ⟨v', hv', hg', fun l h => ?_, fun l h => SState.lou1_pushBindShaped hs.acyc.2.2 hne b v hv (hlou' l h)⟩
    rw [hk.1, hk.2]; exact hl' l h

/-- **The push of a block's frame keeps the invariant** (BLOCK(D187), NEEDS A LEMMA): `pushBlockFrame` is `pushFrame`,
the own-name slot (`unitSlot`, `()` at `Unit`), then `pushBindShaped` of each parameter (`sgood_pushBindShaped` at each:
its argument's `GoodRes`, and its `LabOk`/`LoU` carried across the earlier pushes, which keep `heldTy`, `heldMem` and
every label's liveness, `live_pushBindShaped`). -/
theorem sgood_pushBlockFrame {s : SState} {args : List Res} (ha : ArgsGood K φ s args) (ds : List DeclInfo) :
    SGood K.dm K.Γ φ (pushBlockFrame ds args s) := by
  obtain ⟨hs, ha⟩ := ha
  rw [SState.pushBlockFrame_fold]
  have hs₁ := sgood_pushFrame hs
  have hne₁ : s.pushFrame.env ≠ [] := by simp [SState.pushFrame]
  have hs₀ : SGood K.dm K.Γ φ (pushBindShaped s.pushFrame unitSlot) :=
    sgood_pushBindShaped hs₁ unitSlot rfl (.inl ⟨(), rfl⟩) (fun l h => by cases h) (fun l h => by cases h) hne₁
  have hne₀ : (pushBindShaped s.pushFrame unitSlot).env ≠ [] :=
    SState.env_ne_of_envPush (envPush_pushBindShaped _ _) hne₁
  have hpb : s.pushFrame.pushBind unitSlot = pushBindShaped s.pushFrame unitSlot := rfl
  rw [hpb]
  have hk₀ := held_pushBindShaped s.pushFrame unitSlot
  refine foldl_sgood_push _ hs₀ hne₀ (fun b hb => ?_)
  obtain ⟨x, hx, rfl⟩ := List.mem_map.mp hb
  obtain ⟨hg, hl, hlou⟩ := ha x.2 (List.of_mem_zip hx).2
  refine ⟨_, rfl, hg, fun l h => ?_, fun l h => ?_⟩
  · rw [hk₀.1, hk₀.2]; exact hl l h
  · have hl₁ := hlou l h
    have hl₂ : (s.pushFrame.Live l ∨ ∀ q, Indep l (s.pushFrame.valAt q)) ∧ l < s.pushFrame.nextLoan :=
      ⟨hl₁.1.imp (SState.live_pushFrameB s l).mpr fun hu q => by rw [SState.valAt_pushFrameB]; exact hu q, hl₁.2⟩
    exact SState.lou1_pushBindShaped hs₁.acyc.2.2 hne₁ unitSlot _ rfl hl₂

/-- **The pop of a block's frame keeps the invariant and the result's label** (BLOCK(D187), NEEDS A LEMMA for the first
two conjuncts: the drops by `sgood_letDrop`, the ends by `sgood_foldOk`, the frame's removal as `sgood_transfer` with the
frame removed between the take and the park, its hypothesis by holder counting as `popBlockFrame_props`'s; `heldTy`
and `heldMem` are kept throughout, so the kept label still records the result's type). The third is `popBlockFrame_props`. -/
theorem fund_popBlockFrame {isRef : Bool} {start n : Nat} {r : Sem} {R : TyS} {s s' : SState} {keep : Option Nat}
    (hs : SGood K.dm K.Γ φ s) (hg : GoodRes K.dm.read (r, R)) (hl : LabOk K.dm s (r, R)) (hlou : LoU s R.label)
    (h : popBlockFrame K φ isRef start n r R.label s = some (s', keep)) :
    (SGood K.dm K.Γ φ s' ∧ LabOk K.dm s' (r, { R with label := keep })) ∧ LoU s' keep :=
  ⟨sorry, (popBlockFrame_props K φ (fun _ => True) hs.acyc h).2.1⟩

/-- **A block's call keeps the fundamental lemma**, given its arguments' and its body's. -/
theorem fund_blockCall {isRef : Bool} {ds : List DeclInfo} {argsRun : SM (List Res)} {bodyRun : SM Res}
    (hA : ∀ s args s₁, SGood K.dm K.Γ φ s → argsRun s = some (args, s₁) → ArgsGood K φ s₁ args)
    (hB : FundAt K.dm K.Γ φ bodyRun) : FundAt K.dm K.Γ φ (SM.blockCall K φ isRef ds argsRun bodyRun) := by
  intro s s' r hs h
  unfold SM.blockCall at h
  simp only [Bind.bind, Option.bind_eq_some_iff] at h
  obtain ⟨⟨args, s₃⟩, h3, ⟨⟨rv, R⟩, s₅⟩, h5, ⟨s₈, keep⟩, h8, h⟩ := h
  simp only [Pure.pure, Option.some.injEq] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  obtain ⟨hg, hl, hlou, hs₅⟩ := hB _ _ _ (sgood_pushBlockFrame (hA s args s₃ hs h3) ds) h5
  obtain ⟨⟨hs₈, hl₈⟩, hlou₈⟩ := fund_popBlockFrame hs₅ hg hl hlou h8
  rcases lendSites_eq (if isRef then ((args.filterMap (·.2.label)).flatMap s₃.lent).map fun x => { x with fill := true }
    else []) keep s₈ with e | ⟨k, xs, e⟩ <;> rw [e]
  · exact ⟨hg, hl₈, hlou₈, hs₈⟩
  · exact ⟨hg, fun l hl' => hl₈ l hl', lou_setLent.mpr hlou₈, sgood_setLent hs₈ k xs⟩


/-- A block's argument (`blockArg`): a place read (by move), a borrow (by `&`), an in-place read. -/
theorem fund_blockArg (hc : FundCtx K) (qk : Place × Nat) : Fund K ρ φ (blockArg qk) := by
  unfold blockArg
  split
  · exact fund_place hc _
  · exact fund_borrow hc _
  · intro tl hint s s' r hs h
    rw [runT] at h
    refine fund_erasedS ?_ s s' r hs h
    intro s s' r hs h
    rcases headOf_some' h with ⟨p, -, h⟩ | h
    · exact readPlace_fund_all p true s s' r hs h
    · exact fund_place hc _ false hint s s' r hs h

/-- The block's arguments' runs: a good state, each argument good with its label recording its type (carried across the
later arguments' runs, `runT_heldKeep`), and the earlier labels' records kept. -/
theorem fund_blockArgs_aux (hc : FundCtx K) : ∀ (caps : List (Place × Nat)) (s s₁ : SState) (args : List Res),
    SGood K.dm K.Γ φ s →
    SM.blockArgs (fun qk => runT K ρ φ false (.plain TyM.err) (blockArg qk)) caps s = some (args, s₁) →
    SGood K.dm K.Γ φ s₁ ∧ (∀ a ∈ args, GoodRes K.dm.read a ∧ LabOk K.dm s₁ a) ∧ s.nextLoan ≤ s₁.nextLoan ∧
      ∀ l, l < s.nextLoan → s₁.heldTy l = s.heldTy l ∧ s₁.heldMem l = s.heldMem l
  | [], s, s₁, args, hs, h => by
    simp only [SM.blockArgs] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SM.pure_some h)
    exact ⟨hs, (fun a ha => by cases ha), Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩⟩
  | qk :: qs, s, s₁, args, hs, h => by
    simp only [SM.blockArgs] at h
    obtain ⟨x, s₂, h2, h⟩ := SM.bind_some h
    obtain ⟨rs, s₃, h3, h⟩ := SM.bind_some h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SM.pure_some h)
    obtain ⟨hg, hl, hlou, hs₂⟩ := fund_blockArg hc qk false _ s s₂ x hs h2
    have hn₂ : s.nextLoan ≤ s₂.nextLoan :=
      (runT_rinvG K ρ φ (fun n => (hc.globals n).2) false _ _ s s₂ x (L := fun _ => True) hs.acyc h2).2.2.2.1
    have hk₂ := runT_heldKeep h2
    obtain ⟨hs₃, hrest, hn₃, hk₃⟩ := fund_blockArgs_aux hc qs s₂ _ rs hs₂ h3
    refine ⟨hs₃, fun a ha => ?_, Nat.le_trans hn₂ hn₃, fun l hl' => ?_⟩
    · rcases List.mem_cons.mp ha with rfl | ha
      · refine ⟨hg, fun l hl' => ?_⟩
        obtain ⟨e1, e2⟩ := hk₃ l (hlou l hl').2
        rw [e1, e2]; exact hl l hl'
      · exact hrest a ha
    · obtain ⟨e1, e2⟩ := hk₃ l (Nat.lt_of_lt_of_le hl' hn₂)
      obtain ⟨e3, e4⟩ := hk₂ l hl'
      exact ⟨e1.trans e3, e2.trans e4⟩

/-- **A block's arguments leave what its call asks** (`ArgsGood`): the labels live or unread by `blockArgs_props`. -/
theorem fund_blockArgs (hc : FundCtx K) (caps : List (Place × Nat)) (s s₁ : SState) (args : List Res)
    (hs : SGood K.dm K.Γ φ s)
    (h : SM.blockArgs (fun qk => runT K ρ φ false (.plain TyM.err) (blockArg qk)) caps s = some (args, s₁)) :
    ArgsGood K φ s₁ args := by
  obtain ⟨hs₁, ha, -, -⟩ := fund_blockArgs_aux hc caps s s₁ args hs h
  have hl := (blockArgs_props (fun qk L' s s' r hi h =>
    runT_rinvG K ρ φ (fun n => (hc.globals n).2) false _ _ s s' r hi h) caps hs.acyc h).2.2.2
  exact ⟨hs₁, fun a ha' => ⟨(ha a ha').1, (ha a ha').2, fun y hy => hl a ha' y hy⟩⟩


/-- A call's arguments' runs (`runArgs`, a statement argument on a copy with no label): as `fund_blockArgs_aux`. -/
theorem fund_runArgs_aux (hc : FundCtx K) (stmt : Bool) (fT : TyM) : ∀ (args : List Term), (∀ a ∈ args, Fund K ρ φ a) →
    ∀ (earlier : List Sem) (s s₁ : SState) (rs : List Res), SGood K.dm K.Γ φ s →
    runArgs K ρ φ stmt fT earlier args s = some (rs, s₁) →
    SGood K.dm K.Γ φ s₁ ∧ (∀ a ∈ rs, GoodRes K.dm.read a ∧ LabOk K.dm s₁ a) ∧ s.nextLoan ≤ s₁.nextLoan ∧
      ∀ l, l < s.nextLoan → s₁.heldTy l = s.heldTy l ∧ s₁.heldMem l = s.heldMem l
  | [], _, earlier, s, s₁, rs, hs, h => by
    simp only [runArgs] at h
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SM.pure_some h)
    exact ⟨hs, (fun a ha => by cases ha), Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩⟩
  | a :: as, ha, earlier, s, s₁, rs, hs, h => by
    simp only [runArgs] at h
    obtain ⟨x, s₂, h1, h2⟩ := SM.bind_some h
    obtain ⟨y, s₃, h3, h4⟩ := SM.bind_some h2
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (SM.pure_some h4)
    have hx : GoodRes K.dm.read x ∧ LabOk K.dm s₂ x ∧ LoU s₂ x.2.label ∧ SGood K.dm K.Γ φ s₂ ∧
        s.nextLoan ≤ s₂.nextLoan ∧ ∀ l, l < s.nextLoan → s₂.heldTy l = s.heldTy l ∧ s₂.heldMem l = s.heldMem l := by
      rcases SM.stmtIf_some h1 with ⟨-, h1⟩ | ⟨-, rfl, hnl, r₀, s₀, h0, rfl⟩
      · obtain ⟨hg, hl, hlou, hs₂⟩ := ha a (List.mem_cons_self ..) false _ s s₂ x hs h1
        exact ⟨hg, hl, hlou, hs₂,
          (runT_rinvG K ρ φ (fun n => (hc.globals n).2) false _ _ s s₂ x (L := fun _ => True) hs.acyc h1).2.2.2.1,
          runT_heldKeep h1⟩
      · obtain ⟨hg, -, -, -⟩ := ha a (List.mem_cons_self ..) false _ _ s₀ r₀ hs h0
        exact ⟨hg, fun l hl => by simp at hl, fun l hl => by simp at hl, hs, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩⟩
    obtain ⟨hg, hl, hlou, hs₂, hn₂, hk₂⟩ := hx
    obtain ⟨hs₃, hrest, hn₃, hk₃⟩ :=
      fund_runArgs_aux hc stmt fT as (fun b hb => ha b (List.mem_cons_of_mem _ hb)) _ s₂ _ y hs₂ h3
    refine ⟨hs₃, fun b hb => ?_, Nat.le_trans hn₂ hn₃, fun l hl' => ?_⟩
    · rcases List.mem_cons.mp hb with rfl | hb
      · refine ⟨hg, fun l hl' => ?_⟩
        obtain ⟨e1, e2⟩ := hk₃ l (hlou l hl').2
        rw [e1, e2]; exact hl l hl'
      · exact hrest b hb
    · obtain ⟨e1, e2⟩ := hk₃ l (Nat.lt_of_lt_of_le hl' hn₂)
      obtain ⟨e3, e4⟩ := hk₂ l hl'
      exact ⟨e1.trans e3, e2.trans e4⟩

/-- **A sealed block's call's arguments leave what its call asks** (`ArgsGood`; the labels by `runArgs_rinvG`). -/
theorem fund_runArgs (hc : FundCtx K) (stmt : Bool) (fT : TyM) (args : List Term) (ha : ∀ a ∈ args, Fund K ρ φ a)
    (s s₁ : SState) (rs : List Res) (hs : SGood K.dm K.Γ φ s) (h : runArgs K ρ φ stmt fT [] args s = some (rs, s₁)) :
    ArgsGood K φ s₁ rs := by
  obtain ⟨hs₁, hg, -, -⟩ := fund_runArgs_aux hc stmt fT args ha [] s s₁ rs hs h
  have hl := (runArgs_rinvG K ρ φ (fun n => (hc.globals n).2) stmt fT args [] s s₁ rs hs.acyc h).2.2.2
  exact ⟨hs₁, fun a ha' => ⟨(hg a ha').1, (hg a ha').2, fun y hy => hl a ha' y hy⟩⟩


/-- **A call**: the head (a place read in place, or a run), the arguments, then the application: its
result is a member of the type it is given (`callOf_res_mem`, from `ApplyMem.app_mem'`), the state is
`callOfS_sgood`'s, a returned borrow's label is parked (`callOfS_lou`). -/
theorem fund_call (_hc : FundCtx K) {f : Term} {args : List Term} {hd : Bool} (hf : Fund K ρ φ f)
    (hargs : ∀ a ∈ args, Fund K ρ φ a)
    (hsb : ∀ x, blockHead? f = some x → Fund K ρ φ x.1.1 ∧ Fund K ρ φ x.1.2.1) :
    Fund K ρ φ (.call f args hd) := fun tl hint => by
  intro s s' r hs h
  rw [runT] at h
  refine fund_erasedS ?_ s s' r hs h
  intro s₀ s₃ r₀ hs₀ h₀
  cases hbh : blockHead? f with
  | some x =>
    -- a sealed block's call (`SM.blockCall` at its arguments, its body at its codomain): the arguments
    -- (`fund_runArgs`), the frame and [Lend] (`fund_blockCall`), the body's run by `Fund` at the body (`hsb`: the
    -- induction at the measure, the body's `valsOk` from the head's, `Term.valsOk_blockHead`); the codomain is only read
    -- for the body's hint
    rcases x with ⟨⟨body, c, ds⟩, hw⟩
    simp only [hbh] at h₀
    exact fund_blockCall (fun s' rs s₁ hs h => fund_runArgs _hc _ _ args hargs s' s₁ rs hs h)
      (fun s s' r hs h => (hsb _ hbh).1 true _ s s' r hs h) _ _ _ hs₀ h₀
  | none =>
  simp only [hbh] at h₀
  obtain ⟨fv, s₁, h1, h2⟩ := SM.bind_some h₀
  have hfv : GoodRes K.dm.read fv ∧ SGood K.dm K.Γ φ s₁ := by
    rcases headOf_some' h1 with ⟨p, -, h1⟩ | h1
    · obtain ⟨hg, -, -, hs'⟩ := readPlace_fund_all p true s₀ s₁ fv hs₀ h1; exact ⟨hg, hs'⟩
    · obtain ⟨hg, -, -, hs'⟩ := hf false _ s₀ s₁ fv hs₀ h1; exact ⟨hg, hs'⟩
  obtain ⟨as, s₂, h3, h4⟩ := SM.bind_some h2
  have hs₂ := runArgsS_pres _ _ args hargs [] s₁ s₂ as hfv.2 h3
  obtain ⟨ht, h5⟩ := open Classical in ite_none_some h4
  obtain ⟨s₄, h6⟩ := callOfS_res h5
  obtain ⟨hlab, hs₃⟩ := callOfS_sgood hs₂ hfv.1 ht h5
  exact ⟨.inl (callOf_res_mem hfv.1 h6), hlab, callOfS_lou hs₂.acyc.2.2 h5, hs₃⟩

end

end Ochr.Meaning.Strict
