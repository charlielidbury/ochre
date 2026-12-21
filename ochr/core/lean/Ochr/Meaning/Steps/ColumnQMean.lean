import Ochr.Meaning.Steps.ColumnQRun

/-!
# The column `Q`: the match run directly, and the closed-off block's meaning (lead18, 2026-11-21; docs/31 D137)

`runMatchQ`: the reference's run of the match NOT in tail position ([Entry], one arm, the join) from every state
reading like `Q`'s start (`ColumnP.RefP`). `mean_vQ`: the meaning of the checker's sealed block `⌈anonQ(σ0)⌉` is the
result of calling the closure `anonQ` means at `ρ σ0`, and that call runs `matchQ` in tail position in the closure's
frame (`FrameJ2.closureJ2`), which `ColumnP.runP` computes. Both give `ρ σ0 - 1`.
-/

namespace Ochr.Meaning.Steps.Form.ColumnQ

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Strict.Witness
open Ochr.Meaning.Steps.Form.ColumnI (piNat nB psI outI selfTy selfSem)
open Ochr.Meaning.Steps.Form.ColumnP (RIu pn0 ParDecP RefJ RefP dropN setN0 nBot)

/-! ## The match, run directly -/

section
variable {K : RunCtx} {ρ : Assignment} {φ : Future} {g : Sem} {s : SState}

/-- The join's drop of `n` after the arm's move of `n.0` leaves what the drop alone leaves: `n` moved. -/
theorem dropN_setN0 (K : RunCtx) (s : SState) : dropN K (setN0 K s) = dropN K s := by
  unfold dropN setN0
  have hv : ∀ (s' : SState), (fun φ' => (Sem.updAt K.dm K.Γ (s'.tyAt (.bind 1 1)) (fun _ => Sem.moved) []
      (s'.valAt (.bind 1 1) φ')).getD .err) = fun _ => Sem.moved := fun s' => by
    funext φ'; rw [Sem.updAt.eq_def]; rfl
  rw [hv, hv]
  simp only [SState.setAt, List.modify_modify_eq]
  congr 2
  funext fr
  simp only [Function.comp_apply, List.modify_modify_eq]
  rfl

-- lead100 (R1): `entryQ` ([Entry] at `Q`'s match through `matchEntry`) DELETED with `matchEntry`: the match is its
-- block's call now (`SM.blockCall`), whose entry is `entryAccess` at the same captures.

/-- **The match, not in tail position, at both tags** (as `ColumnP.runP`, with [Entry] first): on `0` the arm `Z`, on
`a + 1` the arm's read of `n.0`; then the join's drop of `n`. The state after is `n` moved in both. -/
theorem runMatchQ (hd : ParDecQ K.D) (h : RefP ρ φ g s RIu) (hg : ∀ q, Sem.movedIn g q = []) (hint : TyS) :
    (ρ 0 = .el0 Nat 0 → runT K ρ φ false hint matchQ s = some ((.el0 Nat 0, .plain TyM.nat), dropN K s)) ∧
    (∀ a, ρ 0 = .el0 Nat (a + 1) →
      runT K ρ φ false hint matchQ s = some ((.el0 Nat a, .plain TyM.nat), dropN K s)) := by
  -- BLOCK(D187): not in tail position the match is its block's call (`SM.blockCall`): [Entry] at `n` by move (no
  -- change), the argument `n` moved (`n` reads moved after), the frame with the parameter holding `ρ σ0`, the body
  -- (the match renamed) at tail ( `ColumnP.runP`'s computation in the frame), the pop and no lending. Owed: the block's
  -- unfolding at this state, and that the state after the pop is `dropN K s` (the frame's removal and the argument's
  -- temporary; MAY BE FALSE as stated, up to the moved argument's parked temporary)
  sorry

/-- **`Q`'s body, run directly**: `S(ρ σ0 - 1)` at `Nat`, `n` moved. -/
theorem runBodyQ (hd : ParDecQ K.D) (h : RefP ρ φ g s RIu) (hg : ∀ q, Sem.movedIn g q = []) (tl : Bool) (hint : TyS)
    {m : Nat} (h0 : ρ 0 = .el0 Nat m) :
    runT K ρ φ tl hint bodyQ s = some ((.el0 Nat (m - 1 + 1), .plain TyM.nat), dropN K s) := by
  have hfl : K.D.flags (scopeOf s) (.succ matchQ) = (false, false) := by rw [h.scope]; exact hd.flBody
  have hm : runT K ρ φ false (.plain TyM.err) matchQ s = some ((.el0 Nat (m - 1), .plain TyM.nat), dropN K s) := by
    obtain ⟨hZ, hS⟩ := runMatchQ (K := K) hd h hg (.plain TyM.err)
    cases m with
    | zero => exact hZ h0
    | succ a => exact hS a h0
  show runT K ρ φ tl hint (.succ matchQ) s = _
  rw [runT_succ_of _ _ _ s hfl hm rfl]
  unfold SM.strictS
  have hsu : (Sem.el0 Nat (m - 1)).succ = .el0 Nat (m - 1 + 1) := by rw [Sem.succ, Sem.asNat_el0]
  have hc : (Sem.el0 Nat (m - 1)).succ ∈ₛ[K.dm.read] (TyS.plain TyM.nat).m := by rw [hsu]; exact ⟨m - 1 + 1, rfl⟩
  dsimp only; rw [if_pos hc, hsu]

end

/-! ## What the closed-off block means -/

section
variable {K : RunCtx} {ρ : Assignment} {φ : Future}

theorem runT_valNat (tl : Bool) (h : TyS) (s : SState) :
    runT K ρ φ tl h (.val .tNat) s = some ((.ty TyM.nat, { tyUniv (.ty TyM.nat) with label := none }), s) := by
  rw [runT_val_def' (v := .tNat), valT, meanV]  -- REFOUND (lead99): valT and meanV by their equations
  exact if_pos (.inl ⟨⟨Nat, Code0.nat, rfl⟩, rfl⟩)

theorem bindsOf_valNat (s : SState) (hd : K.D.paramDecls (scopeOf s) [.val .tNat] = [.other]) :
    bindsOf K ρ φ s [.val .tNat] = [(fun _ => .plain TyM.nat, .other)] := by
  unfold bindsOf; rw [hd]
  simp only [runBinds, mkBind, runT_valNat]
  rfl

theorem codOf_valNat (s : SState) (bs : List PBind) (rs : List Bool) : codOf K ρ φ s bs rs (.val .tNat) = outI := by
  unfold codOf; simp only [Term.refBody, Term.isRefTy, run, runT_valNat]; all_goals rfl  -- REFOUND (lead99)

theorem runDoms_valNat (s : SState) (hd : K.D.paramDecls (scopeOf s) [.val .tNat] = [.other]) :
    runDoms K ρ φ s [.val .tNat] = psI := by
  unfold runDoms; rw [bindsOf_valNat s hd]; rfl

/-- The binders and codomain the `.fix` clause reads the block's signature at, from the empty state. -/
noncomputable def fbA (K : RunCtx) (ρ : Assignment) (φ : Future) : List PBind × PBind :=
  (bindsOf K ρ φ (emptyState 0) [.val .tNat],
    fixCod K ρ φ (emptyState 0) (bindsOf K ρ φ (emptyState 0) [.val .tNat]) ([.val .tNat].map Term.isRefTy) (.val .tNat),
    K.D.typeDecl (K.D.teleDecls (scopeOf (emptyState 0)) [.val .tNat]) (.val .tNat))

/-- **The block's function** (no `by`: one run of its body, `()` in the slot; R-dec, docs/31 D296). -/
noncomputable def gA (K : RunCtx) (ρ : Assignment) (φ : Future) : List Sem → Option BodyOut :=
  fixG K ρ φ (fbA K ρ φ) 1 (emptyState 0) psI outI (piTyAt K.dm.read 1 psI outI) 0 none matchQ

theorem paramDecls_A (hd : ParDecQ K.D) : K.D.paramDecls (scopeOf (emptyState 0)) [.val .tNat] = [.other] := by
  show K.D.paramDecls [] [.val .tNat] = [.other]
  simp [Decisions.paramDecls, Decisions.teleDecls, hd.td0]

/-- **The block's body in its closure's frame, at every number**: `fixBodyU` starts from `FrameJ2.closureJ2 a` (the
frame `[{}, {_ ↦ (), n ↦ a}]`) and the body `matchQ` runs there in tail position (`ColumnP.runP`): `a - 1`, no
final. -/
theorem gA_run (hd : ParDecQ K.D) (a : Nat) : gA K ρ φ [.el0 Nat a] = some ⟨.el0 Nat (a - 1), [], none⟩ := by
  have h1 : (fbA K ρ φ).1 = [(fun _ => .plain TyM.nat, .other)] := bindsOf_valNat _ (paramDecls_A hd)
  have h2 : (fbA K ρ φ).2.2 = .other := by
    show K.D.typeDecl (K.D.teleDecls [] [.val .tNat]) (.val .tNat) = .other
    simp [Decisions.teleDecls, hd.td0, hd.td1]
  have hst : ([Sem.el0 Nat a].zip psI).foldl (fixStep (fbA K ρ φ))
      ((emptyState 0).under.pushBind unitSlot, [], []) = (FrameJ2.closureJ2 K.dm.read φ a, [.el0 Nat a], []) := by
    simp only [psI, List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil, fixStep, h1,
      Bool.false_eq_true, if_false, List.length_nil, List.getElem?_cons_zero, List.nil_append]
    rfl
  have hP := CallJ2.refP_closureJ2 K.dm.read φ a
  obtain ⟨hZ, hS⟩ := ColumnP.runP (K := K) hd.p hP (fun _ => rfl) ((fbA K ρ φ).2.1 [.el0 Nat a])
  have hl : ∀ s', (s' = dropN K (FrameJ2.closureJ2 K.dm.read φ a) ∨ s' = dropN K (setN0 K (FrameJ2.closureJ2 K.dm.read φ a))) →
      s'.liveLabels = [] := by
    intro s' hs'
    have hc : (FrameJ2.closureJ2 K.dm.read φ a).liveLabels = [] := hP.live
    rcases hs' with rfl | rfl
    · unfold dropN; rw [Strict.liveLabels_setAt]; exact hc
    · unfold dropN; rw [Strict.liveLabels_setAt]; unfold setN0; rw [Strict.liveLabels_setAt]; exact hc
  show fixBodyU K ρ φ (fbA K ρ φ) (emptyState 0) psI outI 0 matchQ [.el0 Nat a] = _
  unfold fixBodyU fixBodyWith
  dsimp only
  rw [hst]
  dsimp only
  rw [h2, fnErasedD_other, SM.bodyRun_false]     -- main's D142: `Q` returns data
  rw [ColumnP.runT_bodyP K ρ (fun _ => .el0 Nat a) ((fbA K ρ φ).2.1 [.el0 Nat a]) ((fbA K ρ φ).2.1 [.el0 Nat a])]
  cases a with
  | zero =>
    rw [hZ rfl]; dsimp only; rw [hl _ (.inl rfl)]
    simp [ColumnI.endsOk_nil]
    rfl
  | succ a =>
    rw [hS a rfl]; dsimp only; rw [hl _ (.inr rfl)]
    simp [ColumnI.endsOk_nil]
    rfl

theorem gA_tot (hd : ParDecQ K.D) :
    ∀ args, DomMembers K.dm.read psI args →
      ∃ o, gA K ρ φ args = some o ∧ OutGood K.dm.read psI outI args o ∧ o.finals.length = (psI.filter (·.isRef)).length := by
  intro args ha
  obtain ⟨m, rfl⟩ := ColumnR.domMembers_one ha
  refine ⟨_, gA_run hd m, ⟨⟨m - 1, rfl⟩, fun i d hi hd' => ?_⟩, rfl⟩
  rcases i with _ | i
  · simp [psI] at hi; subst hi; cases hd'
  · simp [psI] at hi

/-- The block's closure is a member of `Π(n : Nat). Nat`. -/
theorem gA_mem (hd : ParDecQ K.D) : closureAt K.dm.read 1 φ psI outI (gA K ρ φ) ∈ₛ[K.dm.read] piTyAt K.dm.read 1 psI outI :=
  closure_mem_of_total' K.dm.read 1 φ psI outI _ ⟨Nat.le_refl 1, by omega⟩ rfl (fun _ _ => Nat.le_refl 1) (gA_tot hd)

theorem gA_ne_err (hd : ParDecQ K.D) : closureAt K.dm.read 1 φ psI outI (gA K ρ φ) ≠ .err := by
  have hm := gA_mem (ρ := ρ) (φ := φ) hd
  revert hm
  show closureL (lvl0 K.dm.read) φ (telL (lvl0 K.dm.read) psI [] PUnit outI).2 _ ∈ₛ[K.dm.read] _ →
    closureL (lvl0 K.dm.read) φ (telL (lvl0 K.dm.read) psI [] PUnit outI).2 _ ≠ .err
  unfold closureL
  split
  · intro _ e; simp [lvl0] at e
  · intro h; exact absurd h (ClosureCE.err_not_mem_pi K.dm.read _ _)

/-- **The block's code means its closure**: `anonQ`'s `.fix`, run from the empty state, forms the closure of `gA`, a
member of `Π(n : Nat). Nat`, and leaves the state as it was. -/
theorem runT_anonFix (hd : ParDecQ K.D) (tl : Bool) (hint : TyS) :
    runT K ρ φ tl hint anonFix (emptyState 0) =
      some ((closureAt K.dm.read 1 φ psI outI (gA K ρ φ), .plain (piTyAt K.dm.read 1 psI outI)), emptyState 0) := by
  have hpd := paramDecls_A (K := K) hd
  have hsort : fixSort K (emptyState 0) [⟨"n"⟩] [.val .tNat] (.val .tNat) = 1 := hd.srt
  have hty : fixTy K ρ φ (emptyState 0) [⟨"n"⟩] [.val .tNat] (.val .tNat) = piTyAt K.dm.read 1 psI outI := by
    unfold fixTy; rw [hsort, runDoms_valNat _ hpd, codOf_valNat]
  have hclo : fixClo K ρ φ (emptyState 0) [⟨"n"⟩] [.val .tNat] (.val .tNat) none matchQ =
      closureAt K.dm.read 1 φ psI outI (gA K ρ φ) := by
    unfold fixClo
    rw [hty, hsort, runDoms_valNat _ hpd, codOf_valNat]
    rfl
  have hrun := run_fix_of_mem (K := K) (ρ := ρ) (φ := φ) tl hint ⟨"_"⟩ [⟨"n"⟩] [.val .tNat] (.val .tNat) none matchQ
    (emptyState 0) hd.flFix (by rw [show capOrder (.fix ⟨"_"⟩ [⟨"n"⟩] [.val .tNat] (.val .tNat) none matchQ) = [] from rfl]; trivial)
    (by rw [hty, hclo]; exact gA_mem hd)
    (by rw [runDoms_valNat _ hpd, codOf_valNat]; exact ⟨rfl, fun _ _ => rfl⟩)
  show runT K ρ φ tl hint (.fix ⟨"_"⟩ [⟨"n"⟩] [.val .tNat] (.val .tNat) none matchQ) (emptyState 0) = _
  rw [hrun, hclo, hty]
  rfl

/-- **The call `anonQ(a)`**, at any number `a` (of any recorded type): `a - 1` at `Nat`, the state as it was. -/
theorem callOf_A (hd : ParDecQ K.D) (a : Nat) (T : TyS) (hT : T.label = none) (s : SState) :
    callOf K.dm.read (closureAt K.dm.read 1 φ psI outI (gA K ρ φ), .plain (piTyAt K.dm.read 1 psI outI)) [(.el0 Nat a, T)] s =
      some ((.el0 Nat (a - 1), .plain TyM.nat), s) := by
  obtain ⟨s', hs'⟩ := closure_apply' K.dm.read 1 φ psI outI (gA K ρ φ) ⟨Nat.le_refl 1, by omega⟩ rfl
    (fun _ _ => Nat.le_refl 1) (gA_tot hd) [(.el0 Nat a, T)] s ⟨.el0 Nat (a - 1), [], none⟩
    (ColumnR.domMembers_nat K.dm.read a)
    (fun i d hd' => by rcases i with _ | i <;> simp [psI] at hd'; subst hd'; exact Nat.le_refl 1)
    trivial (gA_run hd a)
  have hss : s' = s := ColumnJ.callOf_unlabelled_state _ _ _ _ _ _ hs' (fun a ha => by simp at ha; subst ha; exact hT) rfl
  subst hss
  exact hs'

/-- **What the block's closure value means** (docs/31 D137, after ruling (A): `CapsOk` reads the captures against the
first `caps.length` readings only; the block's parameter reading in `rd` is not a capture's): the closure of `gA`. Before
the ruling this was `err` (`CapsOk [] [_]` was `False`): every closed-off block that took a place meant `err`. -/
theorem meanV_anonQ (hd : ParDecQ K.D) (hint : TyS) :
    meanV K ρ φ hint anonQ = closureAt K.dm.read 1 φ psI outI (gA K ρ φ) := by
  show meanV K ρ φ hint (.clo [] anonFix [(.other, .tNat)]) = _
  rw [meanV, if_pos (by simp only [capsVals, capsTys]; exact trivial)]  -- REFOUND (lead99): the captures by their equations
  have hs0 : stateOf 0 (capsState (capsVals K ρ φ []) (capsTys K ρ φ [(.other, .tNat)])) = emptyState 0 := by
    simp only [capsVals, capsTys]; rfl
  rw [hs0, runT_anonFix hd]

/-- **The sealed block's run**: the call of the closure `anonQ` means, at `ρ σ0`. -/
theorem runT_sealQ (hd : ParDecQ K.D) (h : TyS) {m : Nat} (h0 : ρ 0 = .el0 Nat m) :
    runT K ρ φ false h sealQ (emptyState 0) = some ((.el0 Nat (m - 1), .plain TyM.nat), emptyState 0) := by
  have h1 : runT K ρ φ false (TyS.plain TyM.err) (Term.val anonQ) (emptyState 0) =
      some ((closureAt K.dm.read 1 φ psI outI (gA K ρ φ), .plain (piTyAt K.dm.read 1 psI outI)), emptyState 0) := by
    show runT K ρ φ false (TyS.plain TyM.err) (Term.val (.clo [] anonFix [(.other, .tNat)])) (emptyState 0) = _
    unfold runT
    show strictVal K.dm.read (.clo [] anonFix [(.other, .tNat)]) (meanV K ρ φ (.plain TyM.err) anonQ, _) (emptyState 0) = _
    rw [meanV_anonQ hd]
    have hs0 : stateOf 0 (capsState (capsVals K ρ φ []) (capsTys K ρ φ [(.other, .tNat)])) = emptyState 0 := by
      simp only [capsVals, capsTys]; rfl  -- REFOUND (lead99)
    simp only [strictVal, gA_ne_err hd, if_false, hs0, runT_anonFix hd]
    rfl
  have h2 : ∀ T, runArgs K ρ φ false T [] [Term.val (.abs 0)] (emptyState 0) =
      some ([(ρ 0, { K.Δ 0 with label := none })], emptyState 0) := by
    intro T
    rw [runArgs]
    simp only [Bool.false_and, SM.stmtIf, Bool.false_eq_true, if_false, Bind.bind]
    rw [runT, meanV]; simp only [runArgs]; rfl  -- REFOUND (lead99): meanV and the rest's runArgs by their equations
  -- BLOCK(D187): `anonQ` is a sealed block's head (`blockHead?`: no captures, no `by`, a reading recorded for its
  -- parameter), so the reference calls it as the block it is (`SM.blockCall` at the argument `ρ σ0`, its body `matchQ`
  -- renamed at its codomain's meaning, in tail position), not through the closure's meaning (`callOf_A`, the proof as it
  -- stood). Owed: the block's unfolding here (the frame pushed on `emptyState 0`, `ColumnP.runP`'s computation in the
  -- frame, the pop back to a state equal to `emptyState 0`: the shape after the removal is `none` everywhere, by `funext`).
  -- MECHANICAL, likely true
  have _ := h1; have _ := h2
  sorry

/-- **What the checker's closed-off block means**: `⌈anonQ(σ0)⌉` means `ρ σ0 - 1` wherever `ρ σ0` is a number, at every
hint: the reference's direct run of the match (`runMatchQ`) gives the same, at every assignment. -/
theorem mean_vQ (hd : ParDecQ K.D) (hint : TyS) {m : Nat} (h0 : ρ 0 = .el0 Nat m) :
    meanV K ρ φ hint vQ = .el0 Nat (m - 1) := by
  rw [show vQ = .sealed sealQ from rfl, meanV]  -- REFOUND (lead99): meanV at the sealed program by its equation
  show (match runT K ρ φ false hint sealQ (emptyState 0) with
    | some ((v, _), _) => (open Classical in if v.whole then v else .err)
    | none => .err) = _
  rw [runT_sealQ hd hint h0]
  -- lead94 (the sealed meaning measured): the run's value is a number, whole
  exact if_pos (c := Sem.whole (Sem.el0 Nat (m - 1))) (by simp [Sem.whole])

end

end Ochr.Meaning.Steps.Form.ColumnQ
