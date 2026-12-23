import Ochr.Meaning.Steps.StepValFacts
import Ochr.Meaning.Steps.MasterLeaf
import Ochr.Meaning.Steps.MovedPlace
import Ochr.Meaning.Steps.EmbAnchor

/-!
# `StepVal`: the checker's inversion at `.val`, and the kinds that come out PROVED (lead78, docs/31 D399)

The inversion (`ValInvG`, a fact about the checker alone) is what the sweep shows (rows V07/V08): the value returned is
the embedded one, the end state's kernel is the start's, the mode and the frames are kept, and the type returned is
none, the checker's own type of the value (`valType?` at the start), or the hint where the value has none of its own
(`⋆`, a loan) or `valType?` gives none. From it, at a number and at `()`, `EvalAt` holds with the extension the
identity: those two kinds assume the inversion and nothing else.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Machine

/-- **The class outside the embedded value's step** (lead170; the orchestrator's ruling (1) of 23 December): the
embedded value is a proof token `⋆` or a hole `⊥`, whose type is the hint, and the hint is DEFERRED, `⋄hint(P, ws)`
(D124's `hintLater`, made only by an in-place call's untyped body run, `runBodyCore`), recognised on the checker's side
as `forceHint` recognises it (`deferredHint?`; the sweep's `deferred` on the hint, row VK01d, is the same shape test).
Why it is outside: the checker forces the hint (`declCallType P ws`, its arguments bound at `etaUnit`), the reference
reads `hintM` (the codomain's run at the arguments' MEANINGS), and nothing says the arguments are members of `P`'s
domains (lead164's (H): `⋆` at `⋄hint(Π(u : Unit). u = u, [⋆])`, the checker's `() = ()` against the reference's
`err`); and `ValInvG`'s kernel conjunct is doubtful there (forcing evaluates a codomain on a private copy that keeps new
unknowns). MEASURED: no run of the whole suite evaluates an embedded `⋆` or `⊥` at a deferred hint (sweep row VK01d).
The class is stated, not proved: what it will need is the hint's premise `HintOk` (each argument's meaning a member of
its domain at the earlier ones, from the reference call's success) and the induction hypothesis at the forcing
(lead165's paper). -/
def ValDeferredHole (w : Value) (hint : Option Value) : Prop :=
  (w = .proof ∨ w = .bot) ∧ ∃ T, hint = some T ∧ (deferredHint? T).isSome = true

/-- Outside the class: a value that is neither `⋆` nor `⊥`. PROVED. -/
theorem not_valDeferredHole_of {w : Value} {hint : Option Value} (h1 : w ≠ .proof) (h2 : w ≠ .bot) :
    ¬ ValDeferredHole w hint := fun h => h.1.elim h1 h2

/-- Outside the class: no hint. PROVED. -/
theorem not_valDeferredHole_none {w : Value} : ¬ ValDeferredHole w none := fun ⟨_, _, e, _⟩ => by cases e

/-- (VI) **The checker's inversion at `.val`** (a fact about the CHECKER alone; SWEPT: rows V07/V08 at every successful
plain-mode `.val` run, 1 + 14 + 7,286 + 3 + 799 + 2,654 + 3,795 + 13,170 + 1,966 gated, the value returned is `w` and
the end kernel is the start's; the mode and frames: rows X01-X04 at every run; the type: `evalCore`'s `.val` clause
read).
RESTATED (lead165, the orchestrator's ruling (V), 23 December; lead164's attack): the type returned where the value has
none of its own is the FORCED hint, not the hint: `evalCore`'s `.val` arm runs `forceHint` first (Machine.lean, D124),
which at a deferred hint `⋄hint(P, ws)` (`hintLater`, made by an in-place call's body run, `runBodyCore`) computes the
codomain of `P` at `ws` (`declCallType`, on a private copy); at every other hint it is the hint itself at the same state
(`forceHint_plain`, PROVED). As first stated (`hint = some T`) it was false at every deferred hint (`⋆` at
`⋄hint(Π(n : Nat). n = n, [0])` returns `0 = 0`). Its consumers read only the shape of the type, not the hint's equation.
THE KERNEL CONJUNCT (lead164 doubted it): `forceHint` at a deferred hint runs `privately`, whose `restoreKeep` keeps the
private run's new unknowns, loans and records; so `Kern st st'` fails at a deferred hint whose codomain's evaluation makes
one (argued possible; NOT constructed; never observed: sweep row V07b, no `.val` run of the whole suite leaves any). Kept
as stated, its standing in `OPEN.md` row 98; if a state is found, the repair is structural: the step at a deferred hint
evaluates the codomain, so it needs the induction hypothesis at that run (an extension for the new unknowns).
ITS CLASS (lead170, the orchestrator's ruling (1), 23 December): not `⋆` or `⊥` at a deferred hint
(`¬ ValDeferredHole w hint`), the class the embedded value's step covers. The kernel conjunct's doubt is NOT wholly
inside that class: the checker forces the hint at EVERY typed run and every untyped run that wants a type, whatever the
value (Machine.lean's `.val` arm: `let hint ← forceHint fuel' hint` before the match on the value), so a number at a
deferred hint forces the codomain too (OPEN.md row 98). -/
def ValInvG : Prop :=
  ∀ (n : Nat) (typed : Bool) (w : Value) (hint given : Option Value) (st st' : MState) (bh : Nat) (v : Value)
    (T? : Option Value),
    ModeR st →
    -- lead170 (ruling (1)): the class
    ¬ ValDeferredHole w hint →
    Runs (Ochr.eval n typed (.val w) hint given) st bh (v, T?) st' →
    v = w ∧ Kern st st' ∧ ModeEq st st' ∧ st'.env.size = st.env.size ∧
    (T? = none ∨ ∃ T, T? = some T ∧
      ((∃ k b st'', Runs (Ochr.valType? k w) st b (some T) st'') ∨
       ((∃ k₀ b₀ s₀, Runs (Ochr.forceHint k₀ hint) st b₀ (some T) s₀) ∧
        (w = .proof ∨ (∃ l, w = .loan l) ∨ ∃ k b st'', Runs (Ochr.valType? k w) st b none st''))))

/-- **`forceHint` at a hint that is not deferred is the hint itself, at the same state** (PROVED; Machine.lean's
`forceHint`: only `⋄hint(P, ws)` is computed). -/
theorem forceHint_plain {k b : Nat} {hint H : Option Value} {st s₀ : MState}
    (hd : ∀ P as, hint ≠ some (.sealed (.prim "⋄hint" (.val P :: as))))
    (h : Runs (Ochr.forceHint k hint) st b H s₀) : H = hint ∧ s₀ = st := by
  cases k with
  | zero => unfold Ochr.forceHint at h; exact (runs_exhausted_iff.mp h).elim
  | succ k =>
    unfold Ochr.forceHint at h
    split at h
    · exact absurd rfl (hd _ _)
    · obtain ⟨e1, e2⟩ := runs_pure_inv h
      exact ⟨e1, e2⟩

/-- The checker types a number `Nat`. -/
theorem valType?_num {w : Value} (hw : w.Num) {k b : Nat} {st st'' : MState} {r : Option Value}
    (h : Runs (Ochr.valType? k w) st b r st'') : r = some .tNat := by
  cases k with
  | zero => unfold Ochr.valType? at h; exact (runs_exhausted_iff.mp h).elim
  | succ k =>
    unfold Ochr.valType? at h
    cases hw with
    | zero => exact (runs_pure_inv h).1
    | succ _ => exact (runs_pure_inv h).1

/-- The checker types `()` `Unit`. -/
theorem valType?_unit {k b : Nat} {st st'' : MState} {r : Option Value}
    (h : Runs (Ochr.valType? k .unit) st b r st'') : r = some .tUnit := by
  cases k with
  | zero => unfold Ochr.valType? at h; exact (runs_exhausted_iff.mp h).elim
  | succ k => unfold Ochr.valType? at h; exact (runs_pure_inv h).1

/-- What the inversion says of the type at a value the checker types `U` outright. -/
theorem valInv_type_of {w U : Value} {hint : Option Value} {st : MState} {T? : Option Value}
    (hU : ∀ k b st'' r, Runs (Ochr.valType? k w) st b r st'' → r = some U) (hp : w ≠ .proof) (hl : ∀ l, w ≠ .loan l)
    (h : T? = none ∨ ∃ T, T? = some T ∧
      ((∃ k b st'', Runs (Ochr.valType? k w) st b (some T) st'') ∨
       ((∃ k₀ b₀ s₀, Runs (Ochr.forceHint k₀ hint) st b₀ (some T) s₀) ∧
        (w = .proof ∨ (∃ l, w = .loan l) ∨ ∃ k b st'', Runs (Ochr.valType? k w) st b none st'')))) :
    T? = none ∨ T? = some U := by
  rcases h with h | ⟨T, rfl, ⟨k, b, st'', hr⟩ | ⟨-, hw⟩⟩
  · exact .inl h
  · have := hU k b st'' _ hr
    cases this
    exact .inr rfl
  · exfalso
    rcases hw with e | ⟨l, e⟩ | ⟨k, b, st'', hr⟩
    · exact hp e
    · exact hl l e
    · cases hU k b st'' _ hr

/-- The checker types an unknown by its entry in the table (the first piece of the unknown's step). -/
theorem valType?_abs {σ : Nat} {k b : Nat} {st st'' : MState} {r : Option Value}
    (h : Runs (Ochr.valType? k (.abs σ)) st b r st'') : ∃ T, r = some T ∧ st.absTy[σ]? = some T := by
  cases k with
  | zero => unfold Ochr.valType? at h; exact (runs_exhausted_iff.mp h).elim
  | succ k =>
    unfold Ochr.valType? at h
    have h' : Runs (Ochr.absType σ >>= fun T => pure (some T)) st b r st'' := h
    obtain ⟨T, st₁, b₁, h1, h2⟩ := Runs.bind_inv h'
    obtain ⟨rfl, hT⟩ := runs_absType_inv h1
    obtain ⟨rfl, -⟩ := runs_pure_inv h2
    exact ⟨T, rfl, hT⟩

/-- `Kept` from the inversion's kernel, mode and frames. -/
theorem kept_of_valInv {st st' : MState} (hk : Kern st st') (hme : ModeEq st st') (hsz : st'.env.size = st.env.size) :
    Kept st st' :=
  ⟨hme, hsz, (ColumnC.topReadings_kern hk).symm, hk.recStack.symm, hk.liveScope.symm⟩

/-- A number's meaning reads neither the hint nor the future. -/
theorem meanV_num {K : RunCtx} {ρ : Assignment} {w : Value} (hw : w.Num) :
    ∀ (φ φ' : Future) (h h' : TyS), meanV K ρ φ h w = meanV K ρ φ' h' w := by
  induction hw with
  | zero => intro _ _ _ _; simp only [meanV]  -- REFOUND (lead99): meanV by its equations
  | succ _ ih =>
    intro φ φ' h h'
    rw [meanV, meanV]; show (meanV K ρ φ (.plain TyM.nat) _).succ = (meanV K ρ φ' (.plain TyM.nat) _).succ
    rw [ih φ φ' _ _]

/-- **The step at an embedded NUMBER** (PROVED from the inversion alone, `ValInvG`): `EvalAt` with the extension the
identity; the reference's `.val` is untested there and types it `Nat`, as the checker does. -/
theorem evalAt_val_num (hVI : ValInvG) {K : RunCtx} {ρ : Assignment} {φ : Future} {n : Nat} {w : Value} (hw : w.Num) :
    EvalAt K ρ φ n (.val w) := by
  intro st st' typed hint v T? s π hue hm htl hne htd hp hrt hr hS hv hab het hcho hhb hec hnh hok hD given hgc bh h
  obtain ⟨rfl, hk, hme, hsz, hT⟩ := hVI n typed w hint given st st' bh v T? hm
    (not_valDeferredHole_of (fun e => by subst e; cases hw) (fun e => by subst e; cases hw)) h
  have hT' := valInv_type_of (fun k b st'' r hr => valType?_num hw hr) (by cases hw <;> simp) (fun l => by cases hw <;> simp) hT
  have hx : runT K ρ φ st.tailNext (hintM K ρ hint) (.val v) s =
      some ((meanV K ρ φ (hintM K ρ hint) v, .plain TyM.nat), s) := by
    rw [runT_val_def]; cases hw <;> rfl
  refine outLK_of_outK (fun _ _ _ e => by cases e) ⟨OutG.of_kern (Kern.rfl' st) hk ?_, kept_of_valInv hk hme hsz, Value.KindOf.of_notBorrow fun l c e => hw.not_borrow l c e⟩
  have hinv : Inv K.D K.Γ (st.withTempT v T?).norm := invSteps.pushInert K.D K.Γ st v _ (.inl hw) hp.inv
  refine ⟨ρ, K.Δ, π, _, s, ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩, hx,
    meanV_num hw _ _ _ _, ?_, ?_, ⟨hp.ctx.of_eq rfl rfl, hinv, asg_withTempT_inert hp.asg hw.inert _⟩,
    rel_withTempT_inert hr hw.inert _ (VokAt.of_all fun ψ => hw.vok _ _ ψ true), rfl, TempsMean.refl _ _ _ _ _⟩
  · intro T hT _
    rcases hT' with h0 | h1
    · rw [h0] at hT; cases hT
    · rw [h1] at hT; cases hT; rfl
  · cases hw <;> rfl

/-- **The step at an embedded `()`** (PROVED from the inversion alone). -/
theorem evalAt_val_unit (hVI : ValInvG) {K : RunCtx} {ρ : Assignment} {φ : Future} {n : Nat} :
    EvalAt K ρ φ n (.val .unit) := by
  intro st st' typed hint v T? s π hue hm htl hne htd hp hrt hr hS hv hab het hcho hhb hec hnh hok hD given hgc bh h
  obtain ⟨rfl, hk, hme, hsz, hT⟩ := hVI n typed .unit hint given st st' bh v T? hm
    (not_valDeferredHole_of (by simp) (by simp)) h
  have hT' := valInv_type_of (fun k b st'' r hr => valType?_unit hr) (by simp) (fun l => by simp) hT
  have hx : runT K ρ φ st.tailNext (hintM K ρ hint) (.val .unit) s =
      some ((.el0 Unit (), .plain TyM.unit), s) := by
    rw [runT_val_def, meanV]; rfl  -- REFOUND (lead99): meanV by its equation
  refine outLK_of_outK (fun _ _ _ e => by cases e) ⟨OutG.of_kern (Kern.rfl' st) hk ?_, kept_of_valInv hk hme hsz, Value.KindOf.of_notBorrow fun _ _ e => by cases e⟩
  have hinv : Inv K.D K.Γ (st.withTempT .unit T?).norm := invSteps.pushInert K.D K.Γ st .unit _ (.inr rfl) hp.inv
  refine ⟨ρ, K.Δ, π, _, s, ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩, hx,
    by rw [meanV], ?_, rfl, ⟨hp.ctx.of_eq rfl rfl, hinv, asg_withTempT_inert hp.asg Value.inert_unit _⟩,
    rel_withTempT_inert hr Value.inert_unit _ vokAt_unit, rfl, TempsMean.refl _ _ _ _ _⟩
  intro T hT _
  rcases hT' with h0 | h1
  · rw [h0] at hT; cases hT
  · rw [h1] at hT; cases hT; rfl

/-- **The step at an embedded label (a borrow, a loan, a mark)** (PROVED, vacuous): `EmbOk` refuses it, so the entry
condition `EvalClean.vals` fails. -/
theorem evalAt_val_label {K : RunCtx} {ρ : Assignment} {φ : Future} {n : Nat} {w : Value}
    (hw : (∃ l u, w = .borrow l u) ∨ (∃ l, w = .loan l) ∨ (∃ l u, w = .gloan l u)) : EvalAt K ρ φ n (.val w) := by
  intro st st' typed hint v T? s π hue hm htl hne htd hp hrt hr hS hv hab het hcho hhb hec hnh hok hD given hgc bh h
  have he : EmbOk K.Γ w := hec.vals.1
  exfalso
  rcases hw with ⟨l, u, rfl⟩ | ⟨l, rfl⟩ | ⟨l, u, rfl⟩ <;>
    simp [EmbOk, Value.anyAtom, embBad, labelAtom] at he

/-! ## An embedded unknown (13,170 gated runs) -/

/-- **The references of a state with a value in flight** (PROVED; dual to `refd_withTempT_to`): the state's own, or an
unknown the value's term reaches (`AbsReach`: the value's unknowns, closed under their types' unknowns). -/
theorem refd_withTempT_from {st : MState} {v : Value} {T? : Option Value} :
    ∀ τ, (st.withTempT v T?).norm.Refd τ → st.norm.Refd τ ∨ (Term.val v).AbsReach st τ := by
  intro τ h
  induction h with
  | val w hw hab =>
    rcases values_withTempT_norm st v T? w hw with hw | rfl
    · exact .inl (.val w hw hab)
    · exact .inr (.base _ (by simpa [Term.anyAtom, Value.hasAbs] using hab))
  | ty f i b T hb' hT hab =>
    rw [binds_withTempT_norm] at hb'
    exact .inl (.ty f i b T hb' hT hab)
  | lazyTy f i b P ws j hb' hT hab =>
    rw [binds_withTempT_norm] at hb'
    exact .inl (.lazyTy f i b P ws j hb' hT hab)
  | goal G hG hab => exact .inl (.goal G hG hab)
  | neutral n σ' hn hab => exact .inl (.neutral n σ' hn hab)
  | eta σ' w he hab => exact .inl (.eta σ' w he hab)
  | dep σ' T _ hT hab ih =>
    rcases ih with h | h
    · exact .inl (.dep σ' T h hT hab)
    · exact .inr (.dep σ' T _ h hT hab)

/-- **`Asg` with a value in flight whose reached unknowns are typed** (PROVED): the new references are the value's
reach, where `EmbTyped`'s `TypedAt` gives membership, level and `Δ`'s agreement. -/
theorem asg_withTempT_reach {K : RunCtx} {ρ : Assignment} {st : MState} (h : Asg K ρ st.norm) {v : Value}
    (T? : Option Value) (ht : ∀ τ, (Term.val v).AbsReach st τ → TypedAt K ρ st τ) :
    Asg K ρ (st.withTempT v T?).norm := by
  obtain ⟨⟨hm, hne, het, hrf⟩, hlv, hglv, hd⟩ := h
  refine ⟨⟨fun τ hτ hlt => ?_, fun n τ hmem => hne n τ hmem, fun τ w hmem => het τ w hmem,
    fun τ r hmem => hrf τ r hmem⟩, fun τ hτ hlt => ?_, fun G hG => hglv G hG, fun τ hτ hlt => ?_⟩
  · rcases refd_withTempT_from τ hτ with h' | h'
    · exact hm τ h' hlt
    · exact (ht τ h').2.2.2
  · rcases refd_withTempT_from τ hτ with h' | h'
    · exact hlv τ h' hlt
    · exact (ht τ h').2.2.1
  · rcases refd_withTempT_from τ hτ with h' | h'
    · exact hd τ h' hlt
    · exact (ht τ h').2.1

/-- **A typed unknown is sound** (lead127; `TypedAt`'s membership, read at `Δ`), at every reading and future. -/
theorem TypedAt.vok {K : RunCtx} {ρ : Assignment} {st : MState} {σ : Nat} (h : TypedAt K ρ st σ) (ψ : Future)
    (cl : Bool) : Strict.VOk K ρ ψ cl (.abs σ) := by
  obtain ⟨hlt, hΔ, -, hm⟩ := h
  obtain ⟨T, hT⟩ : ∃ T, st.absTy[σ]? = some T := ⟨_, Array.getElem?_eq_getElem hlt⟩
  simp only [Strict.VOk]
  rw [hΔ]
  simp only [MState.absTyM, hT] at hm
  simp only [deltaOf, hT]
  exact hm

/-- **The step at an embedded UNKNOWN** (PROVED from the inversion alone, with `EmbTyped`, an entry condition): the
reference's `.val` is untested there and types it by `Δ`; the checker types it by its table entry, and `EmbTyped`'s
`TypedAt` makes the two agree and gives `Pre`'s membership at the unknowns the value reaches. -/
theorem evalAt_val_abs (hVI : ValInvG) {K : RunCtx} {ρ : Assignment} {φ : Future} {n σ : Nat} :
    EvalAt K ρ φ n (.val (.abs σ)) := by
  intro st st' typed hint v T? s π hue hm htl hne htd hp hrt hr hS hv hab het hcho hhb hec hnh hok hD given hgc bh h
  obtain ⟨rfl, hk, hme, hsz, hT⟩ := hVI n typed (.abs σ) hint given st st' bh v T? hm
    (not_valDeferredHole_of (by simp) (by simp)) h
  have hσ : TypedAt K ρ st σ := het σ (.base σ (by simp [Term.anyAtom, Value.anyAtom, BEq.beq, Value.beq]))
  have hT' : ∀ T, T? = some T → st.absTy[σ]? = some T := by
    intro T e
    rcases hT with h0 | ⟨T', e', ⟨k, b, st'', hr'⟩ | ⟨-, hw⟩⟩
    · rw [h0] at e; cases e
    · obtain ⟨U, hU, hσU⟩ := valType?_abs hr'
      rw [e] at e'; cases e'; cases hU; exact hσU
    · exfalso
      rcases hw with e | ⟨l, e⟩ | ⟨k, b, st'', hr'⟩
      · cases e
      · cases e
      · obtain ⟨U, hU, -⟩ := valType?_abs hr'; cases hU
  have hx : runT K ρ φ st.tailNext (hintM K ρ hint) (.val (.abs σ)) s =
      some ((ρ σ, { K.Δ σ with label := none }), s) := by
    rw [runT_val_def, meanV]; rfl  -- REFOUND (lead99): meanV by its equation
  have he : EmbOk K.Γ (.abs σ) := hec.vals.1
  have hab' : ∀ τ, (Value.abs σ).hasAbs τ = true → τ < st.absTy.size := fun τ h' => by
    rw [abs_hasAbs_eq h']; exact hσ.1
  refine outLK_of_outK (fun _ _ _ e => by cases e) ⟨OutG.of_kern (Kern.rfl' st) hk ?_, kept_of_valInv hk hme hsz, Value.KindOf.of_notBorrow fun _ _ e => by cases e⟩
  refine ⟨ρ, K.Δ, π, _, s, ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩, hx,
    by rw [meanV], ?_, rfl, ⟨hp.ctx.of_eq rfl rfl, inv_pushEmb T? hp.inv he hab', asg_withTempT_reach hp.asg T? het⟩,
    rel_withTempT_emb hr he T? (VokAt.of_all fun ψ => hσ.vok ψ true), rfl, TempsMean.refl _ _ _ _ _⟩
  intro T e _
  have hσT := hT' T e
  show (Value.tyS K.dm K.M K.Γ ρ T).m = (K.Δ σ).m
  rw [hσ.2.1]
  simp only [deltaOf, hσT]

/-- The open case at a label: refused by `EmbOk` at the entry, as the closed one (`evalAt_val_label`). PROVED. -/
theorem evalAtO_val_label {K : RunCtx} {ρ : Assignment} {φ : Future} {n : Nat} {w : Value}
    (hw : (∃ l u, w = .borrow l u) ∨ (∃ l, w = .loan l) ∨ (∃ l u, w = .gloan l u)) : EvalAtO K ρ φ n (.val w) := by
  intro _ st st' H v T? s π hue hm hne htd hp hrt hr hS hv hab het hcho hec hnh hok hD given hgc bh h
  have he : EmbOk K.Γ w := hec.vals.1
  exfalso
  rcases hw with ⟨l, u, rfl⟩ | ⟨l, rfl⟩ | ⟨l, u, rfl⟩ <;>
    simp [EmbOk, Value.anyAtom, embBad, labelAtom] at he

/-- The reference's run of an embedded numeral reads no hint, its type included. PROVED. -/
theorem runT_val_hintEq_num {K : RunCtx} {ρ : Assignment} {φ : Future} {w : Value} (hw : w.Num) (tl : Bool) (H : TyS) :
    runT K ρ φ tl H (.val w) = runT K ρ φ tl (hintM K ρ none) (.val w) := by
  funext s; rw [runT_val_def, runT_val_def, meanV_num hw φ φ H (hintM K ρ none)]; cases hw <;> rfl  -- REFOUND (lead99)

/-! ## `StepVal` assembled -/

/-- **`EvalAt` at the hints of a class `Q`** (lead170, for the orchestrator's ruling (1)): `EvalAt`'s text (Master.lean)
with one premise more, `Q hint`. `EvalAt` is the case `Q` always true (`EvalAt.toR`, `evalAtR_true`). -/
def EvalAtR (Q : Option Value → Prop) (K : RunCtx) (ρ : Assignment) (φ : Future) (n : Nat) (t : Term) : Prop :=
  ∀ (st st' : MState) (typed : Bool) (hint : Option Value) (v : Value) (T? : Option Value) (s : SState)
    (π : Nat → Nat), Q hint →
    UcEntry K typed st → ModeR st → (typed = true → st.tailNext = false) → 0 < st.env.size →
    (st.tailDecl = none ∨ (st.tailDecl = some (K.D.declOf (DecideScope.topReadings st) t) ∧ ReadsAt st t)) →
    EntryC K ρ φ π st s t (HintBelow hint st.absTy.size → EvalClean K.Γ st t hint →
    t.hasHolePrim = false →
    (typed = false → (runT K ρ φ st.tailNext (hintM K ρ hint) t s).isSome) →
    DecTab K.D st' →
    ∀ (given : Option Value), OptTyClean st.absTy.size given →
    ∀ bh, Runs (Ochr.eval n typed t hint given) st bh (v, T?) st' →
    OutL K ρ φ π st st' s (runT K ρ φ st.tailNext (hintM K ρ hint) t) v T? t ∧ Kept st st' ∧ v.KindOf T?)

theorem EvalAt.toR {Q : Option Value → Prop} {K : RunCtx} {ρ : Assignment} {φ : Future} {n : Nat} {t : Term}
    (h : EvalAt K ρ φ n t) : EvalAtR Q K ρ φ n t :=
  fun st st' typed hint v T? s π _ => h st st' typed hint v T? s π

theorem evalAtR_true {K : RunCtx} {ρ : Assignment} {φ : Future} {n : Nat} {t : Term}
    (h : EvalAtR (fun _ => True) K ρ φ n t) : EvalAt K ρ φ n t :=
  fun st st' typed hint v T? s π => h st st' typed hint v T? s π trivial

/-- **The step at the embedded values of one kind** (`P`): a named fact per kind not proved here. Since lead170 (the
orchestrator's ruling (1)): at the hints outside the class `ValDeferredHole` (`⋆` or `⊥` at a deferred hint). -/
def ValKindG (P : Value → Prop) : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (n : Nat) (w : Value), P w →
    -- lead85 (the general statement's eleventh change, D427): with its open case (an unchecked run handed no hint, at
    -- any reference hint; no hint is never deferred)
    EvalAtR (fun hint => ¬ ValDeferredHole w hint) K ρ φ n (.val w) ∧ EvalAtO K ρ φ n (.val w)

/-- The kinds left as named facts, by the checker's census of gated runs (docs/31 D399). -/
def ValKindsG : Prop :=
  -- (an unknown, 13,170 gated runs: PROVED, `evalAt_val_abs`)
  -- a constructor value (7,286): its record's type against `indValType?`; at a checked run its membership
  ValKindG (fun w => ∃ ty c h ps fs, w = .ind ty c h ps fs) ∧
  -- a type value (3,795): `SortLevelG`
  ValKindG (fun w => w.isTyVal = true) ∧
  -- a sealed program (2,655): `sealedType?` against the reference's own run type
  ValKindG (fun w => ∃ t, w = .sealed t) ∧
  -- the token (1,966): the hint on both sides
  ValKindG (fun w => w = .proof) ∧
  -- a closure (14) and a global function (3); lead140: a closure that is NOT a block head (the step's class,
  -- `StepValNB`; the orchestrator's ruling of 19 December)
  ValKindG (fun w => (∃ cs t rd, w = .clo cs t rd) ∧ ¬ Strict.BlockHeadV w) ∧ ValKindG (fun w => ∃ g, w = .gfn g) ∧
  -- the rest, met at no gated run: `S` of a value that is no numeral, `⊥` (a label is refused by `EmbOk`:
  -- `evalAt_val_label`, PROVED)
  ValKindG (fun w => (∃ u, w = .succ u ∧ ¬ u.Num) ∨ w = .bot)

/-- **The step at an embedded value that is NOT A BLOCK HEAD** (lead140, 19 December; the orchestrator's ruling):
`StepVal` restricted, openly, to the class of runs whose embedded value is not a block head (`Strict.BlockHeadV`): the
class `stepVal_of3` covers (row 238: the reference never means a block head well).
AND (lead170, 23 December; the orchestrator's ruling (1)): not `⋆` or `⊥` at a DEFERRED hint (`ValDeferredHole`), a
premise on the hint inside the run's statement (`EvalAtR`), stated openly; the open case (`EvalAtO`) has no hint, so it
is untouched. -/
def StepValNB (K : RunCtx) (φ : Future) : Prop :=
  ∀ n, IH K φ n → ∀ Δ ρ w, ¬ Strict.BlockHeadV w →
    EvalAtR (fun hint => ¬ ValDeferredHole w hint) { K with Δ := Δ } ρ φ n (.val w) ∧
      EvalAtO { K with Δ := Δ } ρ φ n (.val w)

/-- **`StepVal` split into kinds** (lead78, docs/31 D399): PROVED from the checker's inversion (`ValInvG`) alone at a
numeral, `()` and an unknown (`evalAt_val_num`, `evalAt_val_unit`, `evalAt_val_abs`; the unknown with `EmbTyped`, an
entry condition) and outright at a label (`evalAt_val_label`); ASSUMED at each other kind (`ValKindsG`). -/
theorem stepVal_of (hVI : ValInvG) (hK : ValKindsG) (K : RunCtx) (φ : Future) : StepValNB K φ := by
  obtain ⟨hI, hT, hS, hP, hC, hG, hR⟩ := hK
  intro n _ Δ ρ w hnb
  cases w with
  | zero => exact ⟨(evalAt_val_num hVI .zero).toR, .of_hintEq (evalAt_val_num hVI .zero) (runT_val_hintEq_num .zero)⟩
  | succ u =>
    by_cases hu : u.Num
    · exact ⟨(evalAt_val_num hVI (.succ hu)).toR, .of_hintEq (evalAt_val_num hVI (.succ hu)) (runT_val_hintEq_num (.succ hu))⟩
    · exact hR _ _ _ _ _ (.inl ⟨u, rfl, hu⟩)
  | unit => exact ⟨(evalAt_val_unit hVI).toR, .of_hintEq (evalAt_val_unit hVI) (fun _ _ => by funext s; rw [runT_val_def, runT_val_def, meanV, meanV]; rfl)⟩
  | abs σ => exact ⟨(evalAt_val_abs hVI).toR, .of_hintEq (evalAt_val_abs hVI) (fun _ _ => by funext s; rw [runT_val_def, runT_val_def, meanV, meanV]; rfl)⟩
  | ind ty c h ps fs => exact hI _ _ _ _ _ ⟨ty, c, h, ps, fs, rfl⟩
  | sealed t => exact hS _ _ _ _ _ ⟨t, rfl⟩
  | proof => exact hP _ _ _ _ _ rfl
  | clo cs t rd => exact hC _ _ _ _ _ ⟨⟨cs, t, rd, rfl⟩, hnb⟩
  | gfn g => exact hG _ _ _ _ _ ⟨g, rfl⟩
  | bot => exact hR _ _ _ _ _ (.inr rfl)
  | borrow l u => exact ⟨(evalAt_val_label (.inl ⟨l, u, rfl⟩)).toR, evalAtO_val_label (.inl ⟨l, u, rfl⟩)⟩
  | loan l => exact ⟨(evalAt_val_label (.inr (.inl ⟨l, rfl⟩))).toR, evalAtO_val_label (.inr (.inl ⟨l, rfl⟩))⟩
  | gloan l u => exact ⟨(evalAt_val_label (.inr (.inr ⟨l, u, rfl⟩))).toR, evalAtO_val_label (.inr (.inr ⟨l, u, rfl⟩))⟩
  | tNat | tUnit | tEq | tRef | tPi | sort | tInd => exact hT _ _ _ _ _ rfl

end Ochr.Meaning.Steps.Form.Master
