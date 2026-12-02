import Ochr.Meaning.Steps.StepValFacts
import Ochr.Meaning.Steps.MasterLeaf
import Ochr.Meaning.Steps.MovedPlace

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

/-- (VI) **The checker's inversion at `.val`** (a fact about the CHECKER alone; SWEPT: rows V07/V08 at every successful
plain-mode `.val` run, 1 + 14 + 7,286 + 3 + 799 + 2,654 + 3,795 + 13,170 + 1,966 gated, the value returned is `w` and
the end kernel is the start's; the mode and frames: rows X01-X04 at every run; the type: `evalCore`'s `.val` clause
read). -/
def ValInvG : Prop :=
  ∀ (n : Nat) (typed : Bool) (w : Value) (hint given : Option Value) (st st' : MState) (bh : Nat) (v : Value)
    (T? : Option Value),
    ModeR st → Runs (Ochr.eval n typed (.val w) hint given) st bh (v, T?) st' →
    v = w ∧ Kern st st' ∧ ModeEq st st' ∧ st'.env.size = st.env.size ∧
    (T? = none ∨ ∃ T, T? = some T ∧
      ((∃ k b st'', Runs (Ochr.valType? k w) st b (some T) st'') ∨
       (hint = some T ∧ (w = .proof ∨ (∃ l, w = .loan l) ∨ ∃ k b st'', Runs (Ochr.valType? k w) st b none st''))))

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
       (hint = some T ∧ (w = .proof ∨ (∃ l, w = .loan l) ∨ ∃ k b st'', Runs (Ochr.valType? k w) st b none st'')))) :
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
  ⟨hme, hsz, (ColumnC.topReadings_kern hk).symm, hk.recStack.symm⟩

/-- A number's meaning reads neither the hint nor the future. -/
theorem meanV_num {K : RunCtx} {ρ : Assignment} {w : Value} (hw : w.Num) :
    ∀ (φ φ' : Future) (h h' : TyS), meanV K ρ φ h w = meanV K ρ φ' h' w := by
  induction hw with
  | zero => intro _ _ _ _; rfl
  | succ _ ih =>
    intro φ φ' h h'
    show (meanV K ρ φ (.plain TyM.nat) _).succ = (meanV K ρ φ' (.plain TyM.nat) _).succ
    rw [ih φ φ' _ _]

/-- **The step at an embedded NUMBER** (PROVED from the inversion alone, `ValInvG`): `EvalAt` with the extension the
identity; the reference's `.val` is untested there and types it `Nat`, as the checker does. -/
theorem evalAt_val_num (hVI : ValInvG) {K : RunCtx} {ρ : Assignment} {φ : Future} {n : Nat} {w : Value} (hw : w.Num) :
    EvalAt K ρ φ n (.val w) := by
  intro st st' typed hint v T? s π hue hm htl hne htd hp hrt hr hS hv hab het hhb hec hnh hok hD given hgc bh h
  obtain ⟨rfl, hk, hme, hsz, hT⟩ := hVI n typed w hint given st st' bh v T? hm h
  have hT' := valInv_type_of (fun k b st'' r hr => valType?_num hw hr) (by cases hw <;> simp) (fun l => by cases hw <;> simp) hT
  have hx : runT K ρ φ st.tailNext (hintM K ρ hint) (.val v) s =
      some ((meanV K ρ φ (hintM K ρ hint) v, .plain TyM.nat), s) := by
    rw [runT_val_def]; cases hw <;> rfl
  refine outLK_of_outK (fun _ _ _ e => by cases e) ⟨OutG.of_kern (Kern.rfl' st) hk ?_, kept_of_valInv hk hme hsz⟩
  have hinv : Inv K.D K.Γ (st.withTempT v T?).norm := invSteps.pushInert K.D K.Γ st v _ (.inl hw) hp.inv
  refine ⟨ρ, K.Δ, π, _, s, ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩, hx,
    meanV_num hw _ _ _ _, ?_, ?_, ⟨hp.ctx.of_eq rfl rfl, hinv, asg_withTempT_inert hp.asg hw.inert _⟩,
    rel_withTempT_inert hr hw.inert _, rfl⟩
  · intro T hT _
    rcases hT' with h0 | h1
    · rw [h0] at hT; cases hT
    · rw [h1] at hT; cases hT; rfl
  · cases hw <;> rfl

/-- **The step at an embedded `()`** (PROVED from the inversion alone). -/
theorem evalAt_val_unit (hVI : ValInvG) {K : RunCtx} {ρ : Assignment} {φ : Future} {n : Nat} :
    EvalAt K ρ φ n (.val .unit) := by
  intro st st' typed hint v T? s π hue hm htl hne htd hp hrt hr hS hv hab het hhb hec hnh hok hD given hgc bh h
  obtain ⟨rfl, hk, hme, hsz, hT⟩ := hVI n typed .unit hint given st st' bh v T? hm h
  have hT' := valInv_type_of (fun k b st'' r hr => valType?_unit hr) (by simp) (fun l => by simp) hT
  have hx : runT K ρ φ st.tailNext (hintM K ρ hint) (.val .unit) s =
      some ((.el0 Unit (), .plain TyM.unit), s) := by
    rw [runT_val_def]; rfl
  refine outLK_of_outK (fun _ _ _ e => by cases e) ⟨OutG.of_kern (Kern.rfl' st) hk ?_, kept_of_valInv hk hme hsz⟩
  have hinv : Inv K.D K.Γ (st.withTempT .unit T?).norm := invSteps.pushInert K.D K.Γ st .unit _ (.inr rfl) hp.inv
  refine ⟨ρ, K.Δ, π, _, s, ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩, hx,
    rfl, ?_, rfl, ⟨hp.ctx.of_eq rfl rfl, hinv, asg_withTempT_inert hp.asg Value.inert_unit _⟩,
    rel_withTempT_inert hr Value.inert_unit _, rfl⟩
  intro T hT _
  rcases hT' with h0 | h1
  · rw [h0] at hT; cases hT
  · rw [h1] at hT; cases hT; rfl

/-- **The step at an embedded label (a borrow, a loan, a mark)** (PROVED, vacuous): `EmbOk` refuses it, so the entry
condition `EvalClean.vals` fails. -/
theorem evalAt_val_label {K : RunCtx} {ρ : Assignment} {φ : Future} {n : Nat} {w : Value}
    (hw : (∃ l u, w = .borrow l u) ∨ (∃ l, w = .loan l) ∨ (∃ l u, w = .gloan l u)) : EvalAt K ρ φ n (.val w) := by
  intro st st' typed hint v T? s π hue hm htl hne htd hp hrt hr hS hv hab het hhb hec hnh hok hD given hgc bh h
  have he : EmbOk K.Γ w := hec.vals
  exfalso
  rcases hw with ⟨l, u, rfl⟩ | ⟨l, rfl⟩ | ⟨l, u, rfl⟩ <;>
    simp [EmbOk, Value.anyAtom, embBad, labelAtom] at he

/-! ## `StepVal` assembled -/

/-- **The step at the embedded values of one kind** (`P`): a named fact per kind not proved here. -/
def ValKindG (P : Value → Prop) : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (n : Nat) (w : Value), P w → EvalAt K ρ φ n (.val w)

/-- The kinds left as named facts, by the checker's census of gated runs (docs/31 D399). -/
def ValKindsG : Prop :=
  -- an unknown (13,170 gated runs): from `EmbTyped`'s `TypedAt` (the agreement its delta, `Pre` its membership)
  ValKindG (fun w => ∃ σ, w = .abs σ) ∧
  -- a constructor value (7,286): its record's type against `indValType?`; at a checked run its membership
  ValKindG (fun w => ∃ ty c h ps fs, w = .ind ty c h ps fs) ∧
  -- a type value (3,795): `SortLevelG`
  ValKindG (fun w => w.isTyVal = true) ∧
  -- a sealed program (2,655): `sealedType?` against the reference's own run type
  ValKindG (fun w => ∃ t, w = .sealed t) ∧
  -- the token (1,966): the hint on both sides
  ValKindG (fun w => w = .proof) ∧
  -- a closure (14) and a global function (3)
  ValKindG (fun w => ∃ cs t rd, w = .clo cs t rd) ∧ ValKindG (fun w => ∃ g, w = .gfn g) ∧
  -- the rest, met at no gated run: `S` of a value that is no numeral, `⊥` (a label is refused by `EmbOk`:
  -- `evalAt_val_label`, PROVED)
  ValKindG (fun w => (∃ u, w = .succ u ∧ ¬ u.Num) ∨ w = .bot)

/-- **`StepVal` DERIVED** (lead78, docs/31 D399): from the checker's inversion (`ValInvG`) and the kinds' facts
(`ValKindsG`); a number and `()` PROVED from the inversion alone (`evalAt_val_num`, `evalAt_val_unit`). -/
theorem stepVal_of (hVI : ValInvG) (hK : ValKindsG) (K : RunCtx) (φ : Future) : StepVal K φ := by
  obtain ⟨hA, hI, hT, hS, hP, hC, hG, hR⟩ := hK
  intro n _ Δ ρ w
  cases w with
  | zero => exact evalAt_val_num hVI .zero
  | succ u =>
    by_cases hu : u.Num
    · exact evalAt_val_num hVI (.succ hu)
    · exact hR _ _ _ _ _ (.inl ⟨u, rfl, hu⟩)
  | unit => exact evalAt_val_unit hVI
  | abs σ => exact hA _ _ _ _ _ ⟨σ, rfl⟩
  | ind ty c h ps fs => exact hI _ _ _ _ _ ⟨ty, c, h, ps, fs, rfl⟩
  | sealed t => exact hS _ _ _ _ _ ⟨t, rfl⟩
  | proof => exact hP _ _ _ _ _ rfl
  | clo cs t rd => exact hC _ _ _ _ _ ⟨cs, t, rd, rfl⟩
  | gfn g => exact hG _ _ _ _ _ ⟨g, rfl⟩
  | bot => exact hR _ _ _ _ _ (.inr rfl)
  | borrow l u => exact evalAt_val_label (.inl ⟨l, u, rfl⟩)
  | loan l => exact evalAt_val_label (.inr (.inl ⟨l, rfl⟩))
  | gloan l u => exact evalAt_val_label (.inr (.inr ⟨l, u, rfl⟩))
  | tNat | tUnit | tEq | tRef | tPi | sort | tInd => exact hT _ _ _ _ _ rfl

end Ochr.Meaning.Steps.Form.Master
