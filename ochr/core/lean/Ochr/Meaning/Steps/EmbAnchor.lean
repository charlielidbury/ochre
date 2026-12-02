import Ochr.Meaning.Steps.Machine.InvSteps
import Ochr.Meaning.Steps.CleanDefs
import Ochr.Meaning.Steps.PlaceTyping
import Ochr.Meaning.Steps.ColumnPlumbAux
import Ochr.Meaning.Steps.ColumnTemp

/-!
# `StepVal`'s anchor: the invariant with an embedded value in flight (lead75, lead76; docs/31 D389, D392)

THE ANCHOR, PROVED (lead76): `inv_pushEmb : Inv D Γ st.norm → EmbOk Γ v → (∀ σ, v.hasAbs σ → σ < st.absTy.size) →
Inv D Γ (st.withTempT v T?).norm`. Its parts:
- `inv_stepE`: the machine lane's `inv_step` with a third case for a new value, "`EmbOk`, unknowns below the counter":
  each per-value clause from `EmbOk`'s projections; (WF6)'s naming half by induction on `Refd`, the new value's
  unknowns by the bound, a type's by (WF6)'s second part.
- `Quiet`: what every position clause reads of a value (no borrow held, no site, no shape, no outer loan, no live
  label, no label atom); bland values and `EmbOk` values are quiet (`outerLoans_sub`: an outer loan is a loan).
- `PosRelE`, `inv_of_posRelE`: `PosRel` with a new position holding a bland OR an `EmbOk` value.
- `anyAtom_join` (lead75): an atom's own atoms are the value's, which (L′)'s sealed disjunct needs.
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.DecideScope Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master

/-! ## `anyAtom` through an atom's own atoms -/

mutual
theorem anyAtom_join (R : Value → Bool) : ∀ v : Value, v.anyAtom (fun a => a.anyAtom R) = true → v.anyAtom R = true
  | .succ w, h | .tRef w, h | .borrow _ w, h | .gloan _ w, h => by
    rw [Value.anyAtom, Bool.or_eq_true] at h
    rcases h with h | h
    · exact h
    · rw [Value.anyAtom]; simp [anyAtom_join R w h]
  | .tEq A a b, h => by
    rw [Value.anyAtom, Bool.or_eq_true] at h
    rcases h with h | h
    · exact h
    · rw [Value.anyAtom]; simp only [Bool.or_eq_true] at h ⊢
      rcases h with (h | h) | h
      · exact .inr (.inl (.inl (anyAtom_join R A h)))
      · exact .inr (.inl (.inr (anyAtom_join R a h)))
      · exact .inr (.inr (anyAtom_join R b h))
  | .clo cs t rd, h | .tPi cs t rd, h => by
    rw [Value.anyAtom, Bool.or_eq_true] at h
    rcases h with h | h
    · exact h
    · rw [Value.anyAtom]; simp only [Bool.or_eq_true] at h ⊢
      rcases h with (h | h) | h
      · exact .inr (.inl (.inl (anyAtomList_join R cs h)))
      · exact .inr (.inl (.inr (Term_anyAtom_join R t h)))
      · exact .inr (.inr (anyAtomRd_join R rd h))
  | .sealed t, h => by
    rw [Value.anyAtom, Bool.or_eq_true] at h
    rcases h with h | h
    · exact h
    · rw [Value.anyAtom]; simp [Term_anyAtom_join R t h]
  | .ind _ _ _ ps fs, h => by
    rw [Value.anyAtom, Bool.or_eq_true] at h
    rcases h with h | h
    · exact h
    · rw [Value.anyAtom]; simp only [Bool.or_eq_true] at h ⊢
      rcases h with h | h
      · exact .inr (.inl (anyAtomList_join R ps h))
      · exact .inr (.inr (anyAtomList_join R fs h))
  | .tInd _ fs, h => by
    rw [Value.anyAtom, Bool.or_eq_true] at h
    rcases h with h | h
    · exact h
    · rw [Value.anyAtom]; simp [anyAtomList_join R fs h]
  | .zero, h | .unit, h | .gfn _, h | .bot, h | .abs _, h | .proof, h | .tNat, h | .tUnit, h | .sort _, h
  | .loan _, h => by
    unfold Value.anyAtom at h; simp only [Bool.or_false] at h; exact h

theorem anyAtomList_join (R : Value → Bool) : ∀ vs : List Value,
    Value.anyAtomList (fun a => a.anyAtom R) vs = true → Value.anyAtomList R vs = true
  | [], h => by cases h
  | v :: vs, h => by
    rw [Value.anyAtomList, Bool.or_eq_true] at h; rw [Value.anyAtomList, Bool.or_eq_true]
    rcases h with h | h
    · exact .inl (anyAtom_join R v h)
    · exact .inr (anyAtomList_join R vs h)

theorem anyAtomRd_join (R : Value → Bool) : ∀ rd : List (DeclInfo × Value),
    Value.anyAtomRd (fun a => a.anyAtom R) rd = true → Value.anyAtomRd R rd = true
  | [], h => by cases h
  | (_, a) :: as, h => by
    rw [Value.anyAtomRd, Bool.or_eq_true] at h; rw [Value.anyAtomRd, Bool.or_eq_true]
    rcases h with h | h
    · exact .inl (anyAtom_join R a h)
    · exact .inr (anyAtomRd_join R as h)

theorem Term_anyAtom_join (R : Value → Bool) : ∀ t : Term, t.anyAtom (fun a => a.anyAtom R) = true → t.anyAtom R = true
  | .val v, h => by rw [Term.anyAtom] at h ⊢; exact anyAtom_join R v h
  | .assign _ t, h | .succ t, h | .ref t, h => by rw [Term.anyAtom] at h ⊢; exact Term_anyAtom_join R t h
  | .letIn _ t u, h | .seq t u, h | .cong t u, h | .ascribe t u, h | .matchNat _ t u, h => by
    rw [Term.anyAtom, Bool.or_eq_true] at h; rw [Term.anyAtom, Bool.or_eq_true]
    exact h.imp (Term_anyAtom_join R t) (Term_anyAtom_join R u)
  | .pi _ ds c, h => by
    rw [Term.anyAtom, Bool.or_eq_true] at h; rw [Term.anyAtom, Bool.or_eq_true]
    exact h.imp (Term_anyAtomList_join R ds) (Term_anyAtom_join R c)
  | .fix _ _ ds c _ b, h => by
    rw [Term.anyAtom, Bool.or_eq_true, Bool.or_eq_true] at h; rw [Term.anyAtom, Bool.or_eq_true, Bool.or_eq_true]
    exact h.imp (Or.imp (Term_anyAtomList_join R ds) (Term_anyAtom_join R c)) (Term_anyAtom_join R b)
  | .call f as _, h => by
    rw [Term.anyAtom, Bool.or_eq_true] at h; rw [Term.anyAtom, Bool.or_eq_true]
    exact h.imp (Term_anyAtom_join R f) (Term_anyAtomList_join R as)
  | .eq a b c, h | .id a b c, h => by
    rw [Term.anyAtom, Bool.or_eq_true, Bool.or_eq_true] at h; rw [Term.anyAtom, Bool.or_eq_true, Bool.or_eq_true]
    exact h.imp (Or.imp (Term_anyAtom_join R a) (Term_anyAtom_join R b)) (Term_anyAtom_join R c)
  | .ctor _ _ _ ps as, h => by
    rw [Term.anyAtom, Bool.or_eq_true] at h; rw [Term.anyAtom, Bool.or_eq_true]
    exact h.imp (Term_anyAtomList_join R ps) (Term_anyAtomList_join R as)
  | .prim _ as, h | .tind _ as, h => by rw [Term.anyAtom] at h ⊢; exact Term_anyAtomList_join R as h
  | .matchInd _ _ as, h => by rw [Term.anyAtom] at h ⊢; exact Term_anyAtomArms_join R as h
  | .place _, h | .borrow _, h | .const _, h | .sort _, h | .nat, h | .zero, h | .unit, h | .tt, h => by
    unfold Term.anyAtom at h; cases h

theorem Term_anyAtomList_join (R : Value → Bool) : ∀ ts : List Term,
    Term.anyAtomList (fun a => a.anyAtom R) ts = true → Term.anyAtomList R ts = true
  | [], h => by cases h
  | t :: ts, h => by
    rw [Term.anyAtomList, Bool.or_eq_true] at h; rw [Term.anyAtomList, Bool.or_eq_true]
    exact h.imp (Term_anyAtom_join R t) (Term_anyAtomList_join R ts)

theorem Term_anyAtomArms_join (R : Value → Bool) : ∀ as : List (Hint × Term),
    Term.anyAtomArms (fun a => a.anyAtom R) as = true → Term.anyAtomArms R as = true
  | [], h => by cases h
  | (_, t) :: as, h => by
    rw [Term.anyAtomArms, Bool.or_eq_true] at h; rw [Term.anyAtomArms, Bool.or_eq_true]
    exact h.imp (Term_anyAtom_join R t) (Term_anyAtomArms_join R as)
end


/-! ## An outer loan is a loan -/

mutual
theorem outerLoans_sub : ∀ (v : Value) (l : Nat), l ∈ v.outerLoans → l ∈ v.loans
  | .loan m, l, h => by simpa [Value.outerLoans, Value.loans] using h
  | .succ w, l, h | .tRef w, l, h | .borrow _ w, l, h => by
    simp only [Value.outerLoans, Value.loans] at h ⊢; exact outerLoans_sub w l h
  | .gloan m w, l, h => by
    simp only [Value.outerLoans, Value.loans] at h ⊢; exact List.mem_cons_of_mem _ (outerLoans_sub w l h)
  | .tEq A a b, l, h => by
    simp only [Value.outerLoans, Value.loans, List.mem_append] at h ⊢
    rcases h with (h | h) | h
    · exact .inl (.inl (outerLoans_sub A l h))
    · exact .inl (.inr (outerLoans_sub a l h))
    · exact .inr (outerLoans_sub b l h)
  | .clo cs _ _, l, h | .tPi cs _ _, l, h => by
    simp only [Value.outerLoans, Value.loans, List.mem_append] at h ⊢; exact .inl (outerLoansList_sub cs l h)
  | .ind _ _ _ ps fs, l, h => by
    simp only [Value.outerLoans, Value.loans, List.mem_append] at h ⊢
    exact h.imp (outerLoansList_sub ps l) (outerLoansList_sub fs l)
  | .tInd _ fs, l, h => by
    simp only [Value.outerLoans, Value.loans] at h ⊢; exact outerLoansList_sub fs l h
  | .zero, _, h | .unit, _, h | .gfn _, _, h | .bot, _, h | .abs _, _, h | .sealed _, _, h | .proof, _, h
  | .tNat, _, h | .tUnit, _, h | .sort _, _, h => by simp [Value.outerLoans] at h

theorem outerLoansList_sub : ∀ (vs : List Value) (l : Nat), l ∈ Value.outerLoansList vs → l ∈ Value.loansList vs
  | [], _, h => by simp [Value.outerLoansList] at h
  | v :: vs, l, h => by
    simp only [Value.outerLoansList, Value.loansList, List.mem_append] at h ⊢
    exact h.imp (outerLoans_sub v l) (outerLoansList_sub vs l)
end

/-! ## An `EmbOk` value holds no label: what the position clauses read of a pushed temporary -/

/-- An atom equal (by `Value`'s `==`) to a loan is a loan. -/
theorem labelAtom_of_beq_loan {a : Value} {l : Nat} (h : (a == Value.loan l) = true) : labelAtom a = true := by
  revert h; cases a <;> intro h <;> first | rfl | cases h

/-- The atom test of `MState.Occurs` holds only at a label. -/
theorem labelAtom_of_occ {a : Value} {l : Nat}
    (h : (a == Value.loan l || (match a with | .borrow l' _ => l' == l | _ => false)) = true) : labelAtom a = true := by
  revert h; cases a <;> intro h <;> first | rfl | (simp only [Bool.or_false] at h; cases h)

section
variable {Γ : List IndDecl} {v : Value} (h : EmbOk Γ v)
include h

theorem EmbOk.not_borrow (l : Nat) (w : Value) : v ≠ .borrow l w := by
  rintro rfl
  have := h.noBorrow
  simp [Value.hasBorrow, Value.anyAtom] at this

theorem EmbOk.holdsBorrow (l : Nat) : v.holdsBorrow l = false := by
  cases e : v.holdsBorrow l
  · rfl
  · have := hasBorrow_of_holdsBorrow l v e
    rw [h.noBorrow] at this; cases this

theorem EmbOk.sitesOf (l : Nat) (pos : Pos) (path : List Step) : v.sitesOf l pos path = [] :=
  sitesOf_nil_of_hasLoan l pos path v (h.hasLoan l)

theorem EmbOk.shapeOf : shapeOf v = none := by
  have hn := EmbOk.not_borrow h
  cases v with
  | borrow l w => exact absurd rfl (hn l w)
  | _ => rfl

theorem EmbOk.loans : v.loans = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun l hl => by
    have := hasLoan_of_mem_loans hl
    rw [h.hasLoan l] at this; cases this

theorem EmbOk.outerLoans : v.outerLoans = [] :=
  List.eq_nil_iff_forall_not_mem.mpr fun l hl => by
    have := outerLoans_sub v l hl
    rw [EmbOk.loans h] at this; cases this

theorem EmbOk.not_loanLive (l : Nat) : ¬ LoanLive l v := by
  have hl := h.hasLoan l
  rintro (e | e)
  · have : v.anyAtom (embBad Γ) = true := Value.anyAtom_mono (fun a ha => by
      simp [embBad, labelAtom_of_beq_loan ha]) v e
    rw [h] at this; cases this
  · have h1 : v.anyAtom (fun a => a.anyAtom fun | .loan m | .gloan m _ => m == l | _ => false) = true :=
      Value.anyAtom_mono (fun a ha => by
        simp only [Bool.and_eq_true] at ha; exact ha.2) v e
    have := anyAtom_join _ v h1
    have hl' : v.anyAtom (fun | .loan m | .gloan m _ => m == l | _ => false) = false := hl
    rw [hl'] at this; cases this

theorem EmbOk.occurs (l : Nat) :
    v.anyAtom (fun a => a == .loan l || (match a with | .borrow l' _ => l' == l | _ => false)) = false :=
  anyAtom_false_of (fun a ha => by simp [embBad, labelAtom_of_occ ha]) h

end


/-! ## `Inv` across a change that writes simple or `EmbOk` values (`inv_step` widened; handoff seventy-five, item 1 (a)) -/

/-- (WF1)'s first half at an `EmbOk` value. -/
theorem wf1At_emb {Γ : List IndDecl} {v : Value} (h : EmbOk Γ v) :
    match (generalizing := false) v with
    | .borrow _ w => ¬ w.hasBorrow = true
    | v => ¬ v.hasBorrow = true := by
  have hb := h.noBorrow
  have hn := EmbOk.not_borrow h
  split
  · exact absurd rfl (hn _ _)
  · rw [hb]; simp

/-- **`Inv` across a change whose new values are simple or `EmbOk` with their unknowns below the counter**: as
`inv_step`, the per-value clauses at an `EmbOk` value from its projections, (WF6)'s naming half from the bound. -/
theorem inv_stepE {D : Decisions} {Γ : List IndDecl} {a b : MState} (hi : Inv D Γ a) (ht : TabSame a b)
    (hv : ∀ v ∈ Env.values b.env, v ∈ Env.values a.env ∨ v.Simple ∨
      (EmbOk Γ v ∧ ∀ σ, v.hasAbs σ = true → σ < b.absTy.size))
    (hocc : ∀ l, b.Occurs l → a.Occurs l ∨ l < b.nextLoan) (hb : BindsFrom a b)
    (h1 : ∀ p ∈ allPos b.env, ∀ q ∈ allPos b.env, ∀ l, Env.shape b.env p = some l → Env.shape b.env q = some l → p = q)
    (h2 : WF2 b.env) (h12 : WF12 b.env) (h14 : WF14 b.env)
    (hL : ∀ v ∈ Env.values b.env, ∀ l, LoanLive l v → liveLoan b.env l = true)
    (hfits : ∀ p v n args, ckContent b.env p = some v → D.placeDecl (topReadings b) p = .ind n args →
      (Γ.find? (·.name == n)).isSome → v.fitsInd n = true)
    (hpc : ∀ p, GrainOk D Γ (topReadings b) p → ckContent b.env p = some .proof →
      D.copy (D.placeDecl (topReadings b) p) = true) (hK : KindFrom a b) : Inv D Γ b := by
  obtain ⟨⟨w1a, -⟩, -, w3, w4, ⟨w6a, w6b, w6c, w6d, w6e⟩, ⟨w8a, w8b, w8c, w8d⟩, w10, ⟨w11a, w11b, w11c, w11d, w11e⟩,
    -, -, w15, w16, sf, wocc, wk⟩ := hi
  have hlt : ∀ l, b.Occurs l → l < b.nextLoan := fun l hl =>
    (hocc l hl).elim (fun h => Nat.lt_of_lt_of_le (wocc l h) ht.nextLoan) id
  -- (WF6)'s naming half: an unknown `b` names is `a`'s, or an `EmbOk` value's (below the counter), or in a type
  have hrefd : ∀ σ, b.Refd σ → σ < b.absTy.size := by
    intro σ h
    induction h with
    | @val τ v hv' h =>
      rcases hv v hv' with ha | hs | ⟨-, hab⟩
      · rw [← ht.absTy]; exact w6a τ (.val v ha h)
      · rw [Value.hasAbs, hs.anyAtom (P := (· == .abs τ)) rfl (fun _ => rfl) rfl rfl (fun _ _ => rfl) (fun _ => rfl)] at h
        cases h
      · exact hab τ h
    | ty f i bb T hbb hT h =>
      rcases hb f i bb hbb with ⟨f', i', ba, hba, hty, -⟩ | ⟨-, e | e | e⟩
      · rw [← ht.absTy]; exact w6a _ (.ty f' i' ba T hba (hty.trans hT) h)
      · rw [e] at hT; cases hT; rw [tNat_hasAbs] at h; cases h
      · rw [e] at hT; cases hT; rw [tRefNat_hasAbs] at h; cases h
      · rw [e] at hT; cases hT; cases h
    | lazyTy f i bb P ws j hbb hT h =>
      rcases hb f i bb hbb with ⟨f', i', ba, hba, -, hlz⟩ | ⟨e, -⟩
      · rw [← ht.absTy]; exact w6a _ (.lazyTy f' i' ba P ws j hba (hlz.trans hT) h)
      · rw [e] at hT; cases hT
    | goal G hG h => rw [← ht.absTy]; exact w6a _ (.goal G (ht.goal.trans hG) h)
    | neutral m σ' hm h => rw [← ht.absTy]; exact w6a _ (.neutral m σ' (ht.neutrals ▸ hm) h)
    | eta σ' v he h => rw [← ht.absTy]; exact w6a _ (.eta σ' v (ht.etaRefs ▸ he) h)
    | dep σ' T _ hT h _ =>
      rw [← ht.absTy] at hT ⊢
      exact w6b T (Array.mem_toList_iff.mpr (Array.mem_of_getElem? hT)) _ h
  refine ⟨⟨fun p hp => ?_, h1⟩, h2, ?_, ?_, ⟨hrefd, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, h12, h14,
    ?_, ?_, ⟨hfits, hL, ?_, hpc, ?_, ?_, ?_⟩, hlt, kindTyped_of_from wk hK⟩
  · rcases hv _ (mem_values_iff.mpr ⟨p, hp, rfl⟩) with ha | hs | ⟨he, -⟩
    · obtain ⟨q, hq, e⟩ := mem_values_iff.mp ha
      have := w1a q hq; rw [e] at this; exact this
    · exact wf1At_simple hs
    · exact wf1At_emb he
  · refine Subrelation.wf (fun {l m} h => ?_) w3
    obtain ⟨p, hp, w, e, hl⟩ := h
    rcases hv _ (mem_values_iff.mpr ⟨p, hp, e⟩) with ha | hs | ⟨he, -⟩
    · obtain ⟨q, hq, e'⟩ := mem_values_iff.mp ha
      exact ⟨q, hq, w, e', hl⟩
    · rw [simple_borrow_loans hs rfl] at hl; cases hl
    · exact absurd rfl (EmbOk.not_borrow he m w)
  · intro v hv'
    rcases hv v hv' with ha | hs | ⟨he, -⟩
    · exact w4 v ha
    · rw [hs.anyAtom rfl (fun _ => rfl) rfl rfl (fun _ _ => rfl) (fun _ => rfl)]; simp
    · rw [EmbOk.wf4 he]; simp
  · rw [← ht.absTy]; exact w6b
  · rw [← ht.refs, ← ht.absTy]; exact w6c
  · rw [← ht.absTy, ← ht.nextAbs]; exact w6d
  · intro v hv' l hl
    rcases hv v hv' with ha | hs | ⟨he, -⟩
    · exact Nat.lt_of_lt_of_le (w6e v ha l hl) ht.nextLoan
    · have e := simple_loans_sub hs hl
      subst e
      exact hlt l ⟨_, hv', by simp only [Value.anyAtom, Bool.or_eq_true]; left; left; show (l == l) = true; simp⟩
    · rw [EmbOk.loans he] at hl; cases hl
  · intro v hv'
    rcases hv v hv' with ha | hs | ⟨he, -⟩
    · exact w8a v ha
    · exact hs.anyAtom rfl (fun _ => rfl) rfl rfl (fun _ _ => rfl) (fun _ => rfl)
    · exact EmbOk.wf8 he
  · intro f i bb hbb T hT
    rcases hb f i bb hbb with ⟨f', i', ba, hba, hty, -⟩ | ⟨-, e | e | e⟩
    · exact w8b f' i' ba hba T (hty.trans hT)
    · rw [e] at hT; cases hT; rfl
    · rw [e] at hT; cases hT; rfl
    · rw [e] at hT; cases hT; rfl
  · rw [← ht.absTy]; exact w8c
  · rw [← ht.goal]; exact w8d
  · intro v hv'
    rcases hv v hv' with ha | hs | ⟨he, -⟩
    · exact w10 v ha
    · exact hs.anyAtom rfl (fun _ => rfl) rfl rfl (fun _ _ => rfl) (fun _ => rfl)
    · exact EmbOk.wf10 he
  · intro f i bb hbb
    rcases hb f i bb hbb with ⟨f', i', ba, hba, hty, hlz⟩ | ⟨e, e' | e' | e'⟩
    · rw [← hty, ← hlz]; exact w11a f' i' ba hba
    · refine ⟨fun T hT l => ?_, fun P ws j h => by rw [e] at h; cases h⟩
      rw [e'] at hT; cases hT; rfl
    · refine ⟨fun T hT l => ?_, fun P ws j h => by rw [e] at h; cases h⟩
      rw [e'] at hT; cases hT; rfl
    · refine ⟨fun T hT l => ?_, fun P ws j h => by rw [e] at h; cases h⟩
      rw [e'] at hT; cases hT; rfl
  · rw [← ht.absTy]; exact w11b
  · rw [← ht.goal]; exact w11c
  · rw [← ht.neutrals]; exact w11d
  · rw [← ht.etaRefs]; exact w11e
  · intro v hv' l
    rcases hv v hv' with ha | hs | ⟨he, -⟩
    · exact w15 v ha l
    · exact hs.anyAtom rfl (fun _ => rfl) rfl rfl (fun _ _ => rfl) (fun _ => rfl)
    · exact EmbOk.wf15 he l
  · intro v hv'
    rcases hv v hv' with ha | hs | ⟨he, -⟩
    · exact w16 v ha
    · exact hs.anyAtom rfl (fun _ => rfl) rfl rfl (fun _ _ => rfl) (fun _ => rfl)
    · exact EmbOk.wf16 he
  · intro v hv'
    rcases hv v hv' with ha | hs | ⟨he, -⟩
    · exact sf.ctors v ha
    · exact hs.anyAtom rfl (fun _ => rfl) rfl rfl (fun _ _ => rfl) (fun _ => rfl)
    · exact EmbOk.ctors he
  · rw [← ht.etaRefs]; exact sf.etaHint
  · rw [← ht.etaRefs]; exact sf.etaNoSelf
  · exact ⟨by rw [← ht.absTy, ← ht.absDecl]; exact sf.readingsSorted.1,
      fun σ l h => by rw [← ht.absTy]; rw [← ht.absDecl] at h; exact sf.readingsSorted.2 σ l h⟩


/-! ## Positions kept up to simple or `EmbOk` values (`PosRel` widened) -/

/-- What every position clause reads of a value: no borrow held, no site, no shape, no outer loan, no live label,
no label atom. A bland value and an `EmbOk` value are quiet. -/
structure Quiet (v : Value) : Prop where
  holdsBorrow : ∀ l, v.holdsBorrow l = false
  sitesOf : ∀ l pos path, v.sitesOf l pos path = []
  shapeOf : shapeOf v = none
  outerLoans : v.outerLoans = []
  not_loanLive : ∀ l, ¬ LoanLive l v
  occurs : ∀ l, v.anyAtom (fun a => a == .loan l || (match a with | .borrow l' _ => l' == l | _ => false)) = false

theorem _root_.Ochr.Value.Bland.quiet {v : Value} (h : v.Bland) : Quiet v :=
  ⟨h.holdsBorrow, h.sitesOf, h.shapeOf, h.outerLoans, h.not_loanLive, fun _ => h.anyAtom rfl (fun _ => rfl) rfl rfl⟩

theorem EmbOk.quiet {Γ : List IndDecl} {v : Value} (h : EmbOk Γ v) : Quiet v :=
  ⟨EmbOk.holdsBorrow h, EmbOk.sitesOf h, EmbOk.shapeOf h, EmbOk.outerLoans h, EmbOk.not_loanLive h, EmbOk.occurs h⟩

/-- An `EmbOk` value with its unknowns below `n`. -/
def EmbQ (Γ : List IndDecl) (n : Nat) (v : Value) : Prop := EmbOk Γ v ∧ ∀ σ, v.hasAbs σ = true → σ < n

/-- `PosRel` with a new position holding a bland value OR an `EmbOk` value below the counter `n`. -/
structure PosRelE (Γ : List IndDecl) (n : Nat) (a b : Env) (τ : Pos → Pos) : Prop where
  fwd : ∀ p ∈ allPos b, (valAt b p).Bland ∨ EmbQ Γ n (valAt b p) ∨
    (τ p ∈ allPos a ∧ VEq (valAt a (τ p)) (valAt b p) ∧ (τ p = p ∨ (valAt b p).NumBorrow))
  bwd : ∀ q ∈ allPos a, (valAt a q).Bland ∨ ∃ p ∈ allPos b, τ p = q ∧ VEq (valAt a q) (valAt b p)
  inj : ∀ p ∈ allPos b, ∀ p' ∈ allPos b, τ p = τ p' → p = p'

theorem not_quiet_of_site {v : Value} {l : Nat} {pos : Pos} {x : Site} (hx : x ∈ v.sitesOf l pos []) : ¬ Quiet v :=
  fun h => by rw [h.sitesOf] at hx; cases hx

section
variable {Γ : List IndDecl} {n : Nat} {a b : Env} {τ : Pos → Pos} (hr : PosRelE Γ n a b τ)
include hr

/-- The new value at `p` is quiet, or `p` is an old position. -/
theorem PosRelE.fwd' (p : Pos) (hp : p ∈ allPos b) : Quiet (valAt b p) ∨
    (τ p ∈ allPos a ∧ VEq (valAt a (τ p)) (valAt b p) ∧ (τ p = p ∨ (valAt b p).NumBorrow)) := by
  rcases hr.fwd p hp with hb | ⟨he, -⟩ | h
  · exact .inl hb.quiet
  · exact .inl (EmbOk.quiet he)
  · exact .inr h

theorem PosRelE.live (l : Nat) : liveLoan b l = liveLoan a l := by
  apply Bool.eq_iff_iff.mpr
  rw [liveLoan_iff, liveLoan_iff]
  constructor
  · rintro ⟨p, hp, h⟩
    rcases hr.fwd' p hp with hb | ⟨hq, he, -⟩
    · rw [hb.holdsBorrow] at h; cases h
    · exact ⟨τ p, hq, by rw [he.holdsBorrow]; exact h⟩
  · rintro ⟨q, hq, h⟩
    rcases hr.bwd q hq with hb | ⟨p, hp, -, he⟩
    · rw [hb.holdsBorrow] at h; cases h
    · exact ⟨p, hp, by rw [← he.holdsBorrow]; exact h⟩

theorem PosRelE.sites (l : Nat) (x : Site) : x ∈ Env.sitesOf b l ↔ x ∈ Env.sitesOf a l := by
  constructor
  · intro h
    obtain ⟨p, hp, hx⟩ := List.mem_flatMap.mp h
    rcases hr.fwd' p hp with hb | ⟨hq, he, ht | hn⟩
    · exact absurd hb (not_quiet_of_site hx)
    · rcases he with e | ⟨-, hv⟩ | ⟨m, w, w', -, e, -, hw'⟩
      · rw [ht] at e; rw [← e] at hx; rw [ht] at hq; exact mem_env_sitesOf hq hx
      · exact absurd hv (not_siteless hx).1
      · exact absurd ⟨m, w', e, hw'⟩ (not_siteless hx).2
    · exact absurd hn (not_siteless hx).2
  · intro h
    obtain ⟨q, hq, hx⟩ := List.mem_flatMap.mp h
    rcases hr.bwd q hq with hb | ⟨p, hp, hτ, he⟩
    · exact absurd hb (not_siteless hx).1
    · rcases hr.fwd' p hp with hb | ⟨-, -, ht | hn⟩
      · rcases he with e | ⟨hu, -⟩ | ⟨m, w, w', e, -, hw, -⟩
        · rw [e] at hx; exact absurd hb (not_quiet_of_site hx)
        · exact absurd hu (not_siteless hx).1
        · exact absurd ⟨m, w, e, hw⟩ (not_siteless hx).2
      · rw [ht] at hτ; subst hτ
        rcases he with e | ⟨hu, -⟩ | ⟨m, w, w', e, -, hw, -⟩
        · rw [e] at hx; exact mem_env_sitesOf hp hx
        · exact absurd hu (not_siteless hx).1
        · exact absurd ⟨m, w, e, hw⟩ (not_siteless hx).2
      · rcases he with e | ⟨hu, -⟩ | ⟨m, w, w', e, -, hw, -⟩
        · rw [e] at hx; exact absurd hn (not_siteless hx).2
        · exact absurd hu (not_siteless hx).1
        · exact absurd ⟨m, w, e, hw⟩ (not_siteless hx).2

theorem PosRelE.values : ∀ v ∈ Env.values b, v ∈ Env.values a ∨ v.Simple ∨ EmbQ Γ n v := by
  intro v hv
  obtain ⟨p, hp, rfl⟩ := mem_values_iff.mp hv
  rcases hr.fwd p hp with hb | he | ⟨hq, he, -⟩
  · exact .inr (.inl hb.simple)
  · exact .inr (.inr he)
  · rcases he with e | ⟨-, hb⟩ | ⟨m, w, w', -, e, -, hw'⟩
    · exact .inl (mem_values_iff.mpr ⟨τ p, hq, e⟩)
    · exact .inr (.inl hb.simple)
    · exact .inr (.inl (Value.NumBorrow.simple ⟨m, w', e, hw'⟩))

theorem PosRelE.shape (hu : ∀ p ∈ allPos a, ∀ q ∈ allPos a, ∀ l, Env.shape a p = some l → Env.shape a q = some l → p = q) :
    ∀ p ∈ allPos b, ∀ q ∈ allPos b, ∀ l, Env.shape b p = some l → Env.shape b q = some l → p = q := by
  have key : ∀ p ∈ allPos b, ∀ l, Env.shape b p = some l → τ p ∈ allPos a ∧ Env.shape a (τ p) = some l := by
    intro p hp l h
    rw [shape_eq_shapeOf] at h ⊢
    rcases hr.fwd' p hp with hb | ⟨hq, he, -⟩
    · rw [hb.shapeOf] at h; cases h
    · exact ⟨hq, by rw [he.shapeOf]; exact h⟩
  intro p hp q hq l h h'
  obtain ⟨hp', e⟩ := key p hp l h
  obtain ⟨hq', e'⟩ := key q hq l h'
  exact hr.inj p hp q hq (hu _ hp' _ hq' l e e')

theorem PosRelE.wf2 (h2 : WF2 a) : WF2 b := by
  refine ⟨fun v hv l hl => ?_, fun l => ?_⟩
  · obtain ⟨p, hp, rfl⟩ := mem_values_iff.mp hv
    rcases hr.fwd' p hp with hb | ⟨hq, he, -⟩
    · rw [hb.outerLoans] at hl; cases hl
    · rw [← he.outerLoans] at hl
      rw [hr.live]; exact h2.1 _ (mem_values_iff.mpr ⟨τ p, hq, rfl⟩) l hl
  · refine Nat.le_trans ?_ (h2.2 l)
    simp only [Env.values, List.flatMap_map, List.count_flatMap]
    refine sum_le_of_inj τ _ _ _ _ (allPos_nodup b) (fun p hp h0 => ?_) hr.inj
    rcases hr.fwd' p hp with hb | ⟨hq, he, -⟩
    · simp [hb.outerLoans] at h0
    · exact ⟨hq, by simp [Function.comp, he.outerLoans]⟩

theorem PosRelE.loansLive (hL : ∀ v ∈ Env.values a, ∀ l, LoanLive l v → liveLoan a l = true) :
    ∀ v ∈ Env.values b, ∀ l, LoanLive l v → liveLoan b l = true := by
  intro v hv l hl
  obtain ⟨p, hp, rfl⟩ := mem_values_iff.mp hv
  rcases hr.fwd' p hp with hb | ⟨hq, he, -⟩
  · exact absurd hl (hb.not_loanLive l)
  · have hl' : LoanLive l (valAt a (τ p)) := by
      rcases he with e | ⟨hb1, hb2⟩ | ⟨m, w, w', e1, e2, hw, hw'⟩
      · rw [e]; exact hl
      · exact absurd hl (hb2.not_loanLive l)
      · exact absurd hl ((show (valAt b p).NumBorrow from ⟨m, w', e2, hw'⟩).not_loanLive l)
    rw [hr.live]; exact hL _ (mem_values_iff.mpr ⟨τ p, hq, rfl⟩) l hl'

theorem PosRelE.wf12 (h : WF12 a) : WF12 b := by
  intro k l hk hl x hx hf y hy hpos hpre
  rw [hr.live] at hk hl
  rw [hr.sites] at hx hy
  obtain ⟨z, hz, h1, h2, h3⟩ := h k l hk hl x hx hf y hy hpos hpre
  exact ⟨z, (hr.sites l z).mpr hz, h1, h2, h3⟩

theorem PosRelE.wf14 (h : WF14 a) : WF14 b := by
  intro pos path hf l hl x hx hpos k hk
  have hxv := mem_sitesOf_at hx hpos
  have hp : pos ∈ allPos b := by
    obtain ⟨p, hp, hx'⟩ := List.mem_flatMap.mp hx
    have := (sitesOf_prefix l p [] (valAt b p) x hx').1
    rw [← hpos, this]; exact hp
  rcases hr.fwd' pos hp with hb | ⟨-, he, ht | hn⟩
  · exact absurd hb (not_quiet_of_site hxv)
  · rcases he with e | ⟨-, hv⟩ | ⟨m, w, w', -, e, -, hw'⟩
    · rw [ht] at e
      rw [← e] at hf
      rw [hr.live] at hl
      exact h pos path hf l hl x ((hr.sites l x).mp hx) hpos k hk
    · exact absurd hv (not_siteless hxv).1
    · exact absurd ⟨m, w', e, hw'⟩ (not_siteless hxv).2
  · exact absurd hn (not_siteless hxv).2

theorem PosRelE.occurs (l : Nat) (h : ∃ v ∈ Env.values b,
    v.anyAtom (fun a => a == .loan l || (match a with | .borrow l' _ => l' == l | _ => false)) = true) :
    ∃ v ∈ Env.values a,
    v.anyAtom (fun a => a == .loan l || (match a with | .borrow l' _ => l' == l | _ => false)) = true := by
  obtain ⟨v, hv, h⟩ := h
  obtain ⟨p, hp, rfl⟩ := mem_values_iff.mp hv
  rcases hr.fwd' p hp with hb | ⟨hq, he, -⟩
  · rw [hb.occurs l] at h; cases h
  · refine ⟨_, mem_values_iff.mpr ⟨τ p, hq, rfl⟩, ?_⟩
    rcases he with e | ⟨-, hv⟩ | ⟨m, w, w', e, e', hw, hw'⟩
    · rw [e]; exact h
    · rw [hv.anyAtom rfl (fun _ => rfl) rfl rfl] at h; cases h
    · rw [e]; rw [e'] at h
      simp only [Value.anyAtom] at h ⊢
      rw [hw'.anyAtom (by rfl) (fun _ => rfl)] at h
      rw [hw.anyAtom (by rfl) (fun _ => rfl)]
      exact h

end

/-- **`Inv` across a change that keeps the positions up to simple or `EmbOk` values** (`inv_of_posRel` widened). -/
theorem inv_of_posRelE {D : Decisions} {Γ : List IndDecl} {a b : MState} {τ : Pos → Pos} (hi : Inv D Γ a)
    (hr : PosRelE Γ b.absTy.size a.env b.env τ) (ht : TabSame a b) (hb : BindsFrom a b)
    (hfits : ∀ p v n args, ckContent b.env p = some v → D.placeDecl (topReadings b) p = .ind n args →
      (Γ.find? (·.name == n)).isSome → v.fitsInd n = true)
    (hpc : ∀ p, GrainOk D Γ (topReadings b) p → ckContent b.env p = some .proof →
      D.copy (D.placeDecl (topReadings b) p) = true) (hK : KindFrom a b) : Inv D Γ b := by
  have hi' := hi
  obtain ⟨⟨-, w1b⟩, w2, -, -, -, -, -, -, w12, w14, -, -, sf, -⟩ := hi'
  exact inv_stepE hi ht hr.values (fun l h => .inl (hr.occurs l h)) hb (hr.shape w1b) (hr.wf2 w2) (hr.wf12 w12)
    (hr.wf14 w14) (hr.loansLive sf.loans) hfits hpc hK


/-! ## THE ANCHOR: the invariant with an `EmbOk` value in flight (handoff seventy-five, item 1 (b)) -/

theorem posRelE_pushTemp {Γ : List IndDecl} {n : Nat} (E : Env) (v : Value) (fr : Frame)
    (hfr : E[E.size - 1]? = some fr) (hne : 0 < E.size) (hv : v.Bland ∨ EmbQ Γ n v) :
    PosRelE Γ n E (Env.pushTempE E v) id where
  fwd p hp := by
    rw [allPos_pushTempE E v fr hfr hne, List.mem_append, List.mem_singleton] at hp
    rcases hp with hp | rfl
    · exact .inr (.inr ⟨hp, .inl (valAt_pushTempE_mem E v fr hfr hp).symm, .inl rfl⟩)
    · rw [valAt_pushTempE_new E v fr hfr]; exact hv.elim .inl (fun h => .inr (.inl h))
  bwd q hq := .inr ⟨q, by rw [allPos_pushTempE E v fr hfr hne]; exact List.mem_append_left _ hq, rfl,
    .inl (valAt_pushTempE_mem E v fr hfr hq).symm⟩
  inj _ _ _ _ h := h

/-- **THE ANCHOR** (PROVED, lead76; docs/31 D389's plan): the checker's invariant holds with an embedded value in flight,
from the invariant before, the value `EmbOk` and its unknowns below the counter. -/
theorem inv_pushEmb {D : Decisions} {Γ : List IndDecl} {st : MState} {v : Value} (T? : Option Value)
    (hi : Inv D Γ st.norm) (he : EmbOk Γ v) (hab : ∀ σ, v.hasAbs σ = true → σ < st.absTy.size) :
    Inv D Γ (st.withTempT v T?).norm := by
  rw [norm_withTempT]
  by_cases h0 : st.norm.env.size = 0
  · rw [pushTempE_of_empty _ _ h0]; exact hi
  obtain ⟨fr, hfr⟩ : ∃ fr, st.norm.env[st.norm.env.size - 1]? = some fr :=
    ⟨_, Array.getElem?_eq_getElem (Nat.sub_lt (Nat.pos_of_ne_zero h0) Nat.one_pos)⟩
  have hne := Nat.pos_of_ne_zero h0
  have hR : topReadings { st.norm with env := Env.pushTempE st.norm.env v } = topReadings st.norm := by
    unfold topReadings; exact congrArg (fun x => (x.getD []).reverse) (back_pushTempE st.norm.env v)
  obtain ⟨hf, hp⟩ := readClauses_of (b := { st.norm with env := Env.pushTempE st.norm.env v }) hi hR
    (fun p w h => .inl (by rw [← ckContent_pushTempE st.norm.env v]; exact h))
  exact inv_of_posRelE hi (posRelE_pushTemp (n := st.absTy.size) st.norm.env v fr hfr hne (.inr ⟨he, hab⟩))
    (tabSame_env _ _)
    (fun f i bb h => .inl ⟨f, i, bb, by rw [← binds_pushTempE st.norm.env v]; exact h, rfl, rfl⟩) hf hp
    (kindFrom_of_binds rfl (fun f i => binds_pushTempE st.norm.env v f i))


/-! ## `StepVal`'s other needs at an `EmbOk` value (lead76, docs/31 D392) -/

/-- An `EmbOk` value is inert for the relation (no label, no site, no holder). -/
theorem EmbOk.inertO {Γ : List IndDecl} {v : Value} (h : EmbOk Γ v) : v.InertO :=
  ⟨EmbOk.occurs h, EmbOk.holdsBorrow h, EmbOk.sitesOf h, EmbOk.shapeOf h⟩

/-- **The relation with an `EmbOk` value in flight** (PROVED): the value is inert for it. -/
theorem rel_withTempT_emb {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st : MState} {s : SState}
    {Γ : List IndDecl} (hr : Rel K ρ φ π st s) {v : Value} (he : EmbOk Γ v) (T? : Option Value) :
    Rel K ρ φ π (st.withTempT v T?) s :=
  rel_withTempT_inertO hr (EmbOk.inertO he) T?

theorem moved_not_mem_nat' (R : DataRead) : ¬ Sem.moved ∈ₛ[R] TyM.nat := by
  rintro ⟨n, h⟩
  cases h

/-- **An embedded unknown in flight is referenced, so `Pre` after it asks its MEMBERSHIP** (PROVED): whatever the
assignment at the end, `Asg`'s `TypedAssignment.mem` at the pushed unknown. -/
theorem pre_withTempT_abs_mem {K : RunCtx} {ρ : Assignment} {st : MState} {σ : Nat} {T? : Option Value}
    (hne : 0 < st.env.size) (hσ : σ < st.absTy.size) (hp : Pre K ρ (st.withTempT (.abs σ) T?)) :
    ρ σ ∈ₛ[K.dm.read] MState.absTyM K.dm K.M K.Γ ρ st σ := by
  have hne' : 0 < st.norm.env.size := by show 0 < st.env.erase.size; rw [Env.erase_size]; exact hne
  obtain ⟨fr, hfr⟩ : ∃ fr, st.norm.env[st.norm.env.size - 1]? = some fr :=
    ⟨_, Array.getElem?_eq_getElem (Nat.sub_lt hne' Nat.one_pos)⟩
  have hmem : Value.abs σ ∈ Env.values (st.withTempT (.abs σ) T?).norm.env := by
    rw [norm_withTempT]
    show Value.abs σ ∈ Env.values (Env.pushTempE st.norm.env (.abs σ))
    rw [values_pushTempE st.norm.env (.abs σ) fr hfr hne']
    exact List.mem_append_right _ (List.mem_singleton_self _)
  exact hp.asg.asg.mem σ (.val (.abs σ) hmem (by simp [Value.hasAbs, Value.anyAtom, BEq.beq, Value.beq])) hσ

/-- **`StepVal` cannot be met as the general statement stands after the eighth change** (the finding of lead76,
docs/31 D392; PROVED here at its essential point): at a state whose table types `σ` as `Nat` and references nothing
naming it, every entry condition admits `ρ σ = moved` (`Pre` asks nothing of an unreferenced unknown; `EmbTyped` asks
`σ`'s type, `Δ`'s agreement and a level, not membership; `ValsP` at `.val σ` gives `GoodRes`, whose second disjunct is
`moved`), while `Pre` after the value is pushed asks `ρ' σ ∈ Nat`, and `Ext` fixes `ρ' σ = ρ σ` at the old unknown. -/
theorem stepVal_pre_fails {K : RunCtx} {ρ : Assignment} {st : MState} {σ : Nat} {T? : Option Value}
    (hne : 0 < st.env.size) (hσ : σ < st.absTy.size) (hnat : st.absTy[σ]? = some .tNat) (hmv : ρ σ = .moved) :
    ¬ Pre K ρ (st.withTempT (.abs σ) T?) := fun hp => by
  have h := pre_withTempT_abs_mem hne hσ hp
  unfold MState.absTyM at h
  rw [hnat, hmv] at h
  exact moved_not_mem_nat' _ h

end Ochr.Meaning.Steps.Machine
