import Ochr.Meaning.Steps.Machine.InvSteps
import Ochr.Meaning.Steps.CleanDefs
import Ochr.Meaning.Steps.PlaceTyping
import Ochr.Meaning.Steps.ColumnPlumbAux

/-!
# `StepVal`'s anchor: the invariant with an embedded value in flight (lead75; docs/31 D389)

The anchor (NOT YET BUILT; handoff seventy-five, item 1): `Inv D Γ st.norm → EmbOk Γ v → (∀ σ, v.hasAbs σ → σ <
st.norm.absTy.size) → Inv D Γ (st.withTempT v T?).norm`, from `inv_stepE` (the machine lane's `inv_step` with a third
case for a changed value: "`EmbOk`, unknowns below the counter") and the position clauses of the pushed temporary.
Built so far: `anyAtom_join` (PROVED): an atom's own atoms are the value's, which (L′)'s sealed disjunct needs at an
`EmbOk` value (a sealed program holding a loan of `l` puts that loan among the value's atoms, which `EmbOk` excludes).
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.DecideScope Ochr.Meaning.Steps.Form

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

end Ochr.Meaning.Steps.Machine
