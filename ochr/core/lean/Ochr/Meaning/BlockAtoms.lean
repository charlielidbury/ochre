import Ochr.Obs

/-!
# A block's body holds no atom its match does not (lead101)

The block's body is its match with arms selected (`Term.selectArms`) and its places renamed
(`Term.mapFreePlace`). Neither touches a value, so every atom of the body is an atom of the match:
the renaming keeps them (`anyAtom_mapFreePlace`), the selection only drops arms
(`anyAtom_selectArms`). The model's congruences ask a term's loans to be in a set; the body's are
the match's.
-/

namespace Ochr

mutual
theorem anyAtom_mapFreePlace (P : Value → Bool) (f : Nat → Place → Place) :
    ∀ (c : Nat) (t : Term), (t.mapFreePlace f c).anyAtom P = t.anyAtom P
  | _, .place _ => rfl
  | _, .borrow _ => rfl
  | c, .assign _ t => by simp only [Term.mapFreePlace, Term.anyAtom, anyAtom_mapFreePlace P f c t]
  | c, .letIn _ t u => by
    simp only [Term.mapFreePlace, Term.anyAtom, anyAtom_mapFreePlace P f c t, anyAtom_mapFreePlace P f (c + 1) u]
  | c, .seq t u => by simp only [Term.mapFreePlace, Term.anyAtom, anyAtom_mapFreePlace P f c t, anyAtom_mapFreePlace P f c u]
  | c, .matchNat _ z s => by
    simp only [Term.mapFreePlace, Term.anyAtom, anyAtom_mapFreePlace P f c z, anyAtom_mapFreePlace P f c s]
  | _, .const _ => rfl
  | _, .val _ => rfl
  | _, .sort _ => rfl
  | c, .pi _ ds cod => by
    simp only [Term.mapFreePlace, Term.anyAtom, anyAtomList_mapFreePlaceDoms P f c ds,
      anyAtom_mapFreePlace P f (c + ds.length) cod]
  | c, .fix _ _ ds cod _ b => by
    simp only [Term.mapFreePlace, Term.anyAtom, anyAtomList_mapFreePlaceDoms P f c ds,
      anyAtom_mapFreePlace P f (c + ds.length) cod, anyAtom_mapFreePlace P f (c + ds.length + 1) b]
  | c, .call g as _ => by
    simp only [Term.mapFreePlace, Term.anyAtom, anyAtom_mapFreePlace P f c g, anyAtomList_mapFreePlaceList P f c as]
  | _, .nat => rfl
  | _, .zero => rfl
  | c, .succ t => by simp only [Term.mapFreePlace, Term.anyAtom, anyAtom_mapFreePlace P f c t]
  | _, .unit => rfl
  | _, .tt => rfl
  | c, .eq a b d => by
    simp only [Term.mapFreePlace, Term.anyAtom, anyAtom_mapFreePlace P f c a, anyAtom_mapFreePlace P f c b,
      anyAtom_mapFreePlace P f c d]
  | c, .cong a b => by simp only [Term.mapFreePlace, Term.anyAtom, anyAtom_mapFreePlace P f c a, anyAtom_mapFreePlace P f c b]
  | c, .ref a => by simp only [Term.mapFreePlace, Term.anyAtom, anyAtom_mapFreePlace P f c a]
  | c, .id a b d => by
    simp only [Term.mapFreePlace, Term.anyAtom, anyAtom_mapFreePlace P f c a, anyAtom_mapFreePlace P f c b,
      anyAtom_mapFreePlace P f c d]
  | c, .ascribe a b => by
    simp only [Term.mapFreePlace, Term.anyAtom, anyAtom_mapFreePlace P f c a, anyAtom_mapFreePlace P f c b]
  | c, .prim _ as => by simp only [Term.mapFreePlace, Term.anyAtom, anyAtomList_mapFreePlaceList P f c as]
  | c, .tind _ as => by simp only [Term.mapFreePlace, Term.anyAtom, anyAtomList_mapFreePlaceList P f c as]
  | c, .ctor _ _ _ ps as => by
    simp only [Term.mapFreePlace, Term.anyAtom, anyAtomList_mapFreePlaceList P f c ps,
      anyAtomList_mapFreePlaceList P f c as]
  | c, .matchInd _ _ as => by simp only [Term.mapFreePlace, Term.anyAtom, anyAtomArms_mapFreePlaceArms P f c as]
termination_by structural _ t => t

theorem anyAtomList_mapFreePlaceList (P : Value → Bool) (f : Nat → Place → Place) :
    ∀ (c : Nat) (as : List Term), Term.anyAtomList P (Term.mapFreePlaceList f c as) = Term.anyAtomList P as
  | _, [] => rfl
  | c, a :: as => by
    simp only [Term.mapFreePlaceList, Term.anyAtomList, anyAtom_mapFreePlace P f c a,
      anyAtomList_mapFreePlaceList P f c as]
termination_by structural _ as => as

theorem anyAtomArms_mapFreePlaceArms (P : Value → Bool) (f : Nat → Place → Place) :
    ∀ (c : Nat) (as : List (Hint × Term)), Term.anyAtomArms P (Term.mapFreePlaceArms f c as) = Term.anyAtomArms P as
  | _, [] => rfl
  | c, (_, a) :: as => by
    simp only [Term.mapFreePlaceArms, Term.anyAtomArms, anyAtom_mapFreePlace P f c a,
      anyAtomArms_mapFreePlaceArms P f c as]
termination_by structural _ as => as

theorem anyAtomList_mapFreePlaceDoms (P : Value → Bool) (f : Nat → Place → Place) :
    ∀ (c : Nat) (ds : List Term), Term.anyAtomList P (Term.mapFreePlaceDoms f c ds) = Term.anyAtomList P ds
  | _, [] => rfl
  | c, d :: ds => by
    simp only [Term.mapFreePlaceDoms, Term.anyAtomList, anyAtom_mapFreePlace P f c d,
      anyAtomList_mapFreePlaceDoms P f (c + 1) ds]
termination_by structural _ ds => ds
end

mutual
theorem anyAtom_selectArms (P : Value → Bool) (sel : Place → Option (Option Nat)) :
    ∀ (c : Nat) (t : Term), (t.selectArms sel c).anyAtom P = true → t.anyAtom P = true
  | c, .matchInd p ty as, h => by
    simp only [Term.selectArms] at h
    simp only [Term.anyAtom]
    split at h
    · split at h
      · rename_i a ha
        exact anyAtom_selectArmsNth P sel c _ as a ha h
      · simp only [Term.anyAtom] at h; exact anyAtomArms_selectArmsArms P sel c as h
    · simp only [Term.anyAtom] at h; exact anyAtomArms_selectArmsArms P sel c as h
  | c, .matchNat p z s, h => by
    simp only [Term.selectArms] at h
    simp only [Term.anyAtom, Bool.or_eq_true]
    split at h
    · exact .inr (anyAtom_selectArms P sel c s h)
    · simp only [Term.anyAtom, Bool.or_eq_true] at h
      exact h.imp (anyAtom_selectArms P sel c z) (anyAtom_selectArms P sel c s)
  | _, .place _, h => h
  | _, .borrow _, h => h
  | _, .const _, h => h
  | _, .val _, h => h
  | _, .sort _, h => h
  | _, .nat, h => h
  | _, .zero, h => h
  | _, .unit, h => h
  | _, .tt, h => h
  | c, .assign _ t, h => by
    simp only [Term.selectArms, Term.anyAtom] at h ⊢; exact anyAtom_selectArms P sel c t h
  | c, .succ t, h => by
    simp only [Term.selectArms, Term.anyAtom] at h ⊢; exact anyAtom_selectArms P sel c t h
  | c, .ref t, h => by
    simp only [Term.selectArms, Term.anyAtom] at h ⊢; exact anyAtom_selectArms P sel c t h
  | c, .letIn _ t u, h => by
    simp only [Term.selectArms, Term.anyAtom, Bool.or_eq_true] at h ⊢
    exact h.imp (anyAtom_selectArms P sel c t) (anyAtom_selectArms P sel (c + 1) u)
  | c, .seq t u, h => by
    simp only [Term.selectArms, Term.anyAtom, Bool.or_eq_true] at h ⊢
    exact h.imp (anyAtom_selectArms P sel c t) (anyAtom_selectArms P sel c u)
  | c, .cong t u, h => by
    simp only [Term.selectArms, Term.anyAtom, Bool.or_eq_true] at h ⊢
    exact h.imp (anyAtom_selectArms P sel c t) (anyAtom_selectArms P sel c u)
  | c, .ascribe t u, h => by
    simp only [Term.selectArms, Term.anyAtom, Bool.or_eq_true] at h ⊢
    exact h.imp (anyAtom_selectArms P sel c t) (anyAtom_selectArms P sel c u)
  | c, .eq a b d, h => by
    simp only [Term.selectArms, Term.anyAtom, Bool.or_eq_true] at h ⊢
    exact h.imp (Or.imp (anyAtom_selectArms P sel c a) (anyAtom_selectArms P sel c b)) (anyAtom_selectArms P sel c d)
  | c, .id a b d, h => by
    simp only [Term.selectArms, Term.anyAtom, Bool.or_eq_true] at h ⊢
    exact h.imp (Or.imp (anyAtom_selectArms P sel c a) (anyAtom_selectArms P sel c b)) (anyAtom_selectArms P sel c d)
  | c, .pi _ ds cod, h => by
    simp only [Term.selectArms, Term.anyAtom, Bool.or_eq_true] at h ⊢
    exact h.imp (anyAtomList_selectArmsDoms P sel c ds) (anyAtom_selectArms P sel (c + ds.length) cod)
  | c, .fix _ _ ds cod _ b, h => by
    simp only [Term.selectArms, Term.anyAtom, Bool.or_eq_true] at h ⊢
    exact h.imp (Or.imp (anyAtomList_selectArmsDoms P sel c ds) (anyAtom_selectArms P sel (c + ds.length) cod))
      (anyAtom_selectArms P sel (c + ds.length + 1) b)
  | c, .call g as _, h => by
    simp only [Term.selectArms, Term.anyAtom, Bool.or_eq_true] at h ⊢
    exact h.imp (anyAtom_selectArms P sel c g) (anyAtomList_selectArmsList P sel c as)
  | c, .prim _ as, h => by
    simp only [Term.selectArms, Term.anyAtom] at h ⊢; exact anyAtomList_selectArmsList P sel c as h
  | c, .tind _ as, h => by
    simp only [Term.selectArms, Term.anyAtom] at h ⊢; exact anyAtomList_selectArmsList P sel c as h
  | c, .ctor _ _ _ ps as, h => by
    simp only [Term.selectArms, Term.anyAtom, Bool.or_eq_true] at h ⊢
    exact h.imp (anyAtomList_selectArmsList P sel c ps) (anyAtomList_selectArmsList P sel c as)
termination_by structural _ t => t

theorem anyAtom_selectArmsNth (P : Value → Bool) (sel : Place → Option (Option Nat)) :
    ∀ (c k : Nat) (as : List (Hint × Term)) (a : Term), Term.selectArmsNth sel c k as = some a →
      a.anyAtom P = true → Term.anyAtomArms P as = true
  | c, 0, (_, b) :: _, a, ha, h => by
    simp only [Term.selectArmsNth, Option.some.injEq] at ha
    subst ha
    simp only [Term.anyAtomArms, Bool.or_eq_true]
    exact .inl (anyAtom_selectArms P sel c b h)
  | c, k + 1, _ :: as, a, ha, h => by
    simp only [Term.selectArmsNth] at ha
    simp only [Term.anyAtomArms, Bool.or_eq_true]
    exact .inr (anyAtom_selectArmsNth P sel c k as a ha h)
  | _, 0, [], _, ha, _ => by simp [Term.selectArmsNth] at ha
  | _, _ + 1, [], _, ha, _ => by simp [Term.selectArmsNth] at ha
termination_by structural _ _ as => as

theorem anyAtomArms_selectArmsArms (P : Value → Bool) (sel : Place → Option (Option Nat)) :
    ∀ (c : Nat) (as : List (Hint × Term)), Term.anyAtomArms P (Term.selectArmsArms sel c as) = true →
      Term.anyAtomArms P as = true
  | _, [], h => h
  | c, (_, a) :: as, h => by
    simp only [Term.selectArmsArms, Term.anyAtomArms, Bool.or_eq_true] at h ⊢
    exact h.imp (anyAtom_selectArms P sel c a) (anyAtomArms_selectArmsArms P sel c as)
termination_by structural _ as => as

theorem anyAtomList_selectArmsList (P : Value → Bool) (sel : Place → Option (Option Nat)) :
    ∀ (c : Nat) (as : List Term), Term.anyAtomList P (Term.selectArmsList sel c as) = true →
      Term.anyAtomList P as = true
  | _, [], h => h
  | c, a :: as, h => by
    simp only [Term.selectArmsList, Term.anyAtomList, Bool.or_eq_true] at h ⊢
    exact h.imp (anyAtom_selectArms P sel c a) (anyAtomList_selectArmsList P sel c as)
termination_by structural _ as => as

theorem anyAtomList_selectArmsDoms (P : Value → Bool) (sel : Place → Option (Option Nat)) :
    ∀ (c : Nat) (ds : List Term), Term.anyAtomList P (Term.selectArmsDoms sel c ds) = true →
      Term.anyAtomList P ds = true
  | _, [], h => h
  | c, d :: ds, h => by
    simp only [Term.selectArmsDoms, Term.anyAtomList, Bool.or_eq_true] at h ⊢
    exact h.imp (anyAtom_selectArms P sel c d) (anyAtomList_selectArmsDoms P sel (c + 1) ds)
termination_by structural _ ds => ds
end

/-- **Every atom of a block's body is an atom of its match.** -/
theorem anyAtom_blockBody (P : Value → Bool) (split : List (Place × Option Nat)) (caps : List (Place × Nat))
    (mt : Term) (h : (blockBody split caps mt).anyAtom P = true) : mt.anyAtom P = true := by
  unfold blockBody blockSel at h
  rw [anyAtom_mapFreePlace] at h
  split at h
  · exact h
  · exact anyAtom_selectArms P _ 0 mt h

end Ochr
