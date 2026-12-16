import Ochr.Meaning.Strict.Comb

/-!
# A block's body keeps its match's embedded values (lead102)

The block's body is its match with the arms on split captures selected (`Term.selectArms`) and its places renamed to
the block's parameters (`Term.mapFreePlace`, `Ochr.blockBody`). Neither touches a value: the renaming keeps every
embedded value where it is (`valsOk_mapFreePlace`), the selection only drops arms (`valsOk_selectArms`). So whatever
`Term.valsOk` asks of the match (including, inside a sealed block's head, its body and codomain, `Value.valsOkSealed`),
it asks no more of the body (`valsOk_blockBody`). This is why `valsOk` descends at the value and not at a call's head:
selection can move a value into a call's head.
-/

namespace Ochr

mutual
theorem valsOk_mapFreePlace {P : Value → Prop} (f : Nat → Place → Place) :
    ∀ (c : Nat) (t : Term), t.valsOk P → (t.mapFreePlace f c).valsOk P
  | _, .place _, _ => trivial
  | _, .borrow _, _ => trivial
  | c, .assign _ t, h => valsOk_mapFreePlace f c t h
  | c, .letIn _ t u, h => ⟨valsOk_mapFreePlace f c t h.1, valsOk_mapFreePlace f (c + 1) u h.2⟩
  | c, .seq t u, h => ⟨valsOk_mapFreePlace f c t h.1, valsOk_mapFreePlace f c u h.2⟩
  | c, .matchNat _ z s, h => ⟨valsOk_mapFreePlace f c z h.1, valsOk_mapFreePlace f c s h.2⟩
  | _, .const _, _ => trivial
  | _, .val _, h => h
  | _, .sort _, _ => trivial
  | c, .pi _ ds cod, h =>
    ⟨valsOkList_mapFreePlaceDoms f c ds h.1, valsOk_mapFreePlace f (c + ds.length) cod h.2⟩
  | c, .fix _ _ ds cod _ b, h =>
    ⟨valsOkList_mapFreePlaceDoms f c ds h.1, valsOk_mapFreePlace f (c + ds.length) cod h.2.1,
      valsOk_mapFreePlace f (c + ds.length + 1) b h.2.2⟩
  | c, .call g as _, h => ⟨valsOk_mapFreePlace f c g h.1, valsOkList_mapFreePlaceList f c as h.2⟩
  | _, .nat, _ => trivial
  | _, .zero, _ => trivial
  | c, .succ t, h => valsOk_mapFreePlace f c t h
  | _, .unit, _ => trivial
  | _, .tt, _ => trivial
  | c, .eq a b d, h =>
    ⟨valsOk_mapFreePlace f c a h.1, valsOk_mapFreePlace f c b h.2.1, valsOk_mapFreePlace f c d h.2.2⟩
  | c, .cong a b, h => ⟨valsOk_mapFreePlace f c a h.1, valsOk_mapFreePlace f c b h.2⟩
  | c, .ref a, h => valsOk_mapFreePlace f c a h
  | c, .id a b d, h =>
    ⟨valsOk_mapFreePlace f c a h.1, valsOk_mapFreePlace f c b h.2.1, valsOk_mapFreePlace f c d h.2.2⟩
  | c, .ascribe a b, h => ⟨valsOk_mapFreePlace f c a h.1, valsOk_mapFreePlace f c b h.2⟩
  | c, .prim _ as, h => valsOkList_mapFreePlaceList f c as h
  | c, .tind _ as, h => valsOkList_mapFreePlaceList f c as h
  | c, .ctor _ _ _ ps as, h => ⟨valsOkList_mapFreePlaceList f c ps h.1, valsOkList_mapFreePlaceList f c as h.2⟩
  | c, .matchInd _ _ as, h => valsOkArms_mapFreePlaceArms f c as h
termination_by structural _ t => t

theorem valsOkList_mapFreePlaceList {P : Value → Prop} (f : Nat → Place → Place) :
    ∀ (c : Nat) (as : List Term), Term.valsOkList P as → Term.valsOkList P (Term.mapFreePlaceList f c as)
  | _, [], _ => trivial
  | c, a :: as, h => ⟨valsOk_mapFreePlace f c a h.1, valsOkList_mapFreePlaceList f c as h.2⟩
termination_by structural _ as => as

theorem valsOkArms_mapFreePlaceArms {P : Value → Prop} (f : Nat → Place → Place) :
    ∀ (c : Nat) (as : List (Hint × Term)), Term.valsOkArms P as → Term.valsOkArms P (Term.mapFreePlaceArms f c as)
  | _, [], _ => trivial
  | c, (_, a) :: as, h => ⟨valsOk_mapFreePlace f c a h.1, valsOkArms_mapFreePlaceArms f c as h.2⟩
termination_by structural _ as => as

theorem valsOkList_mapFreePlaceDoms {P : Value → Prop} (f : Nat → Place → Place) :
    ∀ (c : Nat) (ds : List Term), Term.valsOkList P ds → Term.valsOkList P (Term.mapFreePlaceDoms f c ds)
  | _, [], _ => trivial
  | c, d :: ds, h => ⟨valsOk_mapFreePlace f c d h.1, valsOkList_mapFreePlaceDoms f (c + 1) ds h.2⟩
termination_by structural _ ds => ds
end

mutual
theorem valsOk_selectArms {P : Value → Prop} (sel : Place → Option (Option Nat)) :
    ∀ (c : Nat) (t : Term), t.valsOk P → (t.selectArms sel c).valsOk P
  | c, .matchInd p ty as, h => by
    simp only [Term.selectArms]
    split
    · split
      · rename_i a ha
        exact valsOk_selectArmsNth sel c _ as a ha h
      · exact valsOkArms_selectArmsArms sel c as h
    · exact valsOkArms_selectArmsArms sel c as h
  | c, .matchNat p z s, h => by
    simp only [Term.selectArms]
    split
    · exact valsOk_selectArms sel c s h.2
    · exact ⟨valsOk_selectArms sel c z h.1, valsOk_selectArms sel c s h.2⟩
  | _, .place _, h => h
  | _, .borrow _, h => h
  | _, .const _, h => h
  | _, .val _, h => h
  | _, .sort _, h => h
  | _, .nat, h => h
  | _, .zero, h => h
  | _, .unit, h => h
  | _, .tt, h => h
  | c, .assign _ t, h => valsOk_selectArms sel c t h
  | c, .succ t, h => valsOk_selectArms sel c t h
  | c, .ref t, h => valsOk_selectArms sel c t h
  | c, .letIn _ t u, h => ⟨valsOk_selectArms sel c t h.1, valsOk_selectArms sel (c + 1) u h.2⟩
  | c, .seq t u, h => ⟨valsOk_selectArms sel c t h.1, valsOk_selectArms sel c u h.2⟩
  | c, .cong t u, h => ⟨valsOk_selectArms sel c t h.1, valsOk_selectArms sel c u h.2⟩
  | c, .ascribe t u, h => ⟨valsOk_selectArms sel c t h.1, valsOk_selectArms sel c u h.2⟩
  | c, .eq a b d, h =>
    ⟨valsOk_selectArms sel c a h.1, valsOk_selectArms sel c b h.2.1, valsOk_selectArms sel c d h.2.2⟩
  | c, .id a b d, h =>
    ⟨valsOk_selectArms sel c a h.1, valsOk_selectArms sel c b h.2.1, valsOk_selectArms sel c d h.2.2⟩
  | c, .pi _ ds cod, h => ⟨valsOkList_selectArmsDoms sel c ds h.1, valsOk_selectArms sel (c + ds.length) cod h.2⟩
  | c, .fix _ _ ds cod _ b, h =>
    ⟨valsOkList_selectArmsDoms sel c ds h.1, valsOk_selectArms sel (c + ds.length) cod h.2.1,
      valsOk_selectArms sel (c + ds.length + 1) b h.2.2⟩
  | c, .call g as _, h => ⟨valsOk_selectArms sel c g h.1, valsOkList_selectArmsList sel c as h.2⟩
  | c, .prim _ as, h => valsOkList_selectArmsList sel c as h
  | c, .tind _ as, h => valsOkList_selectArmsList sel c as h
  | c, .ctor _ _ _ ps as, h => ⟨valsOkList_selectArmsList sel c ps h.1, valsOkList_selectArmsList sel c as h.2⟩
termination_by structural _ t => t

theorem valsOk_selectArmsNth {P : Value → Prop} (sel : Place → Option (Option Nat)) :
    ∀ (c k : Nat) (as : List (Hint × Term)) (a : Term), Term.selectArmsNth sel c k as = some a →
      Term.valsOkArms P as → a.valsOk P
  | c, 0, (_, b) :: _, a, ha, h => by
    simp only [Term.selectArmsNth, Option.some.injEq] at ha
    subst ha
    exact valsOk_selectArms sel c b h.1
  | c, k + 1, _ :: as, a, ha, h => by
    simp only [Term.selectArmsNth] at ha
    exact valsOk_selectArmsNth sel c k as a ha h.2
  | _, 0, [], _, ha, _ => by simp [Term.selectArmsNth] at ha
  | _, _ + 1, [], _, ha, _ => by simp [Term.selectArmsNth] at ha
termination_by structural _ _ as => as

theorem valsOkArms_selectArmsArms {P : Value → Prop} (sel : Place → Option (Option Nat)) :
    ∀ (c : Nat) (as : List (Hint × Term)), Term.valsOkArms P as → Term.valsOkArms P (Term.selectArmsArms sel c as)
  | _, [], h => h
  | c, (_, a) :: as, h => ⟨valsOk_selectArms sel c a h.1, valsOkArms_selectArmsArms sel c as h.2⟩
termination_by structural _ as => as

theorem valsOkList_selectArmsList {P : Value → Prop} (sel : Place → Option (Option Nat)) :
    ∀ (c : Nat) (as : List Term), Term.valsOkList P as → Term.valsOkList P (Term.selectArmsList sel c as)
  | _, [], h => h
  | c, a :: as, h => ⟨valsOk_selectArms sel c a h.1, valsOkList_selectArmsList sel c as h.2⟩
termination_by structural _ as => as

theorem valsOkList_selectArmsDoms {P : Value → Prop} (sel : Place → Option (Option Nat)) :
    ∀ (c : Nat) (ds : List Term), Term.valsOkList P ds → Term.valsOkList P (Term.selectArmsDoms sel c ds)
  | _, [], h => h
  | c, d :: ds, h => ⟨valsOk_selectArms sel c d h.1, valsOkList_selectArmsDoms sel (c + 1) ds h.2⟩
termination_by structural _ ds => ds
end

/-- **A block's body keeps its match's `valsOk`** (lead102, the ruling's 1(c)): renaming and selection never touch an
embedded value. -/
theorem valsOk_blockBody {P : Value → Prop} (split : List (Place × Option Nat)) (caps : List (Place × Nat))
    (mt : Term) (h : mt.valsOk P) : (blockBody split caps mt).valsOk P := by
  unfold blockBody blockSel
  apply valsOk_mapFreePlace
  split
  · exact h
  · exact valsOk_selectArms _ 0 mt h

/-- The same at the body the reference runs (`Meaning.blockBodyOf`). -/
theorem valsOk_blockBodyOf {P : Value → Prop} {K : Meaning.RunCtx} {φ : Meaning.Future} (s : Meaning.SState)
    (mt : Term) (h : mt.valsOk P) : (Meaning.blockBodyOf K φ s mt).valsOk P :=
  valsOk_blockBody _ _ mt h

end Ochr
