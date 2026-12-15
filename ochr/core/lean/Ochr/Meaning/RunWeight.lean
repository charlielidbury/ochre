import Ochr.Basic

set_option autoImplicit false

/-!
# The weight the reference run decreases (`runT`'s termination measure)

The reference run `runT` (`Run.lean`) is defined by well-founded recursion on `2 * wt t + (if tl then 0 else 1)`
(`tl` its tail flag), not by structural recursion on the term: a match's block (D183, D184, D187) runs its body, the
match ITSELF with its places renamed to the block's parameters (`Term.mapFreePlace` after `Term.selectArms`), in tail
position. That body is no subterm and has the match's size, so structural recursion cannot reach it; the weight here
counts every place as `1`, so the renaming keeps it (`wt_mapFreePlace`) and the arm selection does not raise it
(`wt_selectArms_le`), and the lower tail flag makes the measure drop (lead95's design study, `Lead95Block.lean`, whose
weight lemmas are ported here; lead96's re-foundation). A match weighs at least `4`, more than any argument term of a
block's call (`blockArg`, at most `3`), so the block's arguments, run as terms, are below the match too.

The weight counts an embedded value's terms (`wtV`): `meanV`, in the same mutual block as `runT`, runs a closure's,
a Π-closure's and a sealed program's term. Each list element counts `1` more than its own weight, so a list's tail
weighs strictly less than the list whatever its head.
-/

namespace Ochr.Meaning

open Ochr

mutual
/-- The weight of a term: every place, constant and leaf counts `1`, an embedded value its own weight plus `1`. -/
def wt : Term → Nat
  | .place _ => 1
  | .borrow _ => 1
  | .assign _ t => wt t + 1
  | .letIn _ t u => wt t + wt u + 1
  | .seq t u => wt t + wt u + 1
  | .matchNat _ z s => wt z + wt s + 4
  | .const _ => 1
  | .val v => wtV v + 1
  | .sort _ => 1
  | .pi _ ds c => wtL ds + wt c + 1
  | .fix _ _ ds c _ b => wtL ds + wt c + wt b + 1
  | .call f as _ => wt f + wtL as + 1
  | .nat => 1
  | .zero => 1
  | .succ t => wt t + 1
  | .unit => 1
  | .tt => 1
  | .eq a b d => wt a + wt b + wt d + 1
  | .cong a b => wt a + wt b + 1
  | .ref a => wt a + 1
  | .id a b d => wt a + wt b + wt d + 1
  | .ascribe a b => wt a + wt b + 1
  | .prim _ as => wtL as + 1
  | .tind _ as => wtL as + 1
  | .ctor _ _ _ ps as => wtL ps + wtL as + 1
  | .matchInd _ _ as => wtA as + 4
termination_by structural t => t

/-- A list of terms: each element its weight plus `1`. -/
def wtL : List Term → Nat
  | [] => 0
  | a :: as => wt a + wtL as + 1
termination_by structural as => as

/-- A match's arms: each arm its term's weight plus `1`. -/
def wtA : List (Hint × Term) → Nat
  | [] => 0
  | (_, a) :: as => wt a + wtA as + 1
termination_by structural as => as

/-- The weight of a value: the terms it embeds (a closure's, a Π-closure's, a sealed program's) by their weight. -/
def wtV : Value → Nat
  | .zero => 1
  | .succ v => wtV v + 1
  | .unit => 1
  | .gfn _ => 1
  | .clo caps t rd => wtVL caps + wt t + wtRd rd + 1
  | .borrow _ v => wtV v + 1
  | .loan _ => 1
  | .gloan _ v => wtV v + 1
  | .bot => 1
  | .abs _ => 1
  | .sealed t => wt t + 1
  | .proof => 1
  | .tNat => 1
  | .tUnit => 1
  | .tEq A a b => wtV A + wtV a + wtV b + 1
  | .tRef A => wtV A + 1
  | .tPi caps t rd => wtVL caps + wt t + wtRd rd + 1
  | .sort _ => 1
  | .ind _ _ _ ps fs => wtVL ps + wtVL fs + 1
  | .tInd _ args => wtVL args + 1
termination_by structural v => v

/-- A list of values: each element its weight plus `1`. -/
def wtVL : List Value → Nat
  | [] => 0
  | v :: vs => wtV v + wtVL vs + 1
termination_by structural vs => vs

/-- A closure's recorded readings and types: each type its weight plus `1`. -/
def wtRd : List (DeclInfo × Value) → Nat
  | [] => 0
  | (_, v) :: rest => wtV v + wtRd rest + 1
termination_by structural rest => rest
end

mutual
/-- **The checker's renaming keeps the weight** (`Term.mapFreePlace`, the block's renaming of its places to its
parameters, at any renaming function and depth). PROVED. -/
theorem wt_mapFreePlace (f : Nat → Place → Place) : ∀ (c : Nat) (t : Term), wt (t.mapFreePlace f c) = wt t
  | _, .place _ => rfl
  | _, .borrow _ => rfl
  | c, .assign _ t => by simp only [Term.mapFreePlace, wt, wt_mapFreePlace f c t]
  | c, .letIn _ t u => by simp only [Term.mapFreePlace, wt, wt_mapFreePlace f c t, wt_mapFreePlace f (c + 1) u]
  | c, .seq t u => by simp only [Term.mapFreePlace, wt, wt_mapFreePlace f c t, wt_mapFreePlace f c u]
  | c, .matchNat _ z s => by simp only [Term.mapFreePlace, wt, wt_mapFreePlace f c z, wt_mapFreePlace f c s]
  | _, .const _ => rfl
  | _, .val _ => rfl
  | _, .sort _ => rfl
  | c, .pi _ ds cod => by
    simp only [Term.mapFreePlace, wt, wtL_mapFreePlaceDoms f c ds, wt_mapFreePlace f (c + ds.length) cod]
  | c, .fix _ _ ds cod _ b => by
    simp only [Term.mapFreePlace, wt, wtL_mapFreePlaceDoms f c ds, wt_mapFreePlace f (c + ds.length) cod,
      wt_mapFreePlace f (c + ds.length + 1) b]
  | c, .call g as _ => by simp only [Term.mapFreePlace, wt, wt_mapFreePlace f c g, wtL_mapFreePlaceList f c as]
  | _, .nat => rfl
  | _, .zero => rfl
  | c, .succ t => by simp only [Term.mapFreePlace, wt, wt_mapFreePlace f c t]
  | _, .unit => rfl
  | _, .tt => rfl
  | c, .eq a b d => by
    simp only [Term.mapFreePlace, wt, wt_mapFreePlace f c a, wt_mapFreePlace f c b, wt_mapFreePlace f c d]
  | c, .cong a b => by simp only [Term.mapFreePlace, wt, wt_mapFreePlace f c a, wt_mapFreePlace f c b]
  | c, .ref a => by simp only [Term.mapFreePlace, wt, wt_mapFreePlace f c a]
  | c, .id a b d => by
    simp only [Term.mapFreePlace, wt, wt_mapFreePlace f c a, wt_mapFreePlace f c b, wt_mapFreePlace f c d]
  | c, .ascribe a b => by simp only [Term.mapFreePlace, wt, wt_mapFreePlace f c a, wt_mapFreePlace f c b]
  | c, .prim _ as => by simp only [Term.mapFreePlace, wt, wtL_mapFreePlaceList f c as]
  | c, .tind _ as => by simp only [Term.mapFreePlace, wt, wtL_mapFreePlaceList f c as]
  | c, .ctor _ _ _ ps as => by
    simp only [Term.mapFreePlace, wt, wtL_mapFreePlaceList f c ps, wtL_mapFreePlaceList f c as]
  | c, .matchInd _ _ as => by simp only [Term.mapFreePlace, wt, wtA_mapFreePlaceArms f c as]
termination_by structural _ t => t

theorem wtL_mapFreePlaceList (f : Nat → Place → Place) : ∀ (c : Nat) (as : List Term),
    wtL (Term.mapFreePlaceList f c as) = wtL as
  | _, [] => rfl
  | c, a :: as => by simp only [Term.mapFreePlaceList, wtL, wt_mapFreePlace f c a, wtL_mapFreePlaceList f c as]
termination_by structural _ as => as

theorem wtA_mapFreePlaceArms (f : Nat → Place → Place) : ∀ (c : Nat) (as : List (Hint × Term)),
    wtA (Term.mapFreePlaceArms f c as) = wtA as
  | _, [] => rfl
  | c, (_, a) :: as => by
    simp only [Term.mapFreePlaceArms, wtA, wt_mapFreePlace f c a, wtA_mapFreePlaceArms f c as]
termination_by structural _ as => as

theorem wtL_mapFreePlaceDoms (f : Nat → Place → Place) : ∀ (c : Nat) (ds : List Term),
    wtL (Term.mapFreePlaceDoms f c ds) = wtL ds
  | _, [] => rfl
  | c, d :: ds => by
    simp only [Term.mapFreePlaceDoms, wtL, wt_mapFreePlace f c d, wtL_mapFreePlaceDoms f (c + 1) ds]
termination_by structural _ ds => ds
end

mutual
/-- **The checker's arm selection does not grow the weight** (`Term.selectArms`: a match on a split capture replaced by
its constructor's arm, K1(g)). PROVED. -/
theorem wt_selectArms_le (sel : Place → Option (Option Nat)) : ∀ (c : Nat) (t : Term), wt (t.selectArms sel c) ≤ wt t
  | c, .matchInd p ty as => by
    have hA := wtA_selectArmsArms_le sel c as
    simp only [Term.selectArms]
    split
    · split
      · rename_i a h
        have := selectArmsNth_le sel c _ as a h
        simp only [wt]; omega
      · simp only [wt]; omega
    · simp only [wt]; omega
  | c, .matchNat p z s => by
    have hz := wt_selectArms_le sel c z
    have hs := wt_selectArms_le sel c s
    simp only [Term.selectArms]
    split
    · simp only [wt]; omega
    · simp only [wt]; omega
  | _, .place _ => Nat.le_refl _
  | _, .borrow _ => Nat.le_refl _
  | c, .assign _ t => by have := wt_selectArms_le sel c t; simp only [Term.selectArms, wt]; omega
  | c, .letIn _ t u => by
    have := wt_selectArms_le sel c t; have := wt_selectArms_le sel (c + 1) u
    simp only [Term.selectArms, wt]; omega
  | c, .seq t u => by
    have := wt_selectArms_le sel c t; have := wt_selectArms_le sel c u; simp only [Term.selectArms, wt]; omega
  | _, .const _ => Nat.le_refl _
  | _, .val _ => Nat.le_refl _
  | _, .sort _ => Nat.le_refl _
  | c, .pi _ ds cod => by
    have := wtL_selectArmsDoms_le sel c ds; have := wt_selectArms_le sel (c + ds.length) cod
    simp only [Term.selectArms, wt]; omega
  | c, .fix _ _ ds cod _ b => by
    have := wtL_selectArmsDoms_le sel c ds; have := wt_selectArms_le sel (c + ds.length) cod
    have := wt_selectArms_le sel (c + ds.length + 1) b
    simp only [Term.selectArms, wt]; omega
  | c, .call g as _ => by
    have := wt_selectArms_le sel c g; have := wtL_selectArmsList_le sel c as; simp only [Term.selectArms, wt]; omega
  | _, .nat => Nat.le_refl _
  | _, .zero => Nat.le_refl _
  | c, .succ t => by have := wt_selectArms_le sel c t; simp only [Term.selectArms, wt]; omega
  | _, .unit => Nat.le_refl _
  | _, .tt => Nat.le_refl _
  | c, .eq a b d => by
    have := wt_selectArms_le sel c a; have := wt_selectArms_le sel c b; have := wt_selectArms_le sel c d
    simp only [Term.selectArms, wt]; omega
  | c, .cong a b => by
    have := wt_selectArms_le sel c a; have := wt_selectArms_le sel c b; simp only [Term.selectArms, wt]; omega
  | c, .ref a => by have := wt_selectArms_le sel c a; simp only [Term.selectArms, wt]; omega
  | c, .id a b d => by
    have := wt_selectArms_le sel c a; have := wt_selectArms_le sel c b; have := wt_selectArms_le sel c d
    simp only [Term.selectArms, wt]; omega
  | c, .ascribe a b => by
    have := wt_selectArms_le sel c a; have := wt_selectArms_le sel c b; simp only [Term.selectArms, wt]; omega
  | c, .prim _ as => by have := wtL_selectArmsList_le sel c as; simp only [Term.selectArms, wt]; omega
  | c, .tind _ as => by have := wtL_selectArmsList_le sel c as; simp only [Term.selectArms, wt]; omega
  | c, .ctor _ _ _ ps as => by
    have := wtL_selectArmsList_le sel c ps; have := wtL_selectArmsList_le sel c as
    simp only [Term.selectArms, wt]; omega
termination_by structural _ t => t

theorem selectArmsNth_le (sel : Place → Option (Option Nat)) : ∀ (c k : Nat) (as : List (Hint × Term)) (a : Term),
    Term.selectArmsNth sel c k as = some a → wt a ≤ wtA as
  | c, 0, (_, b) :: _, a, h => by
    simp only [Term.selectArmsNth, Option.some.injEq] at h
    subst h
    have := wt_selectArms_le sel c b
    simp only [wtA]; omega
  | c, k + 1, _ :: as, a, h => by
    simp only [Term.selectArmsNth] at h
    have := selectArmsNth_le sel c k as a h
    simp only [wtA]; omega
  | _, 0, [], _, h => by simp [Term.selectArmsNth] at h
  | _, _ + 1, [], _, h => by simp [Term.selectArmsNth] at h
termination_by structural _ _ as => as

theorem wtA_selectArmsArms_le (sel : Place → Option (Option Nat)) : ∀ (c : Nat) (as : List (Hint × Term)),
    wtA (Term.selectArmsArms sel c as) ≤ wtA as
  | _, [] => Nat.le_refl _
  | c, (_, a) :: as => by
    have := wt_selectArms_le sel c a; have := wtA_selectArmsArms_le sel c as
    simp only [Term.selectArmsArms, wtA]; omega
termination_by structural _ as => as

theorem wtL_selectArmsList_le (sel : Place → Option (Option Nat)) : ∀ (c : Nat) (as : List Term),
    wtL (Term.selectArmsList sel c as) ≤ wtL as
  | _, [] => Nat.le_refl _
  | c, a :: as => by
    have := wt_selectArms_le sel c a; have := wtL_selectArmsList_le sel c as
    simp only [Term.selectArmsList, wtL]; omega
termination_by structural _ as => as

theorem wtL_selectArmsDoms_le (sel : Place → Option (Option Nat)) : ∀ (c : Nat) (ds : List Term),
    wtL (Term.selectArmsDoms sel c ds) ≤ wtL ds
  | _, [] => Nat.le_refl _
  | c, d :: ds => by
    have := wt_selectArms_le sel c d; have := wtL_selectArmsDoms_le sel (c + 1) ds
    simp only [Term.selectArmsDoms, wtL]; omega
termination_by structural _ ds => ds
end

/-- The decreasing proofs of the reference run's mutual block (`Run.lean`): every goal is linear in the weights once
they are unfolded one layer, the tail flags' `if` an atom on both sides or decided. -/
macro "run_decreasing" : tactic => `(tactic| (
  all_goals (try simp only [wt, wtL, wtA, wtV, wtVL, wtRd, Bool.false_eq_true, if_false, if_true] at *)
  all_goals first | omega | (split <;> omega)))

end Ochr.Meaning
