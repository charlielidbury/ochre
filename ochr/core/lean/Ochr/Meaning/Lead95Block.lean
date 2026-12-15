import Ochr.Basic
import Ochr.Meaning.Apply1

set_option autoImplicit false

/-!
# lead95: can the reference make a non-tail match's block call? (a design study's prototype; nothing imports it)

The orchestrator's ruling under study: the reference run `runT`, at a match not in tail position on several
constructors, builds the block's function as the checker's `closeBlock` does and CALLS it, as the checker does since
main's D183. Two questions decide whether it can, and this file tests each on the real syntax and the real model:

1. **Termination.** `runT` is defined by structural recursion on the term (`termination_by structural t => t`,
   `Run.lean`). The block's body is the match ITSELF, its places renamed to the parameters (`closeBlock`'s
   `mt.mapFreePlace …` after `selectArms`), run in tail position: not a subterm, and of the same size, so `runT` cannot
   call itself on it as it is defined. Part 1 shows the way out on the real `Term`: a weight that ignores places is
   INVARIANT under the checker's own renaming (`wt_mapFreePlace`) and does not grow under its arm selection
   (`wt_selectArms_le`), so the measure `2 * wt t + (non-tail ? 1 : 0)` decreases from a non-tail match to its block's
   body in tail position, and from every form to its subterms. `runB` is a toy run with exactly that block clause,
   accepted by well-founded recursion; its block clause unfolds by `rw`, not by `rfl` (well-founded definitions are
   irreducible): the price the real `runT` would pay.
2. **What a block may mean in the model.** The model's closures are TOTAL functions on their domains: `mkTelL` builds a
   closure's element only if its body succeeds at every tuple of members of its parameters' types, and `closureL` is
   `err` otherwise (Part 2, `closureL_err_of_fail`). A checker block's arms are checked at its captures' CURRENT values
   (`closeBlock` checks each arm in place, only the scrutinee refined), never over their types, so a block whose arm
   reads a known value of another capture is not total: such a block cannot be a closure VALUE of the model.
-/

namespace Ochr.Meaning.Lead95

open Ochr

/-! ## 1. Termination: a weight the checker's renaming keeps -/

mutual
/-- The size of a term counting every place, embedded value and leaf as `1`: what the block's renaming
(`Term.mapFreePlace`, which rewrites places only) cannot change. -/
def wt : Term → Nat
  | .place _ => 1
  | .borrow _ => 1
  | .assign _ t => wt t + 1
  | .letIn _ t u => wt t + wt u + 1
  | .seq t u => wt t + wt u + 1
  | .matchNat _ z s => wt z + wt s + 1
  | .const _ => 1
  | .val _ => 1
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
  | .matchInd _ _ as => wtA as + 1
termination_by structural t => t

def wtL : List Term → Nat
  | [] => 0
  | a :: as => wt a + wtL as
termination_by structural as => as

def wtA : List (Hint × Term) → Nat
  | [] => 0
  | (_, a) :: as => wt a + wtA as
termination_by structural as => as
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

/-- **The block's body as `closeBlock` builds it** (main's `Machine.closeBlock`): the match with each split capture's
arm selected (`selectArms`, K1(g)), then its places renamed to the parameters (`mapFreePlace`; `ren` is `closeBlock`'s
function of the capture list: the `k`-th capture to `var (c + n - 1 - k)`, under `*` for a capture by `&`, with the rest
of the path appended). Any `sel` and `ren`: the bound below does not read them. -/
def blockBody (sel : Place → Option (Option Nat)) (ren : Nat → Place → Place) (mt : Term) : Term :=
  (mt.selectArms sel 0).mapFreePlace ren 0

/-- The block's body weighs no more than the match. PROVED. -/
theorem wt_blockBody_le (sel : Place → Option (Option Nat)) (ren : Nat → Place → Place) (mt : Term) :
    wt (blockBody sel ren mt) ≤ wt mt := by
  unfold blockBody
  rw [wt_mapFreePlace]
  exact wt_selectArms_le sel 0 mt

/-- **A toy reference run with the block clause**, by well-founded recursion on `2 * wt t + (non-tail ? 1 : 0)`: a
non-tail match runs its block's body in tail position (the match itself, renamed: same weight, lower flag); a tail
match runs an arm (`tag` stands for the scrutinee's tag); a sequence and a `let` run their parts. The real `runT`'s
other clauses recurse into subterms (lower weight) or into an embedded value's term (`meanV`: the weight would count a
value's embedded terms, which `mapFreePlace` leaves alone). -/
def runB (sel : Place → Option (Option Nat)) (ren : Nat → Place → Place) (tag : Place → Nat) (tl : Bool) (t : Term) :
    Option Nat :=
  match t with
  | .seq a b => (runB sel ren tag false a).bind fun _ => runB sel ren tag tl b
  | .letIn _ a b => (runB sel ren tag false a).bind fun _ => runB sel ren tag tl b
  | .matchNat p z s =>
    if _h : tl = true then (if tag p = 0 then runB sel ren tag true z else runB sel ren tag true s)
    else
      have _hb := wt_blockBody_le sel ren (.matchNat p z s)
      runB sel ren tag true (blockBody sel ren (.matchNat p z s))
  | .zero => some 0
  | .succ u => (runB sel ren tag false u).map (· + 1)
  | _ => none
termination_by 2 * wt t + (if tl then 0 else 1)
decreasing_by
  all_goals simp_all only [wt, Bool.false_eq_true, if_false, if_true, Bool.not_eq_true]
  all_goals first | omega | (split <;> omega)

/-- **The block clause unfolds by the equation lemma** (`rw`), PROVED; NOT by `rfl` (a well-founded definition is
irreducible): every proof that unfolds `runT` by `rfl`/defeq would be rewritten to use the equations. -/
theorem runB_block (sel : Place → Option (Option Nat)) (ren : Nat → Place → Place) (tag : Place → Nat) (p : Place)
    (z s : Term) :
    runB sel ren tag false (.matchNat p z s) = runB sel ren tag true (blockBody sel ren (.matchNat p z s)) := by
  fail_if_success rfl
  rw [runB]
  simp

/-! ## 2. A closure of the model is a TOTAL function on its domains -/

section
universe u
variable (L : Lvl.{u}) (φ : Future)

/-- `xs` are members, encoded, of the successive parameters of the code `t` (one per parameter, to the leaf). -/
def TelPath : {Fin C : Type u} → Tel L.Code Fin C → List Sem → Prop
  | _, _, .dat _ _ _, [] => True
  | _, _, .ref _ _ _, [] => True
  | _, _, .param _ _ A c _ k, x :: xs => ∃ a : A, x = L.enc c a ∧ TelPath (k a) xs
  | _, _, .dat _ _ _, _ :: _ => False
  | _, _, .ref _ _ _, _ :: _ => False
  | _, _, .param .., [] => False

/-- **A body that fails at ONE tuple of members leaves no element** (`mkTelL`, the construction of a closure's
meaning along its type's code, asks the body to succeed at every member of every parameter). PROVED. -/
theorem mkTelL_none_of_fail : ∀ {Fin C : Type u} (t : Tel L.Code Fin C) (acc xs : List Sem)
    (mkFin : List Sem → Option (Fin × List Sem)) (g : List Sem → Option BodyOut),
    TelPath L t xs → g (acc ++ xs) = none → mkTelL L φ t acc mkFin g = none
  | _, _, .dat _ _ _, acc, [], mkFin, g, _, hg => by simp only [List.append_nil] at hg; simp [mkTelL, hg]
  | _, _, .ref _ _ _, acc, [], mkFin, g, _, hg => by simp only [List.append_nil] at hg; simp [mkTelL, hg]
  | _, _, .param _ isRef A c _ k, acc, x :: xs, mkFin, g, hp, hg => by
    simp only [TelPath] at hp
    obtain ⟨a, rfl, hp⟩ := hp
    have ih := mkTelL_none_of_fail (k a) (acc ++ [L.enc c a]) xs (extMkL isRef _ A mkFin (L.dec c)) g hp
      (by simpa using hg)
    simp only [mkTelL]
    rw [dif_neg]
    intro h
    have := h a
    rw [ih] at this
    exact absurd this (by simp)
  | _, _, .dat _ _ _, _, _ :: _, _, _, hp, _ => absurd hp (by simp [TelPath])
  | _, _, .ref _ _ _, _, _ :: _, _, _, hp, _ => absurd hp (by simp [TelPath])
  | _, _, .param .., _, [], _, _, hp, _ => absurd hp (by simp [TelPath])

/-- **So a closure whose body fails at one tuple of members means `err`** (`closureL`; `closureAt` at every level
`l ≥ 1` is `closureL`). PROVED. A checker block is checked at its captures' CURRENT values (`closeBlock` runs each arm in
place, only the scrutinee refined), while its parameters' domains are the captures' TYPES, independent of one another:
`def UnkTot (k : Nat) : Nat := (let a = 0; let x = match k { Z => (let h : Eq(Nat, a, 0) = refl; 1), S _ => 2 }; x)`
is accepted (the checker of spine 53d75f3c4, run: `scratchpad/lead95/atk/Tot.lean`), and its block's body fails the
reference's strict ascription at the tuple `a' = 1, k' = 0` (by reading: `refl : Eq(Nat, 1, 0)`), so the block, as a
closure of the model, is `err`. -/
theorem closureL_err_of_fail {C : Type u} (t : Tel L.Code PUnit C) (g : List Sem → Option BodyOut) (xs : List Sem)
    (hp : TelPath L t xs) (hg : g xs = none) : closureL L φ t g = .err := by
  unfold closureL
  rw [mkTelL_none_of_fail L φ t [] xs _ g hp (by simpa using hg)]

end

end Ochr.Meaning.Lead95
