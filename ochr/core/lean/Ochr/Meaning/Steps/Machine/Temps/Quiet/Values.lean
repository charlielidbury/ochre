import Ochr.Meaning.Steps.Machine.Temps.Quiet.Defs

/-!
# The quiet operations' fact: the three writes below the floor, on a kept-or-ended value (mc11)

By reading (mc11, RULING-mc11-1), the only writes below the floor the ten quiet operations make outside a private copy
are `endBorrow`'s: the REMAINDER (`setAt` at the borrow's holder: `⊥` exactly where the value's root borrow is `ℓ`, given
no borrow below its root), the FILL (`substV (loan ℓ) c`: a value with no loan and no mark is returned unchanged by its
first test) and the `.ended`/`.mark` LEND (`lendV`: a value with no loan, no mark and no borrow below its root is
returned unchanged, a root borrow keeping its label; only `.into`, the call's, relabels a held borrow). Each is a `KE`
step. The attack table (premises dropped one at a time: the instance fails exactly there) is in `reports/mc11.md`.
-/

set_option linter.unusedSimpArgs false

namespace Ochr
mutual
theorem _root_.Ochr.Value.anyAtom_or (P Q : Value → Bool) (v : Value) :
    v.anyAtom (fun a => P a || Q a) = (v.anyAtom P || v.anyAtom Q) := by
    cases v with
    | succ w | tRef w | borrow _ w | gloan _ w =>
      have h0 := Value.anyAtom_or P Q w; simp only [Value.anyAtom, h0, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
    | sealed t => have h0 := Term.anyAtom_or P Q t; simp only [Value.anyAtom, h0, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
    | tInd _ fs => have h0 := Value.anyAtomList_or P Q fs; simp only [Value.anyAtom, h0, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
    | tEq A a b =>
      have h0 := Value.anyAtom_or P Q A; have h1 := Value.anyAtom_or P Q a; have h2 := Value.anyAtom_or P Q b; simp only [Value.anyAtom, h0, h1, h2, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
    | clo cs t rd | tPi cs t rd =>
      have h0 := Value.anyAtomList_or P Q cs; have h1 := Term.anyAtom_or P Q t; have h2 := Value.anyAtomRd_or P Q rd; simp only [Value.anyAtom, h0, h1, h2, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
    | ind _ _ _ ps fs =>
      have h0 := Value.anyAtomList_or P Q ps; have h1 := Value.anyAtomList_or P Q fs; simp only [Value.anyAtom, h0, h1, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
    | zero | unit | gfn _ | loan _ | bot | abs _ | proof | tNat | tUnit | sort _ => simp [Value.anyAtom]
theorem _root_.Ochr.Value.anyAtomList_or (P Q : Value → Bool) :
    ∀ (vs : List Value), Value.anyAtomList (fun a => P a || Q a) vs = (Value.anyAtomList P vs || Value.anyAtomList Q vs)
  | [] => by simp [Value.anyAtomList]
  | v :: vs => by
    have h0 := Value.anyAtom_or P Q v; have h1 := Value.anyAtomList_or P Q vs; simp only [Value.anyAtomList, h0, h1, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
theorem _root_.Ochr.Value.anyAtomRd_or (P Q : Value → Bool) :
    ∀ (rd : List (DeclInfo × Value)), Value.anyAtomRd (fun a => P a || Q a) rd = (Value.anyAtomRd P rd || Value.anyAtomRd Q rd)
  | [] => by simp [Value.anyAtomRd]
  | (_, v) :: rd => by
    have h0 := Value.anyAtom_or P Q v; have h1 := Value.anyAtomRd_or P Q rd; simp only [Value.anyAtomRd, h0, h1, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
theorem _root_.Ochr.Term.anyAtom_or (P Q : Value → Bool) (t : Term) :
    t.anyAtom (fun a => P a || Q a) = (t.anyAtom P || t.anyAtom Q) := by
    cases t with
    | val v => have h0 := Value.anyAtom_or P Q v; simp only [Term.anyAtom, h0]
    | assign _ u | succ u | ref u => have h0 := Term.anyAtom_or P Q u; simp only [Term.anyAtom, h0]
    | letIn _ a b | seq a b | cong a b | ascribe a b =>
      have h0 := Term.anyAtom_or P Q a; have h1 := Term.anyAtom_or P Q b; simp only [Term.anyAtom, h0, h1, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
    | matchNat _ a b =>
      have h0 := Term.anyAtom_or P Q a; have h1 := Term.anyAtom_or P Q b; simp only [Term.anyAtom, h0, h1, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
    | pi _ ds c =>
      have h0 := Term.anyAtomList_or P Q ds; have h1 := Term.anyAtom_or P Q c; simp only [Term.anyAtom, h0, h1, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
    | fix _ _ ds c _ b =>
      have h0 := Term.anyAtomList_or P Q ds; have h1 := Term.anyAtom_or P Q c; have h2 := Term.anyAtom_or P Q b; simp only [Term.anyAtom, h0, h1, h2, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
    | call f as _ =>
      have h0 := Term.anyAtom_or P Q f; have h1 := Term.anyAtomList_or P Q as; simp only [Term.anyAtom, h0, h1, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
    | eq a b c | id a b c =>
      have h0 := Term.anyAtom_or P Q a; have h1 := Term.anyAtom_or P Q b; have h2 := Term.anyAtom_or P Q c; simp only [Term.anyAtom, h0, h1, h2, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
    | ctor _ _ _ ps as =>
      have h0 := Term.anyAtomList_or P Q ps; have h1 := Term.anyAtomList_or P Q as; simp only [Term.anyAtom, h0, h1, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
    | prim _ as | tind _ as => have h0 := Term.anyAtomList_or P Q as; simp only [Term.anyAtom, h0]
    | matchInd _ _ as => have h0 := Term.anyAtomArms_or P Q as; simp only [Term.anyAtom, h0]
    | _ => simp [Term.anyAtom]
theorem _root_.Ochr.Term.anyAtomList_or (P Q : Value → Bool) :
    ∀ (ts : List Term), Term.anyAtomList (fun a => P a || Q a) ts = (Term.anyAtomList P ts || Term.anyAtomList Q ts)
  | [] => by simp [Term.anyAtomList]
  | t :: ts => by
    have h0 := Term.anyAtom_or P Q t; have h1 := Term.anyAtomList_or P Q ts; simp only [Term.anyAtomList, h0, h1, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
theorem _root_.Ochr.Term.anyAtomArms_or (P Q : Value → Bool) :
    ∀ (as : List (Hint × Term)), Term.anyAtomArms (fun a => P a || Q a) as = (Term.anyAtomArms P as || Term.anyAtomArms Q as)
  | [] => by simp [Term.anyAtomArms]
  | (_, t) :: as => by
    have h0 := Term.anyAtom_or P Q t; have h1 := Term.anyAtomArms_or P Q as; simp only [Term.anyAtomArms, h0, h1, Bool.or_assoc, Bool.or_comm, Bool.or_left_comm]
end
end Ochr

namespace Ochr.Meaning.Steps.Machine.Quiet

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.DecideScope

/-! ## The remainder -/

theorem takeBorrow_none_of_noBorrow {l : Nat} : ∀ {w : Value}, w.hasBorrow = false → w.takeBorrow l = none
  | .borrow _ _, h => by simp [Value.hasBorrow, Value.anyAtom] at h
  | .succ w, h => by
    have : w.hasBorrow = false := by simpa [Value.hasBorrow, Value.anyAtom] using h
    simp [Value.takeBorrow, takeBorrow_none_of_noBorrow this]
  | .zero, _ | .unit, _ | .gfn _, _ | .clo _ _ _, _ | .tPi _ _ _, _ | .loan _, _ | .gloan _ _, _ | .bot, _
  | .abs _, _ | .proof, _ | .tNat, _ | .tUnit, _ | .sort _, _ | .tRef _, _ | .tEq _ _ _, _ | .sealed _, _
  | .tInd _ _, _ | .ind _ _ _ _ _, _ => by simp [Value.takeBorrow]

/-- With no borrow below its root, a value gives up the borrow `ℓ` only at its root, leaving `⊥`. -/
theorem takeBorrow_nbbr {l : Nat} {w c r : Value} (hb : w.borrowBelowRoot = false) (h : w.takeBorrow l = some (c, r)) :
    w = .borrow l c ∧ r = .bot := by
  cases w with
  | borrow m w =>
    simp only [Value.borrowBelowRoot] at hb
    simp only [Value.takeBorrow, takeBorrow_none_of_noBorrow hb, Option.map_none] at h
    split at h
    · cases h; rename_i hm; simp at hm; subst hm; exact ⟨rfl, rfl⟩
    · cases h
  | _ =>
    simp only [Value.borrowBelowRoot] at hb
    rw [takeBorrow_none_of_noBorrow hb] at h; cases h

/-- **The remainder is a `KE` step**: a kept-or-ended value giving up a borrow is `⊥`, and it held one. -/
theorem KE.remainder {l : Nat} {w cur c rest : Value} (hk : KE w cur) (h : cur.takeBorrow l = some (c, rest)) :
    KE w rest := by
  intro hl hb
  rcases hk hl hb with rfl | ⟨hw, rfl⟩
  · obtain ⟨rfl, rfl⟩ := takeBorrow_nbbr hb h
    exact .inr ⟨⟨l, c, rfl⟩, rfl⟩
  · simp [Value.takeBorrow] at h

/-! ## The fill -/

/-- A value with no loan and no mark holds no atom `exact` to a loan. -/
theorem anyAtom_exact_loan_false {v : Value} (hv : v.hasLoanOrMark = false) (l : Nat) :
    v.anyAtom (·.exact (.loan l)) = false := by
  cases h : v.anyAtom (·.exact (.loan l)) with
  | false => rfl
  | true =>
    have h' : v.hasLoanOrMark = true :=
      Value.anyAtom_mono (fun a ha => by cases a <;> simp_all [Value.exact]) v h
    rw [hv] at h'; cases h'

/-- **The fill is a `KE` step**: substituting for a loan returns a value with no loan and no mark unchanged. -/
theorem retK_substV_loan (nf : Nat) (l : Nat) (r v : Value) :
    RetK (Ochr.substV nf (.loan l) r v) (fun a => v.hasLoanOrMark = false → a = v) := by
  cases nf with
  | zero => unfold Ochr.substV; exact RetK.exhausted'
  | succ n =>
    constructor
    intro s f lg a s' f' l' e hl
    revert e
    unfold Ochr.substV
    dsimp only
    rw [anyAtom_exact_loan_false hl l]
    intro e
    exact (RetK.pure' (P := (· = v)) rfl).run s f lg a s' f' l' e

theorem retK_substV_ke {nf : Nat} {x r v : Value} (hx : ∃ l, x = .loan l) : RetKR (Ochr.substV nf x r v) (KE v) := by
  obtain ⟨l, rfl⟩ := hx
  exact ⟨fun s f lg a s' f' l' _ e hl _ => .inl ((retK_substV_loan nf l r v).run s f lg a s' f' l' e hl)⟩

/-! ## The lend (other than `.into`) -/

/-- A value with no loan, no mark and no borrow holds no atom a lend reads. -/
theorem anyAtom_lend_false {v : Value} (hl : v.hasLoanOrMark = false) (hb : v.hasBorrow = false) (l : Nat) :
    v.anyAtom (fun | .loan m | .gloan m _ | .borrow m _ => m == l | _ => false) = false := by
  cases h : v.anyAtom (fun | .loan m | .gloan m _ | .borrow m _ => m == l | _ => false) with
  | false => rfl
  | true =>
    have h' := Value.anyAtom_mono (Q := fun a => (match a with | .loan _ | .gloan _ _ => true | _ => false) ||
      (match a with | .borrow _ _ => true | _ => false)) (fun a ha => by cases a <;> simp_all) v h
    rw [Value.anyAtom_or] at h'
    have e1 : v.hasLoanOrMark = v.anyAtom (fun a => match a with | .loan _ | .gloan _ _ => true | _ => false) := rfl
    have e2 : v.hasBorrow = v.anyAtom (fun a => match a with | .borrow _ _ => true | _ => false) := rfl
    rw [← e1, ← e2, hl, hb] at h'; cases h'

theorem retK_lendV_clean (nf : Nat) (op : LendOp) {v : Value} (hl : v.hasLoanOrMark = false)
    (hb : v.hasBorrow = false) : RetK (Ochr.lendV nf op v) (· = v) := by
  cases nf with
  | zero => unfold Ochr.lendV; exact RetK.exhausted'
  | succ n =>
    unfold Ochr.lendV
    cases op <;> dsimp only <;> split
    all_goals first
      | exact RetK.pure' rfl
      | (next hc =>
          exfalso; apply hc
          simp only [Bool.not_eq_true']
          exact anyAtom_lend_false hl hb _)

/-- **The lend is a `KE` step**: a lend other than `.into` returns a value with no loan, no mark and no borrow below
its root unchanged (a root borrow keeps its label; its content is returned unchanged). -/
theorem retK_lendV_ke {nf : Nat} {op : LendOp} {v : Value} (hop : ∀ l g, op ≠ .into l g) :
    RetKR (Ochr.lendV nf op v) (KE v) := by
  refine ⟨fun s f lg a s' f' l' _ e hl hb => .inl ?_⟩
  cases v with
  | borrow m c =>
    simp only [Value.borrowBelowRoot] at hb
    have hlc : c.hasLoanOrMark = false := by
      simpa [Value.hasLoanOrMark, Value.anyAtom] using hl
    cases nf with
    | zero => revert e; unfold Ochr.lendV; intro e; exact (RetK.exhausted' (P := (· = Value.borrow m c))).run s f lg a s' f' l' e
    | succ n =>
      revert e
      unfold Ochr.lendV
      cases op with
      | into l g => exact absurd rfl (hop l g)
      | mark l g =>
        dsimp only
        intro e
        refine (RetK.ite' (P := (· = Value.borrow m c)) (RetK.pure' rfl) (RetK.bind_of (retK_lendV_clean n _ hlc hb) fun c' hc => ?_)).run
          s f lg a s' f' l' e
        subst hc; exact RetK.pure' rfl
      | ended l gs =>
        dsimp only
        intro e
        refine (RetK.ite' (P := (· = Value.borrow m c)) (RetK.pure' rfl) (RetK.bind_of (retK_lendV_clean n _ hlc hb) fun c' hc => ?_)).run
          s f lg a s' f' l' e
        subst hc; exact RetK.pure' rfl
  | _ =>
    simp only [Value.borrowBelowRoot] at hb
    exact (retK_lendV_clean nf op hl hb).run s f lg a s' f' l' e

end Ochr.Meaning.Steps.Machine.Quiet
