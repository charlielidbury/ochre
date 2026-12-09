import Ochr.Meaning.Steps.Machine.Clean.EvalCore3

/-!
# The evaluator's core by hand, fourth batch (mc7): the proof formers `cong`, `symm`, `trans`

Each arm runs erased whatever the caller's flag (D169's `withErased do`). `cong` builds `Eq(B, f(a), f(b))` from two calls
of `f` (`callFn`): their results are clean values (the field) and hold no loan and no mark because they run under the raised
flag (the erased run's clause, added to `callFn`'s role by mc7), so they are clean TYPES, as `mkEqM` asks of an equation's
sides. `symm` and `trans` build theirs from their proofs' types (clean types: `eval`'s field) through `unitTop`.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Machine

variable {nf : Nat}

/-- The erased flags along the anchors in context, as equations (`OnAnchorC.erased`), for `omega`. -/
elab "erased_facts" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let mut g := g
    for d in ← Lean.getLCtx do
      if d.isImplementationDetail then continue
      let ty ← Lean.instantiateMVars d.type
      if ty.consumeMData.isAppOfArity ``Ochr.Meaning.Steps.Form.Master.OnAnchorC 2 then
        let e ← Lean.Meta.mkAppM ``Ochr.Meaning.Steps.Form.Master.OnAnchorC.erased #[d.toExpr]
        let (_, g') ← (← g.assert `herased (← Lean.Meta.inferType e) e).intro1P
        g := g'
    Lean.Elab.Tactic.replaceMainGoal [g]

/-- `0 < B.erasedDepth` at an anchor inside a `withErased` (whose anchor is `{ s with erasedDepth := s.erasedDepth + 1 }`). -/
macro "erased_pos" : tactic => `(tactic| (erased_facts; simp only at *; omega))

/-- A value returned under the erased flag (a field's three clauses) is a clean TYPE further on. -/
theorem tyClean_of_erased {n m : Nat} {v : Value} {T : Option Value}
    (h : ValClean n v ∧ OptTyClean n T ∧ v.anyAtom loanAtom = false) (hb : v.anyAtom borrowAtom = false) (hle : n ≤ m) :
    TyClean m v :=
  tyClean_iff.2 ⟨h.1.mono hle, by unfold NoLoan; exact h.2.2, hb⟩

/-- A value returned under the erased flag is an equation's side further on (mc13: no borrow below its root). -/
theorem sideClean_of_erased {n m : Nat} {v : Value} {T : Option Value}
    (h : ValClean n v ∧ OptTyClean n T ∧ v.anyAtom loanAtom = false ∧ v.borrowBelowRoot = false) (hle : n ≤ m) :
    SideClean m v := by
  refine ⟨h.1.mono hle, fun l => ?_, h.2.2.2⟩
  cases e : v.hasLoan l
  · rfl
  · have := Value.anyAtom_mono (Q := loanAtom) (fun a ha => by cases a <;> simp_all [loanAtom]) v e
    rw [h.2.2.1] at this; cases this

theorem tyClean_of_sensOk {n : Nat} {v : Value} (h : SensOk n v) (hb : v.anyAtom borrowAtom = false) : TyClean n v :=
  tyClean_iff.2 ⟨h.1, h.2.2, hb⟩

/-- `mkEqM`'s result (mc13: its post, a type sensible where read and holding no borrow) is a clean TYPE. -/
theorem tyClean_of_sensOkNB {n m : Nat} {v : Value} (h : SensOk n v ∧ v.anyAtom borrowAtom = false) (hle : n ≤ m) :
    TyClean m v := tyClean_of_sensOk (h.1.mono hle) h.2

theorem sensOk_of_tyClean {n : Nat} {v : Value} (h : TyClean n v) (hr : v.isRefV = false) : SensOk n v :=
  ⟨h.1, hr, NoLoan.of_tyClean h⟩

/-- `unitTop` keeps a type sensible: its parts are the type's own (D50's unit laws at the head). -/
theorem sensOk_unitTop {n : Nat} : ∀ (v : Value), SensOk n v → SensOk n (unitTop v) := by
  intro v
  induction v using unitTop.induct with
  | case1 p q ihp ihq =>
    intro h
    rw [Ochr.unitTop]
    have hv := valClean_tInd.1 h.1
    exact sensOk_mkAnd (ihp (hv p (by simp))) (ihq (hv q (by simp)))
  | case2 v hv => intro h; rw [Ochr.unitTop.eq_2 v hv]; exact h

theorem nb_unitTop : ∀ (v : Value), v.anyAtom borrowAtom = false → (unitTop v).anyAtom borrowAtom = false := by
  intro v
  induction v using unitTop.induct with
  | case1 p q ihp ihq =>
    intro h
    rw [Ochr.unitTop]
    have hv := noBorrow_tInd.1 h
    exact nb_mkAnd (ihp (hv p (by simp))) (ihq (hv q (by simp)))
  | case2 v hv => intro h; rw [Ochr.unitTop.eq_2 v hv]; exact h

theorem tyClean_unitTop {n : Nat} : ∀ (v : Value), TyClean n v → TyClean n (unitTop v) := by
  intro v
  induction v using unitTop.induct with
  | case1 p q _ _ =>
    intro h
    have hnb := nb_unitTop _ h.2.2
    rw [Ochr.unitTop] at hnb ⊢
    have hv := valClean_tInd.1 h.1
    exact tyClean_of_sensOk (sensOk_mkAnd (sensOk_unitTop p (hv p (by simp))) (sensOk_unitTop q (hv q (by simp)))) hnb
  | case2 v hv => intro h; rw [Ochr.unitTop.eq_2 v hv]; exact h

/-- A proof's type read through `unitTop` (the match of the proof formers) is a clean type. -/
theorem tyClean_of_unitTop_eq {n : Nat} {o : Option Value} {T : Value} (h : OptTyClean n o) (e : o.map unitTop = some T) :
    TyClean n T := by
  cases o with
  | none => cases e
  | some v => simp only [Option.map_some, Option.some.injEq] at e; subst e; exact tyClean_unitTop v (h v rfl)

theorem tyClean_of_unitTop_conj {n : Nat} {r : Value × Option Value} {R : Prop} {T : Value}
    (h : ValClean n r.1 ∧ OptTyClean n r.2 ∧ R) (e : r.2.map unitTop = some T) : TyClean n T :=
  tyClean_of_unitTop_eq h.2.1 e

theorem tyClean_tEq_parts {n : Nat} {A a b : Value} (h : TyClean n (.tEq A a b)) :
    TyClean n A ∧ TyClean n a ∧ TyClean n b := by
  have := valClean_tEq.1 h.1
  have hb : (A.anyAtom borrowAtom = false ∧ a.anyAtom borrowAtom = false) ∧ b.anyAtom borrowAtom = false := by
    have := h.2.2
    simpa only [hasBorrow_eq, Value.anyAtom, borrowAtom, Bool.false_or, Bool.or_eq_false_iff] using this
  exact ⟨tyClean_of_sensOk this.1 hb.1.1, tyClean_of_sensOk this.2.1 hb.1.2, tyClean_of_sensOk this.2.2 hb.2⟩

theorem optTy_of_conj {n : Nat} {r : Value × Option Value} {R : Prop} (h : ValClean n r.1 ∧ OptTyClean n r.2 ∧ R) :
    OptTyClean n r.2 := h.2.1

theorem tyClean_get! {n : Nat} {o : Option Value} (h : OptTyClean n o) (hd : TyClean n default) : TyClean n o.get! := by
  cases o with
  | none => exact hd
  | some v => exact h v rfl

open Lean Meta in
/-- The proof formers' match on a proof's type: every `o.map unitTop = some T` in context, with `o`'s clean type (a
field's clauses), gives `TyClean T`. -/
elab "unit_facts" : tactic => do
  let g ← Lean.Elab.Tactic.getMainGoal
  g.withContext do
    let mut g := g
    let ctx ← Lean.getLCtx
    for e in ctx do
      if e.isImplementationDetail then continue
      let ety ← Lean.instantiateMVars e.type
      let some (_, lhs, _) := ety.consumeMData.eq? | continue
      if !(lhs.isAppOf ``Option.map) then continue
      for d in ctx do
        if d.isImplementationDetail then continue
        for lem in [``tyClean_of_unitTop_conj, ``tyClean_of_unitTop_eq] do
          let r ← observing? (do
            let pf ← Lean.Meta.mkAppM lem #[d.toExpr, e.toExpr]
            let ty ← Lean.Meta.inferType pf
            let (_, g') ← (← g.assert `hU ty pf).intro1P
            pure g')
          if let some g' := r then
            g := g'
            -- an equation's three parts
            let r2 ← observing? (g.withContext do
              let hU := (← getLCtx).lastDecl.get!.toExpr
              let pf ← Lean.Meta.mkAppM ``tyClean_tEq_parts #[hU]
              let p1 ← Lean.Meta.mkAppM ``And.left #[pf]
              let pr ← Lean.Meta.mkAppM ``And.right #[pf]
              let p2 ← Lean.Meta.mkAppM ``And.left #[pr]
              let p3 ← Lean.Meta.mkAppM ``And.right #[pr]
              let mut g2 := g
              for (nm, q) in [(`hA, p1), (`ha, p2), (`hb, p3)] do
                let (_, g3) ← (← g2.assert nm (← Lean.Meta.inferType q) q).intro1P
                g2 := g3
              pure g2)
            if let some g' := r2 then g := g'
    Lean.Elab.Tactic.replaceMainGoal [g]

/-- The closers of the proof formers' arms (after `ec_close`). No `‹…›` or nested `by` where the outer term can unify and
the inner fail: their errors are logged, not thrown, and escape `try` (the handoff's trap). -/
macro "pf_close" : tactic => `(tactic| (
  all_goals try (refine OptTyClean.some' (tyClean_of_closed ?_ ?_) <;> decide)
  all_goals try (apply TermClean.mono; apply TermClean.of_sub (t := Term.cong _ _); assumption
                 (intro P hP; simp [Term.anyAtom, Term.anyAtomList, hP]); (clean_facts; simp only at *; omega))
  all_goals try (apply TermClean.mono; apply TermClean.of_sub (t := Term.prim _ _); assumption
                 (intro P hP; simp [Term.anyAtom, Term.anyAtomList, hP]); (clean_facts; simp only at *; omega))
  all_goals try (apply sideClean_of_erased; assumption; (clean_facts; simp only at *; omega))
  all_goals try (apply tyClean_get!; apply OptTyClean.mono; apply optTy_of_conj; assumption
                 (clean_facts; simp only at *; omega); (apply tyClean_of_closed <;> decide))
  all_goals try (apply OptTyClean.some'; apply tyClean_of_sensOkNB; assumption
                 (clean_facts; simp only at *; omega))
  all_goals try (unit_facts; clean_go)
  -- `withErased`'s monotonicity at the three clauses (the third is the anchor's, independent of the state)
  all_goals try (exact fun _ _ _ h hq => ⟨hq.1.mono h, hq.2.1.mono h, hq.2.2⟩)
  all_goals try (intro _ _ h hq; exact ⟨hq.1.mono h, hq.2.1.mono h, hq.2.2⟩)))

attribute [local cleanA] cleanInA_ite_dep in
set_option maxHeartbeats 4000000 in
/-- **(4a) `cong(f, h)`.** -/
theorem ecArm_cong (ih : MachineCleanIH nf) (f h : Term) : ECArm nf (.cong f h) := by
  intro typed hint given A ht hh hg
  unfold Ochr.evalCore
  simp only [Term.placeOperand?]
  try simp only [ite_bind_rejoin, ite_bind_rejoin', ite_bind_rejoin_none, ite_bind_rejoin2, ite_bind_rejoin3,
    ite_bind_rejoin4, ite_pure_rejoin]
  try simp only [err_bind_eq, bind_assoc, pure_bind]
  clean_walk! ih
  ec_close
  pf_close
  ec_erased

attribute [local cleanA] cleanInA_ite_dep in
set_option maxHeartbeats 4000000 in
/-- **(4b) `symm(h)`.** -/
theorem ecArm_symm (ih : MachineCleanIH nf) (h : Term) : ECArm nf (.prim "symm" [h]) := by
  intro typed hint given A ht hh hg
  unfold Ochr.evalCore
  simp only [Term.placeOperand?]
  try simp only [ite_bind_rejoin, ite_bind_rejoin', ite_bind_rejoin_none, ite_bind_rejoin2, ite_bind_rejoin3,
    ite_bind_rejoin4, ite_pure_rejoin]
  try simp only [err_bind_eq, bind_assoc, pure_bind]
  clean_walk! ih
  ec_close
  pf_close
  ec_erased

attribute [local cleanA] cleanInA_ite_dep in
set_option maxHeartbeats 4000000 in
/-- **(4c) `trans(h, k)`.** -/
theorem ecArm_trans (ih : MachineCleanIH nf) (h k : Term) : ECArm nf (.prim "trans" [h, k]) := by
  intro typed hint given A ht hh hg
  unfold Ochr.evalCore
  simp only [Term.placeOperand?]
  try simp only [ite_bind_rejoin, ite_bind_rejoin', ite_bind_rejoin_none, ite_bind_rejoin2, ite_bind_rejoin3,
    ite_bind_rejoin4, ite_pure_rejoin]
  try simp only [err_bind_eq, bind_assoc, pure_bind]
  clean_walk! ih
  ec_close
  pf_close
  ec_erased

end Ochr.Meaning.Steps.Form.Master
