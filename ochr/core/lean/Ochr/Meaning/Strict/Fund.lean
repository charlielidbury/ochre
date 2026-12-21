import Ochr.Meaning.Strict.Clauses2
import Ochr.Meaning.Strict.BlockVals

/-!
# THE FUNDAMENTAL LEMMA (on the strict run `runT`)

From a model state whose positions hold members of their types (`SGood`), a successful strict run
returns a member of the type it returns (or `⊥`, or a value with no data at `err`), whose borrow label,
if any, records that type and is live or unread, and leaves such a state (`fund_all`, one induction
over the term). A proof's run means its proposition is true (`erasedS_clause_true`).

Hypotheses: the context (`FundCtx`: the data layer's read lemma, the globals' membership, no data
declaration at `Type₁`) and the embedded values (`Term.valsOk`: the lemma at each `.val`, decision 5).
-/

namespace Ochr.Meaning.Strict
open Ochr.Meaning

section
variable {K : RunCtx} {ρ : Assignment} {φ : Future}

/-- A `.prim` that is none of the run's primitives fails. -/
theorem runS_prim_other (n : String) (args : List Term) (tl : Bool) (hint : TyS) (s : SState)
    (h1 : ∀ h, ¬ (n = "symm" ∧ args = [h])) (h2 : ∀ h k, ¬ (n = "trans" ∧ args = [h, k]))
    (h3 : ∀ h u, ¬ (n = "rewrite" ∧ args = [h, u])) (h4 : ∀ h u, ¬ (n = "rewriteR" ∧ args = [h, u]))
    (h5 : ∀ A a b P h t, ¬ (n = "J" ∧ args = [A, a, b, P, h, t]))
    (h6 : ∀ u, ¬ (n = "clone" ∧ args = [u])) (h7 : ∀ u, ¬ (n = "peek" ∧ args = [u]))
    (h8 : ∀ u, ¬ (n = "inplace" ∧ args = [u])) (h9 : ∀ f u, ¬ (n = "split" ∧ args = [.const f, u])) :
    runT K ρ φ tl hint (.prim n args) s = none := by
  rw [runT]
  · rfl
  · exact fun h e1 e2 => h1 h ⟨e1, e2⟩
  · exact fun h k e1 e2 => h2 h k ⟨e1, e2⟩
  · exact fun h u e1 e2 => h3 h u ⟨e1, e2⟩
  · exact fun h u e1 e2 => h4 h u ⟨e1, e2⟩
  · exact fun A a b P h t e1 e2 => h5 A a b P h t ⟨e1, e2⟩
  · exact fun u e1 e2 => h6 u ⟨e1, e2⟩
  · exact fun u e1 e2 => h7 u ⟨e1, e2⟩
  · exact fun u e1 e2 => h8 u ⟨e1, e2⟩
  · exact fun f u e1 e2 => h9 f u ⟨e1, e2⟩
/-- The `.prim` clauses: the four equality rules, `J`, the in-place reads, `split f in u` (its term's run, docs/31
D175), and failure otherwise. -/
theorem fund_prim (hc : FundCtx K) (n : String) (args : List Term) (ha : ∀ t ∈ args, Fund K ρ φ t)
    (hJ : ∀ A a b P h t, n = "J" → args = [A, a, b, P, h, t] →
      ∀ s hint, FundAt K.dm K.Γ φ (runT K ρ φ true hint (blockBodyOf K φ s t))) :
    Fund K ρ φ (.prim n args) := by
  by_cases e1 : ∃ h, n = "symm" ∧ args = [h]
  · obtain ⟨h, rfl, rfl⟩ := e1; exact fund_symm h
  by_cases e2 : ∃ h k, n = "trans" ∧ args = [h, k]
  · obtain ⟨h, k, rfl, rfl⟩ := e2; exact fund_trans h k
  by_cases e3 : ∃ h u, n = "rewrite" ∧ args = [h, u]
  · obtain ⟨h, u, rfl, rfl⟩ := e3; exact fund_rewrite h u
  by_cases e4 : ∃ h u, n = "rewriteR" ∧ args = [h, u]
  · obtain ⟨h, u, rfl, rfl⟩ := e4; exact fund_rewriteR h u
  by_cases e5 : ∃ A a b P h t, n = "J" ∧ args = [A, a, b, P, h, t]
  · obtain ⟨A, a, b, P, h, t, rfl, rfl⟩ := e5; exact fund_J hc (ha t (by simp)) (hJ A a b P h t rfl rfl)
  by_cases e6 : ∃ u, n = "clone" ∧ args = [u]
  · obtain ⟨u, rfl, rfl⟩ := e6
    intro tl hint s s' r hs h; rw [runT] at h; exact fund_inPlace hc (ha u (by simp)) tl hint s s' r hs h
  by_cases e7 : ∃ u, n = "peek" ∧ args = [u]
  · obtain ⟨u, rfl, rfl⟩ := e7
    intro tl hint s s' r hs h; rw [runT] at h; exact fund_inPlace hc (ha u (by simp)) tl hint s s' r hs h
  by_cases e8 : ∃ u, n = "inplace" ∧ args = [u]
  · obtain ⟨u, rfl, rfl⟩ := e8
    intro tl hint s s' r hs h; rw [runT] at h; exact fund_inPlace hc (ha u (by simp)) tl hint s s' r hs h
  by_cases e9 : ∃ f u, n = "split" ∧ args = [.const f, u]
  · obtain ⟨f, u, rfl, rfl⟩ := e9
    intro tl hint s s' r hs h; rw [runT] at h; exact fund_erasedS (ha u (by simp) tl hint) s s' r hs h
  intro tl hint s s' r hs h
  rw [runS_prim_other n args tl hint s (fun h e => e1 ⟨h, e⟩) (fun h k e => e2 ⟨h, k, e⟩)
    (fun h u e => e3 ⟨h, u, e⟩) (fun h u e => e4 ⟨h, u, e⟩) (fun A a b P h t e => e5 ⟨A, a, b, P, h, t, e⟩)
    (fun u e => e6 ⟨u, e⟩) (fun u e => e7 ⟨u, e⟩) (fun u e => e8 ⟨u, e⟩) (fun f u e => e9 ⟨f, u, e⟩)] at h
  cases h

variable (K ρ φ) in
/-- The precondition on embedded values (decision 5): the lemma at each `.val`. -/
abbrev ValsP : Value → Prop := fun v => Fund K ρ φ (.val v)

/-- A tested value's strict `.val` succeeds only at a good result (docs/31 D396). -/
theorem strictVal_good {R : DataRead} {v : Value} (hv : (v.hintTested || v.isTyVal) = true) {x r : Res}
    {s s' : SState} (h : strictVal R v x s = some (r, s')) : GoodRes R r := by
  obtain ⟨rfl, rfl⟩ := strictVal_some h
  cases v <;> simp only [Value.hintTested, Value.isTyVal, Bool.false_eq_true, Bool.or_false] at hv <;>
    simp only [strictVal] at h
  all_goals
    repeat' split at h
    all_goals first | (rename_i hg; exact hg) | cases h

/-- **`ValsP` at a value the reference tests at the hint is a THEOREM** (the model's eleventh change, docs/31 D396):
`⋆`, a type value, a sealed program. Before the change it was FALSE at `⋆` and at a type (`not_valsP_proof`,
`not_valsP_tNat`, which stand as records against the old clause). `ValsP` now asks something only of a number, `()`,
a global, an unknown, a closure, `⊥` (good at every type) and a label (refused by `EmbOk`); a constructor value is
strict already (`valsP_ind`). -/
theorem valsP_of_tested {v : Value} (hv : (v.hintTested || v.isTyVal) = true) : ValsP K ρ φ v := by
  intro tl hint s s' r hs h
  rw [runT_val_def' (hv := curVal_of_runT_val (by rw [h]; rfl))] at h
  have hg := strictVal_good hv h
  obtain ⟨rfl, rfl⟩ := strictVal_some h
  exact ⟨hg, (fun l h' => by cases h'), (fun l h' => by cases h'), hs⟩

mutual
/-- **THE FUNDAMENTAL LEMMA, at one tail flag.** From a good state, every successful strict run of a term (at any hint)
returns a good result, its label recording its type and live or unread, and leaves a good state; given the context
(`FundCtx`) and the lemma at the term's embedded values. By `runT`'s own measure (lead102): a block's body is not a
subterm of its match (`blockBodyOf`, `wt_blockBodyOf_le`), and a sealed block's body is inside its head's VALUE, but
each weighs no more than its match (run in tail position, so the flag pays) or less than its head. -/
theorem fund_allT (hc : FundCtx K) : ∀ (tl : Bool) (t : Term), t.valsOk (ValsP K ρ φ) →
    ∀ hint, FundAt K.dm K.Γ φ (runT K ρ φ tl hint t)
  | tl, .place p, _ => fund_place hc p tl
  | tl, .borrow p, _ => fund_borrow hc p tl
  | tl, .assign _ u, h => fund_assign hc (fun tl' => fund_allT hc tl' u h) tl
  | tl, .letIn _ u w, h => fund_letIn hc (fun tl' => fund_allT hc tl' u h.1) (fun tl' => fund_allT hc tl' w h.2) tl
  | tl, .seq u w, h => fund_seq (fun tl' => fund_allT hc tl' u h.1) (fun tl' => fund_allT hc tl' w h.2) tl
  | true, .matchNat p z u, h =>
    fund_matchNat hc (fun tl' => fund_allT hc tl' z h.1) (fun tl' => fund_allT hc tl' u h.2) true (fun htl => by cases htl)
  | false, .matchNat p z u, h =>
    fund_matchNat hc (fun tl' => fund_allT hc tl' z h.1) (fun tl' => fund_allT hc tl' u h.2) false (fun _ s =>
      have _hw : wt (blockBodyOf K φ s (.matchNat p z u)) ≤ wt z + wt u + 4 := wt_blockBodyOf_le K φ s (.matchNat p z u)
      fund_allT hc true _ (valsOk_blockBodyOf s _ h))
  | tl, .const n, _ => fund_const hc n tl
  | tl, .val _, h => h.1 tl
  | tl, .sort l, _ => fund_sort l tl
  | tl, .pi hs ds c, _ => fund_pi hs ds c tl
  | tl, .fix .., _ => fund_fix hc tl
  | tl, .call f args _, h =>
    fund_call hc (fun tl' => fund_allT hc tl' f h.1) (fund_list hc args h.2) (fun x hx => by
      have _hx := x.2
      exact ⟨fun tl' => fund_allT hc tl' x.1.1 (Term.valsOk_blockHead hx h.1).1,
        fun tl' => fund_allT hc tl' x.1.2.1 (Term.valsOk_blockHead hx h.1).2⟩) tl
  | tl, .nat, _ => fund_nat tl
  | tl, .zero, _ => fund_zero tl
  | tl, .succ u, h => fund_succ (fun tl' => fund_allT hc tl' u h) tl
  | tl, .unit, _ => fund_unit tl
  | tl, .tt, _ => fund_tt tl
  | tl, .eq A a b, _ => fund_eq A a b tl
  | tl, .cong f h, _ => fund_cong f h tl
  | tl, .ref A, h => fund_ref (fun tl' => fund_allT hc tl' A h) tl
  | tl, .id A t u, _ => fund_id A t u tl
  | tl, .ascribe u _, h => fund_ascribe (fun tl' => fund_allT hc tl' u h.1) tl
  | tl, .prim n args, h =>
    fund_prim hc n args (fund_list hc args h) (fun A a b P h' t _ ha s =>
      have _hw : wt (blockBodyOf K φ s t) ≤ wt t := wt_blockBodyOf_le K φ s t
      have _hm : wt t < wtL args := by rw [ha]; simp only [wtL]; omega
      fund_allT hc true _ (valsOk_blockBodyOf s t (Term.valsOkList_mem h t (by rw [ha]; simp)))) tl
  | tl, .tind n args, _ => fund_tind hc n args tl
  | tl, .ctor _ _ _ _ args, h => fund_ctor (fund_list hc args h.2) tl
  | true, .matchInd p n arms, h => fund_matchInd hc (fund_arms hc arms h) true (fun htl => by cases htl)
  | false, .matchInd p n arms, h =>
    fund_matchInd hc (fund_arms hc arms h) false (fun _ s =>
      have _hw : wt (blockBodyOf K φ s (.matchInd p n arms)) ≤ wtA arms + 4 := wt_blockBodyOf_le K φ s (.matchInd p n arms)
      fund_allT hc true _ (valsOk_blockBodyOf s _ h))
termination_by tl t => 2 * wt t + (if tl then 0 else 1)
decreasing_by all_goals (simp_wf; simp only [wt, wtL, wtA, wtV, wtVL, wtRd, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte] at *; (repeat' split) <;> omega)

theorem fund_list (hc : FundCtx K) : ∀ (ts : List Term), Term.valsOkList (ValsP K ρ φ) ts → ∀ t ∈ ts, Fund K ρ φ t
  | [], _ => fun _ h' => absurd h' List.not_mem_nil
  | t :: ts, h => fun t' h' =>
    (List.mem_cons.mp h').elim (fun e => e ▸ (show Fund K ρ φ t from fun tl' => fund_allT hc tl' t h.1))
      (fun h' => fund_list hc ts h.2 t' h')
termination_by ts => 2 * wtL ts + 1
decreasing_by all_goals (simp_wf; simp only [wt, wtL, wtA, wtV, wtVL, wtRd, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte] at *; (repeat' split) <;> omega)

theorem fund_arms (hc : FundCtx K) : ∀ (arms : List (Hint × Term)), Term.valsOkArms (ValsP K ρ φ) arms →
    ∀ a ∈ arms, Fund K ρ φ a.2
  | [], _ => fun _ h' => absurd h' List.not_mem_nil
  | (x, t) :: ts, h => fun a h' =>
    (List.mem_cons.mp h').elim (fun e => e ▸ (show Fund K ρ φ t from fun tl' => fund_allT hc tl' t h.1))
      (fun h' => fund_arms hc ts h.2 a h')
termination_by arms => 2 * wtA arms + 1
decreasing_by all_goals (simp_wf; simp only [wt, wtL, wtA, wtV, wtVL, wtRd, Bool.false_eq_true, eq_self_iff_true, ↓reduceIte] at *; (repeat' split) <;> omega)
end

/-- **THE FUNDAMENTAL LEMMA.** `fund_allT` at every tail flag. -/
theorem fund_all (hc : FundCtx K) : ∀ (t : Term), t.valsOk (ValsP K ρ φ) → Fund K ρ φ t :=
  fun t h tl => fund_allT hc tl t h

end

end Ochr.Meaning.Strict

namespace Ochr.Meaning.Strict
section
variable {K : RunCtx} {ρ : Assignment} {φ : Future}
/-- `ValsP` at a value the reference tests at the hint (`⋆`, a sealed program). -/
theorem valsP_of_hintTested {v : Value} (hv : v.hintTested = true) : ValsP K ρ φ v :=
  valsP_of_tested (by simp [hv])
/-- `ValsP` at a type value (tested at its own universe since the twelfth change, docs/31 D398). -/
theorem valsP_of_tyVal {v : Value} (hv : v.isTyVal = true) : ValsP K ρ φ v :=
  valsP_of_tested (by simp [hv])
end
end Ochr.Meaning.Strict
