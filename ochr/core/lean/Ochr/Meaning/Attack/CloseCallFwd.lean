import Ochr.Meaning.Attack.RunEqs

/-!
# (A') of `CloseCall.lean`: the result program means the forward value

The run of `⌈let c1 = σ0 : Nat; let r = σ1(&c1); peek(*r)⌉` from the empty state, stepped
through the normal forms of `RunEqs.lean`: the ascription binds `n`, the borrow makes `S₂`, the
call `S₃`, the binding of `r` `S₄`, and `peek(*r)` reads the forward value.
-/

namespace Ochr.Meaning.Attack

open Ochr.Meaning

set_option maxHeartbeats 1000000 in
/-- **(A') The result program means the forward value** (`CloseCall.lean`'s statement): the run
of `⌈let c1 = σ0 : Nat; let r = σ1(&c1); peek(*r)⌉` at any hint and future is `(F n).val.1`. -/
theorem res_means_fwd (dm : DataModel) (C : CodeMeaning) (n : Nat) (F : GCar) (φ : Future) (hint : TyS) :
    meanV (K₀ dm C) (ρ₀ n F) φ hint (.sealed resR) = .el0 Nat (F n).val.1 := by
  unfold meanV
  simp only [resR, Ochr.Term.loans, Ochr.Term.loansList, Ochr.Value.loans]
  rw [run_letIn (hfl := fun _ _ => rfl), run_ascribe (hfl := fun _ _ => rfl)]
  simp only [run, RunCtx.headRun, RunCtx.curVal, RunCtx.isCur, SM.erasedIf, SM.stmtIf, SM.headOf, SM.onCopy, meanV_abs, meanV_tNat, K₀, D₀, ρ₀, Δ₀, bind, Option.bind, Option.map, pure,
    Sem.asTy, TyS.plain, Bool.false_eq_true, if_false, runT]
  -- the strict ascription `σ0 : Nat`: `n` is a `Nat`, and the unknown's run carries no label
  simp only [SM.strictS, strictVal, valGood_ty_nat, pure, labTyOk, reduceCtorEq, false_implies, implies_true, if_true, mem_nat]
  rw [pushBindShaped_noLabel _ _ rfl, pushBind_emptyState]
  simp only [runArgs, bind, pure]
  simp only [run, RunCtx.headRun, RunCtx.curVal, RunCtx.isCur, SM.erasedIf, SM.stmtIf, Bool.false_and, Bool.false_eq_true, if_false, runT, blockHead?]
  simp only [SM.strictS]
  erw [SM.guarded_of (contentOk_one _ _ _ _)]
  rw [borrowPlace_var0_one _ _ _ _ (by simp [Sem.whole])]
  dsimp only
  simp only [List.nil_append, List.foldl_nil, Nat.zero_add, Bool.false_eq_true, reduceIte, mem_nat, if_true]
  erw [invalidate_noInv (K₀ dm C) φ (fun _ _ => rfl)]
  erw [if_pos ⟨invalidateOk_noInv (K₀ dm C) φ (fun _ _ => rfl) _ _, lentOk_root (K₀ dm C) φ (pos := .bind 0 0) rfl⟩]
  dsimp only
  -- the strict call: the borrow of `c1` is live and holds `Nat`, `σ1`'s parameter's content type
  erw [if_pos ⟨borrowArgs_S₂ dm.read F n ⟨.plain TyM.nat, fun _ => .el0 Nat n, .other, none⟩ 0 (.el0 Nat n) rfl,
    curCallOk_of_cur_none (K := K₀ dm C) rfl⟩]
  erw [callOf_S₂ _ F n ⟨.plain TyM.nat, fun _ => .el0 Nat n, .other, none⟩ 0 (.el0 Nat n)]
  dsimp only
  have hp := pushBindShaped_S₃ F n ⟨.plain TyM.nat, fun _ => .el0 Nat n, .other, none⟩ 0 (.el0 Nat n)
  simp only [rBind] at hp
  simp only [hp]
  erw [SM.guarded_of (contentOk_deref_S₄ _ φ F n _ 0 (.el0 Nat n))]
  simp only [readPlace_deref_r]
  erw [if_pos (guard_S₄ _ φ F n _ 0 (.el0 Nat n))]
  simp only [held_S₄]
  erw [if_pos (letGuard_noShape _ φ _ (shape_S₄_end F n _ 0 (.el0 Nat n)))]
  -- lead94 (the sealed meaning measured): the run's value is a number, whole
  exact if_pos (c := Sem.whole (Sem.el0 Nat (F n).val.fst)) (by simp [Sem.whole])

end Ochr.Meaning.Attack
