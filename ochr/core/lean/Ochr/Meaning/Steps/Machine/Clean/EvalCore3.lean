import Ochr.Meaning.Steps.Machine.Clean.EvalCore2

/-!
# The evaluator's core by hand, third batch (mc7): the assignment, and the tails rejoined

**The assignment `p := u`.** Lean's `do` compiles an `if` followed by more statements by copying the statements after it
into both branches (an early `return`, `if c then act` with no `else`, `let x ← if c then a else b`): the assignment arm,
unfolded, held 640 copies of its last call (`assignPlace`) and 64 of its `eval` (a term of 384,056 nodes), and the walk
timed out on it at 6,000,000 heartbeats. The REJOIN lemmas (`ite_bind_rejoin*`) undo the copying, each an equation of
the monad: `(if c then a >>= f else b >>= f) = (if c then a else b) >>= f` and its shapes (a branch that is the tail
alone, an early `return` of an option); rewritten bottom-up by `simp only`, the arm is 6,315 nodes with one `eval`. The
walk over a rejoined `if` meets a bind whose postcondition is not yet known: `clean_walk!` fixes it by the branch met
first (a callee's field), and makes it `True` where a branch is a bare `pure v` with nothing to fix it.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Machine

variable {nf : Nat}

/-! ## The rejoin equations -/

theorem ite_bind_rejoin {α : Type} {c : Prop} [Decidable c] (x : M PUnit) (k : M α) :
    (if c then x >>= (fun _ => k) else k) = (if c then x else pure PUnit.unit) >>= (fun _ => k) := by
  split <;> simp

theorem ite_bind_rejoin' {α : Type} {c : Prop} [Decidable c] (x : M PUnit) (k : M α) :
    (if c then k else x >>= (fun _ => k)) = (if c then pure PUnit.unit else x) >>= (fun _ => k) := by
  split <;> simp

theorem ite_bind_rejoin_none {α β : Type} {c : Prop} [Decidable c] (x : M (Option α)) (f : Option α → M β) :
    (if c then x >>= f else f none) = (if c then x else pure none) >>= f := by
  split <;> simp

theorem ite_bind_rejoin2 {α β : Type} {c : Prop} [Decidable c] (a b : M α) (f : α → M β) :
    (if c then a >>= f else b >>= f) = (if c then a else b) >>= f := by
  split <;> rfl

theorem ite_bind_rejoin3 {α β : Type} {c : Prop} [Decidable c] (a : M α) (v : α) (f : α → M β) :
    (if c then a >>= f else f v) = (if c then a else pure v) >>= f := by
  split <;> simp

theorem ite_bind_rejoin4 {γ α β : Type} {c : Prop} [Decidable c] (a : M γ) (g : γ → M α) (b : M α) (f : α → M β) :
    (if c then a >>= (fun d => g d >>= f) else b >>= f) = (if c then a >>= g else b) >>= f := by
  split <;> simp [bind_assoc]

/-- A value read off a clean optional type is a clean value further on. -/
theorem valClean_of_optTy {n m : Nat} {o : Option Value} {v : Value} (h : OptTyClean n o) (e : o = some v) (hle : n ≤ m) :
    ValClean m v :=
  (TyClean.mono (h v e) hle).val

/-- Two values under a test, a `pure` of either (`if c then pure a else pure b`, rejoined): the walk reads the result's
fact off each by `split`. -/
theorem ite_pure_rejoin {α : Type} {c : Prop} [Decidable c] (a b : α) :
    (if c then (pure a : M α) else pure b) = pure (if c then a else b) := by
  split <;> rfl


/-- What `lentProofAssign` returns (its role `OptRet`) holds no loan and no mark. -/
theorem optRet_noLoan {n : Nat} {r : Value × Option Value}
    (h : ∀ x, some r = some x → ValClean n x.1 ∧ OptTyClean n x.2 ∧ x.1.anyAtom loanAtom = false) :
    r.1.anyAtom loanAtom = false := (h r rfl).2.2

/-- `some <$> x` of a clean type is a clean optional type. -/
theorem cleanInA_some_map {A : MState} {x : M Value} (hx : CleanInA A x (fun r s => TyClean s.absTy.size r)) :
    CleanInA A (some <$> x) (fun r s => OptTyClean s.absTy.size r) :=
  cleanInA_map some (fun _ _ _ h hq => hq.mono h) (hx.post' fun _ _ h => OptTyClean.some' h)

attribute [local cleanA] cleanInA_ite_dep cleanInA_some_map in
set_option maxHeartbeats 4000000 in
/-- **(3b) The assignment `p := u`.** -/
theorem ecArm_assign (ih : MachineCleanIH nf) (p : Place) (u : Term) : ECArm nf (.assign p u) := by
  intro typed hint given A ht hh hg
  unfold Ochr.evalCore
  simp only [Term.placeOperand?]
  simp only [ite_bind_rejoin, ite_bind_rejoin', ite_bind_rejoin_none, ite_bind_rejoin2, ite_bind_rejoin3,
    ite_bind_rejoin4, ite_pure_rejoin]
  simp only [err_bind_eq, bind_assoc, pure_bind]
  clean_walk! ih
  ec_close
  all_goals try exact OptTyClean.some' (tyClean_of_closed (by decide) (by decide))
  all_goals try (split <;> clean_go)
  all_goals try exact valClean_of_optTy (‹ValClean _ _ ∧ OptTyClean _ _ ∧ _›.2.1) ‹_ = some _› (by clean_facts; omega)
  ec_erased
  all_goals try (apply optRet_noLoan; assumption)

end Ochr.Meaning.Steps.Form.Master
