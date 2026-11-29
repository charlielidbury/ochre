import Ochr.Machine
import Ochr.Meaning.OldEqnsAttr

/-!
# `firstLiveLoanOnPath` by its old equations (main 287ca07c)

`firstLiveLoanOnPath` is structural on the path since main's 287ca07c; before, it was well-founded
on the path and the value. `firstLiveLoanOnPathWF` is the old definition word for word;
`firstLiveLoanOnPath_eq_wf` proves the two equal, and the old equations are restated of
`firstLiveLoanOnPath` in the simp set `flop_old`.
-/

namespace Ochr

/-- The definition of `firstLiveLoanOnPath` before main's 287ca07c. -/
def firstLiveLoanOnPathWF (env : Env) : Value → List Step → Option Nat
  | .loan l, _ => if liveLoan env l then some l else none
  | .gloan l w, ss => if liveLoan env l then some l else firstLiveLoanOnPathWF env w ss
  | v@(.sealed _), _ :: _ => (liveLoansIn env v).head?
  | v, s :: ss => (stepV s v).bind (firstLiveLoanOnPathWF env · ss)
  | _, [] => none
termination_by v ss => (ss, v)

theorem firstLiveLoanOnPath_nil_eq_wf (env : Env) (v : Value) :
    firstLiveLoanOnPath env v [] = firstLiveLoanOnPathWF env v [] := by
  cases v
  case gloan l w =>
    have := firstLiveLoanOnPath_nil_eq_wf env w
    rw [firstLiveLoanOnPathWF.eq_2, ← this]
    simp only [firstLiveLoanOnPath, firstLiveGloan]
  all_goals simp [firstLiveLoanOnPath, firstLiveGloan, firstLiveLoanOnPathWF]
termination_by sizeOf v

theorem firstLiveLoanOnPath_cons_eq_wf (env : Env) (s : Step) (ss : List Step)
    (ih : ∀ v, firstLiveLoanOnPath env v ss = firstLiveLoanOnPathWF env v ss) (v : Value) :
    firstLiveLoanOnPath env v (s :: ss) = firstLiveLoanOnPathWF env v (s :: ss) := by
  cases v
  case gloan l w =>
    have := firstLiveLoanOnPath_cons_eq_wf env s ss ih w
    rw [firstLiveLoanOnPathWF.eq_2, ← this]
    simp only [firstLiveLoanOnPath, firstLiveGloan]
  all_goals simp [firstLiveLoanOnPath, firstLiveGloan, firstLiveLoanOnPathWF, ih]
termination_by sizeOf v

/-- **The structural `firstLiveLoanOnPath` is the old one.** -/
theorem firstLiveLoanOnPath_eq_wf (env : Env) : ∀ (v : Value) (ss : List Step),
    firstLiveLoanOnPath env v ss = firstLiveLoanOnPathWF env v ss
  | v, [] => firstLiveLoanOnPath_nil_eq_wf env v
  | v, s :: ss => firstLiveLoanOnPath_cons_eq_wf env s ss (fun w => firstLiveLoanOnPath_eq_wf env w ss) v

/-! The old equations, of `firstLiveLoanOnPath` (`firstLiveLoanOnPathWF.eq_1` to `eq_5`). -/

@[flop_old] theorem firstLiveLoanOnPath_old_loan (env : Env) (x : List Step) (l : Nat) :
    firstLiveLoanOnPath env (Value.loan l) x = if liveLoan env l = true then some l else none := by
  rw [firstLiveLoanOnPath_eq_wf]; exact firstLiveLoanOnPathWF.eq_1 env x l

@[flop_old] theorem firstLiveLoanOnPath_old_gloan (env : Env) (x : List Step) (l : Nat) (w : Value) :
    firstLiveLoanOnPath env (Value.gloan l w) x =
      if liveLoan env l = true then some l else firstLiveLoanOnPath env w x := by
  simp only [firstLiveLoanOnPath_eq_wf]; exact firstLiveLoanOnPathWF.eq_2 env x l w

@[flop_old] theorem firstLiveLoanOnPath_old_sealed (env : Env) (t : Term) (head : Step) (tail : List Step) :
    firstLiveLoanOnPath env (Value.sealed t) (head :: tail) = (liveLoansIn env (Value.sealed t)).head? := by
  rw [firstLiveLoanOnPath_eq_wf]; exact firstLiveLoanOnPathWF.eq_3 env t head tail

@[flop_old] theorem firstLiveLoanOnPath_old_step (env : Env) (x : Value) (s : Step) (ss : List Step)
    (h1 : ∀ (l : Nat), x = Value.loan l → False)
    (h2 : ∀ (l : Nat) (w : Value), x = Value.gloan l w → False)
    (h3 : ∀ (t : Term), x = Value.sealed t → False) :
    firstLiveLoanOnPath env x (s :: ss) = (stepV s x).bind fun x => firstLiveLoanOnPath env x ss := by
  simp only [firstLiveLoanOnPath_eq_wf]; exact firstLiveLoanOnPathWF.eq_4 env x s ss h1 h2 h3

@[flop_old] theorem firstLiveLoanOnPath_old_nil (env : Env) (x : Value)
    (h1 : ∀ (l : Nat), x = Value.loan l → False)
    (h2 : ∀ (l : Nat) (w : Value), x = Value.gloan l w → False) :
    firstLiveLoanOnPath env x [] = none := by
  rw [firstLiveLoanOnPath_eq_wf]; exact firstLiveLoanOnPathWF.eq_5 env x h1 h2

end Ochr
