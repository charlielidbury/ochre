import Ochr.Meaning.Steps.Machine.Clean.Core

/-!
# Field (i): a type's evaluation returns a clean TYPE (mc1, 2026-11-30; docs/31 D326, D327)

`MachineClean.evalType` is FALSE as stated today (`Clean/Attack.lean`): a fill over a dead hole (its borrow is a call's
result in flight) reaches a type through a read, a capture, a borrow sealed into a stuck call, an embedded value. The
ruling on D326: the CHECKER rejects it where a value enters a type (main's D156). This file proves the field from what
D156 makes true, `EvalErasedFree` (`MachineClean.lean`; a named hypothesis and the field `evalErased`; a theorem about the checker's run, and a field of the
whole-checker induction, once D156 is merged), at the function's own step: `evalType` at fuel `n + 1` from `eval`'s
field at `n` and `EvalErasedFree`.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Machine

/-- A value with no loan atom has no loan of any label. -/
theorem hasLoan_of_loanAtom {v : Value} (h : v.anyAtom loanAtom = false) (l : Nat) : v.hasLoan l = false := by
  cases e : v.hasLoan l
  · rfl
  · have := Value.anyAtom_mono (Q := loanAtom) (fun a ha => by
      cases a <;> simp_all [loanAtom]) v e
    rw [h] at this; cases this

/-- `eval`'s field (exactly `MachineClean.eval`'s statement), at one fuel. -/
def EvalField (n : Nat) : Prop :=
  ∀ (typed : Bool) (t : Term) (hint given : Option Value) (A : MState),
    TermClean A.absTy.size t → HintClean A.absTy.size hint → OptTyClean A.absTy.size given →
    CleanIn A (Ochr.eval n typed t hint given) (fun r s' => ValClean s'.absTy.size r.1 ∧ OptTyClean s'.absTy.size r.2 ∧
      (∀ P ws, s'.callTyLater = some (P, ws) → TyClean s'.absTy.size P ∧
        ∀ w ∈ ws, ValClean s'.absTy.size w ∧ w.borrowBelowRoot = false) ∧
      r.1.borrowBelowRoot = false)

/-- **STAND-IN (mc13, narrowed by mc14 to the SORT branch, RULING-mc14-2; NAMED, NOT proved, FALSE of the checker at
900da8327): a typed evaluation, in a statement from a clean state, that gives its term a SORT returns no borrow.** It is the
one branch of `evalType` that returns `eval`'s value without main's D178 root test (D178 tests only the branch with no
type, carried into `evalType_body` below). FALSE at this clean state (probe scratchpad `mc14/J6main.lean`, main's
checker): `z := loan_1`, `x : sort 0 := borrow_1 0` (the root clause allows a borrow at a binding's root); `evalType
(place x)` returns `borrow_1 0`. RULED (RULING-mc14-2): the root test at EVERY successful return of `evalType` (the sort
branch too, after the match, so a user's "is not a type" keeps its precedence); once that test stands, the sort branch
gives "not a borrow" itself, exactly as the no-type branch does in `evalType_body`, and this stand-in is DELETED (its
only consumer is `evalType_body`'s sort branch). It cannot become a theorem as stated: the repair is in `evalType`, not
in `eval`. -/
def EvalTypeSortNotBorrowG : Prop :=
  ∀ (n : Nat) (t : Term) (s : MState) (b : Nat) (v : Value) (l : Nat) (s' : MState),
    StClean s → 0 < s.erasedDepth → Runs (Ochr.eval n true t) s b (v, some (.sort l)) s' → ∀ k w, v ≠ .borrow k w

/-- A value that is not a borrow and holds none below its root holds none at all. -/
theorem hasBorrow_of_root {v : Value} (hb : v.borrowBelowRoot = false) (hr : ∀ l w, v ≠ .borrow l w) :
    v.hasBorrow = false := by
  cases v with
  | borrow l w => exact absurd rfl (hr l w)
  | _ => simpa [Value.borrowBelowRoot] using hb

/-- `evalType` at `n + 1` (main's D178: the branch with no type refuses a borrow value). -/
theorem evalType_succ' (n : Nat) (t : Term) : Ochr.evalType (n + 1) t = inStatement (do
      let (v, T) ← eval n true t
      match T with
      | some (.sort _) => pure v
      | some T => err s!"{t.pp []} is not a type (it has type {T})"
      | none =>
        if v matches .borrow .. then
          err s!"INTERNAL [Type] {t.pp []} is the borrow {v}, taken as a type (D178: a type is not a borrow value; no borrows inside data or types; please report)"
        pure v) := rfl

/-- The body of `evalType`, from a clean state with the erased flag raised: a clean TYPE (no loan, no borrow). The branch
with no type by main's D178 test; the sort branch by the stand-in `EvalTypeSortNotBorrowG`. -/
theorem evalType_body {n : Nat} (hev : EvalField n) (hE : EvalErasedFree) (hS : EvalTypeSortNotBorrowG) {t : Term}
    {s₀ : MState} (hs₀ : StClean s₀) (hd : 0 < s₀.erasedDepth) (ht : TermClean s₀.absTy.size t) :
    CleanAt s₀ (do
      let (v, T) ← eval n true t
      match T with
      | some (.sort _) => pure v
      | some T => err s!"{t.pp []} is not a type (it has type {T})"
      | none =>
        if v matches .borrow .. then
          err s!"INTERNAL [Type] {t.pp []} is the borrow {v}, taken as a type (D178: a type is not a borrow value; no borrows inside data or types; please report)"
        pure v) (fun T s' => TyClean s'.absTy.size T) := by
  refine cleanAt_bind ((((hev true t none none s₀ ht (HintClean.none _) (optTyClean_none _)).at hs₀).and_runs
    fun b r s' h => hE n true t none none s₀ b r s' hs₀ ht (HintClean.none _) (optTyClean_none _) hd h).and_runs
    (R := fun r => ∀ l, r.2 = some (.sort l) → ∀ k w, r.1 ≠ .borrow k w)
    fun b r s' h l hl => hS n t s₀ b r.1 l s' hs₀ hd (by rw [← hl]; exact h)) fun r s₁ h₁ hr => ?_
  obtain ⟨v, T?⟩ := r
  obtain ⟨⟨⟨hv, -, -, hbr⟩, hfree⟩, hsort⟩ := hr
  have hfin : (∀ k w, v ≠ .borrow k w) → CleanAt s₁ (pure v : M Value) (fun T s' => TyClean s'.absTy.size T) :=
    fun hnb => cleanAt_pure v h₁.clean ⟨hv, fun l => hasLoan_of_loanAtom hfree l, hasBorrow_of_root hbr hnb⟩
  rcases T? with _ | T
  · cases v with
    | borrow k w => exact cleanAt_bind (P := fun (_ : Unit) _ => False) (cleanAt_err _) fun _ _ _ h => False.elim h
    | _ => simpa using hfin (fun _ _ h => by cases h)
  · cases T with
    | sort l => exact hfin (hsort l rfl)
    | _ => exact cleanAt_err _

/-- **Field (i) at `evalType`'s own step**: assumes `eval`'s field at the fuel below (to be supplied by the induction),
`EvalErasedFree` (D156) and the stand-in `EvalTypeSortNotBorrowG` (the sort branch). The value is `eval`'s, clean by its
field; it holds no loan because it was evaluated with the erased flag raised (`inStatement`); no borrow by D178's test
(no type) or the stand-in (a sort). -/
theorem evalType_step {n : Nat} (hev : EvalField n) (hE : EvalErasedFree) (hS : EvalTypeSortNotBorrowG) (t : Term)
    (A : MState) (ht : TermClean A.absTy.size t) :
    CleanIn A (Ochr.evalType (n + 1) t) (fun T s' => TyClean s'.absTy.size T) := by
  refine CleanIn.of_at fun s hs => ?_
  rw [evalType_succ']
  exact cleanAt_inStatement hs.clean cmono_ty (evalType_body hev hE hS
    hs.clean (Nat.succ_pos _) (ht.mono hs.le))

/-- **Field (i), exactly `MachineClean.evalType`'s statement**: from `eval`'s field at every fuel and `EvalErasedFree`
(D156). At fuel `0` the evaluation is out of fuel. -/
theorem evalType_field (hev : ∀ n, EvalField n) (hE : EvalErasedFree) (hS : EvalTypeSortNotBorrowG) :
    ∀ (n : Nat) (t : Term) (A : MState), TermClean A.absTy.size t →
      CleanIn A (Ochr.evalType n t) (fun T s' => TyClean s'.absTy.size T)
  | 0, t, A, _ => by
      have e : Ochr.evalType 0 t = inStatement (exhausted "out of fuel") := rfl
      rw [e]
      exact CleanIn.of_at fun s hs => cleanAt_inStatement hs.clean cmono_ty (cleanAt_exhausted _)
  | n + 1, t, A, ht => evalType_step (hev n) hE hS t A ht

/-- **`MachineClean.evalType` is not independent**: it follows from the fields `eval` and `evalErased`. -/
theorem MachineClean.evalType_of (hcl : MachineClean) (hS : EvalTypeSortNotBorrowG) :
    ∀ (n : Nat) (t : Term) (A : MState), TermClean A.absTy.size t →
      CleanIn A (Ochr.evalType n t) (fun T s' => TyClean s'.absTy.size T) :=
  evalType_field hcl.eval hcl.evalRetLF.erased hS

end Ochr.Meaning.Steps.Form.Master
