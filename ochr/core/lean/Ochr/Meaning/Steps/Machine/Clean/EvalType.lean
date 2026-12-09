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

/-- **STAND-IN (mc13, design (α), RULING-mc12-4; NAMED, NOT proved): a type's evaluation does not return a borrow.**
Stated exactly as the orchestrator's root test in `evalType` (on trial on main: "a type is not a borrow", in every run)
will make it true: every successful run of `evalType` returns a value that is not a borrow at its root. Today a typed
run refuses a borrow by its type ("is not a type", the `some T` branch; probe scratchpad `mc12/D2.lean`), but the
`none` branch passes whatever `eval` returned without a type. With `eval`'s clause (no borrow below the root) it gives
`TyClean`'s new clause, no borrow anywhere (`hasBorrow_of_root`). Once the test lands this is a theorem by inversion of
`evalType`'s run at the test. -/
def EvalTypeNotBorrowG : Prop :=
  ∀ (n : Nat) (t : Term) (s : MState) (b : Nat) (v : Value) (s' : MState),
    Runs (Ochr.evalType n t) s b v s' → ∀ l w, v ≠ .borrow l w

/-- A value that is not a borrow and holds none below its root holds none at all. -/
theorem hasBorrow_of_root {v : Value} (hb : v.borrowBelowRoot = false) (hr : ∀ l w, v ≠ .borrow l w) :
    v.hasBorrow = false := by
  cases v with
  | borrow l w => exact absurd rfl (hr l w)
  | _ => simpa [Value.borrowBelowRoot] using hb

theorem evalType_succ' (n : Nat) (t : Term) : Ochr.evalType (n + 1) t = inStatement (do
      let (v, T) ← eval n true t
      match T with
      | some (.sort _) => pure v
      | some T => err s!"{t.pp []} is not a type (it has type {T})"
      | none => pure v) := rfl

/-- The body of `evalType`, from a clean state with the erased flag raised. -/
theorem evalType_body {n : Nat} (hev : EvalField n) (hE : EvalErasedFree) {t : Term} {s₀ : MState}
    (hs₀ : StClean s₀) (hd : 0 < s₀.erasedDepth) (ht : TermClean s₀.absTy.size t) :
    CleanAt s₀ (do
      let (v, T) ← eval n true t
      match T with
      | some (.sort _) => pure v
      | some T => err s!"{t.pp []} is not a type (it has type {T})"
      | none => pure v) (fun T s' => ValClean s'.absTy.size T ∧ (∀ l, T.hasLoan l = false) ∧
        T.borrowBelowRoot = false) := by
  refine cleanAt_bind (((hev true t none none s₀ ht (HintClean.none _) (optTyClean_none _)).at hs₀).and_runs
    fun b r s' h => hE n true t none none s₀ b r s' hs₀ ht (HintClean.none _) (optTyClean_none _) hd h) fun r s₁ h₁ hr => ?_
  obtain ⟨v, T?⟩ := r
  obtain ⟨⟨hv, -, -, hbr⟩, hfree⟩ := hr
  have hfin : CleanAt s₁ (pure v : M Value) (fun T s' => ValClean s'.absTy.size T ∧ (∀ l, T.hasLoan l = false) ∧
      T.borrowBelowRoot = false) :=
    cleanAt_pure v h₁.clean ⟨hv, fun l => hasLoan_of_loanAtom hfree l, hbr⟩
  rcases T? with _ | ⟨_ | _⟩
  all_goals first | exact hfin | exact cleanAt_err _

/-- **Field (i) at `evalType`'s own step**: assumes `eval`'s field at the fuel below (to be supplied by the induction) and
`EvalErasedFree` (D156). The value is `eval`'s, clean by its field; it holds no loan because it was evaluated with the
erased flag raised (`inStatement`). -/
theorem evalType_step {n : Nat} (hev : EvalField n) (hE : EvalErasedFree) (hR : EvalTypeNotBorrowG) (t : Term)
    (A : MState) (ht : TermClean A.absTy.size t) :
    CleanIn A (Ochr.evalType (n + 1) t) (fun T s' => TyClean s'.absTy.size T) := by
  refine CleanIn.of_at fun s hs => ?_
  refine (CleanAt.and_runs (P := fun T s' => ValClean s'.absTy.size T ∧ (∀ l, T.hasLoan l = false) ∧
    T.borrowBelowRoot = false) (R := fun v => ∀ l w, v ≠ .borrow l w) ?_
    fun b v s' h => hR (n + 1) t s b v s' h).post
    fun T s' ⟨⟨hv, hl, hb⟩, hr⟩ => ⟨hv, hl, hasBorrow_of_root hb hr⟩
  rw [evalType_succ']
  exact cleanAt_inStatement hs.clean (fun _ _ _ hle ⟨hv, hl, hb⟩ => ⟨hv.mono' hle, hl, hb⟩) (evalType_body hev hE
    hs.clean (Nat.succ_pos _) (ht.mono hs.le))

/-- **Field (i), exactly `MachineClean.evalType`'s statement**: from `eval`'s field at every fuel and `EvalErasedFree`
(D156). At fuel `0` the evaluation is out of fuel. -/
theorem evalType_field (hev : ∀ n, EvalField n) (hE : EvalErasedFree) (hR : EvalTypeNotBorrowG) :
    ∀ (n : Nat) (t : Term) (A : MState), TermClean A.absTy.size t →
      CleanIn A (Ochr.evalType n t) (fun T s' => TyClean s'.absTy.size T)
  | 0, t, A, _ => by
      have e : Ochr.evalType 0 t = inStatement (exhausted "out of fuel") := rfl
      rw [e]
      exact CleanIn.of_at fun s hs => cleanAt_inStatement hs.clean cmono_ty (cleanAt_exhausted _)
  | n + 1, t, A, ht => evalType_step (hev n) hE hR t A ht

/-- **`MachineClean.evalType` is not independent**: it follows from the fields `eval` and `evalErased`. -/
theorem MachineClean.evalType_of (hcl : MachineClean) (hR : EvalTypeNotBorrowG) :
    ∀ (n : Nat) (t : Term) (A : MState), TermClean A.absTy.size t →
      CleanIn A (Ochr.evalType n t) (fun T s' => TyClean s'.absTy.size T) :=
  evalType_field hcl.eval hcl.evalRetLF.erased hR

end Ochr.Meaning.Steps.Form.Master
