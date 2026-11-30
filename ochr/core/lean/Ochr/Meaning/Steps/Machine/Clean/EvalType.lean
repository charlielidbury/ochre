import Ochr.Meaning.Steps.Machine.Clean.Core

/-!
# Field (i): a type's evaluation returns a clean TYPE (mc1, 2026-11-30; docs/31 D326, D327)

`MachineClean.evalType` is FALSE as stated today (`Clean/Attack.lean`): a fill over a dead hole (its borrow is a call's
result in flight) reaches a type through a read, a capture, a borrow sealed into a stuck call, an embedded value. The
ruling on D326: the CHECKER rejects it where a value enters a type (main's D156). This file proves the field from what
D156 makes true, `EvalErasedFree` (a named hypothesis; a theorem about the checker's run, and a field of the
whole-checker induction, once D156 is merged), at the function's own step: `evalType` at fuel `n + 1` from `eval`'s
field at `n` and `EvalErasedFree`.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Machine

/-- An atom a TYPE may not hold and a value may: a loan, or a mark of a lent place (`lent_ℓ v`). -/
def loanAtom : Value → Bool
  | .loan _ | .gloan _ _ => true
  | _ => false

/-- **What main's D156 makes true of an evaluation in an erased position** (mc1, docs/31 D327; a HYPOTHESIS until D156
is merged): every successful run of `eval` from a state whose erased flag is raised returns a value holding no loan and
no mark, a sealed program's text and a closure's captures included. Every type is evaluated so (`evalType` runs `eval`
under `inStatement`). It is a property of the whole evaluation, not of one leaf: the induction proves it as a second
postcondition of every function returning a value, and D156's test supplies it at each door where Ω's content enters
a value (`accessInside`'s exit, which every read, borrow and capture passes, and an embedded value), docs/31 D327. -/
def EvalErasedFree : Prop :=
  ∀ (n : Nat) (typed : Bool) (t : Term) (hint : Option Value) (s : MState) (b : Nat) (r : Value × Option Value)
    (s' : MState), 0 < s.erasedDepth → Runs (Ochr.eval n typed t hint) s b r s' → r.1.anyAtom loanAtom = false

/-- A value with no loan atom has no loan of any label. -/
theorem hasLoan_of_loanAtom {v : Value} (h : v.anyAtom loanAtom = false) (l : Nat) : v.hasLoan l = false := by
  cases e : v.hasLoan l
  · rfl
  · have := Value.anyAtom_mono (Q := loanAtom) (fun a ha => by
      cases a <;> simp_all [loanAtom]) v e
    rw [h] at this; cases this

/-- `eval`'s field (exactly `MachineClean.eval`'s statement), at one fuel. -/
def EvalField (n : Nat) : Prop :=
  ∀ (typed : Bool) (t : Term) (hint : Option Value) (A : MState),
    TermClean A.absTy.size t → OptTyClean A.absTy.size hint →
    CleanIn A (Ochr.eval n typed t hint) (fun r s' => ValClean s'.absTy.size r.1 ∧ OptTyClean s'.absTy.size r.2 ∧
      ∀ P ws, s'.callTyLater = some (P, ws) → TyClean s'.absTy.size P ∧ ∀ w ∈ ws, TyClean s'.absTy.size w)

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
      | none => pure v) (fun T s' => TyClean s'.absTy.size T) := by
  refine cleanAt_bind (((hev true t none s₀ ht (optTyClean_none _)).at hs₀).and_runs
    fun b r s' h => hE n true t none s₀ b r s' hd h) fun r s₁ h₁ hr => ?_
  obtain ⟨v, T?⟩ := r
  obtain ⟨⟨hv, _⟩, hfree⟩ := hr
  have hfin : CleanAt s₁ (pure v : M Value) (fun T s' => TyClean s'.absTy.size T) :=
    cleanAt_pure v h₁.2.2.2 ⟨hv, fun l => hasLoan_of_loanAtom hfree l⟩
  rcases T? with _ | ⟨_ | _⟩
  all_goals first | exact hfin | exact cleanAt_err _

/-- **Field (i) at `evalType`'s own step**: assumes `eval`'s field at the fuel below (to be supplied by the induction) and
`EvalErasedFree` (D156). The value is `eval`'s, clean by its field; it holds no loan because it was evaluated with the
erased flag raised (`inStatement`). -/
theorem evalType_step {n : Nat} (hev : EvalField n) (hE : EvalErasedFree) (t : Term) (A : MState)
    (ht : TermClean A.absTy.size t) : CleanIn A (Ochr.evalType (n + 1) t) (fun T s' => TyClean s'.absTy.size T) := by
  refine CleanIn.of_at fun s hs => ?_
  rw [evalType_succ']
  exact cleanAt_inStatement hs.2.2.2 cmono_ty (evalType_body hev hE
    (OnAnchorC.of_eqs hs.2.2.2 rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl).2.2.2 (Nat.succ_pos _) (ht.mono hs.2.1))

/-- **Field (i), exactly `MachineClean.evalType`'s statement**: from `eval`'s field at every fuel and `EvalErasedFree`
(D156). At fuel `0` the evaluation is out of fuel. -/
theorem evalType_field (hev : ∀ n, EvalField n) (hE : EvalErasedFree) :
    ∀ (n : Nat) (t : Term) (A : MState), TermClean A.absTy.size t →
      CleanIn A (Ochr.evalType n t) (fun T s' => TyClean s'.absTy.size T)
  | 0, t, A, _ => by
      have e : Ochr.evalType 0 t = inStatement (exhausted "out of fuel") := rfl
      rw [e]
      exact CleanIn.of_at fun s hs => cleanAt_inStatement hs.2.2.2 cmono_ty (cleanAt_exhausted _)
  | n + 1, t, A, ht => evalType_step (hev n) hE t A ht

end Ochr.Meaning.Steps.Form.Master
