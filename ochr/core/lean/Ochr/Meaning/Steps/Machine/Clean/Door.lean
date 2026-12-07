import Ochr.Meaning.Steps.Machine.Clean.Core
import Ochr.Meaning.Steps.MovedPlace
import Ochr.Meaning.Steps.Machine.StepInv

/-!
# D156's access door: what an erased access returns holds no loan and no mark (mc2, 2026-11-30; docs/31 D333)

Main's D156 tests, at `accessInside`'s exit in an erased position, the content's loan list `Value.loans` (the loop's own
list). `accessInside_exit` (`MovedPlace.lean`, assumes nothing) is that test's postcondition as a theorem about the
checker's run: `v.loans = []`. `Value.loans` walks a value everywhere (successors, borrows' contents, `Eq`'s type and
sides, `&`-types, constructor values' parameters and fields, inductive types' arguments, sealed programs' text,
closures' and Π-types' captured values and code) EXCEPT the declared types a closure or Π-type records for its captures
(`rd`). Those are covered by "clean" since D333 (`Value.loanMisplaced`'s second half: no loan in a recorded type). So
at a clean state the content an erased access returns holds no loan atom anywhere (`erasedAccess_loanFree`): the leaf
`EvalErasedFree`'s induction takes at every read, borrow and capture.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Machine

/-- `Value.rdAny`'s predicate at `loanAtom`: a recorded capture type holding a loan or a mark. -/
def rdLoanQ : Value → Bool
  | .clo _ _ rd | .tPi _ _ rd => rd.any fun e => e.2.anyAtom loanAtom
  | _ => false

theorem rdAny_eq (v : Value) : v.rdAny (·.anyAtom loanAtom) = v.anyAtom rdLoanQ := by
  unfold Value.rdAny rdLoanQ; rfl

/-- A record of declared types none of which holds a loan atom holds none. -/
theorem anyAtomRd_loan_of_any : ∀ (rd : List (DeclInfo × Value)), (rd.any fun e => e.2.anyAtom loanAtom) = false →
    Value.anyAtomRd loanAtom rd = false
  | [], _ => by simp [Value.anyAtomRd]
  | (_, a) :: rd, h => by
    simp only [List.any_cons, Bool.or_eq_false_iff] at h
    simp only [Value.anyAtomRd, Bool.or_eq_false_iff]
    exact ⟨h.1, anyAtomRd_loan_of_any rd h.2⟩

mutual
/-- **No loan in the loan list and none in a recorded type: no loan atom anywhere.** -/
theorem anyAtom_loan_of_loans : ∀ (v : Value), v.loans = [] → v.anyAtom rdLoanQ = false → v.anyAtom loanAtom = false
  | v, h1, h2 => by
    cases v with
    | loan l => simp [Value.loans] at h1
    | gloan l w => simp [Value.loans] at h1
    | succ w | tRef w | borrow _ w =>
      simp only [Value.loans] at h1
      simp only [Value.anyAtom, Bool.or_eq_false_iff] at h2 ⊢
      exact ⟨rfl, anyAtom_loan_of_loans w h1 h2.2⟩
    | sealed t =>
      simp only [Value.loans] at h1
      simp only [Value.anyAtom, Bool.or_eq_false_iff] at h2 ⊢
      exact ⟨rfl, Term.anyAtom_loan_of_loans t h1 h2.2⟩
    | tInd _ fs =>
      simp only [Value.loans] at h1
      simp only [Value.anyAtom, Bool.or_eq_false_iff] at h2 ⊢
      exact ⟨rfl, anyAtomList_loan_of_loans fs h1 h2.2⟩
    | tEq A a b =>
      simp only [Value.loans, List.append_eq_nil_iff] at h1
      simp only [Value.anyAtom, Bool.or_eq_false_iff] at h2 ⊢
      exact ⟨rfl, ⟨anyAtom_loan_of_loans A h1.1.1 h2.2.1.1, anyAtom_loan_of_loans a h1.1.2 h2.2.1.2⟩,
        anyAtom_loan_of_loans b h1.2 h2.2.2⟩
    | clo cs t rd | tPi cs t rd =>
      simp only [Value.loans, List.append_eq_nil_iff] at h1
      simp only [Value.anyAtom, Bool.or_eq_false_iff] at h2 ⊢
      exact ⟨rfl, ⟨anyAtomList_loan_of_loans cs h1.1 h2.2.1.1, Term.anyAtom_loan_of_loans t h1.2 h2.2.1.2⟩,
        anyAtomRd_loan_of_any rd h2.1⟩
    | ind _ _ _ ps fs =>
      simp only [Value.loans, List.append_eq_nil_iff] at h1
      simp only [Value.anyAtom, Bool.or_eq_false_iff] at h2 ⊢
      exact ⟨rfl, anyAtomList_loan_of_loans ps h1.1 h2.2.1, anyAtomList_loan_of_loans fs h1.2 h2.2.2⟩
    | zero | unit | gfn _ | bot | abs _ | proof | tNat | tUnit | sort _ => simp [Value.anyAtom, loanAtom]

theorem anyAtomList_loan_of_loans : ∀ (vs : List Value), Value.loansList vs = [] →
    Value.anyAtomList rdLoanQ vs = false → Value.anyAtomList loanAtom vs = false
  | [], _, _ => by simp [Value.anyAtomList]
  | v :: vs, h1, h2 => by
    simp only [Value.loansList, List.append_eq_nil_iff] at h1
    simp only [Value.anyAtomList, Bool.or_eq_false_iff] at h2 ⊢
    exact ⟨anyAtom_loan_of_loans v h1.1 h2.1, anyAtomList_loan_of_loans vs h1.2 h2.2⟩

theorem Term.anyAtom_loan_of_loans : ∀ (t : Term), t.loans = [] → t.anyAtom rdLoanQ = false →
    t.anyAtom loanAtom = false
  | t, h1, h2 => by
    cases t <;> simp only [Term.loans, Term.anyAtom, List.append_eq_nil_iff, Bool.or_eq_false_iff] at h1 h2 ⊢
    all_goals first
      | rfl
      | exact anyAtom_loan_of_loans _ h1 h2
      | exact Term.anyAtom_loan_of_loans _ h1 h2
      | exact Term.anyAtomList_loan_of_loans _ h1 h2
      | exact Term.anyAtomArms_loan_of_loans _ h1 h2
      | exact ⟨Term.anyAtom_loan_of_loans _ h1.1 h2.1, Term.anyAtom_loan_of_loans _ h1.2 h2.2⟩
      | exact ⟨Term.anyAtomList_loan_of_loans _ h1.1 h2.1, Term.anyAtom_loan_of_loans _ h1.2 h2.2⟩
      | exact ⟨Term.anyAtom_loan_of_loans _ h1.1 h2.1, Term.anyAtomList_loan_of_loans _ h1.2 h2.2⟩
      | exact ⟨Term.anyAtomList_loan_of_loans _ h1.1 h2.1, Term.anyAtomList_loan_of_loans _ h1.2 h2.2⟩
      | exact ⟨⟨Term.anyAtom_loan_of_loans _ h1.1.1 h2.1.1, Term.anyAtom_loan_of_loans _ h1.1.2 h2.1.2⟩,
          Term.anyAtom_loan_of_loans _ h1.2 h2.2⟩
      | exact ⟨⟨Term.anyAtomList_loan_of_loans _ h1.1.1 h2.1.1, Term.anyAtom_loan_of_loans _ h1.1.2 h2.1.2⟩,
          Term.anyAtom_loan_of_loans _ h1.2 h2.2⟩

theorem Term.anyAtomList_loan_of_loans : ∀ (ts : List Term), Term.loansList ts = [] →
    Term.anyAtomList rdLoanQ ts = false → Term.anyAtomList loanAtom ts = false
  | [], _, _ => by simp [Term.anyAtomList]
  | t :: ts, h1, h2 => by
    simp only [Term.loansList, List.append_eq_nil_iff] at h1
    simp only [Term.anyAtomList, Bool.or_eq_false_iff] at h2 ⊢
    exact ⟨Term.anyAtom_loan_of_loans t h1.1 h2.1, Term.anyAtomList_loan_of_loans ts h1.2 h2.2⟩

theorem Term.anyAtomArms_loan_of_loans : ∀ (as : List (Hint × Term)), Term.loansArms as = [] →
    Term.anyAtomArms rdLoanQ as = false → Term.anyAtomArms loanAtom as = false
  | [], _, _ => by simp [Term.anyAtomArms]
  | (_, t) :: as, h1, h2 => by
    simp only [Term.loansArms, List.append_eq_nil_iff] at h1
    simp only [Term.anyAtomArms, Bool.or_eq_false_iff] at h2 ⊢
    exact ⟨Term.anyAtom_loan_of_loans t h1.1 h2.1, Term.anyAtomArms_loan_of_loans as h1.2 h2.2⟩
end

/-- A clean value whose loan list is empty holds no loan atom anywhere (its recorded types hold none: D333). -/
theorem ValClean.loanFree_of_loans {n : Nat} {v : Value} (h : ValClean n v) (hl : v.loans = []) :
    v.anyAtom loanAtom = false := by
  have h3 := h.2.2
  unfold Value.loanMisplaced at h3
  simp only [Bool.or_eq_false_iff] at h3
  exact anyAtom_loan_of_loans v hl (by rw [← rdAny_eq]; exact h3.1.2)

/-- **D156's access door, whole** (PROVED; assumes nothing): a successful erased `accessInside p` (not an
assignment's) ending in a CLEAN state leaves a content holding no loan and no mark anywhere, recorded capture types
included: `accessInside_exit` gives `v.loans = []`, "clean" (D333) the recorded types. A read, a borrow and a capture
take this content (`accessPath; accessInside; content p`). -/
theorem erasedAccess_loanFree {p : Place} {fuel : Nat} {st st' : MState} {b : Nat} {u : Unit}
    (h : Runs (Ochr.accessInside fuel p false) st b u st') (hd : 0 < st'.erasedDepth) (hs : StClean st') :
    ∃ v, ckContent st'.env p = some v ∧ v.anyAtom loanAtom = false := by
  obtain ⟨v, hc, -, hl⟩ := accessInside_exit p fuel h
  exact ⟨v, hc, (hs.content hc).loanFree_of_loans (hl hd)⟩

/-- **D156's embedded-value door** (PROVED; assumes nothing): a successful `evalCore` of an embedded value from a state
whose erased flag is raised: the value holds no loan and no mark (`hasLoanOrMark`, the whole walk). -/
theorem runs_evalCore_val_door {n : Nat} {typed : Bool} {v : Value} {hint : Option Value} {st st' : MState}
    {b : Nat} {r : Value × Option Value} (h : Runs (Ochr.evalCore n typed (.val v) hint) st b r st')
    (hd : 0 < st.erasedDepth) : v.anyAtom loanAtom = false := by
  cases n with
  | zero => unfold Ochr.evalCore at h; simp only [runs_exhausted_iff] at h
  | succ m =>
    unfold Ochr.evalCore at h
    obtain ⟨b₁, h⟩ := Runs.tick_bind h
    obtain ⟨want, s₁, b₂, hw, h⟩ := Runs.bind_inv (runs_get_bind.mp h)
    obtain ⟨hw1, hw2⟩ := runs_wanted_inv hw
    subst hw1 hw2
    simp only [Term.placeOperand?] at h
    peel h
    split at h
    · exact (runs_err_bind.mp h).elim
    · rename_i hc
      simp only [hd, decide_true, Bool.true_and, Bool.not_eq_true] at hc
      exact hc

/-- **D156's record doors** (PROVED; assume nothing): a successful `generalizeNeutral` or `generalizeFound`, in every
mode, records a value holding no loan and no mark. -/
theorem runs_generalizeNeutral_door {n : Nat} {p : Place} {v : Value} {st st' : MState} {b σ : Nat}
    (h : Runs (Ochr.generalizeNeutral n p v) st b σ st') : v.anyAtom loanAtom = false := by
  cases n with
  | zero => unfold Ochr.generalizeNeutral at h; simp only [runs_exhausted_iff] at h
  | succ m =>
    unfold Ochr.generalizeNeutral at h
    split at h
    · obtain ⟨_, _, _, -, h2⟩ := Runs.bind_inv h
      exact (runs_err_bind.mp h2).elim
    · rename_i hc
      have hc' : v.hasLoanOrMark = false := by simpa using hc
      exact hc'

theorem runs_generalizeFound_door {n : Nat} {v T : Value} {st st' : MState} {b σ : Nat}
    (h : Runs (Ochr.generalizeFound n v T) st b σ st') : v.anyAtom loanAtom = false := by
  cases n with
  | zero => unfold Ochr.generalizeFound at h; simp only [runs_exhausted_iff] at h
  | succ m =>
    unfold Ochr.generalizeFound at h
    split at h
    · exact (runs_err_bind.mp h).elim
    · rename_i hc
      have hc' : v.hasLoanOrMark = false := by simpa using hc
      exact hc'

end Ochr.Meaning.Steps.Form.Master
