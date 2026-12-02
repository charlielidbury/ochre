import Ochr.Meaning.Steps.CleanDefs

/-!
# The entry condition on embedded values (lead73, 2026-12-02; docs/31 D385)

A term can EMBED values (`Term.val`: a closure's code, a sealed program's text, the terms the checker builds); the step
for an embedded value (`StepVal`) returns it as it is, so the value must meet, on entry, every clause of the checker's
invariant `Form.Inv` that the conclusion asks of the value in flight (`Out`'s `Pre (st'.withTempT v T?)`). As the
general statement stood (through lead72), the entry conditions on embedded values (`EvalClean.vals`, `TailAt`'s
`valsOk RefOk`, `absBelow`) covered some of those clauses and not others, and `StepVal` was FALSE as stated (docs/31
D383, D384: at `.val (MkB(borrow_0 Z))`).

**The per-value clauses of `Inv`** (each "every value of Ω, and every atom inside it, …", so asked of the value in flight):
(WF1) no borrow below a position's root; (WF4) no closure or Π-type capturing a borrow or `⊥`, no open sealed program;
(WF8, first part) no misplaced `&`; (WF10) no constructor value without its parameters; (WF15) no recorded reading
holding a loan or a mark; (WF16) no sealed program reading the hint at a tail; (N) (`ShapeFacts.ctors`) no constructor
of a `Prop`-sorted, undeclared or `Nat`-named declaration. Two more read the counters: (WF6) the unknowns named are
typed (`absBelow`, kept as its own entry condition) and the labels below `nextLoan`.

**The clauses about the state as a whole**, which cannot be asked of an embedded value as they stand: (WF1, second part)
one borrow per label; (WF2) every loan outside a sealed program live, and occurring once; (WF3) no cycle of loans under
borrows; (WF12), (WF14) the sites of live borrows; (L) (`ShapeFacts.loans`) every loan and mark of a live borrow. What
the conclusion needs instead, of the value in flight: that it adds no borrow (WF1, WF3, and `Out`'s label clause: the
reference's `.val` gives an embedded value no label), no loan outside a sealed program (WF2) and no loan or mark
anywhere ((L), WF12, WF14: a site at the new position). An embedded value can be asked NONE: no borrow, no loan, no mark
(`labelAtom`), the checker's own D156 test (`Value.hasLoanOrMark`) and more. A `lent` mark is not a loan (it is the
LENDER's side, static ends): kept apart in the atom, both excluded. The rest of `Inv` (WF11, (K), the readings' clauses,
`ShapeFacts`' place clauses) is about bindings, types, records and places, not about a value in flight.

So ONE predicate, `EmbOk Γ v`: no atom of `v` is `embBad Γ`, the union of those clauses' own atoms (and `RefOk`'s, which
the clean-value predicate asks and which no loan already gives). Every per-value clause is a projection (`EmbOk.noBorrow`
… `EmbOk.ctors`), and `RefOk` (what `EvalClean.vals` asked) is one too (`EmbOk.refOk`).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-- (WF8)'s atom: `&` out of place here (`Value.refMisplaced v = v.anyAtom refAtom`, by definition). -/
def refAtom : Value → Bool
  | .tRef A => A.isRefV
  | .tInd _ ps => ps.any Value.isRefV
  | .ind _ _ _ ps _ => ps.any Value.isRefV
  | .tEq A a b => A.isRefV || a.isRefV || b.isRefV
  | _ => false

theorem refMisplaced_eq_refAtom (v : Value) : v.refMisplaced = v.anyAtom refAtom := rfl

/-- The atoms that name a label: a borrow (WF1's), a loan (WF2's), a mark `lent_ℓ` ((L)'s; a mark is not a loan). -/
def labelAtom : Value → Bool
  | .borrow _ _ | .loan _ | .gloan _ _ => true
  | _ => false

/-- (WF15)'s atom, and `RefOk`'s second (`Value.rdAny`'s at `loanAtom`): a closure or Π-type recording a declared type
that holds a loan or a mark. -/
def rdAtom : Value → Bool
  | .clo _ _ rd | .tPi _ _ rd => rd.any fun e => e.2.anyAtom loanAtom
  | _ => false

/-- `RefOk`'s first loan atom (`Value.sensAny`'s at `loanAtom`): a loan or a mark at a `&`-sensitive position. -/
def sensLoanAtom : Value → Bool
  | .tRef A => A.anyAtom loanAtom
  | .tInd _ ps => ps.any (·.anyAtom loanAtom)
  | .ind _ _ _ ps _ => ps.any (·.anyAtom loanAtom)
  | .tEq A a b => A.anyAtom loanAtom || a.anyAtom loanAtom || b.anyAtom loanAtom
  | _ => false

theorem anyAtomRd_eq_any (P : Value → Bool) : ∀ (rd : List (DeclInfo × Value)),
    Value.anyAtomRd P rd = rd.any fun e => e.2.anyAtom P
  | [] => by simp [Value.anyAtomRd]
  | (_, a) :: rd => by simp [Value.anyAtomRd, anyAtomRd_eq_any P rd]

/-- (WF16)'s atom: a sealed program reading the hint at a tail. -/
def sealedHintAtom (Γ : List IndDecl) (a : Value) : Bool := a.isSealed && !a.topHintFree Γ

/-- **An atom an embedded value may not hold**: the union of the atoms of `Inv`'s per-value clauses (WF1, WF4, WF8,
WF10, WF15, WF16, (N)) and of what the state-whole clauses need of a value in flight (WF2, (L), WF12, WF14: no label). -/
def embBad (Γ : List IndDecl) (a : Value) : Bool :=
  labelAtom a || a.badCapture || refAtom a || a.bareCtor Γ || rdAtom a || sensLoanAtom a || sealedHintAtom Γ a ||
    dataCtorBad Γ a

/-- **A value meets every per-value clause of the checker's invariant, as an embedded value must** (docs/31 D385). -/
def EmbOk (Γ : List IndDecl) (v : Value) : Prop := v.anyAtom (embBad Γ) = false

instance (Γ : List IndDecl) (v : Value) : Decidable (EmbOk Γ v) := inferInstanceAs (Decidable (_ = _))

theorem anyAtom_false_of {P Q : Value → Bool} (h : ∀ a, P a = true → Q a = true) {v : Value}
    (hq : v.anyAtom Q = false) : v.anyAtom P = false := by
  cases hp : v.anyAtom P
  · rfl
  · rw [Value.anyAtom_mono h v hp] at hq; cases hq

section
variable {Γ : List IndDecl} {v : Value} (h : EmbOk Γ v)
include h

/-- (WF1) at the value, whatever its root (an embedded value is never a position's root: below it is everywhere). -/
theorem EmbOk.noBorrow : v.hasBorrow = false :=
  anyAtom_false_of (fun a ha => by cases a <;> simp_all [embBad, labelAtom]) h

/-- No loan and no mark anywhere (the checker's D156 test). -/
theorem EmbOk.noLoanOrMark : v.hasLoanOrMark = false :=
  anyAtom_false_of (fun a ha => by cases a <;> simp_all [embBad, labelAtom]) h

theorem EmbOk.hasLoan (l : Nat) : v.hasLoan l = false :=
  anyAtom_false_of (fun a ha => by cases a <;> simp_all [embBad, labelAtom]) h

/-- (WF4) at the value. -/
theorem EmbOk.wf4 : v.anyAtom Value.badCapture = false :=
  anyAtom_false_of (fun a ha => by simp [embBad, ha]) h

/-- (WF8) at the value. -/
theorem EmbOk.wf8 : v.refMisplaced = false :=
  (refMisplaced_eq_refAtom v).trans (anyAtom_false_of (fun a ha => by simp [embBad, ha]) h)

/-- (WF10) at the value. -/
theorem EmbOk.wf10 : v.anyAtom (Value.bareCtor Γ) = false :=
  anyAtom_false_of (fun a ha => by simp [embBad, ha]) h

/-- (WF15) at the value. -/
theorem EmbOk.wf15 (l : Nat) : v.anyAtom (Value.rdLoan l) = false :=
  anyAtom_false_of (fun a ha => by
    have hr : rdAtom a = true := by
      cases a <;> simp only [Value.rdLoan, rdAtom] at ha ⊢ <;>
        first
          | exact absurd ha (by decide)
          | (rw [← anyAtomRd_eq_any]; exact Value.anyAtomRd_mono (fun x hx => by cases x <;> simp_all [loanAtom]) _ ha)
    simp [embBad, hr]) h

/-- (WF16) at the value. -/
theorem EmbOk.wf16 : v.anyAtom (fun a => a.isSealed && !a.topHintFree Γ) = false :=
  anyAtom_false_of (fun a ha => by simp [embBad, sealedHintAtom, ha]) h

/-- (N) at the value. -/
theorem EmbOk.ctors : v.anyAtom (dataCtorBad Γ) = false :=
  anyAtom_false_of (fun a ha => by simp [embBad, ha]) h

/-- What `EvalClean.vals` asked: no misplaced `&`, no loan or mark at a `&`-sensitive position or a recorded type. -/
theorem EmbOk.refOk : RefOk v := by
  refine ⟨h.wf8, ?_⟩
  have h1 : v.sensAny (·.anyAtom loanAtom) = false :=
    anyAtom_false_of (fun a ha => by
      have : sensLoanAtom a = true := by cases a <;> simp_all [sensLoanAtom]
      simp [embBad, this]) h
  have h2 : v.rdAny (·.anyAtom loanAtom) = false :=
    anyAtom_false_of (fun a ha => by
      have : rdAtom a = true := by cases a <;> simp_all [rdAtom]
      simp [embBad, this]) h
  simp [Value.loanMisplaced, h1, h2]

end

end Ochr.Meaning.Steps.Form.Master
