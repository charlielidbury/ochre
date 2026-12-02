import Ochr.Test
import Ochr.Meaning.Steps.FormErase

/-!
# The invariant's clause (L′) as lead73 stated it was FALSE at the start of a body run in place (lead77)

RULING-77-L, docs/31 D393. Lead73's (L′) (`ShapeFacts.loans` through `spine-lead77` 0d8695085) asked "every LOAN anywhere,
and every loan or MARK inside a sealed program, is of a live borrow". At `T2` below, `Pick2(n, …)` is stuck (`n`
unknown) and closed off, so `a` and `b` hold sealed programs; `IdR(r)` reserves a label for its result and static ends'
rule 1 marks the lender's content BEFORE the body runs, and that content is INSIDE the sealed programs
(`⌈let c1 = σ1; let c2 = σ2; let r = Pick2(σ0, &c1, &c2); *r := lent_4 loan_2; c1⌉`). `IdR`'s body then runs in place
(call depth 1, unchecked, the plain mode) and succeeds, from a state where the mark's label is reserved, not live. Found
by `lake exe sweep --evalat` (lead77's first run; lead73's sweep of the clause was at call depth 0). After the change
`Form.Inv` asks the uniform form: a LOAN anywhere is of a live borrow; a MARK is asked only (WF6)'s bound, inside a
sealed program as outside (`Steps/Statements.lean`, `LoanLive`). Kept here against the OLD clause, stated locally: the
kernel-checked refutation, and the guards at `T2`'s callee body, where the old clause fails and the new one holds.
-/

namespace Ochr.Meaning.Regress.ReservedMarkSealed

open Ochr Ochr.Test Ochr.Surface Ochr.Meaning Ochr.Meaning.Steps.Form

/-- Lead73's (L′) (`ShapeFacts.loans` with `LoanLive` as it stood through 0d8695085). -/
def OldLP (st : MState) : Prop := ∀ v ∈ Env.values st.env, ∀ l,
  (v.hasLoanM l = true ∨ v.anyAtom (fun a => a.isSealed && a.hasLoan l) = true) → liveLoan st.env l = true

/-- **Kernel-checked**: a state holding at a position a sealed program with a loan or mark of a label whose borrow is
not in Ω fails the old clause, read at the kernel (`st.norm`) as `Pre` reads `Inv`. -/
theorem not_oldLP_of_sealed_mark (st : MState) (p : Pos) (t : Term) (g : Nat)
    (hp : p ∈ allPos st.env) (hv : valAt st.env p = .sealed t) (hm : (Value.sealed t).hasLoan g = true)
    (hl : liveLoan st.env g = false) : ¬ OldLP st.norm := by
  intro h
  have := h (valAt st.env p) (by
    show valAt st.env p ∈ Env.values st.env.erase
    rw [values_erase]; exact List.mem_map.mpr ⟨p, hp, rfl⟩) g (.inr (by
      rw [hv]; unfold Value.anyAtom; simp [Value.isSealed, hm]))
  simp only [MState.norm, liveLoan_erase] at this
  rw [hl] at this; cases this

/-- The old clause, decided (for the labels a value holds). -/
def oldLPB (st : MState) : Bool := (Env.values st.env).all fun v => v.loans.all fun l =>
  !(v.anyAtom (· == .loan l) || v.anyAtom (fun a => match a with | .sealed _ => a.hasLoan l | _ => false)) ||
    liveLoan st.env l

/-- (L′) after the change, decided: every loan anywhere is of a live borrow. -/
def newLPB (st : MState) : Bool := (Env.values st.env).all fun v => v.loans.all fun l =>
  !(v.anyAtom (· == .loan l)) || liveLoan st.env l

/-- A position holding a sealed program with a mark of a label that is not live: the premise of
`not_oldLP_of_sealed_mark`. -/
def sealedMarkB (st : MState) : Bool := (allPos st.env).any fun p => match valAt st.env p with
  | v@(.sealed _) => v.anyAtom fun | .gloan g _ => !liveLoan st.env g | _ => false
  | _ => false

ochr RMark {
  def Pick2 (n : Nat) (x : &Nat) (y : &Nat) : &Nat := match n { Z => x, S _ => y }
  def IdR (x : &Nat) : &Nat := x
  def T2 (n : Nat) (a : Nat) (b : Nat) : Nat := (
    let r = Pick2(n, &a, &b);
    let s = IdR(r);
    0)
}

#guard (Ochr.Test.runWith (some Prelude) "RMark" RMark {} (located := false)).allAsExpected

/-- `T2`'s recorded evaluation entries (every depth; `Config.recordEvals`), with the term, flag and call depth. -/
def t2Entries : List (Term × Option Bool × MState) := Id.run do
  let r := Ochr.Test.runWith (some Prelude) "RMark" RMark { recordEvals := true } (located := true)
  let mut out := []
  for row in r.rows do
    if row.name == "T2" then
      for e in row.trace do
        if let .evalRec false t own _ _ st := e then out := out ++ [(t, own, st)]
  return out

/-- The body run in place of `IdR(r)`: an unchecked evaluation at call depth 1, outside any private copy, in the plain
mode. -/
def bodyEntries : List MState := t2Entries.filterMap fun (_, own, st) =>
  if own == some false && st.depth == 1 && st.privateDepth == 0 && !st.headEval && !st.copying && !st.inPlace then
    some st else none

-- at the body's entry: a sealed program holds a mark of a reserved label; the old clause fails, (L′) holds
#guard bodyEntries.any fun st => sealedMarkB st && !oldLPB st && newLPB st
-- (L′) holds at every recorded entry of `T2`, private copies included
#guard t2Entries.all fun (_, _, st) => newLPB st

end Ochr.Meaning.Regress.ReservedMarkSealed
