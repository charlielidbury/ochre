import Ochr.Test
import Ochr.Meaning.Steps.FormErase

/-!
# The invariant's clause (L) as first stated was FALSE inside a borrow-returning match's arm and call's body (lead73)

RULING-73-L, docs/31 D385. `ShapeFacts.loans` was "every loan AND MARK anywhere in Ω is of a live borrow"
(`∀ v ∈ Env.values st.env, ∀ l ∈ v.loans, liveLoan st.env l = true`; `Value.loans` counts marks). Static ends (rules 1
and 2: `callFn`, `joinEnds`, Machine.lean 4428-4453) mark the places a borrow-returning match's arm, or a borrow-returning
call's body, may return a borrow into for a label RESERVED before the arm or body runs (`freshLoan`), "inert while the arm
runs", and hand the marks on (`lendEnv (.ended g ks)`) only after. So at every state inside such an arm or body the old
clause failed, at ACCEPTED programs, and every step assumed or concluded a false `Pre` there. Kept here against the OLD
clause, stated locally (after the change `Form.Inv` asks (L′), `Steps/Statements.lean`, `LoanLive`): the kernel-checked
refutation, and the guards at `V1`'s arm (a match) and at `C1`'s callee body (a call), where the old clause fails and
the new one holds.
-/

namespace Ochr.Meaning.Regress.DanglingMark

open Ochr Ochr.Test Ochr.Surface Ochr.Meaning Ochr.Meaning.Steps.Form

/-- The clause (L) as first stated (`ShapeFacts.loans` through lead72). -/
def OldL (st : MState) : Prop := ∀ v ∈ Env.values st.env, ∀ l ∈ v.loans, liveLoan st.env l = true

/-- **Kernel-checked**: a state holding a mark `lent_g` of a label whose borrow is not in Ω fails the old clause, read at
the kernel (`st.norm`) as `Pre` reads `Inv`. -/
theorem not_oldL_of_dangling_mark (st : MState) (p : Pos) (g : Nat) (w : Value)
    (hp : p ∈ allPos st.env) (hv : valAt st.env p = .gloan g w) (hl : liveLoan st.env g = false) : ¬ OldL st.norm := by
  intro h
  have := h (valAt st.env p) (by
    show valAt st.env p ∈ Env.values st.env.erase
    rw [values_erase]; exact List.mem_map.mpr ⟨p, hp, rfl⟩) g (by rw [hv]; simp [Value.loans])
  simp only [MState.norm, liveLoan_erase] at this
  rw [hl] at this; cases this

/-- The old clause, decided. -/
def oldLB (st : MState) : Bool := (Env.values st.env).all fun v => v.loans.all (liveLoan st.env)

/-- (L′), decided (`ShapeFacts.loans` after the change, for the labels a value holds). -/
def newLB (st : MState) : Bool := (Env.values st.env).all fun v => v.loans.all fun l =>
  !(v.anyAtom (· == .loan l) || v.anyAtom (fun a => match a with | .sealed _ => a.hasLoan l | _ => false)) ||
    liveLoan st.env l

/-- A position holding a mark of a label whose borrow is not in Ω: the premise of `not_oldL_of_dangling_mark`. -/
def danglingMarkB (st : MState) : Bool := (allPos st.env).any fun p => match valAt st.env p with
  | .gloan g _ => !liveLoan st.env g
  | _ => false

ochr DMark {
  inductive L := LNil | LCons(h : Nat, t : L)
  inductive P := MkP(a : L, b : L)
  def V1 (x : P) (y : P) : L := (let r0 = &x; let ry = &y; let k = Z; let r = match k { Z => ry, S m => (let a = x.1; ry) }; match *r { MkP(a, b) => clone(b) })
  def Pick (n : Nat) (a : &Nat) (b : &Nat) : &Nat := match n { Z => a, S _ => b }
  def C1 (x : Nat) : Nat := (let p = 1; let q = 2; let r = Pick(0, &p, &q); clone(*r))
}

#guard (Ochr.Test.runWith (some Prelude) "DMark" DMark {} (located := false)).allAsExpected

/-- `V1`'s recorded states (a match's arm: rule 2). -/
def v1States : List MState := Id.run do
  let r := Ochr.Test.runWith (some Prelude) "DMark" DMark { recordStates := true } (located := true)
  let mut out := []
  for row in r.rows do
    if row.name == "V1" then
      for e in row.trace do
        if let .state _ _ none st := e then out := out ++ [st]
  return out

/-- `C1`'s recorded states at call depth above 0 (the callee's body: rule 1). -/
def c1States : List MState := Id.run do
  let r := Ochr.Test.runWith (some Prelude) "DMark" DMark { recordStates := true, recordDeep := true } (located := true)
  let mut out := []
  for row in r.rows do
    if row.name == "C1" then
      for e in row.trace do
        if let .deep _ none st := e then out := out ++ [st]
  return out

-- merge1 (R1, D183): the guard "at a match's arm: a state with a dangling mark exists" DELETED: it pinned `joinEnds`'
-- rule-2 marks for a label reserved before the arm, which are gone; `V1`'s match is now its block's call, whose arm runs
-- inside the call (rule 1, the call's twin below)
-- the call's twin: inside the callee's body, the same
#guard c1States.any fun st => danglingMarkB st && !oldLB st && newLB st
-- (L′) holds at every recorded state of both
#guard (v1States ++ c1States).all newLB

end Ochr.Meaning.Regress.DanglingMark
