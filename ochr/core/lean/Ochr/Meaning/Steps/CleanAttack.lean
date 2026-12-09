import Ochr.Meaning.Steps.TabInvAttack
import Ochr.Meaning.Steps.CleanDefs

/-!
# Every value a real run holds is clean (lead54, 2026-11-29; docs/31 D310, the cheap test of candidate (K′))

(K′) would prove one whole-checker theorem: from a state all of whose values and tables are CLEAN, at clean arguments,
every function of the block returns clean values and leaves a clean state. "Clean" is the content of `Inv`'s three
clauses about types, for any value: a value names only unknowns below the counter (WF6) and has no misplaced `&` (WF8); a
TYPE (a stored, deferred or temporary's type, an unknown's type, the goal, a record, a refinement, a global's type)
also holds no loan (WF11).

The test: at every state the check records (entries and exits of located terms, call depth above 0, private copies), EVERY
value the state holds is clean, beyond what `Inv` reads: Ω's values; the bindings' stored and deferred types; the
temporaries' stored types (erased by `norm`); the unknowns' types; the goal; the [Split] refinements, the η and
generalisation records; the globals (type, value, the holes' unknowns and types); the deferred call's record; the
conversion stack; the [Rec] stack. Guarded at the eight blocks of `TabInvAttack` (9,874 states) and 39 more (about 50,000
states: borrows, drops, moves, returned borrows, reborrows, static ends, holes, closing off, stuck blocks, lent indices,
marked fields, splits with joins, recursion, the call under check, erased lets, rewriting, equality, …), and at the
programs below, written against the (K′) leaves read as most likely to break it (a type read from a lent place, a sealed
program holding a borrow in a type, the borrow then ended, a deferred type at a borrow argument, a Π-type with a borrow
domain as a type argument, a constructor's parameter inferred at a borrow type: rejected). No state fails.
-/

namespace Ochr.Meaning.Steps.CleanAtk

open Ochr Ochr.Meaning Ochr.Test
open Ochr.Meaning.Steps.TabInvAtk (recorded block)

/-- A value names only unknowns below `n`. -/
def absOk (n : Nat) (v : Value) : Bool := !(v.anyAtom fun | .abs i => decide (n ≤ i) | _ => false)
/-- A value holds no loan (a sealed program's holes and captures included). -/
def loanFree (v : Value) : Bool := !(v.anyAtom fun | .loan _ | .gloan _ _ => true | _ => false)
/-- A clean value: only unknowns below `n`, no misplaced `&`, no loan or mark at a `&`-sensitive position (the third
clause, mc1, docs/31 D329). -/
def valC (n : Nat) (v : Value) : Bool := absOk n v && !v.refMisplaced && !v.loanMisplaced
/-- A clean type: a clean value holding no loan, and (mc13, design (α)) no borrow. -/
def tyC (n : Nat) (T : Value) : Bool := valC n T && loanFree T && !T.hasBorrow
/-- A value Ω holds (mc13, design (α)): clean, and no borrow below its root. -/
def rootC (n : Nat) (v : Value) : Bool := valC n v && !v.borrowBelowRoot

/-- The parts of a state that are not clean, by name (`n` the number of typed unknowns): `StClean`'s clauses (CleanDefs),
the SAME fields (mc10, RULING-mc10-4: the mirror had three more and the statement one fewer, the [Rec] stack; mc13,
design (α): Ω's values and a deferred type's arguments with the root clause (`rootC`), the types and records holding no
borrow (`tyC`), a global's value with the root clause, a [Rec] entry's function holding no borrow at all). -/
def fails (st : MState) : List String :=
  let n := st.absTy.size
  let binds := st.env.toList.flatMap (·.binds.toList)
  let temps := st.env.toList.flatMap (·.temps.toList)
  let chk (nm : String) (b : Bool) : List String := if b then [] else [nm]
  chk "aligned" (st.absTy.size == st.nextAbs) ++
  chk "omega.vals" (binds.all (fun b => rootC n b.val) && temps.all (rootC n)) ++
  chk "bind.ty" (binds.all fun b => b.ty.all (tyC n)) ++
  chk "bind.lazy" (binds.all fun b => b.lazyTy.all fun (P, ws, _) => tyC n P && ws.all (rootC n)) ++
  -- not `temp.ty`: a temporary's stored type (`Frame.tempTys`, D104) is read by nothing in the checker, so it reaches no
  -- value; `StClean` reads Ω through `env.erase`, which drops it (mc10, RULING-mc10-4)
  chk "absTy" (st.absTy.toList.all (tyC n)) ++
  chk "goal" (st.goal.all (tyC n)) ++
  chk "refs" (st.refs.all fun (σ, r) => decide (σ < n) && tyC n r) ++
  chk "etaRefs" (st.etaRefs.all fun (σ, r) => decide (σ < n) && tyC n r) ++
  chk "neutrals" (st.neutrals.all fun (m, σ) => decide (σ < n) && tyC n m) ++
  chk "globals" (st.globals.all fun g =>
    tyC n g.ty && valC n g.val && g.absTys.all (fun (σ, T) => decide (σ < n) && tyC n T) &&
    -- mc6 (F10): a global holds no loan and no mark: its value, its term
    loanFree g.val && !g.val.borrowBelowRoot && g.fn?.all fun f => !(f.anyAtom fun | .loan _ | .gloan _ _ => true | _ => false)) ++
  -- not `callTyLater`: a deferred call's type is reset by `evalAt` at entry and read only by the `let` of the call that
  -- wrote it, within one evaluation, so eval's postcondition carries it (`MachineClean.eval`), not the state (mc10)
  -- not `convStack`: the pairs being compared are read only by a membership test (`conv`'s hit, a `Bool`), so they reach
  -- no value (mc10)
  chk "recStack" (st.recStack.all fun r => valC n r.fn && !r.fn.hasBorrow &&
    r.entries.toList.all fun o => o.all fun i => decide (i < n))

/-- Every recorded state of a block is clean, and some were recorded. -/
def allClean (b : Surface.Block) : Bool :=
  let sts := recorded b
  !sts.isEmpty && sts.all fun st => (fails st).isEmpty

-- the eight blocks of `TabInvAttack` (`MatchRd`'s 120 states and 9,754)
#guard allClean MatchRd
#guard ["CaseSplits", "ArmEta", "DepFields", "ClosingOff", "FieldHints", "Splitting", "ConvModel"].all
  fun nm => allClean (block nm)
-- 39 more (about 50,000 states when written)
#guard ["Borrows", "Drops", "Moves", "MovedBorrows", "ReturnedBorrows", "Reborrows", "StaticEnds", "HoleSites",
  "ObsMoved", "BlockCaptures", "CloseOffModel", "InFlight", "StuckBlocks", "LentIndex", "ScaffoldLoans", "MarkedFields",
  "MarkedNested", "EarlyEnd", "FnBorrows", "BorrowTypes", "CloneCaptured", "SplitJoinLent", "Snapshots", "Rewriting",
  "Equality", "RenormPi", "GenType", "JoinDeref", "SplitJoin", "SplitJoinInd", "Recursion", "UnderCheck", "LocalRec",
  "GlobalRecords", "ArmRecords", "CallUnknown", "ErasedLets", "Subsingletons", "Destructuring"].all
  fun nm => allClean (block nm)

-- the test is not vacuous: the state that refuted `WorldRefineG`'s old form (a new unknown typed by a loan) fails it
#guard Ochr.Meaning.Steps.TabInvAtk.a1.any fun st =>
  (fails st).isEmpty && (fails (Ochr.Meaning.Steps.TabInvAtk.leftover st)).contains "absTy"

end Ochr.Meaning.Steps.CleanAtk

open Ochr.Test in
#guard_msgs (drop warning) in
ochr CleanProbe {
  def L1 (n : Nat) : Nat := (let a = S(n); let r = &a; let h : Eq(Nat, a, a) = refl; clone(*r))
  def L2 (x : &Nat) (h : Eq(Nat, clone(*x), clone(*x))) : Nat := clone(*x)
  def L4 (n : Nat) : Nat := (let a = 0; let r = &a; let b = match n { Z => clone(*r), S _ => 0 }; clone(*r))
  def F (x : &Nat) : Nat := clone(*x)
  def L5 (n : Nat) : Nat := (let a = n; let b = F(&a); b)
  def H (x : &Nat) : Id(Nat, clone(*x), clone(*x)) := refl
  def L6 (n : Nat) : Nat := (let a = n; let h = H(&a); a)
  def L7 (n : Nat) : Nat := (let a = n; let r = &a; let h : Id(Nat, clone(*r), clone(*r)) = refl; clone(*r))
  def S2 (n : Nat) (x : &Nat) : Nat := match n { Z => clone(*x), S m => 0 }
  def L9 (n : Nat) : Nat := (let a = 0; let h : Eq(Nat, S2(n, &a), S2(n, &a)) = refl; a)
  def L10 (n : Nat) : Nat := (let a = 0; let r = &a; let h : Eq(Nat, S2(n, r), S2(n, r)) = refl; clone(*r))
  def L11 (n : Nat) : Nat := (let a = 0; let r = &a; let h : Eq(Nat, S2(n, r), S2(n, r)) = refl; *r := 5; clone(a))
  def L13 (n : Nat) : Nat := (let a = 0; let r = &a; let b = S2(n, &*r); let h : Eq(Nat, b, b) = refl; *r := 5; b)
  def L14 (n : Nat) (m : Nat) : Nat := (let a = m; let b = S2(n, &a); let h : Eq(Nat, b, b) = refl; a := 3; b)
  inductive Sl (R : Type) := MkSl(c : R)
  reject def U4 (n : Nat) : Unit := (let a = n; let r = &a; let c = MkSl(r); ())
  def DomOf (F : Type) : Type := F
  def U5 (n : Nat) : Unit := (let T = DomOf(Π(y : &Nat). Nat); ())
  def EqT (A : Type) (a : A) : Prop := Eq(A, a, a)
  def U6 (f : Π(y : &Nat). Nat) : Unit := (let P = EqT(Π(y : &Nat). Nat, f); ())
}

namespace Ochr.Meaning.Steps.CleanAtk

#guard (Ochr.Test.runWith (some Prelude) "CleanProbe" CleanProbe {} (located := false)).allAsExpected
#guard allClean CleanProbe

/-! ## `MachineClean`'s three leaf side conditions (docs/31 D311)

1. **A substitution's replacement is not a borrow type** (`substEnv`, `refine`): without it the leaf is FALSE: `x := &Nat`
   substituted under `Eq` gives `Eq(&Nat, 0, 0)`, a misplaced `&`, from a clean value. With it: every refinement the
   checker records (`refs`, the η records), the values `refine` substituted, is clean and not a borrow type, at every
   recorded state. -/

open Ochr.Meaning.Steps.TabInvAtk (recorded block)

-- RECORD: before D163 (main 6d77d98ad) this `substV` returned `Eq(&Nat, 0, 0)` (`refMisplaced`); since D163 (main
-- 6eba343f5, merged by mc4) `mkEqM`'s last line stops it with its INTERNAL `[Eq]` error. The side condition stays.
#guard (Value.tEq (.abs 0) (.abs 1) .zero).refMisplaced == false &&
  (match (runMachine (Ochr.substV 100 (.abs 0) (.tRef .tNat) (.tEq (.abs 0) (.abs 1) .zero)) {} 100000).1 with
   | .fail (.error m _) => m.startsWith "INTERNAL [Eq]"
   | _ => false)

/-- Every recorded refinement is not a borrow type. -/
def refsNotRef (st : MState) : Bool :=
  st.refs.all (fun (_, r) => !r.isRefV) && st.etaRefs.all (fun (_, r) => !r.isRefV)

#guard ["CaseSplits", "ArmEta", "Splitting", "SplitJoin", "SplitJoinInd", "ClosingOff"].all fun nm =>
  (recorded (block nm)).all refsNotRef

/-! 2. **The conversion's compared values are clean types** (`conv`; lead55, docs/31 D314): without it the field is
FALSE. From a clean recorded state of `CleanProbe` (which declares `Sl (R : Type)`), comparing `Π(y : Sl(&Nat)). Nat` (a
borrow type as an inductive's parameter: a misplaced `&`, inside the Π-type's code) with `Π(y : Nat). Nat` goes to
`convPi`, which types a fresh generic argument at the evaluated domain `Sl(&Nat)`, and `restoreNames` keeps the types of
the unknowns made inside: the comparison answers "not convertible" and leaves an unknown whose type is unclean. With the
domain `Sl(Nat)` the same comparison leaves the state clean (the control). `convFnRun` (two closures) types its generic
arguments the same way, from the same domain terms. -/

/-- The two compared Π-types: the first's domain holds a misplaced `&` (`badDom`) or not. -/
def convP (bad : Bool) : Value :=
  .tPi [] (.pi [⟨"y"⟩] [.val (.tInd "Sl" [if bad then .tRef .tNat else .tNat])] .nat) []
def convQ : Value := .tPi [] (.pi [⟨"y"⟩] [.nat] .nat) []

/-- A clean recorded state of `CleanProbe` that knows `Sl`. -/
def convSt : MState :=
  ((recorded CleanProbe).filter fun st => st.inds.any (·.name == "Sl") && (fails st).isEmpty).getLast!

open Ochr.Meaning.Regress.GenNeutralContent (isOk outSt) in
#guard (fails convSt).isEmpty && !tyC 0 (convP true) && tyC 0 (convP false) && tyC 0 convQ &&
  isOk (Ochr.conv 1000 (convP true) convQ) convSt 100000 &&
  (fails (outSt (Ochr.conv 1000 (convP true) convQ) convSt 100000)).contains "absTy" &&
  isOk (Ochr.conv 1000 (convP false) convQ) convSt 100000 &&
  (fails (outSt (Ochr.conv 1000 (convP false) convQ) convSt 100000)).isEmpty &&
  (outSt (Ochr.conv 1000 (convP false) convQ) convSt 100000).absTy.size == convSt.absTy.size + 1

/-! 3. **What a read in a type position returns holds no loan** (`evalType`), NOT the access alone: an erased read of a
place whose value is a sealed program holding a live loan (a stuck borrow-returning call's hole, `*r := loan_l`)
returns that loan, at recorded states of `Drops`, `HoleSites`, `StaticEnds` (the guard below); the type's evaluation
around it leaves no loan (the probes `T1` to `T4`: a type naming such a place while its borrow is live, every state
clean). SINCE main's D156 the access itself holds it: an erased access whose content keeps a loan or a mark is rejected
(the guard below is flipped). -/

/-- The erased reads of variables `0..9` at `st` that succeed and return a value holding a loan. -/
def erasedReadLoan (st : MState) : Bool :=
  let s := { st with erasedDepth := st.erasedDepth + 1 }
  (List.range 10).any fun i =>
    let x : M Value := Ochr.readPlace 1000 (.var i)
    Ochr.Meaning.Regress.GenNeutralContent.isOk x s 100000 &&
      !loanFree (Ochr.Meaning.Regress.GenNeutralContent.outVal x s 100000)

-- FLIPPED by main's D156 (merged by mc2, 2026-11-30): an erased access's content holds no loan and no mark (the test at
-- `accessInside`'s exit), so no erased read of `Drops`' recorded states returns a loan; before D156 some did
#guard !(recorded (block "Drops")).any erasedReadLoan

end Ochr.Meaning.Steps.CleanAtk

open Ochr.Test in
#guard_msgs (drop warning) in
ochr CleanTypeRead {
  def Pick (n : Nat) (x : &Nat) (y : &Nat) : &Nat := match n { Z => x, S _ => y }
  def T1 (n : Nat) (b : Nat) : Nat := (let a = 0; let q = Pick(n, &a, &b); let h : Eq(Nat, a, a) = refl; clone(*q))
  def T2 (n : Nat) (b : Nat) : Nat := (let a = 0; let q = Pick(n, &a, &b); let h : Eq(Nat, a, a) = refl; 0)
  def T3 (n : Nat) (b : Nat) : Unit := (let a = 0; let q = Pick(n, &a, &b); let T = Eq(Nat, a, a); ())
  def T4 (n : Nat) (b : Nat) (P : Π(x : Nat). Prop) (f : Π(x : Nat). P(x)) : Nat := (
    let a = 0; let q = Pick(n, &a, &b); let h : P(a) = f(clone(a)); clone(*q))
}

namespace Ochr.Meaning.Steps.CleanAtk

open Ochr.Meaning.Steps.TabInvAtk (recorded block)

#guard (Ochr.Test.runWith (some Prelude) "CleanTypeRead" CleanTypeRead {} (located := false)).allAsExpected
#guard allClean CleanTypeRead
-- the probe reaches the leaf: some recorded state holds a place whose sealed program holds a loan
#guard (recorded CleanTypeRead).any fun st =>
  (st.env.toList.flatMap (·.binds.toList)).any fun b =>
    b.val.anyAtom fun | .sealed t => !loanFree (.sealed t) | _ => false

end Ochr.Meaning.Steps.CleanAtk
