import Ochr.Meaning.Steps.MatchRead
import Ochr.Examples.Registry
import Ochr.Meaning.Steps.Master

/-!
# The tables' invariant attacked before the whole-machine fact is built (lead53, 2026-11-29; docs/31 D306)

`TabInv` (`Steps/Master.lean`, docs/31 D250) and `KeepsTab` (every successful run from a state meeting it ends in one) as
first stated, run on the real checker:
* **Reachable states** (`recorded`): at every state the check records (on entry to and exit from each located term, and
  inside private copies) in the blocks below, `TabInv` holds AND the frozen readings are as many as the unknowns
  (`absDecl.size = nextAbs`), a clause `TabInv` lacks; and the clauses of `Inv` about the type of EVERY unknown (WF6's
  second, WF8's third, WF11's second) hold too.
* **The missing clause** (`misaligned`): from a state meeting `TabInv` with one frozen reading fewer than unknowns,
  `freshAbsR` at `Sort 0` writes the reading `Sort 0` at an index whose type is `Nat`: `ReadingsSorted` fails after it.
  So `KeepsTab (freshAbsR n (Sort 0))` is FALSE as stated (and with it every function that makes an unknown of a sort).
* **The stored-types clause reads the values**: `freshAbsR` at a type naming an unknown above the counter (`σ9`) stores
  a type naming an untyped unknown. `TabInv` says nothing of the unknowns the state's values or a function's arguments
  name, so a run that types a fresh unknown from them breaks the clause.
* **A later world sees the earlier world's leftover types** (`leftover`): `exitWorld` keeps the types of the unknowns the
  earlier world made (the continuation's included), and `Inv` asks of EVERY unknown's type that it hold no loan (WF11),
  no misplaced `&` (WF8) and name typed unknowns (WF6): a state meeting `TablesGrow` from the snapshot and `TabInv` whose
  new unknown's type holds a loan passes it to the later world's base (`WorldBase`), whose `Pre` (`WorldRefineG`'s
  conclusion) then fails.
-/

namespace Ochr.Meaning.Steps.TabInvAtk

open Ochr Ochr.Meaning Ochr.Test
open Ochr.Meaning.Regress.GenNeutralContent (isOk outSt outVal)
open Ochr.Meaning.Steps.MatchRd (exitBase)

/-- `TabInv` as a test: the counter is the number of typed unknowns, every stored type names typed unknowns, every
unknown read as a sort has that sort as its type. -/
def tabInvB (st : MState) : Bool :=
  st.absTy.size == st.nextAbs &&
  st.absTy.toList.all (fun T => !(T.anyAtom fun | .abs i => decide (st.absTy.size ≤ i) | _ => false)) &&
  (List.range st.absDecl.size).all fun σ => match st.absDecl[σ]? with
    | some (.sort l) => st.absTy[σ]? == some (.sort l)
    | _ => true

/-- The frozen readings are as many as the unknowns. -/
def alignedB (st : MState) : Bool := st.absDecl.size == st.nextAbs

/-- `Inv`'s clauses about every unknown's type: no loan (WF11), no misplaced `&` (WF8). -/
def typesCleanB (st : MState) : Bool :=
  st.absTy.toList.all fun T => !(T.anyAtom fun | .loan _ => true | _ => false) && !T.refMisplaced

/-- Every state a block's check records (located terms, and private copies). -/
def recorded (b : Surface.Block) : List MState :=
  let r := Ochr.Test.runWith (some Prelude) "B" b { recordStates := true, recordDeep := true, recordDeepPrivate := true }
    (located := true)
  r.rows.flatMap fun row => row.trace.toList.filterMap fun e => match e with
    | .state _ _ _ st => some st
    | .deep _ _ st => some st
    | _ => none

/-- At every recorded state: `TabInv`, the readings aligned, the types clean (so the restated invariant, `tabInv'B`,
too); and some states were recorded. -/
def allGood (b : Surface.Block) : Bool :=
  let sts := recorded b
  !sts.isEmpty && sts.all fun st => tabInvB st && alignedB st && typesCleanB st

/-- A block of the registry by name. -/
def block (n : String) : Surface.Block := ((Ochr.Registry.programs.find? (·.1 == n)).map (·.2)).getD MatchRd

-- at every recorded state (entries and exits of located terms, call depth above 0, private copies) of eight blocks:
-- `MatchRd`'s, and 142 + 369 + 2,462 + 3,583 + 739 + 1,602 + 857 states when written
#guard allGood MatchRd
#guard allGood (block "CaseSplits")
#guard allGood (block "ArmEta")
#guard allGood (block "DepFields")
#guard allGood (block "ClosingOff")
#guard allGood (block "FieldHints")
#guard allGood (block "Splitting")
#guard allGood (block "ConvModel")

/-! ## The missing clause: the frozen readings as many as the unknowns

`A1`'s entry (three typed unknowns, three readings) with its last reading dropped meets `TabInv`; `freshAbsR` at `Sort 0`
then pushes the type `Sort 0` at index 3 and the reading `Sort 0` at index 2, where the type is the old `Nat`. -/

/-- `A1`'s entry (`MatchRd`: `A1 (x y n : Nat) : Nat := match n { Z => x, S(m) => y }`). -/
def a1 : Option MState := Ochr.Meaning.Steps.MatchRd.entryOf "A1" 3

/-- `A1`'s entry with one reading fewer than unknowns. -/
def misaligned (st : MState) : MState := { st with absDecl := st.absDecl.pop }

#guard a1.any fun st => tabInvB (misaligned st) && !alignedB (misaligned st)
#guard a1.any fun st =>
  isOk (Ochr.freshAbsR 10 (.sort 0)) (misaligned st) 100000 &&
    !tabInvB (outSt (Ochr.freshAbsR 10 (.sort 0)) (misaligned st) 100000)
-- from the aligned state itself it is kept
#guard a1.any fun st => tabInvB (outSt (Ochr.freshAbsR 10 (.sort 0)) st 100000)

/-! ## The stored-types clause reads what the run is given

`freshAbsR` at a type naming `σ9` (four typed unknowns) stores a type naming an untyped unknown: `TabInv` fails after it
though it held before. `TabInv` bounds no value of the state and no argument. -/

#guard a1.any fun st =>
  let T := Value.tEq .tNat (.abs 9) (.abs 9)
  tabInvB st && isOk (Ochr.freshAbsR 10 T) st 100000 && !tabInvB (outSt (Ochr.freshAbsR 10 T) st 100000)

/-! ## A later world sees the leftover types of an earlier one

`cur`: `A1`'s entry grown by one unknown whose type is the loan `loan_0` (its reading `other`): `TablesGrow` from the
entry, `TabInv` (it names no unknown), the readings aligned. The next world's base, `exitWorld` from it, keeps that type:
`Inv`'s (WF11) (no type of an unknown holds a loan) fails at the base and at its refinement. -/

def leftover (st : MState) : MState :=
  { st with nextAbs := st.nextAbs + 1, absTy := st.absTy.push (.loan 0), absDecl := st.absDecl.push .other }

#guard a1.any fun st =>
  tabInvB (leftover st) && alignedB (leftover st) && !typesCleanB (exitBase st (leftover st)) &&
    isOk (Ochr.refine 1000 2 .zero) (exitBase st (leftover st)) 100000 &&
    !typesCleanB (outSt (Ochr.refine 1000 2 .zero) (exitBase st (leftover st)) 100000)

/-- **`WorldBase` as restated (docs/31 D309) EXCLUDES this `cur`**, grown from ANY state: its new unknown's type is the
loan `loan_0`, so it is not `TypesClean` (WF11's clause). The guard above stays: it refutes `WorldRefineG` with the old
`WorldBase` (`TablesGrow` and `TabInv` of `cur` only), which this state meets. -/
theorem leftover_not_typesClean (st : MState) : ¬ Form.Master.TypesClean (leftover st) := by
  intro h
  have := h.2.1 (.loan 0) (by simp [leftover]) 0
  simp [Value.hasLoan, Value.anyAtom] at this

/-! ## The restated invariant: the counter, the two tables aligned, the sorted readings

`tabInv'B`: what the whole-machine fact keeps once the clauses about every unknown's type are asked of the referenced
unknowns only (docs/31 D306). It reads no value, so a junk value of the state or a junk argument cannot break it (the
`σ9` type is kept); the one argument that can is a substitution OF a sort, which rewrites the type of an unknown read as
that sort (`substV (Sort l) r (Sort l) = r`); every caller of `substEnv … true` substitutes an unknown, a loan, or a
value its own match has just found to be a sealed program or a loan. -/

def tabInv'B (st : MState) : Bool :=
  st.absTy.size == st.nextAbs && st.absDecl.size == st.nextAbs &&
  (List.range st.absDecl.size).all fun σ => match st.absDecl[σ]? with
    | some (.sort l) => st.absTy[σ]? == some (.sort l)
    | _ => true

#guard a1.any fun st =>
  let T := Value.tEq .tNat (.abs 9) (.abs 9)
  tabInv'B st && tabInv'B (outSt (Ochr.freshAbsR 10 T) st 100000) && !tabInv'B (misaligned st)

/-- An unknown of type `Sort 0` made, then a substitution into every stored type. -/
def subAfterSort (x : Value) : M Unit := do
  discard (Ochr.freshAbsR 10 (.sort 0))
  Ochr.substEnv 10 x .tNat true

-- the regression in the restated form (the orchestrator's ruling on D306, condition (4)): the tables' shape at every
-- recorded state of the eight blocks
#guard (recorded MatchRd).all tabInv'B
#guard ["CaseSplits", "ArmEta", "DepFields", "ClosingOff", "FieldHints", "Splitting", "ConvModel"].all fun n =>
  let sts := recorded (block n); !sts.isEmpty && sts.all tabInv'B

-- substituting an unknown (`σ0`) keeps it; substituting the sort `Sort 0` rewrites the sorted unknown's type to `Nat`
#guard a1.any fun st => isOk (subAfterSort (.abs 0)) st 100000 && tabInv'B (outSt (subAfterSort (.abs 0)) st 100000)
#guard a1.any fun st => isOk (subAfterSort (.sort 0)) st 100000 && !tabInv'B (outSt (subAfterSort (.sort 0)) st 100000)

/-! ## What `Refd` counts, and what the checker writes back into Ω (the ruling's condition (1))

`refdSet`: `MState.Refd` computed (the unknowns of Ω's values, of the stored and deferred types, of the goal, of the
generalisation and η records, closed under the types of the unknowns so counted). The checker writes back into Ω the
value `expandRefs refs (.abs σ)` of a generalised program (`recordedNeutral`, `canonNeutral`), so an unknown named only by
a [Split] refinement (`refs`) comes back: below, `σ₁` is named only by the refinement `σ₀ := S σ₁` (`σ₀` by the record
`⌈0⌉ := σ₀`, `a ↦ ⌈0⌉`), and after `evalMatch`'s two steps on the sealed scrutinee (`recordedNeutral`, then `substEnv`)
`a ↦ S σ₁`: `σ₁` is referenced, with the type it had while nothing `Refd` counts named it (here the loan `loan_3`). -/

/-- The unknowns of a value below `n`. -/
def absOf (v : Value) (n : Nat) : List Nat := (List.range n).filter fun σ => v.hasAbs σ

/-- `MState.Refd`, computed. -/
def refdSet (st : MState) : List Nat :=
  let n := st.absTy.size
  let tys := st.env.toList.flatMap fun fr => fr.binds.toList.flatMap fun b =>
    b.ty.toList ++ (match b.lazyTy with | some (P, ws, _) => P :: ws | none => [])
  let base := ((Env.values st.env ++ tys ++ st.goal.toList).flatMap fun v => absOf v n) ++
    st.neutrals.flatMap (fun (m, σ) => σ :: absOf m n) ++ st.etaRefs.flatMap (fun (σ, v) => σ :: absOf v n)
  (List.range (n + 1)).foldl (fun acc _ =>
    (acc ++ acc.flatMap fun σ => match st.absTy[σ]? with | some T => absOf T n | none => []).eraseDups) base.eraseDups

/-- `a ↦ ⌈0⌉`; `σ₀ : Nat`, `σ₁` typed `loan_3`; `⌈0⌉ := σ₀`; `σ₀ := S σ₁`. -/
def refsBack : MState :=
  { env := #[{ binds := #[{ hint := ⟨"a"⟩, ty := some .tNat, val := .sealed .zero }] }],
    absTy := #[.tNat, .loan 3], absDecl := #[.other, .other], nextAbs := 2,
    neutrals := [(.sealed .zero, 0)], refs := [(0, .succ (.abs 1))] }

/-- `evalMatch`'s steps at a sealed scrutinee already generalised in this world. -/
def writeBack : M Unit := do
  let some r ← Ochr.recordedNeutral (.sealed .zero) | err "no record"
  Ochr.substEnv 100 (.sealed .zero) r true

#guard refdSet refsBack == [0]
#guard isOk writeBack refsBack 100000 &&
  (outSt writeBack refsBack 100000).env[0]!.binds[0]!.val == .succ (.abs 1) &&
  (refdSet (outSt writeBack refsBack 100000)).contains 1

-- reachable: at recorded states of `ClosingOff`, unknowns named by a refinement and by nothing `Refd` counts
#guard (recorded (block "ClosingOff")).any fun st =>
  st.refs.any fun (σ, v) => (σ :: absOf v st.absTy.size).any fun τ => !(refdSet st).contains τ

/-! ## A world's result names the world's own unknowns, and the checker stores it

A match on a proof outside tail position runs each arm in a world (`enterWorld`/`inWorld`) and returns the arms' type,
read inside the world: at `Ex := Wit(w : Nat, h : Eq(Nat, w, 0))`, `match e { Wit(w, h) => h }` has the type
`Eq(Nat, σ0, 0)` with `σ0` the arm's generic `w`, made in the world and a leftover once it is left; the `let` then stores it
as `q`'s type. So an exited world's unknown IS named again: by the value `inWorld` returns (the same at `closeBlock`, whose
worlds return each arm's value, type and end state).

SINCE D157 (main, merged by lead60) this route is closed: a match on a proof of a non-subsingleton outside tail position is
checked against a GIVEN type and returns it, so `Q` (no given type) is rejected and no arm's unknown escapes through the
match's type (an annotation, evaluated before the match, cannot name it). The guard below is flipped; `closeBlock`'s worlds
still return each arm's value and type. -/

end Ochr.Meaning.Steps.TabInvAtk

open Ochr.Test in
#guard_msgs (drop warning) in
ochr TabEsc {
  inductive Ex : Prop := Wit(w : Nat, h : Eq(Nat, w, 0))
  reject def Q (e : Ex) : Nat := (let q = match e { Wit(w, h) => h, }; let z = 0; z)   -- D157: no given type
}

namespace Ochr.Meaning.Steps.TabInvAtk

#guard (Ochr.Test.runWith (some Prelude) "TabEsc" TabEsc {} (located := false)).allAsExpected
-- D157: rejected before `q` is bound (was: after the match, the world left, `q : Eq(Nat, σ0, 0)`)
#guard !((recorded TabEsc).any fun st =>
  st.env.toList.any fun fr => fr.binds.toList.any fun b => b.hint.name == "q")

end Ochr.Meaning.Steps.TabInvAtk
