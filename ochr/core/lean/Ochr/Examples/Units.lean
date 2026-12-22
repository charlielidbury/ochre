import Ochr.Examples.Nat
import Ochr.Examples.Functions
import Ochr.Examples.CaseSplits
import Ochr.Examples.Universes

/-! # Unit tests of individual rules, run directly on the machine functions

Not part of the tour: these call the checker's functions on hand-built values, for
[Seal] (a sealed program re-runs when a refinement is substituted) and for the owners and
footprint of RULES §4. The programs they need (`AddM`, `TailM`) come from
`Nats`. -/

open Ochr Ochr.Test Ochr.Surface

namespace Ochr.Units

/-- The globals after checking a block (its library first). -/
def globalsOf (b : Block) : List GDef :=
  let p := Ochr.Test.libOf {} 2000000 b ++ b.decls
  (globalsAfter {} (p.filterMap fun d => (resolveProgram p d).toOption)).1

def st (b : Block) (nAbs : Nat) : MState :=
  { globals := globalsOf b, nextAbs := nAbs, absTy := (List.replicate nAbs Value.tNat).toArray }

def ok? {α : Type} : Except String α → Option α
  | .ok a => some a
  | .error _ => none

/-- `N(v, w) := ⌈let c1 : Nat = v; AddM(&c1, w); c1⌉`, what [Close] leaves in `AddM`'s borrowed
place (the final read of `c1` is an observation, `peek`: it copies, D53; the cell has its
declared type, D82). -/
def N (v w : Value) : Value :=
  .sealed (.letIn ⟨"c1"⟩ (.ascribe (.val v) (.val .tNat)) (.seq (.call (.val (.gfn "AddM")) [.borrow (.var 0), .val w] true) (.prim "peek" [.place (.var 0)])))

/-- `B(v)[h] := ⌈let c1 : Nat = v; let r = TailM(&c1); *r := h; c1⌉`, `TailM`'s effect with its hole. -/
def B (v h : Value) : Value :=
  .sealed (.letIn ⟨"c1"⟩ (.ascribe (.val v) (.val .tNat)) (.letIn ⟨"r"⟩ (.call (.val (.gfn "TailM")) [.borrow (.var 0)] true)
    (.seq (.assign (.deref (.var 0)) (.val h)) (.prim "peek" [.place (.var 1)]))))

-- [Seal] (D9): refining σ0 := S σ1 re-runs N(σ0, 0); the inner call closes off, the
-- head call does not, so the S surfaces (deriver-e1 lemma S2)
#guard ok? (runM (do substV (← fuelLeft) (.abs 0) (.succ (.abs 1)) (N (.abs 0) .zero)) (st Nats 2)) == some (.succ (N (.abs 1) .zero))
-- deriver-e1 S1: N(0, 0) ≡ 0
#guard ok? (runM (do substV (← fuelLeft) (.abs 0) .zero (N (.abs 0) .zero)) (st Nats 1)) == some .zero
-- deriver-e1 S0: N(σ, 0) is normal (its own head call is not closed off again: no loop)
#guard ok? (runM (do substV (← fuelLeft) (.abs 5) .zero (N (.abs 0) .zero)) (st Nats 6)) == some (N (.abs 0) .zero)
-- deriver-e2 §3.4: B(S σ1)[τ] ≡ S B(σ1)[τ]
#guard ok? (runM (do substV (← fuelLeft) (.abs 0) (.succ (.abs 1)) (B (.abs 0) (.abs 2))) (st Nats 3)) == some (.succ (B (.abs 1) (.abs 2)))
-- deriver-e2 F3 / D11, changed by D97: a program whose text holds a loan (a hole) is not run, so
-- substituting into `B(σ0)[loan_9]` leaves it sealed; it runs when the hole is filled (next test)
#guard ok? (runM (do substV (← fuelLeft) (.abs 0) .zero (B (.abs 0) (.loan 9))) (st Nats 1)) == some (B .zero (.loan 9))
-- ending the borrow fills the hole by substitution and re-normalises (D11)
#guard ok? (runM (do substV (← fuelLeft) (.loan 9) (.abs 2) (B .zero (.loan 9))) (st Nats 3)) == some (.abs 2)

-- D18: owners(ℓ) is a set. Ω = [a ↦ S loan_5, b ↦ ⌈… loan_5 …⌉, r ↦ borrow_5 0]
def envD18 : Env := #[{ binds := #[{ hint := ⟨"a"⟩, ty := some .tNat, val := .succ (.loan 5) },
                                  { hint := ⟨"b"⟩, ty := some .tNat, val := .sealed (.val (.loan 5)) },
                                  { hint := ⟨"r"⟩, ty := some (.tRef .tNat), val := .borrow 5 .zero }] }]
#guard owners envD18 5 == [.bind 0 0, .bind 0 1]
-- W(*r := 0, *r := 1) observes both owners
#guard footprint envD18 [.assign (.deref (.var 0)) .zero, .assign (.deref (.var 0)) (.succ .zero)] == [.bind 0 0, .bind 0 1]
-- an occurrence inside another borrow's content contributes that borrow's owners
def envChain : Env := #[{ binds := #[{ hint := ⟨"c"⟩, ty := some .tNat, val := .loan 0 }] },
                        { binds := #[{ hint := ⟨"x"⟩, ty := some (.tRef .tNat), val := .borrow 0 (.succ (.loan 1)) },
                                     { hint := ⟨"x'"⟩, ty := some (.tRef .tNat), val := .borrow 1 (.abs 0) }] }]
#guard owners envChain 1 == [.bind 0 0]

end Ochr.Units

/-! ## Blocks that use other blocks

`AttrUser` uses `AttrLib`. Only `AttrLib`'s accepted, non-`reject` declarations are visible
to it; they are checked again in `AttrUser`, ahead of its own declarations. -/

ochr AttrLib {
  def Swap (P : Prop) (Q : Prop) (h : P ∧ Q) : Q ∧ P := match h { Intro(a, b) => ⟨b, a⟩ }
  reject def Hidden : Nat := ()
}

ochr AttrUser uses AttrLib {
  def UseSwap (P : Prop) (Q : Prop) (h : P ∧ Q) : Q ∧ P := Swap(P, Q, h)
  def Alone : Nat := 0
  -- a `reject` declaration of a used block is not visible
  reject def SeesHidden : Nat := Hidden
}

-- a block's report has rows for its own declarations only
open Ochr.Test in
#guard (run "AttrUser" AttrUser).rows.map (·.name) == ["UseSwap", "Alone", "SeesHidden"]

-- one flat namespace: redeclaring a name a used block declares is a clash (the `ochr` command
-- reports it when the block is elaborated), but a `reject` declaration of the used block is
-- not in the namespace
open Ochr.Surface in
#guard (Block.mk "Clashy" [AttrLib] [{ name := "Swap", expectAccept := true }]).clashes ==
  ["Clashy declares Swap, which AttrLib (used by Clashy) already declares; the declarations of a block and the blocks it uses share one namespace"]
open Ochr.Surface in
#guard (Block.mk "NoClash" [AttrLib] [{ name := "Hidden", expectAccept := true }]).clashes == []
open Ochr.Surface in
#guard (Block.mk "Twice" [AttrLib, AttrUser] []).closure.map (·.name) == ["AttrLib", "AttrUser"]

/-! ## Σ's names are fresh ([Def], [Const], [Ind-decl]), and verdicts are positional

The `ochr` command rejects a block that redeclares a name (`Block.clashes`), so these
programs are put together here from separate blocks, as `checkProgram` takes any list. A
definition or an inductive type, or a constructor, named like a declaration before it is
rejected by the checker itself; and each declaration reports its own verdict, so a rejected
`DupX : False` is not reported with the accepted `DupX : Nat` before it (as when verdicts
were looked up by name). -/

ochr DupA {
  def DupX : Nat := 0
  inductive DupTy := DupC
}

ochr DupB {
  reject def DupX : False := refl
}

ochr DupD {
  def DupX : Nat := 1
  def DupTy : Nat := 0
  def DupC : Nat := 0
}

ochr DupE {
  inductive DupX := DupMk
}

ochr DupG {
  inductive DupX3 := DupX
}

ochr DupF {
  reject inductive DupSelf := DupSelf
}

namespace Ochr.Units
open Ochr.Test

/-- The verdicts of `bs`' declarations, checked as one program after the library: name,
accepted, and the start of the rejection's message. -/
def dupVerdicts (bs : List Ochr.Surface.Block) : List (String × Bool × String) :=
  let own := bs.flatMap (·.decls)
  (checkProgram (Prelude.decls ++ own) {} 2000000).drop Prelude.decls.length |>.map
    fun (n, v, _) => (n, v.ok, match v with | .rejected m _ => (m.splitOn ",").headD "" | .accepted => "" | .undecided m => m)

#guard dupVerdicts [DupA, DupB] ==
  [("DupX", true, ""), ("DupTy", true, ""), ("DupX", false, "DupX is already declared")]
#guard dupVerdicts [DupA, DupD] ==
  [("DupX", true, ""), ("DupTy", true, ""),
   ("DupX", false, "DupX is already declared"),
   ("DupTy", false, "DupTy is already declared"),
   ("DupC", false, "DupC is already declared")]
#guard dupVerdicts [DupA, DupE, DupG, DupF] ==
  [("DupX", true, ""), ("DupTy", true, ""),
   ("DupX", false, "DupX is already declared"),
   ("DupX3", false, "DupX3: the constructor name DupX is already used (constructors are resolved by name)"),
   ("DupSelf", false, "DupSelf: the constructor name DupSelf is already used (constructors are resolved by name)")]

end Ochr.Units

/-! ## A comparison keeps nothing but names (D103)

`conv`, `convPi` and `convFn` put back, on every exit, the state they started from, keeping only
the names made inside (the counters, the frozen readings, the new unknowns' types). Before D103 a
comparison kept the η-records its private copy made: comparing `Π(x : E1). match x { MkE1(e) =>
Nat }` with `Π(y : E1). Nat`, over `E1 := MkE1(e : Empty)`, refined the generic argument in
place (D93) and left a record naming an unknown of type `Empty`, after which no assignment of
the unknowns is typed (found by the rules trial, `Meaning/Rules/EmptyDomain.lean` on
`rules-trial`). Each comparison below answers `true`, adds its unknowns to the table (names are
never reused, D37) and now leaves no record. -/

namespace Ochr.Units

#guard_msgs (drop warning) in
ochr CompareEmpty uses Nats {
  inductive Empty : Type
  inductive E1 : Type := MkE1(e : Empty)
  def F (x : Empty) : Nat := Z
  def G (y : Empty) : Nat := Z
  def P2 : Type := Π(x : E1). (match x { MkE1(e) => Nat })
  def Q2 : Type := Π(y : E1). Nat
  def F3 (x : E1) (n : (match x { MkE1(e) => Nat })) : Nat := Z
  def G3 (y : E1) (m : (match y { MkE1(e) => Nat })) : Nat := Z
  def TAt (n : Nat) : Nat := ?
}

/-- The checker's state at the hole of `TAt`, after the block's declarations. -/
def cmpSt : MState :=
  let r := runWith (some Prelude) "CompareEmpty" CompareEmpty { recordStates := true } (located := true)
  match r.rows.find? (·.name == "TAt") with
  | some row => (row.trace.toList.filterMap fun
      | .state _ false _ st => some st | _ => none).getLast?.getD default
  | none => default

def cmpVal (n : String) : Value := ((cmpSt.globals.find? (·.name == n)).map (·.val)).getD .unit

/-- A comparison from `cmpSt`: its answer, how many unknowns it added, and how many records
(η and generalisation) it left. -/
def cmpLeaves (x : M Bool) : Option (Bool × Nat × Nat) :=
  match (runMachine x cmpSt 1000000).1 with
  | .ok b st' => some (b, st'.absTy.size - cmpSt.absTy.size,
      (st'.etaRefs.length - cmpSt.etaRefs.length) + (st'.neutrals.length - cmpSt.neutrals.length))
  | _ => none

#guard cmpSt.absTy.size == 1
#guard cmpLeaves (conv 100000 (.gfn "F") (.gfn "G")) == some (true, 1, 0)
-- before D103: `some (true, 2, 1)` and `some (true, 3, 1)`, a record naming the unknown of `Empty`
#guard cmpLeaves (conv 100000 (cmpVal "P2") (cmpVal "Q2")) == some (true, 2, 0)
#guard cmpLeaves (conv 100000 (.gfn "F3") (.gfn "G3")) == some (true, 3, 0)

end Ochr.Units

/-! ## The call-deferral flag is consumed when an evaluation starts (D130)

An untyped `let` of a call sets `deferCallTy`, so that the call records its callee's type and
arguments (`callTyLater`) and the binding's type is computed only if it is read. `evalAt` reads the
flag into the state the evaluation starts from (`deferHere`, which `evalCall` reads) and clears it,
as it does the other one-shot flags, and clears the record. Before D130 only `evalCall` cleared the
flag, so a flag left set was read by the next call the run made, whichever it was:
`let y = (Z; Add(x, 0)); y` from a state with the flag set bound `y` with no type. No run of a
program leaves the flag set; these runs start from a state that has it set. -/

namespace Ochr.Units

/-- An untyped run of `t` from the state after `Nats`, with `x ↦ 0 : Nat` bound and the type wanted
(as at a `let`'s right-hand side), the deferral flag and a stale record set as `stale` says: the
type it gives, and whether the flag and the record are set after it. -/
def deferRun (t : Term) (stale : Bool) : Option (Option Value × Bool × Bool) :=
  let fr : Frame := { binds := #[{ hint := ⟨"x"⟩, ty := some .tNat, val := .zero, decl := .other }] }
  let rec0 : Option (Value × List Value) := if stale then some (.tUnit, []) else none
  let s0 : MState := { st Nats 0 with env := #[fr], wantTy := true, deferCallTy := stale, callTyLater := rec0 }
  match (runMachine (Ochr.eval 1000 false t) s0 1000000).1 with
  | .ok (_, T) s => some (T, s.deferCallTy, s.callTyLater.isSome)
  | _ => none

/-- `Add(x, 0)`. -/
def addX : Term := .call (.const "Add") [.place (.var 0), .zero] false

-- a run consumes the flag; one with no call leaves no record (before D130 it left both set,
-- `some (some Nat, true, true)`)
#guard deferRun .zero true == some (some .tNat, false, false)
-- a call whose evaluation starts with the flag set is the deferred call: it gives no type and leaves
-- its record, for its `let` to read
#guard deferRun addX true == some (none, false, true)
-- the binding of `let y = (Z; Add(x, 0)); y` has its type (before D130 the call in the `;`'s tail read
-- the flag and deferred its type, and the `let`, not bound to a call, read no record: `y` was bound
-- with no type, and the run gave none though its type was wanted, `some (none, false, false)`)
#guard deferRun (.letIn ⟨"y"⟩ (.seq .zero addX) (.place (.var 0))) true == some (some .tNat, false, false)
-- a `let`'s tail never reads a flag its right-hand side's evaluation could have left: `let y = Z;
-- Add(y, 0)` from a state with the flag set (before D130 this held because the `let` cleared the flag
-- after its right-hand side; since D130 because the `let`'s own evaluation consumed it on entry)
#guard deferRun (.letIn ⟨"y"⟩ .zero addX) true == some (some .tNat, false, false)
-- a `let` of a call still defers its type to the binding, which gives it when read
#guard deferRun (.letIn ⟨"y"⟩ addX (.place (.var 0))) false == some (some .tNat, false, false)
#guard deferRun (.letIn ⟨"y"⟩ addX (.place (.var 0))) true == some (some .tNat, false, false)

end Ochr.Units

/-! ## A deferred call's head type is tested when the type is recorded (D134)

An untyped run computes a call's type, when wanted, with `declCallType`, which rejects a head type
that is not a function type written as one and a wrong arity. A `let` bound to the call defers the
type (D82, `callTyLater`), and that path recorded the head type untested, so the same call was
rejected outside a `let` and went on inside one with a record nobody could use. Since D134 both
paths make the one test (`callPi`). No surface program reaches the difference (the hunt: a parameter
refined by a split, a function behind a type function's result, a sealed function, an unknown at a
stuck type-function type, each called inside and outside a `let`, at the generic call, an instance
and a generic caller, all accepted alike), so it is pinned on a state: `f` holds `Add` but is stored
at a type that is not its own (the proof lane's `KindCE.stG`). -/

namespace Ochr.Units

/-- An untyped call `f(0, 0)` from the state after `Nats`, `f ↦ Add` stored at `T`, its type wanted,
deferred (as a `let` starts it) or not: its error, or its value, type and record. -/
def callKind (T : Value) (defer : Bool) : Except String (Value × Option Value × Option (Value × List Value)) :=
  let fr : Frame := { binds := #[{ hint := ⟨"f"⟩, ty := some T, val := .gfn "Add", decl := .other }] }
  let s0 : MState := { st Nats 0 with env := #[fr], wantTy := true, deferCallTy := defer }
  runM (do
    let (v, T') ← Ochr.eval 1000 false (.call (.place (.var 0)) [.zero, .zero] false)
    pure (v, T', (← get).callTyLater)) s0

/-- The error's message starts with `pre`. -/
def failsWith {α : Type} (r : Except String α) (pre : String) : Bool :=
  match r with
  | .error m => pre.isPrefixOf m
  | .ok _ => false

-- a head stored at `Nat`: rejected on both paths (before D134 the deferred one returned `0` with
-- no type and the record `(Nat, [0, 0])`)
#guard failsWith (callKind .tNat false) "not a function type: Nat"
#guard failsWith (callKind .tNat true) "not a function type: Nat"
-- a head stored at a function type of one parameter, called with two: rejected on both paths
#guard failsWith (callKind (.tPi [] (.pi [⟨"m"⟩] [.nat] .nat) []) false) "arity: 1 parameters, 2 arguments"
#guard failsWith (callKind (.tPi [] (.pi [⟨"m"⟩] [.nat] .nat) []) true) "arity: 1 parameters, 2 arguments"
-- at its own type, the deferred path records it, and the binding's type is computed when read
#guard match callKind (.tPi [] (.pi [⟨"x"⟩, ⟨"y"⟩] [.nat, .nat] .nat) []) true with
  | .ok (_, none, some (.tPi .., [.zero, .zero])) => true
  | _ => false

end Ochr.Units

/-! ## A function's own-name slot holds it only when it has `by` (D78, D148)

The first binding of a body's frame after the captures is the function's own-name slot. Since D148
it holds the function itself, at its Π-type, with a fresh mark (`Binding.recUid`, its [Rec]
entry's), only for a function that declares `by`: its body calls it, and [Rec] recognises the calls
by the mark. For every other function, a top-level definition without `by` or a local function,
the slot holds `()` at `Unit`, unnamed and unmarked, in the check of the body (`checkFix`) and at
every call (`runBodyCore`): its name is not in scope in its body (D31), and the consistency proof's
model has nothing there for the function itself. (D136's amendment had marked every function's
slot, holding the function; the proof's relation now finds a non-recursive function's slot by its
position.) Pinned on the states at each function's hole, and on hand-built core terms that read the
slot, which no checked body can (D31 rejects it in `checkFix`): only a body run without its check
reaches it, a closure or a global made by hand. -/

namespace Ochr.Units

#guard_msgs (drop warning) in
ochr SelfMarks uses Nats {
  -- a top-level definition that does not recurse
  def NR (n : Nat) : Nat := ?
  -- one that does
  def R (n : Nat) : Nat by n := match n { Z => ?, S(m) => R(m), }
  -- a local function (never recursive, D136) inside one that does not recurse, and inside one that does
  def L (n : Nat) : Nat := (fix go (y : Nat) : Nat := ?)(n)
  def RL (n : Nat) : Nat by n := match n { Z => (fix go (y : Nat) : Nat := ?)(n), S(m) => RL(m), }
}

/-- At each recorded state of `name`'s own code (`Config.recordStates`, located; its body, the
hole included): the own-name slot of the top frame (its first binding that is not a capture), as
its name, value, type and mark, and the marks of the [Rec] stack's entries. -/
def selfMarks (name : String) : List ((String × Value × Option Value × Option Nat) × List Nat) :=
  let r := runWith (some Prelude) "SelfMarks" SelfMarks { recordStates := true } (located := true)
  match r.rows.find? (·.name == name) with
  | some row => row.trace.toList.filterMap fun
      | .state _ false _ st => (st.env.back!.binds.find? (!·.cap)).map fun b =>
          ((b.hint.name, b.val, b.ty, b.recUid), st.recStack.map (·.uid))
      | _ => none
  | none => []

/-- The slot of a function without `by`: `()` at `Unit`, unnamed, unmarked. -/
def unitSlot : String × Value × Option Value × Option Nat → Bool
  | ("_", .unit, some .tUnit, none) => true
  | _ => false

-- the hole of a non-recursive global's body: its slot is `()`, and the [Rec] stack is empty (before
-- D148 it held the global, marked)
#guard !(selfMarks "NR").isEmpty && (selfMarks "NR").all fun (b, rs) => unitSlot b && rs.isEmpty
-- a recursive global: its slot holds it, at its Π-type, and its mark is its [Rec] entry's, the
-- only one on the stack
#guard !(selfMarks "R").isEmpty && (selfMarks "R").all fun
  | (("R", .gfn "R", some (.tPi ..), some m), rs) => rs == [m]
  | _ => false
-- a local function's slot is `()` too, and it has no [Rec] entry; inside a recursive global, the
-- stack holds the global's entry only
#guard !(selfMarks "L").isEmpty && (selfMarks "L").all fun (b, rs) => unitSlot b && rs.isEmpty
#guard (selfMarks "RL").any (fun (b, rs) => unitSlot b && rs.length == 1)

/-- A body made by hand that reads its own-name slot (`.var 1`, after the parameter `x`), with or
without `by`. -/
def readSelf (dec : Option Nat) : Term := .fix ⟨"g"⟩ [⟨"x"⟩] [.nat] .nat dec (.place (.var 1))

/-- The untyped call `f(0)` from the state after `Nats` with the global `G` made by hand from
`readSelf dec`: its value or its error. -/
def callSelf (f : Term) (dec : Option Nat) : String :=
  let G : GDef := { name := "G", ty := .tPi [] (.pi [⟨"x"⟩] [.nat] .nat) [], fn? := some (readSelf dec), val := .gfn "G" }
  match runM (do pure (← Ochr.eval 1000 false (.call f [.zero] false) none).1)
      { st Nats 0 with globals := globalsOf Nats ++ [G] } with
  | .ok v => s!"{v}"
  | .error m => m

-- a closure without `by` reads `()` in its slot (before D148: the closure itself)
#guard callSelf (.val (.clo [] (readSelf none) [])) none == "()"
-- a global without `by` likewise (before D148: `G`)
#guard callSelf (.const "G") none == "()"
-- a global with `by`: its slot holds it
#guard callSelf (.const "G") (some 0) == "G"

end Ochr.Units

/-! ## A definition without `by` enters Σ after its check (D147)

A constant is added to the globals after its body is checked; a function definition was added
before, with or without `by`. So during the check of a non-recursive `f`, `f ∈ Σ`, and the core term
`f(a)` ran `f`'s unchecked body in place. No source program reaches it (D31 takes `f` out of scope
in its body, D118 rejects a written name not in Σ, D55's pass rejects the embedded global), but the
consistency proof speaks of every core term at every state the check reaches. Since D147 only a
definition with `by` is in Σ during its own check (its body calls it); one without `by` is added
once its check succeeds, as a constant is. Pinned on the states the check of each body records
(`Config.recordStates`, located): there, the call `NR(0)` of the non-recursive `NR` names no global
(before D147 it ran `NR`'s body and gave `1`), while the recursive `R` is in Σ and `R(0)` closes off
(D135). After its check `NR` is in Σ and runs. -/

namespace Ochr.Units

#guard_msgs (drop warning) in
ochr InSigma uses Nats {
  def NR (n : Nat) : Nat := S(n)
  def R (n : Nat) : Nat by n := match n { Z => 0, S(m) => S(R(m)), }
  def NRRuns : Eq(Nat, NR(0), 1) := refl
}

/-- At each state recorded in `name`'s own code (`Config.recordStates`, located): whether `name` is
in Σ there, and what the untyped core call `name(0)` gives from that state (its value or its
error). -/
def inSigma (name : String) : List (Bool × String) :=
  let r := runWith (some Prelude) "InSigma" InSigma { recordStates := true } (located := true)
  match r.rows.find? (·.name == name) with
  | some row => row.trace.toList.filterMap fun
      | .state _ false _ st => some (st.globals.any (·.name == name),
          match runM (do pure (← Ochr.eval 1000 false (.call (.const name) [.zero] false) none).1) st with
          | .ok v => s!"{v}"
          | .error m => m)
      | _ => none
  | none => []

-- inside the check of the non-recursive `NR`: not in Σ, and `NR(0)` is an unknown name
#guard !(inSigma "NR").isEmpty && (inSigma "NR").all (· == (false, "unknown constant NR"))
-- inside the check of the recursive `R`: in Σ, and `R(0)` closes off (D135)
#guard !(inSigma "R").isEmpty && (inSigma "R").all (· == (true, "⌈R(0)⌉"))

end Ochr.Units

/-! ## A match has exactly one arm per constructor, checked by the core (D146)

The core pairs a match's arms with its declaration's constructors by position: arm `i` is
constructor `i`'s (an arm's hint is a name for printing, which equality ignores). The surface
resolver orders the arms and rejects a missing or an extra one, so no source program has the wrong
number; but the core took it on trust: at an unknown scrutinee a constructor with no arm got no
world, a known constructor read `arms[c]`, so a missing middle arm made it run the next
constructor's arm, and a match on a proof checked the arms it had. Since D146 every place that
pairs arms with constructors takes them from `ctorArms`, which rejects the match unless there is
exactly one arm per constructor. Pinned on hand-built definitions (the whole match, its last arm
dropped, its middle arm dropped, an arm added, no arms) at an unknown scrutinee at the end of a
body, under a `let`, at a known constructor (the middle one and the last one), on a proof at the
end and under a `let`, and on an untyped call of a global made by hand. Before D146 every
malformed match below was accepted, except at the known last constructor with an arm dropped
("[Match] no arm for constructor 2"), and the untyped call `G(TB)` with the middle arm dropped
gave `2`, the last arm's value. -/

namespace Ochr.Units

#guard_msgs (drop warning) in
ochr ArmCount uses Nats {
  inductive Tri := TA | TB | TC
  inductive Tp : Prop := PA | PB | PC
}

/-- The state after `ArmCount` (a function: a closed definition here would be evaluated when every
executable that imports the examples starts). -/
def stArm (_ : Unit) : MState :=
  let p := Ochr.Test.libOf {} 2000000 ArmCount ++ ArmCount.decls
  let (g, i) := globalsAfter {} (p.filterMap fun d => (resolveProgram p d).toOption)
  { globals := g, inds := i }

def numT : Nat → Term
  | 0 => .zero
  | n + 1 => .succ (numT n)
def reflT : Term := .ctor "True" 0 ⟨"I"⟩ [] []
def triArms : List (Hint × Term) := [(⟨"TA"⟩, numT 0), (⟨"TB"⟩, numT 1), (⟨"TC"⟩, numT 2)]
def tpArms : List (Hint × Term) := [(⟨"PA"⟩, reflT), (⟨"PB"⟩, reflT), (⟨"PC"⟩, reflT)]
/-- The whole match's arms, its last arm dropped, its middle arm dropped, an arm added. -/
def malformed (as : List (Hint × Term)) : List (List (Hint × Term)) :=
  [as.take 2, as.take 1 ++ as.drop 2, as ++ as.drop 2]

/-- The verdict of a definition made by hand, checked after `ArmCount`. -/
def armVerdict (d : Def) : String :=
  match runM (checkDef d) (stArm ()) with
  | .ok () => "accepted"
  | .error m => m

-- at an unknown scrutinee at the end of a body; under a `let`; at a known constructor (`TB`, `TC`);
-- on a proof at the end and under a `let`
def atEnd (as : List (Hint × Term)) : Def :=
  { name := "X", hs := [⟨"t"⟩], doms := [.tind "Tri" []], cod := .nat, body := .matchInd (.var 0) "Tri" as }
def underLet (as : List (Hint × Term)) : Def :=
  { name := "X", hs := [⟨"t"⟩], doms := [.tind "Tri" []], cod := .nat,
    body := .letIn ⟨"r"⟩ (.matchInd (.var 0) "Tri" as) (.place (.var 0)) }
def atKnown (c : Nat) (as : List (Hint × Term)) : Def :=
  { name := "X", hs := [], doms := [], cod := .nat,
    body := .letIn ⟨"t"⟩ (.ctor "Tri" c ⟨"T"⟩ [] []) (.matchInd (.var 0) "Tri" as) }
def onProof (as : List (Hint × Term)) : Def :=
  { name := "X", hs := [⟨"t"⟩], doms := [.tind "Tp" []], cod := .tind "True" [], body := .matchInd (.var 0) "Tp" as }
def onProofLet (as : List (Hint × Term)) : Def :=
  { name := "X", hs := [⟨"t"⟩], doms := [.tind "Tp" []], cod := .tind "True" [],
    body := .letIn ⟨"r"⟩ (.ascribe (.matchInd (.var 0) "Tp" as) (.tind "True" [])) (.place (.var 0)) }

def armMsg (n m : Nat) (d : String) : String :=
  s!"[D146] the match on t has {n} arm{if n == 1 then "" else "s"}, and {d} has {m} constructors: a match has exactly one arm per constructor, in the declaration's order"

-- the whole match is accepted at each place
#guard [atEnd triArms, underLet triArms, atKnown 1 triArms, atKnown 2 triArms, onProof tpArms,
  onProofLet tpArms].all (armVerdict · == "accepted")
-- each malformed one is rejected, by D146
#guard (malformed triArms).all fun as => [atEnd as, underLet as, atKnown 1 as, atKnown 2 as].all fun d =>
  armVerdict d == armMsg as.length 3 "Tri"
#guard (malformed tpArms).all fun as => [onProof as, onProofLet as].all fun d =>
  armVerdict d == armMsg as.length 3 "Tp"
-- no arms: rejected by the rule for a match with no arms at the end of a body, by D146 elsewhere
#guard armVerdict (atEnd []) == "a match with no arms on t : Tri, which has constructors"
#guard armVerdict (onProof []) == "a match with no arms on t : Tp, which has constructors"
#guard [underLet [], atKnown 1 [], onProofLet []].all fun d => (armVerdict d).startsWith "[D146] the match on t has 0 arms"

/-- An untyped run: the call `G(C)` of a global made by hand whose body is a match with the arms
`as`, `C` the constructor `c` of `Tri`. -/
def callArms (c : Nat) (as : List (Hint × Term)) : String :=
  let fx : Term := .fix ⟨"G"⟩ [⟨"t"⟩] [.tind "Tri" []] .nat none (.matchInd (.var 0) "Tri" as)
  let G : GDef := { name := "G", ty := .tPi [] (.pi [⟨"t"⟩] [.tind "Tri" []] .nat) [], fn? := some fx, val := .gfn "G" }
  match runM (do pure (← Ochr.eval 1000 false (.call (.const "G") [.ctor "Tri" c ⟨"T"⟩ [] []] false) none).1)
      (let s := stArm (); { s with globals := s.globals ++ [G] } : MState) with
  | .ok v => s!"{v}"
  | .error m => m

#guard callArms 1 triArms == "1" && callArms 2 triArms == "2"
-- before D146 `G(TB)` with the middle arm dropped gave `2`, the last arm's
#guard (malformed triArms ++ [[]]).all fun as => [1, 2].all fun c => callArms c as == armMsg as.length 3 "Tri"

end Ochr.Units

/-! ## The kernel computes a place's update and its path's first live loan

`Value.updAt` (every write) and `firstLiveLoanOnPath` (every access) were defined by well-founded
recursion, through which the kernel cannot compute, so no fact about a concrete program's check
that touches a place could be proved by computation (the proof lane: `checkInd` of `Pair` and `And`
stopped there). Both are structural now: on the path, the marks a step meets peeled by a helper
structural on the value. These are checked by the kernel (`rfl`); each fails against the
well-founded definitions. The first live loan of a path that meets a loan or a mark still asks
`liveLoan`, whose `findBorrow` walks Ω with `allPos`, a `for` over a range, which Lean defines by
well-founded recursion too. -/

namespace Ochr.Units

example : Value.updAt (fun _ => .zero) [Step.proj 0] (.succ (.succ .zero)) = some (.succ .zero) := rfl
example : Value.updAt (fun _ => .zero) [Step.proj 0] (.gloan 3 (.succ (.succ .zero))) =
    some (.gloan 3 (.succ .zero)) := rfl
example : firstLiveLoanOnPath #[] (.succ (.succ .zero)) [Step.proj 0] = none := rfl
example : firstLiveLoanOnPath #[] (.ind "Box" 0 ⟨"MkBox"⟩ [] [.zero]) [Step.proj 0] = none := rfl
example : firstLiveLoanOnPath #[] (.sealed .zero) [Step.proj 0] = none := rfl

end Ochr.Units

/-! ## A call has one argument per parameter, and a function's binder lists one length (D151)

The resolver writes a call with as many arguments as its function has parameters, and a function
or function type with one name per parameter type; the core took both on trust. A typed call, and
an untyped one that wanted the call's type, checked the count (`callType`, D134), but an untyped
run that did not want it ran the body with the arguments it had: `T3()` read the frame's earlier
binding (the own-name slot, `()`), and `T3(TA, TA)` dropped the extra one. The names and the types
were zipped, so a frame bound the shorter list: `(fix _ (y) [Nat, Nat] : Nat := y)(1, 2)` was
accepted, and two Π-types that differ only in the domain the names leave out were convertible
(`Eq(Type, Π(y)[Nat, Unit]. Nat, Π(y)[Nat, Nat]. Nat)` by `refl`). Since D151 the count is checked
where a body's frame binds its parameters (`runBodyCore`), and the lengths wherever the two lists
are read together (`telescope` and `sortOf`, which walk them in step, `bindersDiffer`). Pinned on hand-built terms: the
guards on malformed terms below fail against the checker before D151, the controls hold. -/

namespace Ochr.Units

#guard_msgs (drop warning) in
ochr CallShape uses Nats {
  inductive Tri := TA | TB | TC
  def T3 (t : Tri) : Nat := match t { TA => 0, TB => 1, TC => 2, }
}

/-- The state after `CallShape` (a function, as `stArm`). -/
def stShape (_ : Unit) : MState :=
  let p := Ochr.Test.libOf {} 2000000 CallShape ++ CallShape.decls
  let (g, i) := globalsAfter {} (p.filterMap fun d => (resolveProgram p d).toOption)
  { globals := g, inds := i }

/-- The verdict of a definition made by hand, checked after `CallShape`. -/
def shapeVerdict (d : Def) : String :=
  match runM (checkDef d) (stShape ()) with
  | .ok () => "accepted"
  | .error m => m

/-- An untyped run: `body` as the body of a global `G (t : Nat) : Nat` made by hand, called `G(0)`;
the call `T3(…)` in it does not want its type. -/
def runShape (body : Term) : String :=
  let fx : Term := .fix ⟨"G"⟩ [⟨"t"⟩] [.nat] .nat none body
  let G : GDef := { name := "G", ty := .tPi [] (.pi [⟨"t"⟩] [.nat] .nat) [], fn? := some fx, val := .gfn "G" }
  match runM (do pure (← Ochr.eval 1000 false (.call (.const "G") [.zero] false) none).1)
      (let s := stShape (); { s with globals := s.globals ++ [G] } : MState) with
  | .ok v => s!"{v}"
  | .error m => m

def shTA : Term := .ctor "Tri" 0 ⟨"TA"⟩ [] []
def shTB : Term := .ctor "Tri" 1 ⟨"TB"⟩ [] []
/-- `fix _ (hs) [ds] : Nat := body` -/
def shLam (hs : List String) (ds : List Term) (body : Term) : Term := .fix ⟨"_"⟩ (hs.map (⟨·⟩)) ds .nat none body
def shId : Term := shLam ["y"] [.nat] (.place (.var 0))
def shConst (cod body : Term) : Def := { name := "X", hs := [], doms := [], cod := cod, body := body }
def arityMsg (n m : Nat) : String := s!"arity: {n} parameters, {m} arguments"
def bindersMsg (n m : Nat) : String := s!"[D151] a function's binder lists differ in length: {n} parameter names, {m} parameter types"

-- (a) the count, in an untyped run that does not want the call's type: a global, a closure, an
-- embedded closure (before D151: `()`, `0`, `()`, `1`, `()`)
#guard runShape (.call (.const "T3") [shTB] false) == "1"
#guard runShape (.call (.const "T3") [] false) == arityMsg 1 0
#guard runShape (.call (.const "T3") [shTA, shTA] false) == arityMsg 1 2
#guard runShape (.call shId [numT 1] false) == "1"
#guard runShape (.call shId [] false) == arityMsg 1 0
#guard runShape (.call shId [numT 1, numT 2] false) == arityMsg 1 2
#guard runShape (.call (.val (.clo [] shId [])) [] false) == arityMsg 1 0
-- ... and typed, as before (`callType`)
#guard shapeVerdict (shConst .nat (.call (.const "T3") [] false)) == arityMsg 1 0

-- (b) the binder lists: a closure called, typed and untyped; a definition's own; a Π-type in an
-- equation, written and embedded; a closure in an arm no run reaches (before D151: all accepted,
-- and the untyped run gave `1`)
def shTwo : Term := shLam ["y"] [.nat, .nat] (.place (.var 0))
#guard shapeVerdict (shConst .nat (.call shTwo [numT 1, numT 2] false)) == bindersMsg 1 2
#guard runShape (.call shTwo [numT 1, numT 2] false) == bindersMsg 1 2
#guard runShape (.call (.val (.clo [] shTwo [])) [numT 1, numT 2] false) == bindersMsg 1 2
#guard shapeVerdict { name := "X", hs := [⟨"t"⟩, ⟨"u"⟩], doms := [.nat], cod := .nat, body := .place (.var 0) } ==
  bindersMsg 2 1
def shPiNU : Term := .pi [⟨"y"⟩] [.nat, .unit] .nat
def shPiNN : Term := .pi [⟨"y"⟩] [.nat, .nat] .nat
#guard shapeVerdict (shConst (.eq (.sort 1) shPiNU shPiNN) reflT) == bindersMsg 1 2
#guard shapeVerdict (shConst (.eq (.sort 1) (.val (.tPi [] shPiNU [])) (.val (.tPi [] shPiNN []))) reflT) == bindersMsg 1 2
#guard shapeVerdict (shConst .nat (.letIn ⟨"z"⟩ .zero (.matchNat (.var 0) (numT 0) (.call shTwo [numT 1, numT 2] false)))) ==
  bindersMsg 1 2
-- the same, well formed: called, and the two Π-types not convertible
#guard shapeVerdict (shConst .nat (.call (shLam ["y", "z"] [.nat, .nat] (.place (.var 1))) [numT 1, numT 2] false)) == "accepted"
#guard runShape (.call (shLam ["y", "z"] [.nat, .nat] (.place (.var 1))) [numT 1, numT 2] false) == "1"
#guard shapeVerdict (shConst (.eq (.sort 1) (.pi [⟨"y"⟩, ⟨"z"⟩] [.nat, .unit] .nat) (.pi [⟨"y"⟩, ⟨"z"⟩] [.nat, .nat] .nat)) reflT) ==
  "the body of X has type ⊤, but the goal is Eq(Type, Π(y : Nat) (z : Unit). Nat, Π(y : Nat) (z : Nat). Nat)"

end Ochr.Units

/-! ## A field of a proof is read only where `.i` could read it (D153)

A proof is `⋆`, which says nothing about its constructor, and every field step of `⋆` was `⋆`, at
the declared type of the field the place names: so a hand-built field place naming another
constructor's field proved anything that field's type says. With `E : Prop := A | B(k : False)`,
the core term `def Bad : False := (let t = A; t.k)`, `t.k` naming `B`'s field, was accepted: an
accepted definition of `False` in the core, which the surface cannot write (a pattern variable
stays in its arm, `.i` is a match), found by D146's hunt. Since D153 a field place on a proof is
read only where the positional `.i` could be: a proposition with one constructor, and a proof
field (`proofField`, sharing `projMatch`'s test `fieldRead?`), where its type is read
(`placeType?`) and where its value is (`content`); and the arm of a match on a proof binds as a
local every field of its constructor that test rejects (`bindDataFields`, D154, below), so the
checker writes no field place a read rejects. Pinned through `checkDefs` after the library: the
four forms of the fault are rejected (each was accepted before D153), and the reads the surface
writes stay accepted. -/

namespace Ochr.Units

#guard_msgs (drop warning) in
ochr ProofFields uses Nats {
  inductive E : Prop := A | B(k : False)
  inductive E2 : Prop := U1(h : True) | U2(k : False)
  inductive Ex : Prop := W1(n : Nat) | W2(m : Nat)
  inductive Or2 (P : Prop) (Q : Prop) : Prop := Inl(h : P) | Inr(k : Q)
}

/-- The library and `ProofFields`, as items (a function, as `stArm`). -/
def pfLib (_ : Unit) : List Item :=
  let p := Ochr.Test.libOf {} 2000000 ProofFields ++ ProofFields.decls
  p.filterMap fun d => (resolveProgram p d).toOption

/-- The verdicts of definitions made by hand, checked in order after the library (`checkDefs`). -/
def pfVerdicts (ds : List Def) : List String :=
  let lib := pfLib ()
  ((checkDefs {} (lib ++ ds.map .defn)).drop lib.length).map fun (_, v, _) =>
    match v with | .accepted => "accepted" | .rejected m _ => m | .undecided m => s!"undecided: {m}"

def pfField (t : String) (c i : Nat) (n : String) (p : Place) : Term := .place (.field ⟨t, c, i, n⟩ p)
def pfX (doms : List Term) (cod body : Term) : Def := { name := "X", hs := doms.map fun _ => ⟨"t"⟩, doms, cod, body }
def pfConst (n : String) (cod body : Term) : Def := { name := n, hs := [], doms := [], cod, body }
def pfFalse : Term := .tind "False" []
def pfTrue : Term := .tind "True" []
def pfU1 : Term := .ctor "E2" 0 ⟨"U1"⟩ [] [reflT]
def pfMany (pq n : String) : String :=
  s!"{pq}: {n} has 2 constructors, and a field of a proof is read outside a match naming its constructor only in a type with exactly one (D153)"

-- the fault, rejected: no match; a function, then its call; another constructor's arm; data out of a proof
#guard pfVerdicts [pfConst "Bad" pfFalse (.letIn ⟨"t"⟩ (.ctor "E" 0 ⟨"A"⟩ [] []) (pfField "E" 1 0 "k" (.var 0)))] ==
  [pfMany "t.k" "E"]
#guard pfVerdicts [pfX [.tind "E2" []] pfFalse (pfField "E2" 1 0 "k" (.var 0)),
    pfConst "Bad" pfFalse (.call (.const "X") [pfU1] false)] == [pfMany "t.k" "E2", "unknown constant X"]
#guard pfVerdicts [pfX [.tind "E2" []] pfFalse (.matchInd (.var 0) "E2"
    [(⟨"U1"⟩, pfField "E2" 1 0 "k" (.var 0)), (⟨"U2"⟩, pfField "E2" 1 0 "k" (.var 0))]),
    pfConst "Bad" pfFalse (.call (.const "X") [pfU1] false)] == [pfMany "t.k" "E2", "unknown constant X"]
#guard pfVerdicts [pfX [.tind "Ex" []] .nat (pfField "Ex" 1 0 "m" (.var 0))] == [pfMany "t.m" "Ex"]
-- what the surface writes stays accepted: each arm its own fields, a match on the same proof inside
-- an arm, `Or`'s arms, `And`'s fields by name and by `.0`
#guard pfVerdicts [pfX [.tind "E2" []] pfTrue (.matchInd (.var 0) "E2"
    [(⟨"U1"⟩, pfField "E2" 0 0 "h" (.var 0)), (⟨"U2"⟩, .matchInd (.field ⟨"E2", 1, 0, "k"⟩ (.var 0)) "" [])])] == ["accepted"]
#guard pfVerdicts [pfX [.tind "E2" []] pfTrue (.matchInd (.var 0) "E2"
    [(⟨"U1"⟩, .matchInd (.var 0) "E2" [(⟨"U1"⟩, pfField "E2" 0 0 "h" (.var 0)),
      (⟨"U2"⟩, .matchInd (.field ⟨"E2", 1, 0, "k"⟩ (.var 0)) "" [])]), (⟨"U2"⟩, reflT)])] == ["accepted"]
#guard pfVerdicts [pfX [.tind "Or2" [pfTrue, pfTrue]] pfTrue (.matchInd (.var 0) "Or2"
    [(⟨"Inl"⟩, pfField "Or2" 0 0 "h" (.var 0)), (⟨"Inr"⟩, pfField "Or2" 1 0 "k" (.var 0))])] == ["accepted"]
#guard pfVerdicts [pfX [.tind "And" [pfTrue, pfTrue]] pfTrue (pfField "And" 0 0 "l" (.var 0))] == ["accepted"]
#guard pfVerdicts [pfX [.tind "And" [pfTrue, pfTrue]] pfTrue (.place (.proj 1 (.var 0)))] == ["accepted"]

end Ochr.Units

/-! ## In a match on a proof, a field is a local of the arm only where it is not read as a place (D154)

D153 bound every field of the arm's constructor as a local, so that the checker never writes a
field place a read rejects. But a proof field of a proposition with one constructor (`And`'s `l`)
is a place read anywhere, and binding it made the typed check run a rewritten arm (the fields
let-bound) where a run and the consistency proof's model run the arm written, `a` the place `p.l`.
Since D154 `bindDataFields` binds a field exactly where `fieldRead?` rejects reading it as a place
(a data field of a proof; any field of a proposition with several constructors), and every field
of a dependent constructor (D49 (3)). Pinned on the states the check records on entry to the arm's
term: at `And` the arm checked is the arm written (the frame binds no local, and the one term at
`a`'s range is the place `p.l`); at a proposition with two constructors the arm's proof field is a
local, `⋆` (the term at `a`'s range is also the rebuilt arm's local, `relocate`). A write to `And`'s
field in its arm is rejected, as before D153 (a proof has no field to write); in an arm of a
two-constructor proposition it writes the local, as since D153. Against the checker before D154
(86dde9a90) `AndWrite` is accepted and the first two guards below fail (the frame binds `l` and
`r`, and `a`'s range also locates the local); the last holds on both. -/

namespace Ochr.Units

#guard_msgs (drop warning) in
ochr ArmFields {
  inductive Or2 (P : Prop) (Q : Prop) : Prop := Inl(h : P) | Inr(k : Q)
  def AndArm (P : Prop) (Q : Prop) (p : And(P, Q)) : P := match p { Intro(a, b) => a }
  def OrArm (P : Prop) (p : Or2(P, P)) : P := match p { Inl(a) => a, Inr(b) => b }
  reject def AndWrite (P : Prop) (Q : Prop) (p : And(P, Q)) (q : P) : P := match p { Intro(a, b) => (a := q; a) }
  def OrWrite (p : Or2(True, True)) : True := match p { Inl(a) => (a := I; a), Inr(b) => b }
}

#guard (run "ArmFields" ArmFields).rejectedWith [("AndWrite", "no such place p.l: its path does not exist in ⋆")]

/-- The source ranges of a declaration's body, a match, and of its arms' terms. -/
def armLocs (n : String) : Option (Loc × List Loc) := do
  let d ← ArmFields.decls.find? (·.name == n)
  let l ← d.body.loc?
  let .matchGen _ arms := d.body.unloc | none
  pure (l, ← arms.mapM (·.2.2.loc?))

/-- The check of `ArmFields`, recording the state at each located term (a function, so that no
executable importing this module runs it when it starts). -/
def armReport (_ : Unit) : Report :=
  runWith (some Prelude) "ArmFields" ArmFields { recordStates := true } (located := true)

/-- The states recorded on entry to the located term at `l` in the check of `n`. -/
def statesAt (r : Report) (n : String) (l : Loc) : List MState :=
  match r.rows.find? (·.name == n) with
  | some row => row.trace.toList.filterMap fun
      | .state l' false _ st => if l' == l then some st else none
      | _ => none
  | none => []

/-- The terms the editor's table locates at `l` in the state `st`: the term written there, and a
rebuilt copy of it (`relocate`). -/
def termsAt (st : MState) (l : Loc) : List Term :=
  st.locs.keep.toList.filter fun t => st.locs.table.get? (termAddr t) == some l

/-- The names of the innermost frame's bindings. -/
def topNames (st : MState) : List String :=
  ((st.env.back?.map (·.binds)).getD #[]).toList.map fun (b : Binding) => b.hint.name

-- `And`: the arm checked is the arm written: no local for `a`, the term at `a` is the place `p.l`
#guard match armLocs "AndArm" with
  | some (lm, [la]) =>
    let r := armReport ()
    let atM := statesAt r "AndArm" lm
    let atA := statesAt r "AndArm" la
    atM.length == 1 && !atA.isEmpty && atA.all fun st =>
      topNames st == topNames atM.head! &&
      match termsAt st la with
      | [.place (.field g (.var 0))] => g.ty == "And" && g.ctor == 0 && g.idx == 0
      | _ => false
  | _ => false

-- a proposition with two constructors: each arm's proof field is a local holding `⋆`
#guard match armLocs "OrArm" with
  | some (lm, [la, lb]) =>
    let r := armReport ()
    let atM := statesAt r "OrArm" lm
    let bound (l : Loc) (f : String) := (statesAt r "OrArm" l) matches _ :: _ &&
      (statesAt r "OrArm" l).all fun st =>
        topNames st == topNames atM.head! ++ [f] &&
        (st.env.back?.bind (·.binds.back?)).any (·.val == .proof) &&
        (termsAt st l).contains (.place (.var 0))
    atM.length == 1 && bound la "h" && bound lb "k"
  | _ => false

end Ochr.Units

/-! ## A dependent constructor's fields are locals of the arm only when it has a data field (D155)

D154 bound every field of a dependent constructor in an arm of a match on a proof (D49 (3): a later
field's type may read an earlier one), so at a dependent subsingleton all of whose fields are proofs
(`DS3 := MkDS3(p : True, q : Eq(True, p, p))`, the proof lane's `PMRes`, docs/31 D323) the typed
check ran a rewritten arm where a run and the consistency proof's model run the arm written. Since
D155 such a constructor's fields stay places, as `And`'s do, and a later field's type is computed
from the earlier fields of the proof `⋆`, each `⋆` (`depFieldType`), as the locals held them. A
dependent constructor with a data field, and a proposition with several constructors, still bind
them. Pinned on the states the check records on entry to the arms' terms: at `DS3` the frame binds
no local and the term at `q`'s range is the place `d.q`; at `DOr` (two constructors) and `DD` (a
data field) the arms bind their fields. A write to `DS3`'s field in its arm is rejected, as at `And`
(D154). Against the checker before D155 (df315969f) `WrP` is accepted (its pin fails) and the
`DS3` guard fails (the frame binds `p` and `q`); the `DOr`/`DD` guard holds on both. -/

namespace Ochr.Units

#guard_msgs (drop warning) in
ochr DepArms {
  inductive DS3 : Prop := MkDS3(p : True, q : Eq(True, p, p))
  inductive DOr : Prop := L(p : True, q : Eq(True, p, p)) | R(k : False)
  inductive DD : Prop := MkDD(n : Nat, h : Eq(Nat, n, n))
  def UseDS3 (d : DS3) : Nat := match d { MkDS3(p, q) => (let k : Eq(True, p, p) = q; S(Z)) }
  def UseDS3Run : Eq(Nat, UseDS3(MkDS3(I, refl)), 1) := refl
  def UseDS4 (d : DS3) : True := match d { MkDS3(p, q) => q }
  def OrArm (d : DOr) : True := match d { L(p, q) => p, R(k) => match k {} }
  def DdArm (d : DD) : True := match d { MkDD(n, h) => (let e : Eq(Nat, n, n) = h; I) }
  reject def WrP (d : DS3) : True := match d { MkDS3(p, q) => (p := I; p) }
}

#guard (run "DepArms" DepArms).rejectedWith [("WrP", "no such place d.p: its path does not exist in ⋆")]

/-- The source ranges of a declaration's body, a match, and of its arms' terms, in `b`. -/
def armLocsIn (b : Block) (n : String) : Option (Loc × List Loc) := do
  let d ← b.decls.find? (·.name == n)
  let l ← d.body.loc?
  let .matchGen _ arms := d.body.unloc | none
  pure (l, ← arms.mapM (·.2.2.loc?))

/-- The check of `DepArms`, recording the state at each located term (a function, as `armReport`). -/
def depArmReport (_ : Unit) : Report :=
  runWith (some Prelude) "DepArms" DepArms { recordStates := true } (located := true)

/-- On entry to the arm at `l` of `n`'s match at `lm`, the frame binds exactly the match's names and
then `fs`. -/
def armBinds (r : Report) (n : String) (lm l : Loc) (fs : List String) : Bool :=
  let atM := statesAt r n lm
  atM.length == 1 && (statesAt r n l) matches _ :: _ &&
    (statesAt r n l).all fun st => topNames st == topNames atM.head! ++ fs

-- `DS3`: the arm checked is the arm written: no local, the term at `q` is the place `d.q`
#guard match armLocsIn DepArms "UseDS4" with
  | some (lm, [la]) =>
    let r := depArmReport ()
    armBinds r "UseDS4" lm la [] && (statesAt r "UseDS4" la).all fun st =>
      match termsAt st la with
      | [.place (.field g (.var 0))] => g.ty == "DS3" && g.ctor == 0 && g.idx == 1
      | _ => false
  | _ => false

-- two constructors (`DOr`), a data field (`DD`): the arms bind their fields
#guard match armLocsIn DepArms "OrArm", armLocsIn DepArms "DdArm" with
  | some (lo, [l1, l2]), some (ld, [l3]) =>
    let r := depArmReport ()
    armBinds r "OrArm" lo l1 ["p", "q"] && armBinds r "OrArm" lo l2 ["k"] && armBinds r "DdArm" ld l3 ["n", "h"]
  | _, _ => false

end Ochr.Units

/-! ## A value that enters a type or a record holds no loan and no mark (D156)

At the exit of a call that returns a borrow, the borrow is in flight (the checker holds it, not
Ω) and the loan it left in its lender, inside the call's fill (a sealed program), is dead: no
borrow in Ω ends it. No program evaluates a type in that window (a call's arguments are
temporaries in Ω, D115), but nothing in the state kept a type evaluated there from reading the
lender: the access ends only live loans, and `readPlace`'s D111 assertion looks only outside
sealed programs. So the type `Eq(Nat, a, 0)` came back holding the dead `loan_2`, and the
consistency proof's whole-checker fact (every function keeps its values well formed) was false
at that state. Since D156 a value is tested where it ENTERS a type or a record, as an internal
error: in an erased position (every type is evaluated in one) an accessed place's content, every
live loan in it ended (`accessInside`'s exit: a read, a borrow, a capture), and an embedded value
(`evalCore`'s `.val`); in every mode the neutral a match generalises and records
(`generalizeNeutral`, `generalizeFound`). Pinned at the call's exit as the check records it (the
proof lane's `MC1Hole`, `MC1Doors`), one door each: a type reading the lender; an inductive type
at a value parameter; a constructor's written parameter (its returned type); a Π-type capturing
`a`, in its domain and in its codomain; `&a` in a type (sealed into a stuck call's program); an
embedded mark; a stuck match on `a`, generalised; `generalizeNeutral` and `generalizeFound` on
the fill. Against the checker before D156 (f7ed21c6f) every door succeeds, returning a type or
leaving a record that holds the dead loan or the mark, and the guard on every recorded state
fails at the call's exit. In an erased read D156's test runs before D111's assertion and covers
it (a dead loan outside a sealed program is a loan): at a lender holding a bare dead loan the
erased read reported D156 and the runtime read D111. Since D175 the access's test and the
embedded value's run in every position (section D175 below), so the runtime read reports it too,
and the two messages name D175. -/

namespace Ochr.Units

#guard_msgs (drop warning) in
ochr TypeDoors {
  def Pick (n : Nat) (x : &Nat) (y : &Nat) : &Nat := match n { Z => x, S _ => y }
  def G (n : Nat) (x : &Nat) : Nat := match n { Z => 0, S _ => 1 }
  inductive DP (n : Nat) := MkDP(z : Nat)
  def E (n : Nat) (b : Nat) : Unit := (let a = 0; let q = Pick(n, &a, &b); ())
}

/-- The states the check of `TypeDoors` records at its located terms, each with whether it is a
term's exit and the value in flight there (a function, as `armReport`). -/
def doorStates (_ : Unit) : List (Bool × Option (Value × Option Value) × MState) :=
  let r := runWith (some Prelude) "TypeDoors" TypeDoors { recordStates := true } (located := true)
  r.rows.flatMap fun row => row.trace.toList.filterMap fun
    | .state _ ex fl st => some (ex, fl, st)
    | _ => none

/-- The recorded exits with the borrow `borrow_l` in flight. -/
def exitsWith (l : Nat) : List MState :=
  (doorStates ()).filterMap fun
    | (true, some (.borrow l' _, _), st) => if l' == l then some st else none
    | _ => none

/-- The exit of the call `Pick(n, &a, &b)` in `E`: the returned `borrow_2` in flight; `a`
(variable 0) holds the call's fill `⌈…; *r := loan_2; c1⌉`, its hole dead. -/
def doorSt (_ : Unit) : MState := (exitsWith 2).head!

/-- The error a run of `x` from `st` ends with, if it fails. -/
def errAt {α : Type} (x : M α) (st : MState) : Option String :=
  match (runMachine x st 100000).1 with
  | .fail (.error m _) => some m
  | _ => none

/-- The value a run of `x` from `st` returns and the state it ends in, if it succeeds. -/
def okAt {α : Type} (x : M α) (st : MState) : Option (α × MState) :=
  match (runMachine x st 100000).1 with
  | .ok a st' => some (a, st')
  | _ => none

def d156 : String := "(D156: a value that enters a type or a record holds no loan and no mark; please report)"
/-- The access's test and the embedded value's (D156's two tests, in every position since D175,
whose messages they now give). -/
def d156Access (p : String) : String :=
  s!"INTERNAL [Access] {p} holds a loan or a mark whose borrow is not in Ω (D175: every loan and mark a read, a borrow or a capture reaches is live, inside a sealed program too, as D111 asks of a loan outside one; please report)"
def d156Val : String :=
  "INTERNAL [Val] an embedded value holds a loan or a mark (D175: a value an evaluation returns holds none, in every position, D156; please report)"
def d156Split : String := s!"INTERNAL [Split] the neutral at a, generalised and recorded, holds a loan or a mark {d156}"
def d156Found : String := s!"INTERNAL [Split] the neutral found in the goal, generalised and recorded, holds a loan or a mark {d156}"

/-- `a`'s content at the call's exit: the fill. -/
def fillA (_ : Unit) : Value := (doorSt ()).env.back!.binds.back!.val

def eqA (t : Term) : Term := .eq .nat t .zero

-- the state: one exit with `borrow_2` in flight; `a` holds the fill, its `loan_2` dead
#guard (exitsWith 2).length == 1 && (fillA ()) matches .sealed _ && (fillA ()).loans == [2] &&
  !liveLoan (doorSt ()).env 2
-- through a read: a type reading the lender; an inductive type at a value parameter; a
-- constructor's written parameter (evaluated in an erased position, `inStatement`), at a runtime
-- position: its returned type was `DP(⌈…loan_2…⌉)`
#guard errAt (evalType 1000 (eqA (.place (.var 0)))) (doorSt ()) == some (d156Access "a")
#guard errAt (evalType 1000 (.tind "DP" [.place (.var 0)])) (doorSt ()) == some (d156Access "a")
#guard errAt (eval 1000 true (.ctor "DP" 0 ⟨"MkDP"⟩ [.place (.var 0)] [.zero])) (doorSt ()) == some (d156Access "a")
-- through a capture: a Π-type capturing `a` in its domain, in its codomain
#guard errAt (evalType 1000 (.pi [⟨"y"⟩] [eqA (.place (.var 0))] .nat)) (doorSt ()) == some (d156Access "a")
#guard errAt (evalType 1000 (.pi [⟨"y"⟩] [.nat] (eqA (.place (.var 1))))) (doorSt ()) == some (d156Access "a")
-- through a borrow: `&a` in a type, the argument of a stuck call whose program [Close] seals
#guard errAt (evalType 1000 (eqA (.call (.const "G") [.val (.abs 0), .borrow (.var 0)] false))) (doorSt ()) ==
  some (d156Access "a")
-- an embedded value holding a mark
#guard errAt (evalType 1000 (eqA (.val (.gloan 7 .zero)))) (doorSt ()) == some d156Val
-- a record: a stuck match on `a` in a type generalises the fill, and `neutrals` would keep it;
-- `generalizeNeutral` and `generalizeFound` on the fill, in a runtime position too
#guard errAt (evalType 1000 (eqA (.matchNat (.var 0) .zero (.succ .zero)))) (doorSt ()) == some d156Split
#guard errAt (generalizeNeutral 1000 (.var 0) (fillA ())) (doorSt ()) == some d156Split
#guard errAt (generalizeFound 1000 (fillA ()) .tNat) (doorSt ()) == some d156Found
-- an erased read of `a`; since D175 a runtime read too (before, it returned the fill with its dead
-- hole: what an evaluation returns holds no loan and no mark, in every position); a type not
-- reading the lender is evaluated
#guard errAt (eval 1000 true (.place (.var 0))) { doorSt () with erasedDepth := 1 } == some (d156Access "a")
#guard errAt (eval 1000 true (.place (.var 0))) (doorSt ()) == some (d156Access "a")
#guard (okAt (evalType 1000 (eqA .zero)) (doorSt ())).isSome
-- at every recorded state and every variable bound there, the type `Eq(Nat, x_i, 0)` is
-- rejected or holds no loan and no mark, and no record does after it
#guard (doorStates ()).all fun (_, _, st) => (List.range 4).all fun i =>
  match okAt (evalType 1000 (eqA (.place (.var i)))) st with
  | some (T, st') => !T.hasLoanOrMark && !st'.neutrals.any (·.1.hasLoanOrMark)
  | none => true
-- D111 at a lender holding a bare dead loan (`a = loan_0` at an exit with `borrow_0` in flight):
-- an erased read and, since D175, a runtime read meet the access's test first (before D175 the
-- runtime read met D111's assertion: "INTERNAL [Read] a holds a loan whose borrow is not in Ω")
/-- The recorded exits with `borrow_0` in flight where `a` (variable 0) holds `loan_0`. -/
def bareSts (_ : Unit) : List MState := (exitsWith 0).filter fun st =>
  st.env.back!.binds.back!.hint.name == "a" && st.env.back!.binds.back!.val == .loan 0
#guard !(bareSts ()).isEmpty && (bareSts ()).all fun st =>
  errAt (evalType 1000 (eqA (.place (.var 0)))) st == some (d156Access "a") &&
  errAt (eval 1000 true (.place (.var 0))) st == some (d156Access "a")

/-! The access's test reads the content's loan list (`Value.loans`), which does not look at the
declared types a closure or Π-type records for its captures: each is the result of an erased
evaluation, made through the doors above. Guarded on the states the check records in blocks of
closures and Π-types (`Functions`, `RenormPi`, `PiSorts`, and `TypeDoors`): no recorded capture
type, in any value of the state (Ω's contents and stored types, its temporaries and theirs, the
records, the goal, the unknowns' types) or in flight, holds a loan or a mark; and some value
there records a capture (the guard is not vacuous). -/

/-- Some closure or Π-type inside `v` records a capture's declared type holding a loan or a mark. -/
def rdDirty (v : Value) : Bool := v.anyAtom fun
  | .clo _ _ rd | .tPi _ _ rd => rd.any (·.2.hasLoanOrMark)
  | _ => false

/-- Some closure or Π-type inside `v` records a capture. -/
def hasRd (v : Value) : Bool := v.anyAtom fun
  | .clo _ _ (_ :: _) | .tPi _ _ (_ :: _) => true
  | _ => false

/-- Every value a state holds, and the value and type in flight. -/
def heldValues (fl : Option (Value × Option Value)) (st : MState) : List Value :=
  (st.env.toList.flatMap fun f =>
    f.binds.toList.flatMap (fun b => b.val :: b.ty.toList) ++ f.temps.toList ++ f.tempTys.toList.filterMap id) ++
  st.refs.map (·.2) ++ st.etaRefs.map (·.2) ++ st.neutrals.map (·.1) ++ st.goal.toList ++ st.absTy.toList ++
  (fl.map fun (v, T) => v :: T.toList).getD []

/-- Every value held at every state the check of `b` records. -/
def recordedValues (n : String) (b : Block) : List Value :=
  (runWith (some Prelude) n b { recordStates := true } (located := true)).rows.flatMap fun row =>
    row.trace.toList.flatMap fun
      | .state _ _ fl st => heldValues fl st
      | _ => []

/-- The values recorded in the blocks of the guard (a function, as `armReport`). -/
def rdValues (_ : Unit) : List Value :=
  recordedValues "Functions" Functions ++ recordedValues "RenormPi" RenormPi ++
    recordedValues "PiSorts" PiSorts ++ recordedValues "TypeDoors" TypeDoors

#guard (rdValues ()).all (!rdDirty ·) && (rdValues ()).any hasRd

end Ochr.Units


/-! ## A `let` binds its value at a type, in every run (D158)

D82 says every binding, in every run, has its declared type; D158 enforces it where a binding
enters: a `let` (`evalCore`'s and `checkTail`'s) whose value would get neither a stored type nor a
deferred one (D130) is an internal error ("a fault of the checker, please report"). No run of a
checked program reaches it (D157 rejects the one known producer, an unannotated match on a proof of
a non-subsingleton, at its definition); these runs are of a core term the checked run rejects.
`E2`'s body (`ProofMatchGiven`), run unchecked with `h ↦ ⋆ : ExA` bound as a call in place binds
it: before D158 the run bound `q` with no type and failed later, at `q.0`, with the user-facing
"q is not known to be of an inductive type"; now it fails at the `let`. Its annotated form
(`let q : U1 = match …`) runs to its value. -/

namespace Ochr.Units

#guard_msgs (drop warning) in
ochr LetDoor uses Nats {
  inductive U1 : Prop := MkU1(t : True)
  inductive ExA : Prop := W(n : Nat)
}

/-- The state after the library and `LetDoor` (a function, as `stArm`). -/
def stLet (_ : Unit) : MState :=
  let p := Ochr.Test.libOf {} 2000000 LetDoor ++ LetDoor.decls
  let (g, i) := globalsAfter {} (p.filterMap fun d => (resolveProgram p d).toOption)
  { globals := g, inds := i }

/-- `match h { W(n) => MkU1(refl) }`, `h` the variable 0. -/
def letMatch : Term := .matchInd (.var 0) "ExA" [(⟨"W"⟩, .ctor "U1" 0 ⟨"MkU1"⟩ [] [reflT])]

/-- `E2`'s body, `let q = match h {…}; let k = q.0; Z`, or annotated, `let q = (match h {…} : U1); …`. -/
def letBody (ann : Bool) : Term :=
  .letIn ⟨"q"⟩ (if ann then .ascribe letMatch (.tind "U1" []) else letMatch)
    (.letIn ⟨"k"⟩ (.place (.proj 0 (.var 0))) .zero)

/-- The unchecked run of `t` with `h ↦ ⋆ : ExA` bound: its value, or its error. -/
def letRun (t : Term) : String :=
  let fr : Frame := { binds := #[{ hint := ⟨"h"⟩, ty := some (.tInd "ExA" []), val := .proof, decl := .prop }] }
  let s0 : MState := { stLet () with env := #[fr] }
  match (runMachine (Ochr.eval 1000 false t) s0 1000000).1 with
  | .ok (v, _) _ => s!"ok {v}"
  | .fail (.error m _) => m
  | .fail (.stuck _) => "stuck"
  | .exhausted m => s!"exhausted {m}"

#guard letRun (letBody false) ==
  "INTERNAL [Let] a let binds q with no type (D82: every binding has its declared type; this is a fault of the checker, please report)"
#guard letRun (letBody true) == "ok 0"

end Ochr.Units


/-! ## A value enters a binding only where its declared reading fits it (D159)

D131 tests, in a typed run, that a binding's value agrees with its declared reading; a run without
checking (a body run in place at a call, a comparison's generic call, a sealed program's re-run)
tested nothing and relied on the typed check of the same code. D159 tests the value's ROOT where it
enters a binding, in every run (`fitsWhy`, through `readingAgrees`: the unchecked `let` and the
parameters of a body run in place, beside the typed sites). No checked program reaches the failure;
these runs are of a core term the typed check rejects. The closed `J` through a type function
returning `Prop` (D131's `V1`'s right-hand side) reads as data while its value is the token: run
unchecked, its `let` bound `⋆` at a reading of data before D159 (`ok ⋆`) and is an internal error
now; its typed twin is rejected by D131 before and after, with the same message. A reading of a proof
admits the token, an unknown or a sealed program, and no function value: D159's exemption (RULING-22-GFN)
admitted a global function at a reading of a proof FUNCTION, for a recursive lemma's own-name slot and a
stuck block's copy of it (`Recursion.C1`); since D162 that slot holds the token, and the exemption is
gone. -/

namespace Ochr.Units

#guard_msgs (drop warning) in
ochr FitDoor uses Nats {
  def PropF (n : Nat) : Type₁ := Prop
  def Refl0 (x : Nat) : Eq(Nat, x, x) := refl
}

/-- The state after the library and `FitDoor`, with one empty frame. -/
def stFit (_ : Unit) : MState :=
  let p := Ochr.Test.libOf {} 2000000 FitDoor ++ FitDoor.decls
  let (g, i) := globalsAfter {} (p.filterMap fun d => (resolveProgram p d).toOption)
  { globals := g, inds := i, env := #[{}] }

/-- `λ(x : Nat) : PropF(x) => ⊤`. -/
def fitLamP : Term := .fix ⟨"P"⟩ [⟨"x"⟩] [.nat] (.call (.const "PropF") [.place (.var 0)] false) none (.tind "True" [])
/-- `let y = J(Nat, Z, Z, λ(x : Nat) : PropF(x) => ⊤, refl, refl); y`: the `J` reads as data (its
motive's codomain hides the sort `Prop` behind a call), its value is `⋆`. -/
def fitLet : Term :=
  .letIn ⟨"y"⟩ (.prim "J" [.nat, .zero, .zero, fitLamP, .ctor "True" 0 ⟨"I"⟩ [] [], .ctor "True" 0 ⟨"I"⟩ [] []]) (.place (.var 0))

/-- The run of `t` from `stFit`, checked (`typed`) or not: its value, or its error. -/
def fitRun (typed : Bool) (t : Term) : String :=
  match (runMachine (Ochr.eval 1000 typed t) (stFit ()) 1000000).1 with
  | .ok (v, _) _ => s!"ok {v}"
  | .fail (.error m _) => m
  | .fail (.stuck _) => "stuck"
  | .exhausted m => s!"exhausted {m}"

-- unchecked: before D159 `ok ⋆` (the token bound at a reading of data)
#guard fitRun false fitLet ==
  "INTERNAL [D159] y is bound to ⋆, which does not fit its declared reading other (the token ⋆ at a reading that is not a proof) (D159: a value enters a binding only where its declared reading fits it; this is a fault of the checker, please report)"
-- checked: D131, unchanged
#guard fitRun true fitLet ==
  "[D131] y is a proof (its type ⊤ is a proposition), but its declared type reads as data: a sort is hidden from the reading, behind a call of a function whose body is a sort, a constant, an ascription or a match whose arms disagree; write the sort itself there"

/-- The binding test of an unchecked run (`readingAgrees`, `typed = false`) of `v` at the reading `d`. -/
def fitAt (d : DeclInfo) (v : Value) : String :=
  match (runMachine (readingAgrees 1000 false ⟨"f"⟩ none d v) (stFit ()) 1000000).1 with
  | .ok _ _ => "ok"
  | .fail (.error m _) => m
  | .fail (.stuck _) => "stuck"
  | .exhausted m => s!"exhausted {m}"

/-- A closure into proofs, `λ(x : Nat) : ⊤ => refl`. -/
def fitClo : Value := .clo [] (.fix ⟨"g"⟩ [⟨"x"⟩] [.nat] (.tind "True" []) none (.ctor "True" 0 ⟨"I"⟩ [] [])) []

-- D162: a global function at a reading of a proof function does not fit (D159's exemption, for a
-- recursive lemma's own-name slot, is gone: the slot holds the token), nor a closure there, nor a
-- global function at a plain proposition's reading
#guard fitAt (.pi .prop) (.gfn "Refl0") ==
  "INTERNAL [D159] f is bound to Refl0, which does not fit its declared reading pi prop (a reading of a proof holding Refl0) (D159: a value enters a binding only where its declared reading fits it; this is a fault of the checker, please report)"
#guard fitAt (.pi .prop) fitClo ==
  "INTERNAL [D159] f is bound to fix g (x : Nat) : ⊤ := refl, which does not fit its declared reading pi prop (a reading of a proof holding fix g (x : Nat) : ⊤ := refl) (D159: a value enters a binding only where its declared reading fits it; this is a fault of the checker, please report)"
#guard fitAt .prop (.gfn "Refl0") ==
  "INTERNAL [D159] f is bound to Refl0, which does not fit its declared reading prop (a reading of a proof holding Refl0) (D159: a value enters a binding only where its declared reading fits it; this is a fault of the checker, please report)"
-- the token at a reading of a proof fits; at a reading of data it does not (F1)
#guard fitAt .prop .proof == "ok"
#guard (fitAt .other .proof).startsWith "INTERNAL [D159] f is bound to ⋆, which does not fit its declared reading other (the token ⋆"

end Ochr.Units

/-! ## The core's doors for a borrow type (D163)

A borrow type stands only at the top of a declared type (D48), and no surface term computes one
(`BorrowTypes.lean`, `BorrowDoors`: every attempt is rejected by D48 (2) or by the parser). The
core tests it itself where a computed value lands in a position a borrow type may not hold, each
an internal error. Pinned here on hand-built states (the proof lane's `CleanAtk.MC3`), each of
which returned the misplaced borrow type before D163: a sealed program's re-run, alone and
under a refinement (`substV`, `substEnv`, `refine`), and a re-run returning a mark; an equation,
typed and not; a data type's and a constructor's given parameters, typed and not. -/

namespace Ochr.Units

/-- `⌈let x = σ0; match x { Z => &Nat, S _ => Nat }⌉`, under `&`: a type whose sealed program's
re-run, once `σ0 := 0`, computes `&Nat`. -/
def bdSp : Value := .sealed (.letIn ⟨"x"⟩ (.val (.abs 0)) (.matchNat (.var 0) (.ref .nat) .nat))
def bdSt0 : MState := { absTy := #[.tNat], nextAbs := 1, absDecl := #[.other] }
/-- One binding `y : &⌈…⌉`. -/
def bdSt1 : MState := { bdSt0 with env := #[{ binds := #[{ hint := ⟨"y"⟩, ty := some (.tRef bdSp), val := .unit }] }] }
/-- `B (A : Type) := MkB`. -/
def bdB : IndDecl := { name := "B", params := [(⟨"A"⟩, .sort 1)], ctors := [("MkB", [])] }
def bdStB : MState := { inds := [bdB] }
/-- One binding `x : Type` holding the value `&Nat`. -/
def bdStx : MState := { env := #[{ binds := #[{ hint := ⟨"x"⟩, ty := some (.sort 1), val := .tRef .tNat }] }] }
def bdEval (typed : Bool) (t : Term) : M Value := do let (v, _) ← Ochr.eval 100 typed t none none; pure v

def d163 : String := "(D163: the core tests its own doors; "
def d163Seal : String :=
  s!"INTERNAL [Seal] a sealed program's re-run computed the borrow type &Nat {d163}a borrow type stands only at the top of a declared type; please report)"
def d163Eq (a b : String) : String :=
  s!"INTERNAL [Eq] the equation Eq(Type, {a}, {b}) has a borrow type as its type or a side {d163}a borrow type stands only at the top of a declared type; please report)"
def d163Param : String :=
  s!"INTERNAL [Param] the parameter &Nat of B is a borrow type {d163}no borrows inside data; please report)"

-- a re-run: directly, and when a refinement reaches the sealed program (a binding's type)
#guard errAt (Ochr.nfSealed 100 (.ref .nat)) bdSt0 == some d163Seal
#guard errAt (Ochr.substV 100 (.abs 0) .zero (.tRef bdSp)) bdSt0 == some d163Seal
#guard errAt (Ochr.substEnv 100 (.abs 0) .zero true) bdSt1 == some d163Seal
#guard errAt (Ochr.refine 100 0 .zero) bdSt1 == some d163Seal
-- ... and a re-run's value holds no loan and no mark (its text has no hole and it starts from an
-- empty state, so every borrow it makes ends inside it): a mark embedded in the text is refused
-- at the embedded value since D175 (before, returned and refused here); a mark a hand-built
-- global holds, read by the constant's arm (untested there: D169 tests a global where it is
-- recorded), is refused here
def d163Mark : String :=
  "INTERNAL [Seal] a sealed program's re-run computed lent_3 0, which holds a loan or a mark (D163: a re-run of a text with no hole starts from an empty state, so every borrow it makes ends inside it; please report)"
#guard errAt (Ochr.nfSealed 100 (.val (.gloan 3 .zero))) bdSt0 == some d156Val
#guard errAt (Ochr.nfSealed 100 (.const "g"))
    { bdSt0 with globals := [{ name := "g", ty := .tNat, fn? := none, val := .gloan 3 .zero }] } == some d163Mark
-- ... where runs go, the borrow of the run's own local ends at the local's drop, or the run
-- reads the local back with no loan
#guard (errAt (Ochr.nfSealed 100 (.letIn ⟨"x"⟩ .zero (.borrow (.var 0)))) bdSt0).map (·.startsWith "[Drop] x dies") == some true
#guard (okAt (Ochr.nfSealed 100 (.letIn ⟨"x"⟩ .zero (.letIn ⟨"r"⟩ (.borrow (.var 0)) (.place (.var 1))))) bdSt0).map (·.1) == some .zero
-- ... controls: a re-run computing a type that is not a borrow type; the refinement to `S(σ1)`
#guard (okAt (Ochr.nfSealed 100 .nat) bdSt0).map (·.1) == some .tNat
#guard (okAt (Ochr.substV 100 (.abs 0) (.succ (.abs 0)) (.tRef bdSp)) bdSt0).map (·.1) == some (.tRef .tNat)
-- an equation, typed and not: `&Nat` written, and read from a binding
#guard [true, false].all fun ty =>
  errAt (bdEval ty (.eq (.sort 1) (.ref .nat) .nat)) {} == some (d163Eq "&Nat" "Nat") &&
  errAt (bdEval ty (.eq (.sort 1) (.place (.var 0)) .nat)) bdStx == some (d163Eq "&Nat" "Nat") &&
  errAt (bdEval ty (.eq (.sort 1) .nat (.ref .nat))) {} == some (d163Eq "Nat" "&Nat")
-- ... control: an equation that stays (between an unknown and a number) reaches the same line
#guard (okAt (bdEval false (.eq .nat (.val (.abs 0)) .zero)) bdSt0).map (·.1) == some (.tEq .tNat (.abs 0) .zero)
-- a data type's and a constructor's given parameters, typed and not
#guard [true, false].all fun ty =>
  errAt (bdEval ty (.tind "B" [.ref .nat])) bdStB == some d163Param &&
  errAt (bdEval ty (.ctor "B" 0 ⟨"MkB"⟩ [.ref .nat] [])) bdStB == some d163Param
-- ... control: at `Nat`
#guard [true, false].all fun ty => (okAt (bdEval ty (.tind "B" [.nat])) bdStB).map (·.1) == some (.tInd "B" [.tNat])

end Ochr.Units

/-! ## The doors where a constructor's parameters are solved (D164)

D163 tests a constructor's WRITTEN parameters in every run. Where none is written, they are
SOLVED: an unchecked run of a constructor application records the parameters it solves from its
fields' types or the type the context requires (a checked run tests them, `noBorrowParam`, the
user's error), and the type of a value that records none is solved from its fields' values' types
(`indValType?`, from `valType?`). Each is an internal error when a solved parameter is a borrow
type. Pinned here on the proof lane's state (`CleanAtk.MC4`), from which, before D164, the
untyped `MkBox(x)` returned `MkBox[&Nat](borrow_1 0)` and `valType?` of `MkBox(borrow_1 0)`
returned `Box(&Nat)`; no program reaches either (`BorrowTypes.lean`, `BorrowDoorsSolved`). -/

namespace Ochr.Units

/-- `Box (A : Type) := MkBox(a : A)`. -/
def sdBox : IndDecl := { name := "Box", params := [(⟨"A"⟩, .sort 1)], ctors := [("MkBox", [("a", .place (.var 0))])] }
/-- `n ↦ loan_1 : Nat`, `x ↦ borrow_1 0 : &Nat`, `m ↦ 0 : Nat`, with `Box` and `B` (`bdB`). -/
def sdSt : MState :=
  { inds := [sdBox, bdB], nextLoan := 2,
    env := #[{ binds := #[{ hint := ⟨"n"⟩, ty := some .tNat, val := .loan 1 },
                          { hint := ⟨"x"⟩, ty := some (.tRef .tNat), val := .borrow 1 .zero },
                          { hint := ⟨"m"⟩, ty := some .tNat, val := .zero }] }] }
def sdCtor (typed : Bool) (i : Nat) : M (Value × Option Value) :=
  Ochr.eval 100 typed (.ctor "Box" 0 ⟨"MkBox"⟩ [] [.place (.var i)]) none none
def sdVal (f : Value) : Value := .ind "Box" 0 ⟨"MkBox"⟩ [] [f]

def d164 : String := "(D164: the core tests its own doors; no borrows inside data; please report)"

-- an unchecked run's solved parameters: from a field's type (`MkBox((0 : &Nat))`: a field of borrow type
-- holding no borrow), from the type the context requires (`MkB`, hinted `B(&Nat)`); typed, `noBorrowParam`
-- (the user's error) as before
#guard errAt (Ochr.eval 100 false (.ctor "Box" 0 ⟨"MkBox"⟩ [] [.ascribe .zero (.ref .nat)]) none none) sdSt ==
  some s!"INTERNAL [Ctor] the parameter &Nat of Box, solved for MkBox from its fields' types or the type the context requires, is a borrow type {d164}"
-- ... `MkBox(x)` (`x` is `.var 1`, holding `borrow_1 0`): since D177 the field's own test, first, where the
-- value is built (before: D164's, above, the parameter solved from the field's type `&Nat`)
#guard errAt (sdCtor false 1) sdSt ==
  some "INTERNAL [Ctor] field a of MkBox is the borrow borrow_1 0 (D177: no borrows inside data, tested where data is built; please report)"
#guard errAt (Ochr.eval 100 false (.ctor "B" 0 ⟨"MkB"⟩ [] []) (some (.tInd "B" [.tRef .tNat])) none) sdSt ==
  some s!"INTERNAL [Ctor] the parameter &Nat of B, solved for MkB from its fields' types or the type the context requires, is a borrow type {d164}"
#guard (errAt (sdCtor true 1) sdSt).map (·.startsWith "Box at &Nat: no borrows inside data") == some true
-- ... control: `MkBox(m)` at `Nat`, the value records the parameter it solved (no type is wanted)
#guard (okAt (sdCtor false 0) sdSt).map (·.1) == some (.ind "Box" 0 ⟨"MkBox"⟩ [.tNat] [.zero], none)
-- a value's type solved from its fields' values' types: a field holding a borrow
#guard errAt (Ochr.valType? 100 (sdVal (.borrow 1 .zero))) sdSt ==
  some s!"INTERNAL [Val-type] the parameter &Nat of Box, solved from the types of a value's fields, is a borrow type {d164}"
-- ... control: a field holding a number
#guard (okAt (Ochr.valType? 100 (sdVal .zero)) sdSt).map (·.1) == some (some (.tInd "Box" [.tNat]))

end Ochr.Units

/-! ## A borrow type is built by one tested constructor (D166)

The checker's monadic code builds a borrow type `&T` only through `refTy`, an internal error when
`T` is itself a borrow type. Before D166 two lines built one over a computed type untested
(`valType?`'s borrow arm; the unchecked `&p`), and a stuck match's capture by reference a third.
Pinned here on the proof lane's states (`CleanAtk.MC5`, its finding F7), from which before D166
the embedded value `borrow_2 (borrow_1 0)` was typed `&(&Nat)`, typed or not; the unchecked `&x`
at `x : &Nat` holding an unknown returned `borrow_0 σ0 : &(&Nat)`; and `valType?` of `borrow_1 σ0`
there returned `&(&Nat)`. No program reaches any of them (`BorrowTypes.lean`, `BorrowOfBorrow`). -/

namespace Ochr.Units

/-- The empty state, a type wanted. -/
def rtSt0 : MState := { wantTy := true }
/-- `x ↦ σ0`, `x : &Nat`, `σ0 : &Nat` (an unknown of a borrow type, as a generic body's parameter
`r : &X`), a type wanted. -/
def rtSt2 : MState :=
  { env := #[{ binds := #[{ hint := ⟨"x"⟩, ty := some (.tRef .tNat), val := .abs 0 }] }],
    absTy := #[.tRef .tNat], nextAbs := 1, absDecl := #[.other], wantTy := true }
/-- `x ↦ 0`, `x : Nat`, a type wanted. -/
def rtStN : MState :=
  { env := #[{ binds := #[{ hint := ⟨"x"⟩, ty := some .tNat, val := .zero }] }], wantTy := true }

def d166 : String :=
  "&Nat, the type a borrow type is being built over, is a borrow type (D166: a borrow type is built by one tested constructor; no borrow of a borrow; please report)"

-- (F7a) the embedded value `borrow_2 (borrow_1 0)`, typed and untyped: `valType?`'s borrow arm
#guard [true, false].all fun ty =>
  errAt (Ochr.eval 100 ty (.val (.borrow 2 (.borrow 1 .zero))) none none) rtSt0 == some s!"INTERNAL [Ref-type] {d166}"
-- (F7b) unchecked `&x` at `x : &Nat` holding an unknown; checked, the user's error, first
#guard errAt (Ochr.eval 100 false (.borrow (.var 0)) none none) rtSt2 == some s!"INTERNAL [Ref-type] {d166}"
#guard errAt (Ochr.eval 100 true (.borrow (.var 0)) none none) rtSt2 == some "&x: a borrow of a borrow-typed place"
-- (F7c) `valType?` of `borrow_1 σ0`
#guard errAt (Ochr.valType? 100 (.borrow 1 (.abs 0))) rtSt2 == some s!"INTERNAL [Ref-type] {d166}"
-- the type former `&A` over a borrow type: its own user's error, first
#guard [true, false].all fun ty =>
  errAt (Ochr.eval 100 ty (.ref (.ref .nat)) none none) {} == some "&A needs A borrow-free (RULES §1)"
-- ... controls: a borrow's type over `Nat`, from a value, from `&x` (both modes) and the type former
#guard (okAt (Ochr.valType? 100 (.borrow 1 .zero)) {}).map (·.1) == some (some (.tRef .tNat))
#guard [true, false].all fun ty =>
  (okAt (Ochr.eval 100 ty (.borrow (.var 0)) none none) rtStN).map (·.1.2) == some (some (.tRef .tNat)) &&
  (okAt (Ochr.eval 100 ty (.ref .nat) none none) {}).map (·.1) == some (.tRef .tNat, some (.sort 1))

end Ochr.Units

/-! ## A closure or a Π-type holds no loan and no mark, nor does a type read off a text (D167)

D156: a value that enters a type holds no loan and no mark. A closure's type is built from its
own captures and code (`valType?`), and a Π-type is a type, so the evaluator's fix and pi arms
test what they build, in every run, before a checked run's own tests; and `sealedType?`, which
reads a type off a sealed program's TEXT when the text holds a loan (D97), tests the cell's type
it reads there. Each is an internal error. Pinned here on the proof lane's states (`CleanAtk.MC5`,
findings F8a, F8b, F9), from which before D167: a closure capturing `x` at `x ↦ loan_5` or
`x ↦ lent_5 0` (no borrow 5 in Ω) kept the dead loan or mark in its captures and its type
(untyped; typed, the run failed later, at the body's read of the capture: D111 for the loan,
D53's move for the mark); the untyped closure whose domain is the embedded `loan_1` kept it in its
code and its type (typed, it failed at the domain's evaluation by D156, as did the typed Π-type;
the untyped Π-type failed only where its sort was wanted, "loan_1 is not a type"); and the
embedded `⌈let c = (0 : ⌜loan_1⌝); peek(c)⌉` was typed `loan_1`, typed and untyped. No program
reaches any of them (`Borrows.lean`, `ClosureLoans`). -/

namespace Ochr.Units

/-- `x ↦ v`, `x : Nat`, the next loan 6, a type wanted. -/
def cloSt (v : Value) : MState :=
  { env := #[{ binds := #[{ hint := ⟨"x"⟩, ty := some .tNat, val := v }] }], nextLoan := 6, wantTy := true }
/-- `fix f (y : Nat) : Nat := x` (`x` is variable 2 inside), and its control that clones `x`. -/
def cloX : Term := .fix ⟨"f"⟩ [⟨"y"⟩] [.nat] .nat none (.place (.var 2))
def cloXc : Term := .fix ⟨"f"⟩ [⟨"y"⟩] [.nat] .nat none (.prim "clone" [.place (.var 2)])
/-- `x ↦ MkBox[Nat](loan_5)`, `r ↦ borrow_5 0`: `x`'s field LIVE-lent; and a closure cloning `x`. -/
def cloStL : MState :=
  { inds := [sdBox], nextLoan := 6, wantTy := true,
    env := #[{ binds := #[{ hint := ⟨"x"⟩, ty := some (.tInd "Box" [.tNat]), val := sdVal (.loan 5) },
                          { hint := ⟨"r"⟩, ty := some (.tRef .tNat), val := .borrow 5 .zero }] }] }
def cloL : Term := .fix ⟨"f"⟩ [⟨"y"⟩] [.nat] (.tind "Box" [.nat]) none (.prim "clone" [.place (.var 3)])
/-- `⌈let c = (u : T); peek(c)⌉`, a fill's shape: a cell of the type `T`, read back. -/
def cloFill (u T : Value) : Value := .sealed (.letIn ⟨"c"⟩ (.ascribe (.val u) (.val T)) (.prim "peek" [.place (.var 0)]))

def d167 : String := "holds a loan or a mark (D167: a closure or a Π-type holds none; please report)"
def d167Sealed : String :=
  "INTERNAL [Sealed-type] the type loan_1, read off a sealed program's text, holds a loan or a mark (D167: a type the core does not evaluate is tested where it is read; please report)"

-- (F8a) a dead loan, a dead mark, captured: typed and untyped, since D175 the capture's access
-- (before, the closure's test: "INTERNAL [Capture] the closure fix f (y : Nat) : Nat := κ1 where
-- κ1 = loan_5 holds a loan or a mark", and `lent_5 0` likewise)
#guard [true, false].all fun ty =>
  errAt (Ochr.eval 100 ty cloX none none) (cloSt (.loan 5)) == some (d156Access "x") &&
  errAt (Ochr.eval 100 ty cloX none none) (cloSt (.gloan 5 .zero)) == some (d156Access "x")
-- (F8b) a loan in a domain: the closure (typed: before the domain's evaluation, D156) and the Π-type
#guard [true, false].all fun ty =>
  errAt (Ochr.eval 100 ty (.fix ⟨"f"⟩ [⟨"y"⟩] [.val (.loan 1)] .nat none .zero) none none) rtSt0 ==
    some s!"INTERNAL [Capture] the closure fix f (y : loan_1) : Nat := 0 {d167}" &&
  errAt (Ochr.eval 100 ty (.pi [⟨"y"⟩] [.val (.loan 1)] .nat) none none) rtSt0 ==
    some s!"INTERNAL [Capture] the Π-type Π(y : loan_1). Nat {d167}"
-- (F9) a type read off a sealed program's text: since D182 no type is read off a cell's ascription
-- (a sealed program's type is its head's function type at its arguments), and this text, with no
-- call, is not of a shape [Close] makes: an internal error (before D182, here: `d167Sealed`); the
-- same program embedded, typed and untyped, is refused at the embedded value since D175
#guard (errAt (Ochr.valType? 100 (cloFill .zero (.loan 1))) rtSt0).map (·.startsWith "INTERNAL [Sealed-type] the sealed program") == some true
#guard [true, false].all fun ty => errAt (Ochr.eval 100 ty (.val (cloFill .zero (.loan 1))) none none) rtSt0 == some d156Val
-- ... controls: a fill whose cell holds the hole: not of a shape [Close] makes either (before D182,
-- typed `Nat`, read off its text); embedded, since D175 refused at the embedded value, its hole dead:
-- a text with a hole is never run (D97), so no run meets one
#guard (errAt (Ochr.valType? 100 (cloFill (.loan 1) .tNat)) rtSt0).map (·.startsWith "INTERNAL [Sealed-type]") == some true
#guard [true, false].all fun ty =>
  errAt (Ochr.eval 100 ty (.val (cloFill (.loan 1) .tNat)) none none) rtSt0 == some d156Val
-- ... a closure capturing a number
#guard [true, false].all fun ty =>
  (okAt (Ochr.eval 100 ty cloXc none none) (cloSt .zero)).map (·.1) ==
    some (.clo [.zero] (.fix ⟨"f"⟩ [⟨"y"⟩] [.nat] .nat none (.prim "clone" [.place (.var 2)])) [(.other, .tNat)],
          some (.tPi [.zero] (.pi [⟨"y"⟩] [.nat] .nat) [(.other, .tNat)]))
-- ... a closure capturing a place whose field is LIVE-lent: the access ends the borrow (`r ↦ ⊥`),
-- and the capture holds the field's content, no loan
#guard [true, false].all fun ty =>
  match okAt (Ochr.eval 100 ty cloL none none) cloStL with
  | some ((.clo cs _ _, some (.tPi ..)), st) =>
    cs == [sdVal .zero] && st.env.back!.binds.toList.map (·.val) == [.bot, .bot]
  | _ => false

end Ochr.Units

/-! ## A leaf field's type is read in its own scope (D168)

`Decide.fieldIsLeaf` on declarations with type parameters, leading fields and trailing fields, as
checked (`LeafUnits`, not registered; the programs are `DependentFields.lean`'s `LeafScope`).
`E.x : Pick(A, b)` is `Pick(var 0, var 2)` in the resolver's scope `[A, x, b]`, which `fieldIsLeaf`
reads since D168, as `fieldDecl` does; before, it read it in `[b, A]` (the earlier field innermost):
`var 0` at the field `b`, `var 2` past the scope, and the answer was the same. Pinned with the live
mode off and on, from a frame holding a binding (on, a variable past the scope would read it; none
is past the scope now): every field's answer, a leaf where its type is a parameter's at some
instance, a tree (`T13.x`, a data type at every instance) not. -/

namespace Ochr.Units

#guard_msgs (drop warning) in
ochr LeafUnits {
  inductive One := O
  inductive Bit := B0 | B1
  inductive PBox (X : Type) := MkPBox(x : X)
  def Pick (X : Type) (b : Bit) : Type := match b { B0 => X, B1 => PBox(X), }
  def SelT (b : Bit) (X : Type) : Type := match b { B0 => PBox(X), B1 => One, }
  inductive E (A : Type) := MkE(b : Bit, x : Pick(A, b))
  inductive G (A : Type) (B : Type) := MkG(c : Bit, b : Bit, x : Pick(B, b), z : A)
  inductive T13 (X : Type) := MkT13(a : Nat, b : Bit, x : SelT(b, X), z : X)
}

/-- The state after checking `LeafUnits`, with a frame binding `y : Type ↦ Nat`. -/
def leafSt (_ : Unit) : MState :=
  let p := LeafUnits.decls
  let (g, i) := globalsAfter {} (p.filterMap fun d => (resolveProgram p d).toOption)
  { globals := g, inds := i,
    env := #[{ binds := #[{ hint := ⟨"y"⟩, ty := some (.sort 1), val := .tNat, decl := .sort 1 }] }] }

/-- `fieldIsLeaf` of field `i` of the one constructor of `n`, in the live mode `live`. -/
def leafOf (live : Bool) (n : String) (i : Nat) : Option Bool :=
  match (leafSt ()).inds.find? (·.name == n) with
  | some d => (okAt (withLive live (fieldIsLeaf 100 d 0 i)) (leafSt ())).map (·.1)
  | none => none

#guard [false, true].all fun live =>
  [("E", [false, true]), ("G", [false, false, true, false]), ("T13", [false, false, false, false])].all
    fun (n, ls) => (List.range ls.length).map (leafOf live n) == ls.map some

end Ochr.Units

/-! ## The stuck block's function holds no loan and no mark (D167, its fourth line)

A match stuck in a checked run closes off to a call of a function built from new code (`closeBlock`):
its parameters' types, the block's type and the running match's own text. It is tested where it is
built, as the evaluator's fix and pi arms test theirs. From a clean state (`n ↦ σ0`), a match whose
arm text embeds a mark or an ascribed loan: before, the sealed program `⌈(fix _ (n : Nat) : Nat :=
match n { Z => lent_1 0, … })(σ0)⌉` was returned with the mark (the loan likewise) in its function's
body. An unchecked stuck match does not close off (it is stuck, and its enclosing call closes off
with the call's own text), so the route is a checked run's. -/

namespace Ochr.Units

/-- `n ↦ σ0`, `n : Nat`, a type wanted. -/
def sbSt : MState :=
  { env := #[{ binds := #[{ hint := ⟨"n"⟩, ty := some .tNat, val := .abs 0 }] }],
    absTy := #[.tNat], nextAbs := 1, absDecl := #[.other], wantTy := true }
/-- `match n { Z => a, S _ => 0 }`. -/
def sbMatch (a : Term) : Term := .matchNat (.var 0) a .zero

-- a mark, an ascribed loan, a bare loan in an arm's text: since D175 the arm's run refuses the
-- embedded value before the block's function is built (before: the function's test, "INTERNAL
-- [Capture] the closure fix _ (n : Nat) : Nat := match n { Z => lent_1 0, S _ => 0 } holds a loan
-- or a mark", likewise `(loan_1 : Nat)`; the bare loan failed the arm's typing, "cannot infer the
-- type of the value loan_1")
#guard [sbMatch (.val (.gloan 1 .zero)), sbMatch (.ascribe (.val (.loan 1)) .nat), sbMatch (.val (.loan 1))].all
  fun m => errAt (Ochr.eval 100 true m none none) sbSt == some d156Val
-- ... in the branch of an inner match on a known `0` that no run takes: since D188 that match is at the tail of
-- the block's arm, so it runs its live arm only (an arm no run takes of a tail match is not checked) and the
-- function's test refuses the text, as before D183 (D183 to D187: the inner match was a block of its own, every arm
-- checked, and the arm's run refused the mark, `d156Val`). A text no surface program writes: an embedded mark
#guard errAt (Ochr.eval 100 true (sbMatch (.letIn ⟨"z"⟩ .zero (.matchNat (.var 0) .zero (.val (.gloan 1 .zero))))) none none) sbSt ==
  some "INTERNAL [Capture] the closure fix _ (n : Nat) : Nat := match n { Z => let z = 0; match z { Z => 0, S _ => lent_1 0 }, S _ => 0 } holds a loan or a mark (D167: a closure or a Π-type holds none; please report)"
-- ... the function's test, where no arm is run before the function is built: a match on a known `0`
-- in a run that is not type-checking, which is its block's call (D183); its codomain is no type
/-- `n ↦ 0`, `n : Nat`, a type wanted. -/
def sbStK : MState := { sbSt with env := #[{ binds := #[{ hint := ⟨"n"⟩, ty := some .tNat, val := .zero }] }] }
#guard errAt (Ochr.eval 100 false (sbMatch (.val (.gloan 1 .zero))) none none) sbStK ==
  some s!"INTERNAL [Capture] the closure fix _ (n : Nat) : uncheckedBlockType := match n \{ Z => lent_1 0, S _ => 0 } {d167}"
#guard errAt (Ochr.eval 100 false (sbMatch (.ascribe (.val (.loan 1)) .nat)) none none) sbStK ==
  some s!"INTERNAL [Capture] the closure fix _ (n : Nat) : uncheckedBlockType := match n \{ Z => (loan_1 : Nat), S _ => 0 } {d167}"
-- ... unchecked, the match is stuck (no error, no value)
#guard [sbMatch (.val (.gloan 1 .zero)), sbMatch (.ascribe (.val (.loan 1)) .nat)].all fun m =>
  match (runMachine (Ochr.eval 100 false m none none) sbSt 100000).1 with
  | .fail (.stuck _) => true
  | _ => false
-- ... control: a number in the arm closes off to a call of the block's function, which holds none
#guard match okAt (Ochr.eval 100 true (sbMatch (.val .zero)) none none) sbSt with
  | some ((.sealed (.call (.val f@(.clo [] (.fix ..) _)) _ _), some .tNat), _) => !f.hasLoanOrMark
  | _ => false

end Ochr.Units

/-! ## A global holds no loan and no mark; a proof former's arm runs erased (D169)

The top level records a global in one place (`Check.checkDef`), and the evaluator's constant arm
returns a global's value untested, so `checkDef` tests what it records: a constant's value and type,
and a function's term (its type is built from the same written domains and codomain; its value is
its name). Pinned on hand-built definitions whose text embeds a loan or a mark (the proof lane's
finding F10: from a global `g := S(loan_1)`, `Eq(Nat, g, σ0)` evaluated to `Eq(Nat, S(loan_1), σ0)`,
which it still does from such a hand-built state); before D169 each was accepted and recorded
holding it. And `cong`, `symm`, `trans` and `rewrite` run erased whatever the caller's flag: the
pre-pass erases them everywhere but at a call's head, where it is skipped; pinned on the proof lane's
states (D1: the head flag raised by hand, the erased flag down), where before an embedded loan as the
proof passed untested (`⋆` untyped; typed, the former's own error) and `cong`'s two calls ran with the
flag down. No program reaches either: the surface writes no embedded value, its constants' values
hold none (below, and `Borrows.lean`, `GlobalLoans`), and a call headed by a proof former is erased
by its own pre-pass (`Equality.lean`, `ProofFormerSites`). -/

namespace Ochr.Units

def d169 (what n : String) : String :=
  s!"INTERNAL [Def] {what} of {n} holds a loan or a mark (D169: a global holds none; please report)"
/-- `def g : cod := b`, and `def f (x : Nat) : Nat := b`, hand-built. -/
def d169C (b : Term) (cod : Term := .nat) : Def := { name := "g", hs := [], doms := [], cod := cod, body := b }
def d169F (b : Term) : Def := { name := "f", hs := [⟨"x"⟩], doms := [.nat], cod := .nat, body := b }

-- (F10) a constant whose value holds a loan or a mark: since D175 the body's run refuses the
-- embedded value (before, the value's test here: `d169 "the value S(loan_1)" "g"`, and
-- `S(lent_1 0)` likewise); the value's test, where the value comes from a hand-built global the
-- constant's arm reads untested
#guard [d169C (.val (.succ (.loan 1))), d169C (.val (.succ (.gloan 1 .zero))), d169C (.succ (.val (.loan 1))),
    d169C (.ascribe (.val (.succ (.loan 1))) .nat)].all fun d => errAt (checkDef d) {} == some d156Val
#guard errAt (checkDef (d169C (.const "h"))) { globals := [{ name := "h", ty := .tNat, fn? := none, val := .succ (.loan 1) }] } ==
  some (d169 "the value S(loan_1)" "g")
-- ... a function whose term holds one: the term's test
#guard errAt (checkDef (d169F (.val (.succ (.loan 1))))) {} == some (d169 "the term fix f (x : Nat) : Nat := S(loan_1)" "f")
#guard errAt (checkDef (d169F (.seq (.val (.gloan 1 .zero)) (.place (.var 0))))) {} ==
  some (d169 "the term fix f (x : Nat) : Nat := lent_1 0; x" "f")
-- ... a loan written where a type is: D55's syntactic test, first, as before; a bound one, since D175
-- the embedded value (before, D111's read: "INTERNAL [Read] y holds a loan whose borrow is not in Ω")
#guard errAt (checkDef (d169C .zero (.val (.loan 1)))) {} ==
  some "[D55] loan_1 is written where a type is expected, but its declared type is not a sort (it is a type only by computation)"
#guard errAt (checkDef (d169C (.letIn ⟨"y"⟩ (.val (.succ (.loan 1))) (.place (.var 0))))) {} == some d156Val
-- ... controls: recorded, holding none
#guard (okAt (checkDef (d169C (.val (.succ .zero)))) {}).map (·.2.globals.map (·.val)) == some [.succ .zero]
#guard (okAt (checkDef (d169F (.place (.var 0)))) {}).map (·.2.globals.map (·.fn?)) ==
  some [some (.fix ⟨"f"⟩ [⟨"x"⟩] [.nat] .nat none (.place (.var 0)))]
-- ... the read the clause closes, from a hand-built state: the constant arm returns the value, and
-- since D173 the equation built from it is refused where it is built (before: `Eq(Nat, S(loan_1), σ0)`)
#guard errAt (Ochr.evalType 100 (.eq .nat (.const "g") (.val (.abs 0))))
    { globals := [{ name := "g", ty := .tNat, fn? := none, val := .succ (.loan 1) }], env := #[{}], wantTy := true,
      absTy := #[.tNat], nextAbs := 1, absDecl := #[.other] } ==
  some "INTERNAL [Eq] the equation Eq(Nat, S(loan_1), σ0) holds a loan or a mark (D173: an equation is a type, and a value that enters a type or a record holds no loan and no mark, D156; please report)"

/-- `fix f (x : Nat) : Nat := x`; the head flag raised (as `evalCall` raises it before a call's
head), the erased flag down; an embedded loan as the proof. -/
def d169Id : Value := .clo [] (.fix ⟨"f"⟩ [⟨"x"⟩] [.nat] .nat none (.place (.var 0))) []
def d169H : MState := { env := #[{}], wantTy := true, headEval := true }
def d169L : Term := .val (.succ (.loan 1))
/-- `x : Eq(Nat, 0, σ0)` holding `⋆`, the head flag `hd`, the globals `gs`. -/
def d169X (hd : Bool) (gs : List GDef := []) : MState :=
  { env := #[{ binds := #[{ hint := ⟨"x"⟩, ty := some (.tEq .tNat .zero (.abs 0)), val := .proof }] }],
    absTy := #[.tNat], nextAbs := 1, absDecl := #[.other], wantTy := true, headEval := hd, globals := gs }
/-- A hand-built global function whose term holds a mark (D169's term test keeps it out of every
global `checkDef` records): its body's mark meets D156's [Val] test only where it runs erased. -/
def d169M : GDef :=
  { name := "hM", ty := .tPi [] (.pi [⟨"x"⟩] [.nat] .nat) [],
    fn? := some (.fix ⟨"hM"⟩ [⟨"x"⟩] [.nat] .nat none (.seq (.val (.gloan 1 .zero)) (.place (.var 0)))), val := .gfn "hM" }

-- (D1) an embedded loan as the proof, at a head: D156's [Val] test meets it now (before: `⋆` untyped;
-- typed, "cong: the proof has type Nat, which is not an equation", "symm: not an equation", …)
#guard [true, false].all fun ty =>
  [Term.cong (.val d169Id) d169L, .prim "symm" [d169L], .prim "trans" [d169L, d169L]].all fun t =>
    errAt (Ochr.eval 100 ty t none none) d169H == some d156Val
#guard errAt (Ochr.eval 100 true (.prim "rewrite" [d169L, .val .proof]) (some (.tEq .tNat .zero .zero)) none) d169H == some d156Val
-- ... a reading handed down that is not a proof (`tailDecl`): before, the pre-pass's own assertion
#guard errAt (Ochr.eval 100 false (.cong (.val d169Id) d169L) none none) { env := #[{}], wantTy := true, tailDecl := some .other } ==
  some d156Val
-- (D1) `cong(id, x)` and `symm(x)` at a head: the outcome, before as after, the flag left down
#guard [true, false].all fun ty => [true, false].all fun hd =>
  match okAt (Ochr.eval 100 ty (.cong (.val d169Id) (.place (.var 0))) none none) (d169X hd) with
  | some ((.proof, some T), s) => T == .tEq .tNat .zero (.abs 0) && s.erasedDepth == 0
  | _ => false
#guard match okAt (Ochr.eval 100 true (.prim "symm" [.place (.var 0)]) none none) (d169X true) with
  | some ((.proof, some T), s) => T == .tEq .tNat (.abs 0) .zero && s.erasedDepth == 0
  | _ => false
-- ... `cong`'s two calls run erased: the mark in `hM`'s body meets D156's test (before, at the head,
-- `hM` ran with the flag down and the equation `Eq(Nat, 0, σ0)` was built)
#guard errAt (Ochr.eval 100 false (.cong (.const "hM") (.place (.var 0))) none none) (d169X true [d169M]) == some d156Val
-- ... control, the surface's shape `cong(f, x)(0)`: the call's own pre-pass erases it, before D169 as after
#guard [true, false].all fun ty =>
  errAt (Ochr.eval 100 ty (.call (.cong (.const "hM") (.place (.var 0))) [.zero] false) none none) (d169X false [d169M]) ==
    some d156Val
#guard errAt (Ochr.eval 100 true (.call (.cong (.val d169Id) (.place (.var 0))) [.zero] false) none none) (d169X false) ==
  some "not a function type: Eq(Nat, 0, σ0)"

-- From the surface: the constants of `GlobalLoans` whose values come nearest a loan (a fill over a
-- hole, a mark, a stuck match returning a borrow) record none: each read of the lent place is an
-- access, which ends the borrow and fills the hole with what the borrow reads back
#guard_msgs (drop warning) in
ochr GlobalUnits uses Nats {
  def Pick2 (n : Nat) (a : &Nat) (b : &Nat) : &Nat := match n { Z => a, S _ => b }
  def ReadAt (n : Nat) (r : &Nat) : Nat := match n { Z => clone(*r), S _ => 0 }
  def GStuckRead : Nat := (let n : Nat = ?; let a = 1; let r = &a; ReadAt(n, r))
  def GStuckPickLive : Nat := (let n : Nat = ?; let a = 1; let b = 2; let q = Pick2(n, &a, &b); a)
  def GTailLive : Nat := (let n : Nat = ?; let x = S(n); let q = TailM(&x); x)
  def GCloMark : (Π(k : Nat). Nat) := (let n : Nat = ?; let a = 0; let b = 0; let q = Pick2(n, &a, &b); (λ(m : Nat) : Nat => clone(b)))
  def GCloFill : (Π(k : Nat). Nat) := (let n : Nat = ?; let x = S(n); let q = TailM(&x); (λ(m : Nat) : Nat => clone(x)))
  def GHoleStuckRefLive : Nat := (let n : Nat = ?; let a = 0; let q = match n { Z => &a, S _ => &a }; a)
}

#guard (globalsOf GlobalUnits).length == 14 &&
  (globalsOf GlobalUnits).all fun g => !g.val.hasLoanOrMark && !g.ty.hasLoanOrMark && !(g.fn?.any Term.hasLoanOrMark)
-- ... `GStuckPickLive`'s value: the lender's fill, its hole filled by the borrow's read-back
#guard ((globalsOf GlobalUnits).find? (·.name == "GStuckPickLive")).map (toString ·.val) ==
  some "⌈let c1 = 1; let c2 = 2; let r = Pick2(σ1, &c1, &c2); *r := ⌈let c1 = 1; let c2 = 2; let r = Pick2(σ1, &c1, &c2); *r⌉; c1⌉"

end Ochr.Units

/-! ## `J`'s typed path runs its two motive calls erased (D170)

`J`'s typed path computes `P(a)` and `P(b)` by calling the motive, and uses both as types (`t`'s
hint, the transported term's expected type, the stuck block's type, the arm's own). It never checks
that `P` is a motive, and `callFn` reads the callee's class off the head's own type, so a motive whose
declared codomain is not syntactically a sort (`TU` below, an alias of `Type`; the surface's
`PropF(x)` and `PC`, `Universes.lean`) has class 0, and its body ran with the caller's flag, possibly
down, where D156's tests read nothing it computes. D170 runs the two calls under `withErased`, as the
untyped path runs `P(a)` in a statement (`jMotiveAt`). Pinned on hand-built globals (D169's term test
keeps a loan or a mark out of every global `checkDef` records), the flag down: before D170 a motive
that reads an embedded mark or loan returned `Nat` and the `J` was typed `Nat`, on the convertible
path and the stuck one (a sealed block at `Nat`); a motive that returns a type holding a loan typed
the `J` at it (`Eq(Nat, loan_1, 0)`, or "the transported term has type Nat, expected Eq(Nat, loan_1,
0)"); now each meets D156's [Val] test. Unchanged: a clean motive, of class 0 or 1, gives the same
value and type, the flag left as it was; a motive of class 1 already ran erased by its class; a `λ`
whose body calls the class-0 motive is erased there by the pre-pass; a closure motive that embeds a
mark is stopped where it is built (D167). -/

namespace Ochr.Units

/-- `TU : Type₁ := Type`: a codomain written through it is not syntactically a sort, so a motive
declared into it has class 0. -/
def d170TU : GDef := { name := "TU", ty := .sort 2, fn? := none, val := .sort 1 }
/-- A hand-built global function `n (x : Nat) : cod := body`. -/
def d170Mot (n : String) (body : Term) (cod : Term := .const "TU") : GDef :=
  { name := n, ty := .tPi [] (.pi [⟨"x"⟩] [.nat] cod) [], fn? := some (.fix ⟨n⟩ [⟨"x"⟩] [.nat] cod none body), val := .gfn n }
/-- `hP` reads an embedded mark and `hPl` a loan, each returning `Nat`; `hL` returns a type holding a
loan; `hN` is clean; `hNT` and `hPT` are `hN` and `hP` declared into `Type` (class 1). -/
def d170Gs : List GDef :=
  [d170TU, d170Mot "hP" (.seq (.val (.gloan 1 .zero)) .nat), d170Mot "hPl" (.seq (.val (.succ (.loan 1))) .nat),
   d170Mot "hL" (.val (.tEq .tNat (.loan 1) .zero)), d170Mot "hN" .nat, d170Mot "hNT" .nat (.sort 1),
   d170Mot "hPT" (.seq (.val (.gloan 1 .zero)) .nat) (.sort 1)]
/-- The flag at `ed` (down by default), one unknown `σ0 : Nat`. -/
def d170St (ed : Nat := 0) : MState :=
  { env := #[{}], wantTy := true, globals := d170Gs, absTy := #[.tNat], nextAbs := 1, absDecl := #[.other], erasedDepth := ed }
/-- `J(Nat, 0, b, P, (⋆ : Eq(Nat, 0, b)), t)`, typed. -/
def d170J (P : Term) (b : Term := .zero) (t : Term := .zero) : M (Value × Option Value) :=
  Ochr.eval 100 true (.prim "J" [.nat, .zero, b, P, .ascribe (.val .proof) (.eq .nat .zero b), t]) none none
def d170B : Term := .val (.abs 0)

-- a motive that reads an embedded mark or loan, on the convertible and the stuck path: now D156's
-- [Val] test (before: `(0, Nat)`, and the stuck block `⌈(fix _ : Nat := J Nat 0 σ0 hP … 0)()⌉` at `Nat`)
#guard [Term.const "hP", .const "hPl"].all fun P =>
  errAt (d170J P) (d170St) == some d156Val && errAt (d170J P d170B) (d170St) == some d156Val
-- a motive that returns a type holding a loan: now D156's [Val] test (before: `t := ⋆` typed the `J`
-- at `Eq(Nat, loan_1, 0)`; `t := 0`, "the transported term has type Nat, expected Eq(Nat, loan_1, 0)")
#guard errAt (d170J (.const "hL") .zero (.val .proof)) (d170St) == some d156Val
#guard errAt (d170J (.const "hL")) (d170St) == some d156Val
#guard errAt (d170J (.const "hL") d170B) (d170St) == some d156Val
-- controls, before as after: a clean motive of class 0 or 1, the flag left as it was
#guard [Term.const "hN", .const "hNT"].all fun P => [0, 1].all fun ed =>
  match okAt (d170J P) (d170St ed) with
  | some ((.zero, some .tNat), s) => s.erasedDepth == ed
  | _ => false
#guard match okAt (d170J (.const "hN") d170B) (d170St) with
  | some ((.sealed _, some .tNat), s) => s.erasedDepth == 0
  | _ => false
-- ... a motive of class 1 runs erased by its class; a `λ` calling the class-0 motive, by the pre-pass
#guard errAt (d170J (.const "hPT")) (d170St) == some d156Val
#guard errAt (d170J (.fix ⟨"m"⟩ [⟨"z"⟩] [.nat] (.const "TU") none (.call (.const "hP") [.place (.var 0)] false))) (d170St) ==
  some d156Val
-- ... a closure motive embedding a mark is stopped where it is built (D167)
#guard errAt (d170J (.fix ⟨"m"⟩ [⟨"z"⟩] [.nat] (.const "TU") none (.seq (.val (.gloan 1 .zero)) .nat))) (d170St) ==
  some "INTERNAL [Capture] the closure fix m (z : Nat) : TU := lent_1 0; Nat holds a loan or a mark (D167: a closure or a Π-type holds none; please report)"

end Ochr.Units

/-! ## A refinement holds no loan and no mark (D171)

`refine` applies `σ := r` to every position of the state (Ω's values, the values in flight among
them, the stored types, the unknowns' types, the goal) and records it in `refs`, a record (D156), so
it tests `r`: an internal error. Its callers hand it `0`, `S σ'` with `σ'` fresh, or a constructor
value built by `ctorRefinement` at parameters read off the scrutinee's stored type (or the split
call's result type), directly or through the world's η-record (`etaInPlace`, `etaRefs`). Pinned from
hand-built states: before D171, `refine` substituted a loan or a mark into a waiting temporary, a
binding's value and stored type and the goal, and recorded it; a split or an η in place on a
scrutinee whose stored type holds a loan recorded a constructor value holding it among its
parameters (which the printer does not show: `TA(σ1)` there is `TA(S(loan_1); σ1)`), and the arms
were checked under it; a split in a non-tail position was stopped only later, where the stuck block's
function is built (D167); in tail position nothing stopped it. Now each is D171's error. Controls,
before as after: `0`, `S σ'` and a clean constructor value. -/

namespace Ochr.Units

def d171 (r σ : String) : String :=
  s!"INTERNAL [Split] the refinement {r} of σ{σ} holds a loan or a mark (D171: a value that enters a record holds none; please report)"
/-- `x : Eq(Nat, σ0, σ1)` holding `⋆`, `y : Nat` holding `σ0`, a waiting temporary `S(σ0) : Nat`,
the goal `Eq(Nat, σ0, σ1)`. -/
def d171St : MState :=
  { env := #[{ binds := #[{ hint := ⟨"x"⟩, ty := some (.tEq .tNat (.abs 0) (.abs 1)), val := .proof, proof := true },
                         { hint := ⟨"y"⟩, ty := some .tNat, val := .abs 0 }],
               temps := #[.succ (.abs 0)], tempTys := #[some .tNat] }],
    absTy := #[.tNat, .tNat], nextAbs := 2, absDecl := #[.other, .other], goal := some (.tEq .tNat (.abs 0) (.abs 1)) }
/-- `y`'s value and stored type, the temporary, `x`'s stored type, the goal, the record. -/
def d171View (s : MState) : List Value × List (Nat × Value) :=
  ([s.env[0]!.binds[1]!.val, s.env[0]!.temps[0]!] ++ s.env[0]!.binds[0]!.ty.toList ++ s.goal.toList, s.refs)

-- a loan or a mark: now D171's error (before: `y`, the temporary `S(σ0)`, `x`'s stored type and the
-- goal held it, `S(loan_1)`, `S(S(loan_1))`, `Eq(Nat, S(loan_1), σ1)`, and `refs` recorded it)
#guard errAt (refine 100 0 (.succ (.loan 1))) d171St == some (d171 "S(loan_1)" "0")
#guard errAt (refine 100 0 (.succ (.gloan 1 .zero))) d171St == some (d171 "S(lent_1 0)" "0")
-- controls, before as after: `0` and `S σ'`
#guard (okAt (refine 100 0 .zero) d171St).map (d171View ·.2) ==
  some ([.zero, .succ .zero, .tEq .tNat .zero (.abs 1), .tEq .tNat .zero (.abs 1)], [(0, .zero)])
#guard (okAt (refine 100 0 (.succ (.abs 1))) d171St).map (d171View ·.2) ==
  some ([.succ (.abs 1), .succ (.succ (.abs 1)), .tEq .tNat (.succ (.abs 1)) (.abs 1), .tEq .tNat (.succ (.abs 1)) (.abs 1)],
        [(0, .succ (.abs 1))])

/-- `Two(n) := TA(z : Nat) | TB` and `One(n) := MkOne(z : Nat)`, by hand. -/
def d171Two : IndDecl := { name := "Two", params := [(⟨"n"⟩, .nat)], ctors := [("TA", [("z", .nat)]), ("TB", [])], nestable := [false] }
def d171One : IndDecl := { name := "One", params := [(⟨"n"⟩, .nat)], ctors := [("MkOne", [("z", .nat)])], nestable := [false] }
/-- `y : D(p)` holding the unknown `σ0`, the flag down. -/
def d171SplitSt (D : String) (p : Value) : MState :=
  { env := #[{ binds := #[{ hint := ⟨"y"⟩, ty := some (.tInd D [p]), val := .abs 0 }] }],
    absTy := #[.tInd D [p]], nextAbs := 1, absDecl := #[.other], inds := [d171Two, d171One], wantTy := true }
def d171Match (D : String) : Term :=
  if D == "Two" then .matchInd (.var 0) "Two" [(⟨"TA"⟩, .zero), (⟨"TB"⟩, .succ .zero)] else .matchInd (.var 0) "One" [(⟨"MkOne"⟩, .zero)]
def d171Loan : Value := .succ (.loan 1)
/-- `TA(p; σ1)`, the refinement `ctorRefinement` builds at the parameter `p`. -/
def d171TA (p : Value) : Value := .ind "Two" 0 ⟨"TA"⟩ [p] [.abs 1]

-- a constructor value holding a loan among its parameters: now D171's error (before: recorded)
#guard (d171TA d171Loan).hasLoanOrMark && toString (d171TA d171Loan) == "TA(σ1)"
#guard errAt (refine 100 0 (d171TA d171Loan)) { d171SplitSt "Two" (.succ .zero) with nextAbs := 2, absTy := #[.tInd "Two" [.succ .zero], .tNat] } ==
  some (d171 "TA(σ1)" "0")
-- a split on a scrutinee whose stored type holds a loan, through `ctorRefinement`: non-tail (before:
-- D167's error at the stuck block's function, after the arms were checked under it), tail (before:
-- accepted), and η in place (`etaInPlace`; before: accepted, `refs` and `etaRefs` recording it)
#guard errAt (Ochr.eval 100 true (d171Match "Two") none none) (d171SplitSt "Two" d171Loan) == some (d171 "TA(σ1)" "0")
#guard errAt (checkTail 100 (d171Match "Two") fun _ _ => pure ()) (d171SplitSt "Two" d171Loan) == some (d171 "TA(σ1)" "0")
#guard errAt (Ochr.eval 100 true (d171Match "One") none none) (d171SplitSt "One" d171Loan) == some (d171 "MkOne(σ1)" "0")
#guard errAt (checkTail 100 (d171Match "One") fun _ _ => pure ()) (d171SplitSt "One" d171Loan) == some (d171 "MkOne(σ1)" "0")
#guard errAt (etaInPlace 100 0 d171One [d171Loan]) (d171SplitSt "One" d171Loan) == some (d171 "MkOne(σ1)" "0")
-- controls, before as after: a clean constructor value; the same splits at `S(0)`
#guard (okAt (refine 100 0 (d171TA (.succ .zero))) { d171SplitSt "Two" (.succ .zero) with nextAbs := 2, absTy := #[.tInd "Two" [.succ .zero], .tNat] }).map
  (fun (_, s) => (s.refs.map (toString ·.2), s.env[0]!.binds[0]!.val == d171TA (.succ .zero))) == some (["TA(σ1)"], true)
#guard match okAt (Ochr.eval 100 true (d171Match "Two") none none) (d171SplitSt "Two" (.succ .zero)) with
  | some ((.sealed _, some .tNat), s) => s.refs.isEmpty
  | _ => false
#guard (okAt (checkTail 100 (d171Match "Two") fun _ _ => pure ()) (d171SplitSt "Two" (.succ .zero))).isSome
#guard match okAt (Ochr.eval 100 true (d171Match "One") none none) (d171SplitSt "One" (.succ .zero)) with
  | some ((.zero, some .tNat), s) => s.refs.map (toString ·.2) == ["MkOne(σ1)"] && s.etaRefs.map (toString ·.2) == ["MkOne(σ1)"] &&
      !s.refs.any (·.2.hasLoanOrMark)
  | _ => false

end Ochr.Units

/-! ## A borrow at a reading that is not a borrow (D172)

D172's test is in two halves, as D131's and D159's are: in a typed run the binding's stored type is a
borrow type exactly when its reading is one (a program a user writes is rejected: the reading lost the
borrow behind a function it does not see through), and in every run a borrow value enters a binding
only at a reading of a borrow (`fitsWhy`'s (F5), an internal error). Pinned on a hand-built term the
surface also writes: `f` bound to `Id1` at a function type under an ascription, which the reader does
not see through (D55), so `f(&w)` reads as data, and `y` holds a borrow its reading hides. -/

namespace Ochr.Units

#guard_msgs (drop warning) in
ochr HiddenBorrowDoor {
  def Id1 (n : &Nat) : &Nat := n
}

/-- The state after the library and `HiddenBorrowDoor`, with one empty frame. -/
def stHB (_ : Unit) : MState :=
  let p := Ochr.Test.libOf {} 2000000 HiddenBorrowDoor ++ HiddenBorrowDoor.decls
  let (g, i) := globalsAfter {} (p.filterMap fun d => (resolveProgram p d).toOption)
  { globals := g, inds := i, env := #[{}] }

/-- The run of `t` from `stHB`, checked (`typed`) or not: its value, or its error. -/
def hbRun (typed : Bool) (t : Term) : String :=
  match (runMachine (Ochr.eval 1000 typed t) (stHB ()) 1000000).1 with
  | .ok (v, _) _ => s!"ok {v}"
  | .fail (.error m _) => m
  | .fail (.stuck _) => "stuck"
  | .exhausted m => s!"exhausted {m}"

/-- `(Π(n : &Nat). &Nat : Type)`: a function type under an ascription, which reads as data. -/
def hbTy : Term := .ascribe (.pi [⟨"n"⟩] [.ref .nat] (.ref .nat)) (.sort 1)
/-- `let w = 0; let f = (Id1 : hbTy); let y = f(&w); ()`, `y` annotated `&Nat` when `ann`. -/
def hbLet (ann : Bool) : Term :=
  let c : Term := .call (.place (.var 0)) [.borrow (.var 1)] false
  .letIn ⟨"w"⟩ .zero (.letIn ⟨"f"⟩ (.ascribe (.const "Id1") hbTy)
    (.letIn ⟨"y"⟩ (if ann then .ascribe c (.ref .nat) else c) .tt))

-- unchecked: (F5); before D172 `ok ()` (a borrow bound at a reading of data)
#guard hbRun false (hbLet false) ==
  "INTERNAL [D159] y is bound to borrow_2 0, which does not fit its declared reading other (a borrow at a reading that is not a borrow) (D159: a value enters a binding only where its declared reading fits it; this is a fault of the checker, please report)"
-- checked: D172's message; before D172 `ok ()`
#guard (hbRun true (hbLet false)).startsWith
  "[D172] y is a borrow (its type &Nat), but its declared type does not read as one"
-- the way out: annotated, both runs
#guard hbRun false (hbLet true) == "ok ()"
#guard hbRun true (hbLet true) == "ok ()"

-- the binding test alone (`fitAt`, an unchecked run's): a borrow at a reading of data, of a
-- function, of `Unit`, through a mark; a borrow at a reading of a borrow and at an unknown reading
-- fits, and so does a loan at a reading of data
#guard fitAt .other (.borrow 1 .zero) ==
  "INTERNAL [D159] f is bound to borrow_1 0, which does not fit its declared reading other (a borrow at a reading that is not a borrow) (D159: a value enters a binding only where its declared reading fits it; this is a fault of the checker, please report)"
#guard (fitAt (.pi (.ref .other)) (.borrow 1 .zero)).startsWith "INTERNAL [D159] f is bound to borrow_1 0, which does not fit its declared reading pi ref other (a borrow at a reading that is not a borrow)"
#guard (fitAt .unit (.borrow 1 .zero)).startsWith "INTERNAL [D159] f is bound to borrow_1 0, which does not fit its declared reading unit (a borrow at a reading that is not a borrow)"
#guard (fitAt .other (.gloan 2 (.borrow 1 .zero))).startsWith "INTERNAL [D159] f is bound to lent_2 (borrow_1 0), which does not fit its declared reading other (a borrow at a reading that is not a borrow)"
#guard fitAt (.ref .other) (.borrow 1 .zero) == "ok"
#guard fitAt .any (.borrow 1 .zero) == "ok"
#guard fitAt .other (.loan 1) == "ok"

end Ochr.Units

/-! ## An equation holds no loan and no mark (D173)

`mkEqM` builds the type `Eq(A, a, b)`, and takes apart an equation between constructor values
([Eq-inj]) into the equations of their fields, at field types it evaluates in the run's state
(`fieldTypesOf`): a field type that reads a global (the evaluator's constant arm returns its value
untested, D169) or an earlier field. An equation is a type, and a value that enters a type holds no
loan and no mark (D156): its final `.tEq` is now tested, and every equation `mkEqM` returns is that
one, `⊤`, `⊥`, or a conjunction of the equations its recursive calls returned. Pinned from
hand-built states (the surface writes none of them: no checked global holds a loan, D169); each
attack built its equation, loan or mark included, on main's checker. -/

namespace Ochr.Units

def d173 : String :=
  "(D173: an equation is a type, and a value that enters a type or a record holds no loan and no mark, D156; please report)"
def e173DN : IndDecl := { name := "DN", params := [(⟨"n"⟩, .nat)], ctors := [("MkDN", [("m", .nat)])], nestable := [false] }
def e173DN2 : IndDecl :=
  { name := "DN2", params := [(⟨"a"⟩, .nat), (⟨"b"⟩, .nat)], ctors := [("MkDN2", [("m", .nat)])], nestable := [false, false] }
/-- `MkWG(f : DN(g))`: a field type that reads the global `g`. -/
def e173WG : IndDecl := { name := "WG", ctors := [("MkWG", [("f", .tind "DN" [.const "g"])])] }
/-- `MkDG(k : Nat, f : DN2(k, g))`: a dependent constructor whose later field's type reads the
earlier field and the global. -/
def e173DG : IndDecl := { name := "DG", ctors := [("MkDG", [("k", .nat), ("f", .tind "DN2" [.place (.var 1), .const "g"])])] }
/-- `MkWP(f : DN(0))`, the control. -/
def e173WP : IndDecl := { name := "WP", ctors := [("MkWP", [("f", .tind "DN" [.zero])])] }
/-- The inductives above, `g := S(loan_1)` (when `loan`) or `0`, and two unknowns of `Nat`. -/
def e173St (loan : Bool) : MState :=
  { inds := [e173DN, e173DN2, e173WG, e173DG, e173WP], env := #[{}], absTy := #[.tNat, .tNat], nextAbs := 2,
    absDecl := #[.other, .other],
    globals := [{ name := "g", ty := .tNat, fn? := none, val := if loan then .succ (.loan 1) else .zero }] }
def e173C (t c : String) (fs : List Value) : Value := .ind t 0 ⟨c⟩ [] fs
def e173Eq (st : MState) (A a b : Value) : Option Value := (okAt (mkEqM 1000 A a b) st).map (·.1)
def e173Err (st : MState) (A a b : Value) : Option String := errAt (mkEqM 1000 A a b) st

-- at loan arguments, from the empty state (the proof lane's `mc9/P1`): before, `Eq(Nat, loan_1, loan_2)`
#guard e173Err {} .tNat (.loan 1) (.loan 2) == some s!"INTERNAL [Eq] the equation Eq(Nat, loan_1, loan_2) holds a loan or a mark {d173}"
-- a loan or a mark as one side: before, built
#guard e173Err (e173St false) .tNat (.succ (.loan 1)) (.abs 0) == some s!"INTERNAL [Eq] the equation Eq(Nat, S(loan_1), σ0) holds a loan or a mark {d173}"
#guard e173Err (e173St false) .tNat (.gloan 2 .zero) (.abs 0) == some s!"INTERNAL [Eq] the equation Eq(Nat, lent_2 0, σ0) holds a loan or a mark {d173}"
-- [Eq-inj] at loan-free sides, the field type reading a global that holds a loan: before,
-- `Eq(DN(S(loan_1)), σ0, σ1)`
#guard e173Err (e173St true) (.tInd "WG" []) (e173C "WG" "MkWG" [.abs 0]) (e173C "WG" "MkWG" [.abs 1]) ==
  some s!"INTERNAL [Eq] the equation Eq(DN(S(loan_1)), σ0, σ1) holds a loan or a mark {d173}"
-- [Eq-inj] at a dependent constructor (its index field convertible), the same: before, `Eq(DN2(0, S(loan_1)), σ0, σ1)`
#guard e173Err (e173St true) (.tInd "DG" []) (e173C "DG" "MkDG" [.zero, .abs 0]) (e173C "DG" "MkDG" [.zero, .abs 1]) ==
  some s!"INTERNAL [Eq] the equation Eq(DN2(0, S(loan_1)), σ0, σ1) holds a loan or a mark {d173}"
-- controls, the same before and after: the global loan-free; a loan in convertible sides is `⊤`
-- (no equation is built); `S` taken apart; distinct constructors `⊥`; [Eq-inj] at the control
-- declaration and at the dependent one with distinct fields
#guard e173Eq (e173St false) (.tInd "WG" []) (e173C "WG" "MkWG" [.abs 0]) (e173C "WG" "MkWG" [.abs 1]) ==
  some (.tEq (.tInd "DN" [.zero]) (.abs 0) (.abs 1))
#guard e173Eq (e173St false) (.tInd "DG" []) (e173C "DG" "MkDG" [.zero, .abs 0]) (e173C "DG" "MkDG" [.zero, .abs 1]) ==
  some (.tEq (.tInd "DN2" [.zero, .zero]) (.abs 0) (.abs 1))
#guard e173Eq {} .tNat (.succ (.loan 1)) (.succ (.loan 1)) == some vTrue
#guard e173Eq (e173St false) .tNat (.succ (.abs 0)) (.succ (.abs 1)) == some (.tEq .tNat (.abs 0) (.abs 1))
#guard e173Eq {} .tNat .zero (.succ .zero) == some vFalse
#guard e173Eq (e173St true) (.tInd "WP" []) (e173C "WP" "MkWP" [.abs 0]) (e173C "WP" "MkWP" [.abs 1]) ==
  some (.tEq (.tInd "DN" [.zero]) (.abs 0) (.abs 1))
#guard e173Eq (e173St true) (.tInd "DG" []) (e173C "DG" "MkDG" [.zero, .zero]) (e173C "DG" "MkDG" [.zero, .succ .zero]) == some vFalse

end Ochr.Units

/-! ## A sealed program's re-run starts in the runtime mode (D174)

`nfSealed` re-runs a sealed program's text from an empty Ω. Since D174 its start state also clears
every one-shot flag `evalAt` reads at entry as the evaluated term's own (`headEval`, `tailDecl`,
`tailNext`, `wantTy`, `deferCallTy`) and the triggering context's reading modes (`copying`,
`inPlace`). Before, it kept the triggering state's: a refinement or an [End] reached from a copying
read (`clone`, an observation's `peek`) re-ran the program with copying reads (19 definitions of the
suite did so at their first re-run, every one with the same verdict either way). Each run below
starts `nfSealed` from a hand-built state with one of them raised, on a text whose run differs under
it, and now runs as from the plain state, its control; the comment says what main's checker
(47f0deca3) did. `deferCallTy` changes a run only together with `wantTy` (`callFn` defers a type it
was asked for). The six fields `evalAt` overwrites before any read (`typing`, `curDecl`, `curTail`,
`wantHere`, `deferHere`, `callTyLater`) are pinned as not inherited in effect: the same runs, the
same results, before and after. -/

namespace Ochr.Units

/-- How `nfSealed t` ends from `s`. -/
def d174Res (s : MState) (t : Term) : String :=
  match (runMachine (Ochr.nfSealed 1000 t) s 100000).1 with
  | .ok v _ => s!"ok {v}"
  | .fail (.error m _) => s!"error {m}"
  | .fail _ => "stuck"
  | .exhausted m => s!"exhausted {m}"

/-- The type the re-run's top term returned (dev tooling's record of its exit at depth 1). -/
def d174Ty (s : MState) (t : Term) : Option (Option Value) :=
  let s := { s with cfg := { s.cfg with recordDeep := true } }
  let log := (runMachine (Ochr.nfSealed 1000 t) s 100000).2.2
  (log.toList.filterMap fun e => match e with
    | .deep true (some (_, T)) st => if st.depth == 1 then some T else none
    | _ => none).getLast?

/-- `let x = 0; let y = x; x`: `x` is moved by its first read, and read again. -/
def d174Twice : Term := .letIn ⟨"x"⟩ .zero (.letIn ⟨"y"⟩ (.place (.var 0)) (.place (.var 1)))
/-- The same over `σ0`, sealed: a refinement `σ0 := 0` re-runs it. -/
def d174TwiceS : Value := .sealed (.letIn ⟨"x"⟩ (.val (.abs 0)) (.letIn ⟨"y"⟩ (.place (.var 0)) (.place (.var 1))))
/-- `(lent_3 0 : Eq(Nat, 0, 0))`: a proof by its declared type, which the pre-pass erases. -/
def d174Mark : Term := .ascribe (.val (.gloan 3 .zero)) (.eq .nat .zero .zero)
/-- `let x = 0; let r = &x; let z = 0; match z { Z => (*r := 1; x), S _ => (*r := 1; x) }`: the
match is not in tail position, so its entry accesses its captures, `x` among them, which ends `r`'s
borrow before the arm writes through it. -/
def d174Entry : Term := .letIn ⟨"x"⟩ .zero (.letIn ⟨"r"⟩ (.borrow (.var 0)) (.letIn ⟨"z"⟩ .zero
  (.matchNat (.var 0) (.seq (.assign (.deref (.var 1)) (.succ .zero)) (.place (.var 2)))
    (.seq (.assign (.deref (.var 1)) (.succ .zero)) (.place (.var 2))))))
/-- `(λ(n : Nat). n)(0)`. -/
def d174Id : Term := .call (.fix ⟨"f"⟩ [⟨"n"⟩] [.nat] .nat none (.place (.var 0))) [.zero] false

def d174Moved : String := "error [Read] x was moved out or its borrow ended (reading ⊥)"
def d174NoR : String := "error no such place *r: its path does not exist in ⊥"

-- the controls: the plain state
#guard d174Res {} d174Twice == d174Moved
#guard d174Res {} .zero == "ok 0"
#guard d174Res {} d174Mark == "error " ++ d156Val
#guard d174Res {} d174Entry == d174NoR
#guard d174Ty {} d174Id == some none
#guard (errAt (Ochr.substV 1000 (.abs 0) .zero d174TwiceS) bdSt0).map ("error " ++ ·) == some d174Moved
-- `copying` and `inPlace` (main: `ok 0`, the second read of `x` reading what the first copied or
-- read in place); and the same under the refinement `σ0 := 0` from a copying read (main: `0`)
#guard d174Res { copying := true } d174Twice == d174Moved
#guard d174Res { inPlace := true } d174Twice == d174Moved
#guard (errAt (Ochr.substV 1000 (.abs 0) .zero d174TwiceS) { bdSt0 with copying := true }).map ("error " ++ ·) == some d174Moved
-- `tailDecl`: a pending reading `Prop` (main: "INTERNAL [pre-pass] 0: erased/proof = (true, true) by its
-- declared type, (false, false) after running")
#guard d174Res { tailDecl := some .prop } .zero == "ok 0"
-- `headEval`: the pre-pass erases the proof, so its embedded mark is read in an erased position
-- (main: the pre-pass skipped, the mark returned, "INTERNAL [Seal] … computed lent_3 0, which holds a
-- loan or a mark")
#guard d174Res { headEval := true } d174Mark == "error " ++ d156Val
-- `tailNext`: the match is not the tail of a body (main: in tail position, no entry access, `ok 1`)
#guard d174Res { tailNext := true } d174Entry == d174NoR
-- `wantTy`, and `deferCallTy` with it: the re-run's type is not read (main: `Nat` with `wantTy`
-- alone, computed; none with both, deferred)
#guard d174Ty { wantTy := true } d174Id == some none
#guard d174Ty { wantTy := true, deferCallTy := true } d174Id == some none
#guard d174Ty { deferCallTy := true } d174Id == some none
-- not inherited in effect (the same before D174): `evalAt` overwrites each before any read
#guard d174Res { typing := true } d174Twice == d174Moved
#guard d174Res { curDecl := some .prop } .zero == "ok 0"
#guard d174Res { curTail := true } d174Entry == d174NoR
#guard d174Ty { wantHere := true } d174Id == some none
#guard d174Ty { deferHere := true } d174Id == some none
#guard d174Ty { callTyLater := some (.tUnit, []) } d174Id == some none
#guard d174Res { callTyLater := some (.tUnit, []) } d174Twice == d174Moved

end Ochr.Units

/-! ## The two loan tests of D156 in every position (D175)

D156 tested two things in an erased position only: that what an access leaves at a place it reads,
borrows or captures holds no loan and no mark (`accessInside`, once it has ended every live one: one
left is dead), and that an embedded value holds none (`evalCore`'s `.val`). In the runtime mode
nothing stood there but `readPlace`'s D111 assertion, which looks at loans outside sealed programs
and not at marks, so from a hand-built state the evaluator RETURNED a dead loan or mark (the proof
lane's states): `loan_5` from the empty state, a binding's dead mark `lent_5 0` read or borrowed
with the mark inside, a sealed program with a dead hole likewise. Since D175 both tests run in every
position. Pinned here, with the erased flag down, from states with no borrow in Ω (every loan and
mark dead): the proof lane's states, and a read, a borrow, a capture and an embedded value each of
a dead loan, a dead mark and a sealed program with a dead hole, typed and untyped. The comments say
what the checker before D175 (f81ed0543) did. Controls: the same places LIVE-lent (the access ends
the borrow and returns what the borrow left; nothing fires), among them a sealed program whose hole
is still lent (never run while lent, D97: the access ends its borrow, which fills the hole and runs
it), a copying read (erased, so tested before D175 too), and clean values. No program reaches a dead
loan or mark at a read or an embedded value: every verdict, message and derivation line of the
suite and the case studies is the same. -/

namespace Ochr.Units

/-- `x ↦ v`, `x : Nat`, variable 0; with `live`, also `r ↦ borrow_5 0 : &Nat` (variable 1), so that a
loan or a mark labelled 5 in `v` is live; without it, dead. -/
def d175St (v : Value) (live : Bool := false) : MState :=
  { nextLoan := 6,
    env := #[{ binds := (if live then #[{ hint := ⟨"r"⟩, ty := some (.tRef .tNat), val := .borrow 5 .zero }] else #[]) ++
      #[{ hint := ⟨"x"⟩, ty := some .tNat, val := v }] }] }
/-- A dead loan, a dead mark, a sealed program with a dead hole (each labelled 5). -/
def d175Dead : List Value := [.loan 5, .gloan 5 .zero, .sealed (.succ (.val (.loan 5)))]
/-- A read of `x`, its borrow, a closure capturing it (`cloXc`, whose body clones it). -/
def d175Ops : List Term := [.place (.var 0), .borrow (.var 0), cloXc]

-- the proof lane's states (from the empty state, or `x ↦ v` with no stored type; untyped): an
-- embedded loan, an embedded mark (before: returned, `loan_5`, `lent_5 0`); a binding holding a
-- dead mark or a sealed program with a dead hole, read and borrowed (before: returned, `lent_5 0`
-- and `borrow_0 (lent_5 0)`, the program and its borrow); an embedded loan beside the dead mark
def d175E (v : Value) : MState := { env := #[{ binds := #[{ hint := ⟨"x"⟩, ty := none, val := v }] }] }
#guard [Value.loan 5, .gloan 5 .zero].all fun v => errAt (Ochr.eval 100 false (.val v) none none) {} == some d156Val
#guard [Value.gloan 5 .zero, .sealed (.succ (.val (.loan 5)))].all fun v =>
  [Term.place (.var 0), .borrow (.var 0)].all fun t => errAt (Ochr.eval 100 false t none none) (d175E v) == some (d156Access "x")
#guard errAt (Ochr.eval 100 false (.val (.loan 5)) none none) (d175E (.gloan 5 .zero)) == some d156Val
-- a read, a borrow and a capture of each dead value, typed and untyped: the access's test (before: the
-- read of the dead loan met D111's assertion, the reads of the mark and of the program returned them,
-- each borrow returned `borrow_6 v`, each capture met the closure's test, D167)
#guard [true, false].all fun ty => d175Dead.all fun v => d175Ops.all fun t =>
  errAt (Ochr.eval 100 ty t none none) (d175St v) == some (d156Access "x")
-- ... each embedded, typed and untyped: the embedded value's test (before: returned untyped; typed,
-- the loan and the program failed "cannot infer the type of the value …", the mark was returned at
-- `Nat`)
#guard [true, false].all fun ty => d175Dead.all fun v =>
  errAt (Ochr.eval 100 ty (.val v) none none) (d175St v) == some d156Val
-- ... a copying read of the dead mark: erased, so the access's test before D175 too (its message then
-- D156's)
#guard [true, false].all fun ty =>
  errAt (Ochr.eval 100 ty (.prim "clone" [.place (.var 0)]) none none) (d175St (.gloan 5 .zero)) == some (d156Access "x")

/-- What the run of `t` from `st` returns, if it succeeds. -/
def d175Ok (ty : Bool) (t : Term) (st : MState) : Option Value := (okAt (Ochr.eval 100 ty t none none) st).map (·.1.1)

-- controls, LIVE-lent (`r ↦ borrow_5 0`): the access ends borrow 5 and nothing fires. The loan and the
-- mark leave `0`; the sealed program's hole is filled with `0` and the program runs, `S(0)`
#guard [true, false].all fun ty => [(Value.loan 5, Value.zero), (.gloan 5 .zero, .zero),
    (.sealed (.succ (.val (.loan 5))), .succ .zero)].all fun (v, c) =>
  d175Ok ty (.place (.var 0)) (d175St v true) == some c &&
  d175Ok ty (.borrow (.var 0)) (d175St v true) == some (.borrow 6 c) &&
  (match d175Ok ty cloXc (d175St v true) with
   | some (.clo cs _ _) => cs == [c]
   | _ => false)
-- ... an embedded loan is refused live or dead (before: returned): a text with a hole is never run
-- (D97), so no run meets one
#guard [true, false].all fun ty => errAt (Ochr.eval 100 ty (.val (.loan 5)) none none) (d175St .zero true) == some d156Val
-- ... clean values: read, borrowed, captured, embedded
#guard [true, false].all fun ty =>
  d175Ok ty (.place (.var 0)) (d175St .zero) == some .zero &&
  d175Ok ty (.borrow (.var 0)) (d175St .zero) == some (.borrow 6 .zero) &&
  (match d175Ok ty cloXc (d175St .zero) with
   | some (.clo cs _ _) => cs == [.zero]
   | _ => false) &&
  d175Ok ty (.val (.succ .zero)) (d175St .zero) == some (.succ .zero)

end Ochr.Units

/-! ## A sealed program's re-run returns no borrow (D176)

D163 tests, where a re-run's value goes back where the sealed program stood, that it is not a borrow
type and holds no loan and no mark. A borrow VALUE in it was not tested, and the consistency proof's
fact that a value waiting on the temporary stack holds no borrow below its root, kept by the
checker's rewrites, rests on a re-run's value holding none (the proof lane's finding (R): `S(σ0)`
became `S(borrow_1 0)` under the substitution `σ0 := borrow_1 0`). Since D176 the one walk looks for a
loan, a mark or a borrow, and the message says which. No re-run of a program returns one: [Close]'s
texts end in a copying read of a cell (a fill's, a borrow result's `peek(*r)`) or in the call of a
result that is not a borrow, data holds no borrow (D48), and a borrow the run makes ends at its
local's drop at the latest (pinned in section D163). Pinned from hand-built texts and globals, the
comments saying what the checker before D176 (D175's) did: an embedded borrow at the root and below
it, a global holding one read by the constant's arm (the embedded value's test, D175, looks for
loans and marks only), and a substitution of a borrow for an unknown re-running the text; a borrow
holding a mark gives D163's message. Controls: a re-run computing `0`, through a borrow it makes
and ends, a global holding a number. -/

namespace Ochr.Units

def d176 (v : String) : String :=
  s!"INTERNAL [Seal] a sealed program's re-run computed {v}, which holds a borrow (D176: a re-run of a text with no hole starts from an empty state, so every borrow it makes ends inside it and none comes back; please report)"
/-- The globals `g ↦ v`, `g : T`. -/
def d176G (v T : Value) : MState := { globals := [{ name := "g", ty := T, fn? := none, val := v }] }

-- an embedded borrow at the root and below it (before: returned, `borrow_5 0`, `S(borrow_5 0)`)
#guard errAt (Ochr.nfSealed 100 (.val (.borrow 5 .zero))) {} == some (d176 "borrow_5 0")
#guard errAt (Ochr.nfSealed 100 (.val (.succ (.borrow 5 .zero)))) {} == some (d176 "S(borrow_5 0)")
-- a global holding one, read by the constant's arm (before: returned)
#guard errAt (Ochr.nfSealed 100 (.const "g")) (d176G (.borrow 5 .zero) (.tRef .tNat)) == some (d176 "borrow_5 0")
-- the substitution `σ0 := borrow_5 0` into `⌈σ0⌉` and `⌈S(σ0)⌉` re-runs them (before: returned)
#guard errAt (Ochr.substV 100 (.abs 0) (.borrow 5 .zero) (.sealed (.val (.abs 0)))) bdSt0 == some (d176 "borrow_5 0")
-- ... `⌈S(σ0)⌉`'s re-run meets `S`'s own test since D177, first (before: D176's, `S(borrow_5 0)`); D176's is
-- reached by the same substitution into the embedded value `⌈⌜S(σ0)⌝⌉`, which the re-run returns as it is
#guard errAt (Ochr.substV 100 (.abs 0) (.borrow 5 .zero) (.sealed (.succ (.val (.abs 0))))) bdSt0 ==
  some "INTERNAL [Succ] the argument of S is the borrow borrow_5 0 (D177: no borrows inside data, tested where data is built; please report)"
#guard errAt (Ochr.substV 100 (.abs 0) (.borrow 5 .zero) (.sealed (.val (.succ (.abs 0))))) bdSt0 == some (d176 "S(borrow_5 0)")
-- ... a borrow whose content holds a mark: D163's message, as before
#guard errAt (Ochr.nfSealed 100 (.const "g")) (d176G (.borrow 5 (.gloan 3 .zero)) (.tRef .tNat)) ==
  some "INTERNAL [Seal] a sealed program's re-run computed borrow_5 (lent_3 0), which holds a loan or a mark (D163: a re-run of a text with no hole starts from an empty state, so every borrow it makes ends inside it; please report)"
-- controls: a re-run computing `0` (directly; through a borrow of its own cell, read back by `peek`
-- and ended at the drop, as [Close]'s borrow result's text does); a global holding a number; the
-- substitution `σ0 := 0`
#guard (okAt (Ochr.nfSealed 100 .zero) {}).map (·.1) == some .zero
#guard (okAt (Ochr.nfSealed 100 (.letIn ⟨"c"⟩ .zero (.letIn ⟨"r"⟩ (.borrow (.var 0)) (.prim "peek" [.place (.deref (.var 0))])))) {}).map (·.1) ==
  some .zero
#guard (okAt (Ochr.nfSealed 100 (.const "g")) (d176G (.succ .zero) .tNat)).map (·.1) == some (.succ .zero)
#guard (okAt (Ochr.substV 100 (.abs 0) .zero (.sealed (.succ (.val (.abs 0))))) bdSt0).map (·.1) == some (.succ .zero)

end Ochr.Units

/-! ## No borrows inside data, tested where data is built (D177)

A borrow sits only at a value's root (D48: `&` is only ever the whole type of a parameter, a result or
an annotated term; D111: no borrow below a root in Ω). A checked run refuses a borrow inside data by
its type checks; an unchecked run (a body run in place, a comparison's generic call, a sealed
program's re-run) had nothing, and the consistency proof's invariant ("a waiting value has no borrow
below its root") is a fact about the checker alone. Since D177 the core tests it where data is built,
in every run, after a checked run's own tests (so a user's type error keeps its message): `S`'s
argument, a constructor's fields, a data type's or a constructor's written parameters, an equation's
type and sides, an assignment below a root, and a closure's, a Π-type's or a stuck block's function's
code (D167's walk, with D176's predicate). Pinned on the proof lane's states (`mc12/D1.lean`), from
which the checker before D177 built, untyped, `S(borrow_5 0)`, `mk(borrow_5 0)`, `Q.mk` recording the
parameter `borrow_5 0`, the type `Q(borrow_5 0)`, the equation `Eq(Nat, borrow_5 0, 0)`, left
`r ↦ borrow_1 (borrow_5 0)` after `*r := &y` and `p ↦ mk(borrow_5 0)` after `p.0 := &y`, and returned
the closure `fix f (n : Nat) : Nat := borrow_1 0` (the comments say so row by row). Typed, each door
gives the user's error, as before. Controls: a borrow at a root (a `let`, a value in flight, an
argument, a binding read through, an equation between borrows' contents, data built from a
borrow's content) and a borrow assigned to a variable. -/

namespace Ochr.Units

/-- `P := mk(f : Nat)`; `Q (a : Nat) := mk`. -/
def u177P : IndDecl := { name := "P", ctors := [("mk", [("f", .nat)])] }
def u177Q : IndDecl := { name := "Q", params := [(⟨"a"⟩, .nat)], ctors := [("mk", [])] }
def u177B (n : String) (v : Value) (T : Value := .tNat) : Binding := { hint := ⟨n⟩, ty := some T, val := v }
/-- `x ↦ 0` (variable 1), `y ↦ 0` (variable 0). -/
def u177St0 : MState := { env := #[{ binds := #[u177B "x" .zero, u177B "y" .zero] }], nextLoan := 5, inds := [u177P, u177Q] }
/-- `z ↦ loan_1` (variable 2), `r ↦ borrow_1 0 : &Nat` (variable 1), `y ↦ 0` (variable 0). -/
def u177StR : MState :=
  { env := #[{ binds := #[u177B "z" (.loan 1), u177B "r" (.borrow 1 .zero) (.tRef .tNat), u177B "y" .zero] }],
    nextLoan := 5, inds := [u177P, u177Q] }
/-- `p ↦ mk(0) : P` (variable 1), `y ↦ 0` (variable 0). -/
def u177StP : MState :=
  { env := #[{ binds := #[u177B "p" (.ind "P" 0 ⟨"mk"⟩ [] [.zero]) (.tInd "P" []), u177B "y" .zero] }],
    nextLoan := 5, inds := [u177P, u177Q] }
def u177Err (typed : Bool) (t : Term) (st : MState) : Option String := errAt (Ochr.eval 100 typed t none none) st
def u177Ok (typed : Bool) (t : Term) (st : MState) : Option (Value × List Value) :=
  (okAt (Ochr.eval 100 typed t none none) st).map fun ((v, _), st') =>
    (v, st'.env.toList.flatMap fun fr => fr.binds.toList.map (·.val))
def d177 : String := "(D177: no borrows inside data, tested where data is built; "
/-- No value of Ω holds a borrow below its root (D111). -/
def u177Clean (vs : List Value) : Bool := vs.all fun v => !v.borrowBelowRoot

-- (A) `S(&x)` (before: `S(borrow_5 0)`); typed, the argument's type
#guard u177Err false (.succ (.borrow (.var 1))) u177St0 ==
  some s!"INTERNAL [Succ] the argument of S is the borrow borrow_5 0 {d177}please report)"
#guard u177Err true (.succ (.borrow (.var 1))) u177St0 == some "the argument of S has type &Nat, expected Nat"
-- (B) `P.mk(&x)` (before: `mk(borrow_5 0)`); typed, the field's type ([T-Ctor])
#guard u177Err false (.ctor "P" 0 ⟨"mk"⟩ [] [.borrow (.var 1)]) u177St0 ==
  some s!"INTERNAL [Ctor] field f of mk is the borrow borrow_5 0 {d177}please report)"
#guard u177Err true (.ctor "P" 0 ⟨"mk"⟩ [] [.borrow (.var 1)]) u177St0 == some "field f of mk has type &Nat, expected Nat"
-- (C) a written parameter: `Q.mk[&x]()` (before: `mk` recording `borrow_5 0`) and the type `Q(&x)` (before:
-- `Q(borrow_5 0)`); typed, the parameter's type (`checkParams`)
#guard [Term.ctor "Q" 0 ⟨"mk"⟩ [.borrow (.var 1)] [], .tind "Q" [.borrow (.var 1)]].all fun t =>
  u177Err false t u177St0 == some s!"INTERNAL [Param] the parameter borrow_5 0 of Q is a borrow {d177}please report)" &&
  u177Err true t u177St0 == some "the parameter a of Q has type &Nat, expected Nat"
-- (D) an equation's side, left and right (before: `Eq(Nat, borrow_5 0, 0)`); typed, the side's type
#guard u177Err false (.eq .nat (.borrow (.var 1)) .zero) u177St0 ==
  some s!"INTERNAL [Eq] the equation Eq(Nat, borrow_5 0, 0) holds a borrow {d177}an equation is a type; please report)"
#guard u177Err false (.eq .nat .zero (.borrow (.var 1))) u177St0 ==
  some s!"INTERNAL [Eq] the equation Eq(Nat, 0, borrow_5 0) holds a borrow {d177}an equation is a type; please report)"
#guard u177Err true (.eq .nat (.borrow (.var 1)) .zero) u177St0 == some "the left side of Eq has type &Nat, expected Nat"
#guard u177Err true (.eq .nat .zero (.borrow (.var 1))) u177St0 == some "the right side of Eq has type &Nat, expected Nat"
-- ... below a side's root, an equation rebuilt by a substitution `σ0 := S(borrow_5 0)` (before: built)
#guard errAt (Ochr.substV 100 (.abs 0) (.succ (.borrow 5 .zero)) (.tEq .tNat (.abs 0) (.abs 1)))
    { absTy := #[.tNat, .tNat], nextAbs := 2, absDecl := #[.other, .other] } ==
  some s!"INTERNAL [Eq] the equation Eq(Nat, S(borrow_5 0), σ1) holds a borrow {d177}an equation is a type; please report)"
-- (E) an assignment below a root: through a borrow, `*r := &y` (before: `r ↦ borrow_1 (borrow_5 0)`), and
-- into a field, `p.0 := &y` (before: `p ↦ mk(borrow_5 0)`); typed, the assigned value's type
#guard u177Err false (.seq (.assign (.deref (.var 1)) (.borrow (.var 0))) .tt) u177StR ==
  some s!"INTERNAL [Assign] the borrow borrow_5 0 is assigned below a root, at *r {d177}a borrow is assigned only to a variable; please report)"
#guard u177Err true (.seq (.assign (.deref (.var 1)) (.borrow (.var 0))) .tt) u177StR ==
  some "the assigned value has type &Nat, expected Nat"
#guard u177Err false (.seq (.assign (.proj 0 (.var 1)) (.borrow (.var 0))) .tt) u177StP ==
  some s!"INTERNAL [Assign] the borrow borrow_5 0 is assigned below a root, at p.f {d177}a borrow is assigned only to a variable; please report)"
#guard u177Err true (.seq (.assign (.proj 0 (.var 1)) (.borrow (.var 0))) .tt) u177StP ==
  some "the assigned value has type &Nat, expected Nat"
-- (F) a closure's code embedding a borrow (before: the closure returned), typed and untyped (the test
-- is before `checkFix`); a Π-type's; the stuck block's function, from a branch its arm's run does not take
#guard [true, false].all fun ty =>
  u177Err ty (.fix ⟨"f"⟩ [⟨"n"⟩] [.nat] .nat none (.val (.borrow 1 .zero))) u177St0 ==
    some s!"INTERNAL [Capture] the closure fix f (n : Nat) : Nat := borrow_1 0 holds a borrow {d177}a closure or a Π-type holds none; please report)" &&
  u177Err ty (.pi [⟨"n"⟩] [.nat] (.val (.borrow 1 .zero))) u177St0 ==
    some s!"INTERNAL [Capture] the Π-type Π(n : Nat). borrow_1 0 holds a borrow {d177}a closure or a Π-type holds none; please report)"
-- ... a borrow in the branch of an inner match on a known `0` that no run takes: since D188 that match is at the
-- tail of the block's arm and runs its live arm only, so the stuck block's function's test refuses the text, as
-- before D183 (D183 to D187: the arm was checked, and its type was not the other arm's, "the arms of a non-tail match
-- have different types (Nat and &Nat)"). A text no surface program writes: an embedded borrow; the function's test
-- where no arm is run first: a match on a known `0` in a run that is not type-checking (D183)
#guard errAt (Ochr.eval 100 true (sbMatch (.letIn ⟨"z"⟩ .zero (.matchNat (.var 0) .zero (.val (.borrow 1 .zero))))) none none) sbSt ==
  some "INTERNAL [Capture] the closure fix _ (n : Nat) : Nat := match n { Z => let z = 0; match z { Z => 0, S _ => borrow_1 0 }, S _ => 0 } holds a borrow (D177: no borrows inside data, tested where data is built; a closure or a Π-type holds none; please report)"
#guard errAt (Ochr.eval 100 false (sbMatch (.val (.borrow 1 .zero))) none none) sbStK ==
  some s!"INTERNAL [Capture] the closure fix _ (n : Nat) : uncheckedBlockType := match n \{ Z => borrow_1 0, S _ => 0 } holds a borrow {d177}a closure or a Π-type holds none; please report)"
-- ... a loan beside the borrow: D167's and D173's messages, as before (the walk says which it found)
#guard u177Err false (.fix ⟨"f"⟩ [⟨"n"⟩] [.nat] .nat none (.val (.borrow 1 (.gloan 2 .zero)))) u177St0 ==
  some s!"INTERNAL [Capture] the closure fix f (n : Nat) : Nat := borrow_1 (lent_2 0) {d167}"
#guard errAt (Ochr.substV 100 (.abs 0) (.borrow 5 (.loan 2)) (.tEq .tNat (.abs 0) (.abs 1)))
    { absTy := #[.tNat, .tNat], nextAbs := 2, absDecl := #[.other, .other] } ==
  some s!"INTERNAL [Eq] the equation Eq(Nat, borrow_5 loan_2, σ1) holds a loan or a mark {d173}"

-- controls, typed and untyped: a borrow at a root is legal everywhere. A `let`; a value in flight; an
-- argument; a binding read through; data built from a borrow's content; an equation between contents
#guard [true, false].all fun ty =>
  u177Ok ty (.letIn ⟨"r"⟩ (.borrow (.var 1)) .tt) u177St0 == some (.unit, [.zero, .zero]) &&
  (u177Ok ty (.borrow (.var 1)) u177St0).map (·.1) == some (.borrow 5 .zero) &&
  (u177Ok ty (.call (.fix ⟨"f"⟩ [⟨"q"⟩] [.ref .nat] .nat none .zero) [.borrow (.var 1)] false) u177St0).map (·.1) == some .zero &&
  (u177Ok ty (.prim "clone" [.place (.deref (.var 1))]) u177StR).map (·.1) == some .zero &&
  (u177Ok ty (.ctor "P" 0 ⟨"mk"⟩ [] [.prim "clone" [.place (.deref (.var 1))]]) u177StR).map (·.1) ==
    some (.ind "P" 0 ⟨"mk"⟩ [] [.zero]) &&
  (u177Ok ty (.succ (.prim "clone" [.place (.deref (.var 1))])) u177StR).map (·.1) == some (.succ .zero)
-- ... a borrow assigned to a variable: `r := &y` re-points `r` (its old borrow ends, `z` gets its `0` back)
#guard [true, false].all fun ty =>
  match u177Ok ty (.seq (.assign (.var 1) (.borrow (.var 0))) .tt) u177StR with
  | some (.unit, vs) => vs == [.zero, .borrow 5 .zero, .loan 5] && u177Clean vs
  | _ => false

end Ochr.Units

/-! ## A type is not a borrow value; a refinement holds no borrow (D178)

The two places D177's enumeration left (no borrows inside data, tested where data is built). (i)
`evalType` returned the value it took as a type as it was; since D178 that value is tested at its root
(a borrow is an internal error; below its root it is an evaluation's result, D177's invariant), at
every successful return, after the user's error for a term whose type is not a sort (D178 amended: the
first form tested only the branch where the typed evaluation gives no type, which no run reaches, since
every arm of the typed evaluator returns a type or fails). Pinned: a term whose type is not a sort (a
borrow value, a borrow, a number, a binding at `&Nat` holding a borrow) is the user's error, as before;
a binding at a sort holding a borrow (a hand-built state no program reaches) is now D178's error
(before the amendment: returned as a type); a sort-typed type is returned. (ii) `refine` tests the
value it substitutes into every position of the state and records (D171's walk, now D176's predicate):
a borrow at the root, below it, among a constructor value's parameters (which the printer does not
show: `TA(σ1)` there is `TA(borrow_5 0; σ1)`) or its fields, now D178's error (before: `y ↦ borrow_5 0`,
the temporary `S(borrow_5 0)` and `refs` recording it; with an equation among the stored types, D177's
test met it at the equation's rebuild). A loan or a mark beside the borrow keeps D171's message.
Through `ctorRefinement`, a scrutinee whose stored type holds a borrow: a split not in tail position
(before: D177's closure test, at the stuck block's function), in tail position and η in place,
evaluated, in tail position and `etaInPlace` itself (before: each accepted, `refs` and `etaRefs`
recording it). Controls: `0`, `S σ'`, the same splits at `S(0)`. -/

namespace Ochr.Units

def d178R (r σ : String) : String :=
  s!"INTERNAL [Split] the refinement {r} of σ{σ} holds a borrow (D178: a value that enters a record holds no borrow; no borrows inside data or types; please report)"
/-- A binding `x : T` holding `v`. -/
def u178B (T v : Value) : MState := { env := #[{ binds := #[{ hint := ⟨"x"⟩, ty := some T, val := v }] }] }
def u178Ty (t : Term) (st : MState) : Option Value := (okAt (evalType 100 t) st).map (·.1)

-- (i) a type that is not a sort, the user's error, before as after (first, a borrow included)
#guard errAt (evalType 100 (.val (.borrow 5 .zero))) {} == some "borrow_5 0 is not a type (it has type &Nat)"
#guard errAt (evalType 100 (.borrow (.var 0))) (u178B .tNat .zero) == some "&#0 is not a type (it has type &Nat)"
#guard errAt (evalType 100 (.place (.var 0))) (u178B .tNat .zero) == some "#0 is not a type (it has type Nat)"
#guard errAt (evalType 100 (.place (.var 0))) (u178B (.tRef .tNat) (.borrow 5 .zero)) ==
  some "#0 is not a type (it has type &Nat)"
-- ... a sort-typed value that is a borrow: D178's error (before the amendment: returned as a type)
#guard errAt (evalType 100 (.place (.var 0))) (u178B (.sort 1) (.borrow 5 .zero)) ==
  some "INTERNAL [Type] #0 is the borrow borrow_5 0, taken as a type (D178: a type is not a borrow value; no borrows inside data or types; please report)"
-- ... controls: a sort-typed type, a binding at a sort holding one
#guard u178Ty .nat {} == some .tNat
#guard u178Ty (.place (.var 0)) (u178B (.sort 1) .tNat) == some .tNat

/-- D171's state without the equation: `y : Nat` holding `σ0`, a waiting temporary `S(σ0) : Nat`. -/
def d178St : MState :=
  { env := #[{ binds := #[{ hint := ⟨"y"⟩, ty := some .tNat, val := .abs 0 }], temps := #[.succ (.abs 0)], tempTys := #[some .tNat] }],
    absTy := #[.tNat], nextAbs := 1, absDecl := #[.other], goal := some .tNat }
def d178B : Value := .borrow 5 .zero
/-- `d171SplitSt`'s state at `Two(S(0))`, with `σ1` declared. -/
def d178TwoSt : MState := { d171SplitSt "Two" (.succ .zero) with nextAbs := 2, absTy := #[.tInd "Two" [.succ .zero], .tNat] }

-- (ii) a borrow at the root and below it: now D178's error (before: `y ↦ borrow_5 0`, the temporary
-- `S(borrow_5 0)`, recorded; `y ↦ S(borrow_5 0)`, `S(S(borrow_5 0))`, recorded)
#guard errAt (refine 100 0 d178B) d178St == some (d178R "borrow_5 0" "0")
#guard errAt (refine 100 0 (.succ d178B)) d178St == some (d178R "S(borrow_5 0)" "0")
-- ... with an equation among the stored types, now D178's error first (before: D177's, at its rebuild)
#guard errAt (refine 100 0 d178B) d171St == some (d178R "borrow_5 0" "0")
-- ... among a constructor value's parameters and in its fields (before: recorded)
#guard errAt (refine 100 0 (d171TA d178B)) d178TwoSt == some (d178R "TA(σ1)" "0")
#guard errAt (refine 100 0 (.ind "Two" 0 ⟨"TA"⟩ [.succ .zero] [d178B])) d178TwoSt == some (d178R "TA(borrow_5 0)" "0")
-- ... a loan or a mark beside the borrow: D171's message, as before
#guard errAt (refine 100 0 (.succ (.borrow 5 (.loan 1)))) d178St == some (d171 "S(borrow_5 loan_1)" "0")
#guard errAt (refine 100 0 (.succ (.borrow 5 (.gloan 1 .zero)))) d178St == some (d171 "S(borrow_5 (lent_1 0))" "0")
-- through `ctorRefinement`, a scrutinee whose stored type holds a borrow: a split not in tail position
-- (before: D177's closure test), in tail position, η in place evaluated, in tail position and itself
-- (before: each accepted)
#guard errAt (Ochr.eval 100 true (d171Match "Two") none none) (d171SplitSt "Two" d178B) == some (d178R "TA(σ1)" "0")
#guard errAt (checkTail 100 (d171Match "Two") fun _ _ => pure ()) (d171SplitSt "Two" d178B) == some (d178R "TA(σ1)" "0")
#guard errAt (Ochr.eval 100 true (d171Match "One") none none) (d171SplitSt "One" d178B) == some (d178R "MkOne(σ1)" "0")
#guard errAt (checkTail 100 (d171Match "One") fun _ _ => pure ()) (d171SplitSt "One" d178B) == some (d178R "MkOne(σ1)" "0")
#guard errAt (etaInPlace 100 0 d171One [d178B]) (d171SplitSt "One" d178B) == some (d178R "MkOne(σ1)" "0")
-- controls, before as after: `0`; the splits at `S(0)` (D171's section has `S σ'` and the clean value)
#guard (okAt (refine 100 0 .zero) d178St).map (fun (_, s) => (s.env[0]!.binds[0]!.val, s.env[0]!.temps[0]!, s.refs)) ==
  some (.zero, .succ .zero, [(0, .zero)])
#guard (okAt (Ochr.eval 100 true (d171Match "Two") none none) (d171SplitSt "Two" (.succ .zero))).isSome
#guard match okAt (checkTail 100 (d171Match "One") fun _ _ => pure ()) (d171SplitSt "One" (.succ .zero)) with
  | some (_, s) => s.refs.map (toString ·.2) == ["MkOne(σ1)"] && !s.refs.any (·.2.hasLoanMarkOrBorrow)
  | none => false

end Ochr.Units

/-! ## An unchecked embedded value returns no type where its context wants none (D179)

The evaluator's `.val` arm, in an unchecked run whose context does not read the value's type (`want`
down), returned the hint as the value's type, untested, under a comment saying that where nothing reads
the type it is not computed; the place arm and the unchecked ascription return none there. The
consistency proof's inversion of the arm (the type an embedded value returns is its own typing, or the
hint only where that typing gives none) was false of the checker at an unchecked sealed program under
an ascription whose own typing fails (`HashMapLookupTests.SlotGetMutRead` and `.SlotGetFind`: the hint
`List(Word × σ0)` returned). Since D179 the arm returns none there. Pinned from a hand-built state with
the hint `Unit` (the type of none of the values but the proof's and ⊥'s positions), for each kind of
value the checker embeds: a number, an unknown, a constructor value, a closure, a sealed program whose
own typing fails and one whose typing succeeds, a type, a proof, ⊥. Want down: none (before: `Unit`).
Want up, as before: the value's own type, else the hint (the proof, ⊥); the sealed program whose typing
fails fails. Without a hint, as before: none with want down. -/

namespace Ochr.Units

def u179St (w : Bool) : MState := { absTy := #[.tNat], nextAbs := 1, absDecl := #[.other], inds := [u177P], wantTy := w }
/-- `nope()`: a sealed program whose own typing fails (no global `nope`). -/
def u179Bad : Value := .sealed (.call (.const "nope") [] false)
/-- D182: a sealed program of a shape [Close] makes, `⌈(fix f (n : Nat) : Nat := n)(σ0)⌉`, typed by its
head's function type at its argument (before D182 the kind was `⌈S(σ0)⌉`, typed by a run of its text,
which since D182 is not a sealed program: no head call). -/
def u179Good : Value :=
  .sealed (.call (.val (.clo [] (.fix ⟨"f"⟩ [⟨"n"⟩] [.nat] .nat none (.place (.var 0))) [])) [.val (.abs 0)] true)
def u179Kinds : List Value :=
  [.succ .zero, .abs 0, .ind "P" 0 ⟨"mk"⟩ [] [.zero], .clo [] (.fix ⟨"f"⟩ [⟨"n"⟩] [.nat] .nat none .zero) [],
   u179Bad, u179Good, .tNat, .proof, .bot]
/-- The type the unchecked run of the embedded `v` returns, printed, if it succeeds. -/
def u179Ty (w : Bool) (v : Value) (hint : Option Value) : Option String :=
  (okAt (Ochr.eval 100 false (.val v) hint none) (u179St w)).map (toString ·.1.2)

-- want down: none for every kind, with the hint `Unit` (before: `Unit`) and without one (as before)
#guard u179Kinds.all fun v => u179Ty false v (some .tUnit) == some "none" && u179Ty false v none == some "none"
-- want up, as before: the value's own type, else the hint; the sealed program that has no type fails
#guard u179Kinds.map (u179Ty true · (some .tUnit)) ==
  [some "(some Nat)", some "(some Nat)", some "(some P)", some "(some (Π(n : Nat). Nat))", none, some "(some Nat)",
   some "(some Type)", some "(some Unit)", some "(some Unit)"]
-- (D182: `nope()` is not of a shape [Close] makes, an internal error; before, its typing run failed,
-- "unknown constant nope")
#guard (errAt (Ochr.eval 100 false (.val u179Bad) (some .tUnit) none) (u179St true)).map
  (·.startsWith "INTERNAL [Sealed-type] the sealed program") == some true
#guard u179Kinds.map (u179Ty true · none) ==
  [some "(some Nat)", some "(some Nat)", some "(some P)", some "(some (Π(n : Nat). Nat))", none, some "(some Nat)",
   some "(some Type)", some "none", some "none"]

end Ochr.Units

/-! ## A match not in tail position is its block's call on every path (D183)

D180 marked, for a match not in tail position run on a known constructor, the places the stuck block
it would close off as takes by `&`, through a borrow variable's borrow (`joinEnds`' loop, static ends
rule 2). D183 removes that mimicry: on a known constructor the match IS its block's call, as on an
unknown one, and in a type-checking run every arm is checked first. The proof lane's hand-built states
(`mc14/J2.lean`) now meet the block. (A) `z ↦ loan_1`, `q ↦ borrow_1 0` (declared `Nat`, `&Nat` or
untyped), `y ↦ 0`, `n ↦ 0`, `match n { Z => &y, S _ => &q }`: typed, the dead arm `&q` is checked and
refused (D48), as at an unknown `n`; unchecked, no arm is checked, and the block cannot take `q` by `&`:
D48's [Borrow] at its argument where `q` is declared `Nat`, D166's assertion where it is declared `&Nat`
(a term no checked run reaches, as D177's (E)); the result lent as a call's (rule 1) where the dead
arm is `&*q`. (B) an arm that assigns a borrow into a place the block takes by `&` (`r := &w; &y`, `r`
declared `Nat`): unchecked, the assignment is through the block's `&` parameter, below a root, D177's
assertion (as (E)); `r` declared `&Nat` is taken by move (K1 (b)) and is `⊥` after the match. -/

namespace Ochr.Units


/-- (A): `z ↦ loan_1` (variable 3), `q ↦ borrow_1 0` declared `T` (variable 2), `y ↦ 0` (1), `n ↦ 0` (0). -/
def u180A (T : Option Value) : MState :=
  { env := #[{ binds := #[{ hint := ⟨"z"⟩, ty := some .tNat, val := .loan 1 }, { hint := ⟨"q"⟩, ty := T, val := .borrow 1 .zero },
      { hint := ⟨"y"⟩, ty := some .tNat, val := .zero }, { hint := ⟨"n"⟩, ty := some .tNat, val := .zero }] }], nextLoan := 5 }
/-- (B): `r ↦ 0` declared `T` (variable 3), `y ↦ 0` (2), `w ↦ 0` (1), `n ↦ S(0)` (0). -/
def u180B (T : Option Value) : MState :=
  { env := #[{ binds := #[{ hint := ⟨"r"⟩, ty := T, val := .zero }, { hint := ⟨"y"⟩, ty := some .tNat, val := .zero },
      { hint := ⟨"w"⟩, ty := some .tNat, val := .zero }, { hint := ⟨"n"⟩, ty := some .tNat, val := .succ .zero }] }], nextLoan := 5 }
/-- `match n { Z => z, S _ => s }`, not in tail position: its result and Ω's values after. -/
def u180Run (ty : Bool) (z s : Term) (st : MState) : Option (Value × List Value) :=
  (okAt (Ochr.evalMatch 100 ty (.var 0) z s none false) st).map fun ((v, _), st') =>
    (v, st'.env.toList.flatMap fun fr => fr.binds.toList.map (·.val))
def u180Ty : List (Bool × Option Value) :=
  [(true, some .tNat), (false, some .tNat), (true, some (.tRef .tNat)), (false, some (.tRef .tNat)), (false, none)]
/-- `q` declared `&Nat`, typed and untyped: where `*q` is a place a typed run can read. -/
def u180TyRef : List (Bool × Option Value) := [(true, some (.tRef .tNat)), (false, some (.tRef .tNat))]

-- (A) the taken arm `&y`, the dead arm `&q`: refused where the block cannot take `q` by `&` (D187: at the capture, in every
-- run, with D48's message; before D187 a run that is not type-checking met D166's internal test)
#guard [(true, some Value.tNat), (false, some .tNat)].all fun (ty, T) =>
  errAt (Ochr.evalMatch 100 ty (.var 0) (.borrow (.var 1)) (.borrow (.var 2)) none false) (u180A T) ==
    some "[Borrow] a borrow of a borrow (&&T is outside the core)"
#guard u180TyRef.all fun (ty, T) =>
  errAt (Ochr.evalMatch 100 ty (.var 0) (.borrow (.var 1)) (.borrow (.var 2)) none false) (u180A T) ==
    some "&q: a borrow of a borrow-typed place"
-- ... the taken arm `&*q`: as above (the dead arm decides)
#guard u180TyRef.all fun (ty, T) =>
  errAt (Ochr.evalMatch 100 ty (.var 0) (.borrow (.deref (.var 2))) (.borrow (.var 2)) none false) (u180A T) ==
    some "&q: a borrow of a borrow-typed place"
-- ... control: the dead arm `&*q`: the result is lent `y` (by its loan) and `*q` (marked), as by D180
#guard u180TyRef.all fun (ty, T) =>
  match u180Run ty (.borrow (.var 1)) (.borrow (.deref (.var 2))) (u180A T) with
  | some (.borrow k .zero, vs) => vs == [.loan 1, .borrow 1 (.gloan k .zero), .gloan k (.loan k), .zero] && u177Clean vs
  | _ => false
-- ... the entry, before as after: it takes q by `&` (mode 1) and accesses it as `*q`, ending a live
-- reborrow of `*q` (`s ↦ borrow_2 0`, `q ↦ borrow_1 loan_2`)
-- (D184: `blockEntry` is gone, `J`'s computing path being its block's call too: the block's own entry,
-- its static join, its captures in order, and `entryAccess`)
#guard (okAt (do
      let mt := Term.matchNat (.var 0) (.borrow (.var 1)) (.borrow (.var 3))
      let (_, st) ← Ochr.staticJoin 100 mt
      let (caps, _, _) ← Ochr.blockCaptures 100 mt st
      let capsS := blockCapOrder caps
      Ochr.entryAccess 100 capsS
      pure capsS)
    { u180A (some (.tRef .tNat)) with
      env := #[{ binds := #[{ hint := ⟨"z"⟩, ty := some .tNat, val := .loan 1 },
        { hint := ⟨"q"⟩, ty := some (.tRef .tNat), val := .borrow 1 (.loan 2) }, { hint := ⟨"s"⟩, ty := some (.tRef .tNat), val := .borrow 2 .zero },
        { hint := ⟨"y"⟩, ty := some .tNat, val := .zero }, { hint := ⟨"n"⟩, ty := some .tNat, val := .zero }] }] }).map
    (fun (caps, st') => (caps.toList.map (·.2), st'.env.toList.flatMap fun fr => fr.binds.toList.map (·.val))) ==
  some ([1, 1, 0], [.loan 1, .borrow 1 .zero, .bot, .zero, .zero])
-- The block called in a run that is not type-checking (D183): `n ↦ 0` (variable 1), `m ↦ σ0` (0).
-- Its type is its body's, exactly where the match's type is wanted; a stuck body is stuck where the
-- match stands, never sealed (the enclosing call closes off, as before D183).
def u183St (want : Bool) : MState :=
  { env := #[{ binds := #[{ hint := ⟨"n"⟩, ty := some .tNat, val := .zero }, { hint := ⟨"m"⟩, ty := some .tNat, val := .abs 0 }] }],
    absTy := #[.tNat], nextAbs := 1, absDecl := #[.other], wantHere := want }
#guard (okAt (Ochr.evalMatch 100 false (.var 1) (.val (.succ .zero)) (.val .zero) none false) (u183St true)).map (·.1) ==
  some (.succ .zero, some .tNat)
#guard (okAt (Ochr.evalMatch 100 false (.var 1) (.val (.succ .zero)) (.val .zero) none false) (u183St false)).map (·.1) ==
  some (.succ .zero, none)
#guard match (runMachine (Ochr.evalMatch 100 false (.var 1) (.matchNat (.var 0) (.val (.succ .zero)) (.val .zero)) (.val .zero) none false) (u183St true) 100000).1 with
  | .fail (.stuck _) => true
  | _ => false
-- (B) unchecked: the arm assigns a borrow through the block's `&` parameter, below a root (D177's
-- assertion); typed, the user's error, as before
def u180BArm : Term := .seq (.assign (.var 3) (.borrow (.var 1))) (.borrow (.var 2))
#guard (errAt (Ochr.evalMatch 100 false (.var 0) (.borrow (.var 2)) u180BArm none false) (u180B (some .tNat))).any
  (·.startsWith "INTERNAL [Assign] the borrow borrow_")
#guard errAt (Ochr.evalMatch 100 true (.var 0) (.borrow (.var 2)) u180BArm none false) (u180B (some .tNat)) ==
  some "the assigned value has type &Nat, expected Nat"
-- ... control: `r` declared `&Nat` is taken by move (K1 (b)): `⊥` after the match, the result lent `y`
-- and `w`
#guard [true, false].all fun ty =>
  match u180Run ty (.borrow (.var 2)) u180BArm (u180B (some (.tRef .tNat))) with
  | some (.borrow k .zero, vs) => vs == [.bot, .gloan k (.loan k), .gloan k .zero, .succ .zero]
  | _ => false

end Ochr.Units

/-! ## An unchecked `rewrite` returns no type where its context wants none (D181)

The evaluator's `rewrite`/`rewriteR` arm, in an unchecked run, does not run the rewritten term: its
type is the goal it is checked against (D124: a proof has no typing of its own), the hint. It returned
the hint in every unchecked run, where the context reads the type (`want` up) and where it does not;
since D181 it returns none where nothing reads it, as every other arm does there (D179). Pinned from a
hand-built state: want down, none (before: the hint `Unit`); want up, the hint, as before; no hint,
none, as before. -/

namespace Ochr.Units

def urwSt (w : Bool) : MState := { absTy := #[.tNat], nextAbs := 1, absDecl := #[.other], wantTy := w }
def urwTy (nm : String) (w : Bool) (hint : Option Value) : Option String :=
  (okAt (Ochr.eval 100 false (.prim nm [.tt, .tt]) hint none) (urwSt w)).map (toString ·.1.2)

#guard ["rewrite", "rewriteR"].all fun nm =>
  urwTy nm false (some .tUnit) == some "none" && urwTy nm false none == some "none" &&
  urwTy nm true (some .tUnit) == some "(some Unit)" && urwTy nm true none == some "none"

end Ochr.Units

/-! ## An unchecked embedded value forces no deferred hint where its context wants none (D181)

D179 made the `.val` arm return no type in an unchecked run whose context does not read it (`want`
down), but the arm forced its hint first (`forceHint`: a called body's declared codomain at its
arguments, deferred, D124), computing a type it then dropped, though RULES says a hint nothing reads is
not computed. Since D181 it exits above `forceHint` (D175's loan test stays first). Pinned from a
hand-built state with a deferred hint whose forcing fails (`⋄hint` over `Nat`, not a function type) and
one whose forcing succeeds (over `Π(n : Nat). Nat` at `0`): want down, none, the failing one included
(before: "not a function type: Nat"); want up, as before (the failure; `Nat`). -/

namespace Ochr.Units

def ufhSt (w : Bool) : MState := { absTy := #[.tNat], nextAbs := 1, absDecl := #[.other], wantTy := w }
def ufhBad : Value := .sealed (.prim "⋄hint" [.val .tNat])
def ufhGood : Value := .sealed (.prim "⋄hint" [.val (.tPi [] (.pi [⟨"n"⟩] [.nat] .nat) []), .val .zero])
def ufhTy (w : Bool) (v h : Value) : Option String :=
  (okAt (Ochr.eval 100 false (.val v) (some h) none) (ufhSt w)).map (toString ·.1.2)

-- want down: none, the failing hint not forced (before: "not a function type: Nat")
#guard [Value.zero, .proof].all fun v => ufhTy false v ufhBad == some "none" && ufhTy false v ufhGood == some "none"
-- want up, as before: the failing hint fails; the other is the value's own type, or the hint's
#guard [Value.zero, .proof].all fun v =>
  errAt (Ochr.eval 100 false (.val v) (some ufhBad) none) (ufhSt true) == some "not a function type: Nat"
#guard ufhTy true .zero ufhGood == some "(some Nat)" && ufhTy true .proof ufhGood == some "(some Nat)"

end Ochr.Units

/-! ## A sealed program's type is read off its text (D182)

A sealed program's type is its head's function type at its arguments, read off the text [Close]
wrote (`Machine.sealedType`): the codomain for a result, the codomain's content for a borrow
result; a fill is its cell's own type, the type the cell was bound at (D190; D182 read the content
of the borrowed parameter's domain). Before D182 a text with no hole
was run in a checked run (`sealedType?`), which also compared each embedded argument's own type
with its parameter's. That check is gone: an argument was checked where its call was made (a
checked run) or the call was made in a run of checked code; the proof owes "a call closed off in a
run that is not type-checking has arguments of its parameters' types". The hand-built programs below
have arguments of the wrong types: before D182 refused at the read, now typed by their declaration
(the "before" outputs: `scratchpad/design1/P182-main.txt`). -/

namespace Ochr.Units

/-- `⌈Add(a, 0)⌉`, what [Close] leaves for a call of `Add : Π(x : Nat)(y : Nat). Nat`. -/
def d182Add (a : Value) : Value := .sealed (.call (.val (.gfn "Add")) [.val a, .val .zero] true)
/-- `⌈let c1 = (v : T); AddM(&c1, w); c1⌉`, `AddM`'s fill, its cell ascribed `T`. -/
def d182Fill (v T w : Value) : Value :=
  .sealed (.letIn ⟨"c1"⟩ (.ascribe (.val v) (.val T)) (.seq (.call (.val (.gfn "AddM")) [.borrow (.var 0), .val w] true) (.prim "peek" [.place (.var 0)])))
/-- `⌈let c1 = (σ0 : Nat); let r = TailM(&c1); peek(*r)⌉`, the content of `TailM`'s borrow result. -/
def d182Tail : Value :=
  .sealed (.letIn ⟨"c1"⟩ (.ascribe (.val (.abs 0)) (.val .tNat)) (.letIn ⟨"r"⟩ (.call (.val (.gfn "TailM")) [.borrow (.var 0)] true) (.prim "peek" [.place (.deref (.var 0))])))
def d182Ty (v : Value) : Option (Option Value) := (okAt (Ochr.valType? 1000 v) (st Nats 1)).map (·.1)

-- each shape, well typed: `Nat` (the result, the fill, the fill with its hole, the borrow result's content)
#guard [d182Add (.abs 0), N (.abs 0) .zero, B (.abs 0) (.loan 9), d182Tail].all (d182Ty · == some (some .tNat))
-- (a) an argument of the wrong type for its head: `()` and `⋆` for `x : Nat` in `Add`, `()` for
-- `y : Nat` in `AddM`'s fill: typed by the declaration, `Nat` (before D182: refused at the read, by
-- the typing run's argument check)
#guard [d182Add .unit, d182Add .proof, N (.abs 0) .unit].all (d182Ty · == some (some .tNat))
-- a cell ascribed a type that is not its parameter's: D190: the fill is its cell's type, the ascription
-- `Unit`, as the reference's `peek` reads it (D182 to D190: `AddM`'s `&Nat`'s content, the domain
-- reading; before D182: refused, the typing run's check of the ascription)
#guard d182Ty (d182Fill (.abs 0) .tUnit .zero) == some (some .tUnit)
-- a text of no shape [Close] makes (no head call): an internal error (before D182: `Nat`, by its run)
#guard (errAt (Ochr.valType? 1000 (.sealed (.succ (.val (.abs 0))))) (st Nats 1)).map
  (·.startsWith "INTERNAL [Sealed-type] the sealed program") == some true
-- the head's function type is its value's own: an unknown function `σ1 : Π(n : Nat). Nat` at `σ0`
#guard (okAt (Ochr.valType? 1000 (.sealed (.call (.val (.abs 1)) [.val (.abs 0)] true)))
  { st Nats 2 with absTy := #[.tNat, .tPi [] (.pi [⟨"n"⟩] [.nat] .nat) []] }).map (·.1) == some (some .tNat)

end Ochr.Units
