import Ochr.Test

/-!
# A read of a proof VARIABLE, attacked on the real checker (lead58, 2026-11-30; docs/31 D322)

The erased wrapper's first instance (docs/31 D320, `ProofVarTrueG`): at a read of a variable the table reads as a
proof, the checker's `evalAt` runs `evalCore` on a private copy (`inStatement`) and puts its environment back
(`env := before`); `evalCore`'s `.place` clause returns the binding's value at the binding's type. What the statement
assumes of the checker at such a read, pinned here at every located read of `h` (the states `recordStates` logs on
entry to `eval` and as it leaves it):
* the value returned is `⋆` (E2), and the type returned is the binding's STORED type, exactly (`b.ty = some T`);
* the binding holds `⋆`, is not a function's binding of itself (`recUid = none`), and has a stored type;
* the environment after the read is the environment before it (E1's `env := before`), and so is the goal.

The programs (D320's attack list): `V` (D320's term: a proof parameter whose stored type holds a stuck call); `Vp` (its
type an unknown proposition); `Vb` (read while a borrow of another parameter is live); `Vl` (captured by a λ, read in
the closure's body at its generic call); `Vc` (read inside the side of an `Eq` inside a `let`'s annotation: a private
copy inside a private copy); `Vs` (its type a stuck call `IfP(σ0)` refined by a split to `⊤` in one world and `False`
in the other); `Vk` (a `let`-bound copy of a proof, its stored type the one the erased run returned).
-/

open Ochr.Test

#guard_msgs (drop warning) in
ochr PVAtk {
  def IsZ (n : Nat) : Nat := match n { Z => Z, S(m) => Z, }
  def IfP (b : Nat) : Prop := match b { Z => True, S(m) => False, }
  def V (n : Nat) (h : Eq(Nat, IsZ(n), Z)) : Eq(Nat, IsZ(n), Z) := h
  def Vp (P : Prop) (h : P) : P := h
  def Vb (x : &Nat) (h : True) : True := (let r = &*x; h)
  def Vl (P : Prop) (h : P) : (Π(n : Nat). P) := λ(n : Nat) : P => h
  def Vc (P : Prop) (h : P) : True := (let e : Eq(P, h, h) = refl; refl)
  def Vs (b : Nat) (h : IfP(b)) : IfP(b) := match b { Z => h, S(m) => h, }
  def Vk (P : Prop) (h : P) : P := (let k = h; k)
  def D1 (n : Nat) (h : Eq(Nat, n, n)) : Nat := (let q = h; n)
  def C1 (m : Nat) : Nat := D1(m, refl)
}

namespace Ochr.Meaning.Steps.ProofVarAtk

open Ochr

-- every verdict as expected (all accepted)
#guard ((Ochr.Test.runWith (some Prelude) "PVAtk" PVAtk {} (located := false)).allAsExpected)

/-- The log of a definition's check, with every located term's state on entry and exit. -/
def logOf (nm : String) : List LogEntry :=
  let r := Ochr.Test.runWith (some Prelude) "PVAtk" PVAtk { recordStates := true } (located := true)
  match r.rows.find? (·.name == nm) with
  | some row => row.trace.toList
  | none => []

/-- What a state's environment holds, comparably: each frame's bindings (value, stored type) and temporaries. -/
def envKey (e : Env) : List (List (Value × Option Value) × List Value) :=
  e.toList.map fun fr => (fr.binds.toList.map fun b => (b.val, b.ty), fr.temps.toList)

/-- The innermost binding named `x`. -/
def bindNamed (st : MState) (x : String) : Option Binding :=
  st.env.toList.reverse.findSome? fun fr => fr.binds.toList.reverse.find? (·.hint.name == x)

/-- The state on entry to the evaluation whose exit is the `i`-th entry of the log, at location `l`. -/
def entryBefore (es : List LogEntry) (i : Nat) (l : Loc) : Option MState :=
  ((es.take i).reverse.find? fun e => match e with
    | .state l' false _ _ => l' == l
    | _ => false).bind fun e => match e with
    | .state _ _ _ st => some st
    | _ => none

/-- Every exit of an evaluation returning `⋆` at the stored type of the binding named `x`: whether the binding holds
`⋆`, is unmarked, and the environment and goal are the entry's. -/
def reads (nm x : String) : List Bool :=
  let es := logOf nm
  es.zipIdx.filterMap fun (e, i) => match e with
    | .state l true (some (.proof, some T)) st => match bindNamed st x with
      | some b =>
        if b.ty == some T then
          some (b.val == .proof && b.recUid == none &&
            (entryBefore es i l).any fun st₀ => envKey st₀.env == envKey st.env && st₀.goal == st.goal &&
              -- E1 (a): the kernel unchanged (the copy made no unknown, issued no label, recorded nothing)
              st₀.absTy == st.absTy && st₀.nextAbs == st.nextAbs && st₀.nextLoan == st.nextLoan &&
              st₀.neutrals == st.neutrals && st₀.etaRefs == st.etaRefs && st₀.refs == st.refs)
        else none
      | none => none
    | _ => none

/-- The stored type of `x` at each such read. -/
def readTys (nm x : String) : List Value :=
  (logOf nm).filterMap fun e => match e with
    | .state _ true (some (.proof, some T)) st => match bindNamed st x with
      | some b => if b.ty == some T then some T else none
      | none => none
    | _ => none

-- each read of the proof variable returns `⋆` at the binding's stored type, the binding holds `⋆`, unmarked, and the
-- environment and goal after the read are the entry's; one read each, two in `Vc` (both sides of the `Eq`) and `Vs`
-- (one per world); in `Vl` the read is of the closure's capture of `h` (named `κ`), in its body at the generic call
#guard reads "V" "h" == [true]
#guard reads "Vp" "h" == [true]
#guard reads "Vb" "h" == [true]
#guard reads "Vl" "κ" == [true]
#guard reads "Vc" "h" == [true, true]
#guard reads "Vs" "h" == [true, true]
#guard reads "Vk" "k" == [true]
-- the type returned is the stored type as stored: at `V` it holds the stuck call; at `Vs` the split refined it to `⊤`
-- in one world and `False` in the other (the `False` world is reached by no good reference state: `h`'s domain is
-- empty there); at `Vk` the `let`'s stored type is the one the erased read of `h` returned
#guard (readTys "V" "h").map Value.pp == ["Eq(Nat, ⌈IsZ(σ0)⌉, 0)"]
#guard (readTys "Vs" "h").map Value.pp == ["⊤", "False"]
#guard (readTys "Vk" "k").map Value.pp == ["σ0"]

/-! ### A proof parameter bound UNTYPED: E1's case (b)

`C1` calls the accepted `D1` at a typed site, so `D1`'s body runs IN PLACE, untyped (`runBody`): its parameters are bound
with no stored type, deferred (`lazyTy`), and `let q = h` reads `h` with its type wanted, which `bindTy?` computes
(`Eq(Nat, σ0, σ0)`, normalised to `⊤`). D320's `ProofVarTrueG` (at `b.ty = some T`) did not cover this read; the
restatement at `Env.hintAt` does (`Steps/ErasedWrap`, `ErasedVarLazyG`). The in-place run is at call depth 1, which
`recordStates` does not reach; `recordDeep` does. -/

/-- The deep log of a definition's check. -/
def deepOf (nm : String) : List LogEntry :=
  let r := Ochr.Test.runWith (some Prelude) "PVAtk" PVAtk { recordDeep := true, recordDeepPrivate := true }
    (located := true)
  match r.rows.find? (·.name == nm) with
  | some row => row.trace.toList
  | none => []

/-- Each deep exit returning `⋆` where the binding named `x` holds `⋆` with no stored type: the type returned, and
whether the binding's type is deferred. -/
def lazyReads (nm x : String) : List (Option String × Bool) :=
  (deepOf nm).filterMap fun e => match e with
    | .deep true (some (.proof, T)) st => match bindNamed st x with
      | some b => if b.val == .proof && b.ty.isNone then some (T.map Value.pp, b.lazyTy.isSome) else none
      | none => none
    | _ => none

#guard lazyReads "C1" "h" == [(some "⊤", true)]

end Ochr.Meaning.Steps.ProofVarAtk
