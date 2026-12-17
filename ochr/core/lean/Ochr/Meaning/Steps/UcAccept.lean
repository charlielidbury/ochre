import Ochr.Test
import Ochr.Meaning.Steps.UcTransport

/-!
# The boundary of the unchecked suffix, at the real checker's recorded states (lead65, 2026-12-01; docs/31 D358)

The general statement's sixth change (an unchecked run certifies nothing, D357) erases, in the relation's skeleton, the
positions of the unchecked suffix whose checker value is `⋆` (`tokAt`), and owes the agreement of a result's type only at
no boundary or at a value that is not `⋆` (`AgreeOwed`). A run in place of a body has the boundary `bodyUc K.uc n` at its
pushed frame `n` (`CallRanSim`, `UcTransport`). Two ACCEPTANCE GUARDS pin, at the states the checker records while it
checks two accepted programs, what the change relies on:

* **(i) `G` runs `F`'s body in place**, and `F` binds `let q = Sy(x, x, refl)` and then reads `q` (`let r = q`). The
  push lands in the body's frame, at the boundary (`LetPushG`'s `UcBelow`), holding `⋆` at the type `⊤` the checker
  computed with no argument checked (`declCallType`): the position is ERASED (`tokAt` true), and the read of `q` returns
  `⋆` at a run whose boundary makes nothing owed there (`AgreeOwed` false). This is `LetPushG`'s guard: where its guard
  fails, the new position is erased.
* **(ii) `C` calls `H` in place, and `H` refines in place an unknown that `C`'s proof binding's type names.** `H`'s match
  on a known `S(Z)` drops, at its join, what the other arm moves (`x`'s field `a`, `movedPlace`), which η-refines the
  unknown `σ0 := MkP(σ1, σ2)` in place, in every stored type: `C`'s `h : Eq(Nat, ⌈Fst(σ0)⌉, 0)` becomes
  `h : Eq(Nat, σ1, 0)` while `H`'s body runs. `h` sits in a CHECKED frame, below the body's boundary, so the relation
  compares it there (`tokAt` false): `C`'s truth survives the call by that comparison, and after the pop the relation at
  the body's boundary is the caller's (`Rel.narrow`). This is `CallExitG`'s guard (its end relation at the body's
  boundary).
-/

open Ochr.Test

#guard_msgs (drop warning) in
ochr UcAcc {
  inductive Pr := MkP(a : Nat, b : Nat)
  def Fst (x : Pr) : Nat := match x { MkP(a, b) => a, }
  def Sy (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) : Eq(Nat, b, a) := symm(h)
  def F (x : Nat) : Nat := (let q = Sy(x, x, refl); let r = q; x)
  def G (m : Nat) : Nat := F(S(m))
  def H (x : Pr) (n : Nat) : Nat := match n { Z => match x { MkP(a, b) => a, }, S(k) => Z, }
  def C (x : Pr) (h : Eq(Nat, Fst(x), Z)) : Eq(Nat, Fst(x), Z) := (H(x, S(Z)); h)
  def Jn (n : Nat) : Nat := n
  def F3 (x : Nat) : Nat := Jn(x)
  def G3 (m : Nat) : Nat := F3(S(m))
  def W (y : &Nat) : Nat := (*y := Z; Z)
  def F4 (x : Nat) : Nat := (W(&x); x)
  def G4 (m : Nat) : Nat := F4(S(m))
}

namespace Ochr.Meaning.Steps.UcAccept

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master

/-- `AgreeOwed` as a boolean (the guard reads the boundary and the value only). -/
def agreeOwedB (u : Option Nat) (v : Value) : Bool := u.isNone || !tokThru v

theorem agreeOwed_iff (K : RunCtx) (v : Value) : AgreeOwed K v ↔ agreeOwedB K.uc v = true := by
  unfold AgreeOwed agreeOwedB
  cases K.uc <;> cases tokThru v <;> simp

-- every program is accepted
#guard (Ochr.Test.runWith (some Prelude) "UcAcc" UcAcc {} (located := false)).allAsExpected
#guard ((Ochr.Test.runWith (some Prelude) "UcAcc" UcAcc {} (located := false)).rows.length == 13)
#guard ((Ochr.Test.runWith (some Prelude) "UcAcc" UcAcc {} (located := false)).rows.filter
  (fun r => !(r.verdict matches .accepted))).isEmpty

/-- The deep log (every evaluation at call depth above 0, private copies included). -/
def deepOf (nm : String) : List LogEntry :=
  let r := Ochr.Test.runWith (some Prelude) "UcAcc" UcAcc { recordDeep := true, recordDeepPrivate := true }
    (located := true)
  match r.rows.find? (·.name == nm) with
  | some row => row.trace.toList
  | none => []

/-- The located log of a definition's check (its own frame's states). -/
def logOf (nm : String) : List LogEntry :=
  let r := Ochr.Test.runWith (some Prelude) "UcAcc" UcAcc { recordStates := true } (located := true)
  match r.rows.find? (·.name == nm) with
  | some row => row.trace.toList
  | none => []

/-- A binding named `x` of frame `f`: its position in the frame, value, stored type. -/
def bindAt (st : MState) (f : Nat) (x : String) : Option (Nat × Value × Option Value) :=
  (st.env[f]?.map (·.binds.toList.zipIdx)).bind fun bs =>
    (bs.find? (·.1.hint.name == x)).map fun (b, j) => (j, b.val, b.ty)

/-- At a deep state of the body run in place (three frames: the globals', the caller's, the body's, pushed at `2`), the
position of `x` in the body's frame: whether the relation at the body's boundary erases it, and its value and type. -/
def bodyPos (st : MState) (x : String) : Option (Bool × String × Option String) :=
  if st.env.size != 3 then none else
  (bindAt st 2 x).map fun (j, v, T) => (tokAt (bodyUc none (st.env.size - 1)) st.env 2 j, v.pp, T.map Value.pp)

-- (i) `q` and `r` in `F`'s frame while `G` runs it in place: unchecked (`typing` false), the boundary `bodyUc none 2 =
-- some 2` below the frame count 3 (`UcBelow`), each holding `⋆` at `⊤`, each ERASED in the skeleton
#guard bodyUc none 2 = some 2
#guard ((deepOf "G").filterMap fun e => match e with
    | .deep false _ st => if st.typing then none else (bodyPos st "q").map (fun p => p) | _ => none).eraseDups ==
  [(true, "⋆", some "⊤")]
#guard ((deepOf "G").filterMap fun e => match e with
    | .deep false _ st => if st.typing then none else bodyPos st "r" | _ => none).eraseDups ==
  [(true, "⋆", some "⊤")]
-- the read of `q` (the right-hand side of `let r = q`, at a state where `q` is bound and `r` not yet): `⋆` at `⊤` at
-- the unchecked run, where the agreement is NOT owed at the body's boundary
#guard ((deepOf "G").filterMap fun e => match e with
    | .deep true (some (v, T)) st =>
      if st.typing || st.env.size != 3 || (bindAt st 2 "q").isNone || (bindAt st 2 "r").isSome || v != .proof then none
      else some (v.pp, T.map Value.pp, agreeOwedB (bodyUc none (st.env.size - 1)) v)
    | _ => none) == [("⋆", some "⊤", false)]

-- (ii) while `H` runs in place for `C`: `C`'s `h` (frame 1, a CHECKED frame below the body's boundary 2) holds `⋆` and is
-- COMPARED (`tokAt` false); its type names `σ0` on entry and `σ1` once `H`'s join has η-refined `σ0` in place
def callerH (st : MState) : Option (Bool × String × Option String × Nat) :=
  if st.env.size != 3 then none else
  (bindAt st 1 "h").map fun (j, v, T) =>
    (tokAt (bodyUc none (st.env.size - 1)) st.env 1 j, v.pp, T.map Value.pp, st.etaRefs.length)
#guard ((deepOf "C").filterMap fun e => match e with
    | .deep _ _ st => if st.typing then none else callerH st | _ => none).eraseDups ==
  [(false, "⋆", some "Eq(Nat, ⌈Fst(σ0)⌉, 0)", 0), (false, "⋆", some "Eq(Nat, σ1, 0)", 1)]
-- after the pop, in `C`'s own (checked) run: `h` at `Eq(Nat, σ1, 0)`, one η record (`σ0 := MkP(σ1, σ2)`), and the
-- tail `h` returns `⋆` at it, which the goal (refined alike) accepts
#guard ((logOf "C").filterMap fun e => match e with
    | .state _ true (some (v, T)) st =>
      if st.env.size == 2 && v == .proof then some (T.map Value.pp, (bindAt st 1 "h").map (·.2.2.map Value.pp),
        st.etaRefs.length) else none
    | _ => none).getLast? == some (some "Eq(Nat, σ1, 0)", some (some "Eq(Nat, σ1, 0)"), 1)

-- (iii) RULING-65-T4 (the family turned round, docs/31 D359): an UNCHECKED CALL in place, whose call point's membership
-- clauses are read off the reference's success (`callPtMembers_of`). `G3` runs `F3`'s body in place, and that body calls
-- `Jn(x)` unchecked: `Jn`'s frame is pushed above the unchecked suffix (four frames), its parameter bound to the argument
-- `S(σ0)` with its type deferred, the run untyped
#guard ((deepOf "G3").filterMap fun e => match e with
    | .deep false _ st =>
      if st.typing || st.env.size != 4 then none
      else (bindAt st 3 "n").map fun (_, v, T) => (v.pp, T.map Value.pp)
    | _ => none).eraseDups == [("S(σ0)", none)]
-- `G4` runs `F4`'s body in place, which calls `W(&x)` unchecked with a BORROW argument (the clauses `BorrowArgsTyped`,
-- `ArgsHeld` of the success): `W`'s parameter holds the borrow of `F4`'s `x`, whose content the write sets to `0`
#guard ((deepOf "G4").filterMap fun e => match e with
    | .deep false _ st =>
      if st.typing || st.env.size != 4 then none
      else (bindAt st 3 "y").map fun (_, v, T) => (v matches .borrow .., T.map Value.pp)
    | _ => none).eraseDups == [(true, some "&Nat")]
#guard ((deepOf "G4").filterMap fun e => match e with
    | .deep true (some (v, _)) st =>
      if st.typing || st.env.size != 3 then none else (bindAt st 2 "x").map fun (_, w, _) => (v.pp, w.pp)
    | _ => none).contains ("0", "0")

end Ochr.Meaning.Steps.UcAccept
