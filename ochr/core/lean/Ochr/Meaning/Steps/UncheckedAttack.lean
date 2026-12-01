import Ochr.Test

/-!
# The unchecked half: who consumes the truth of a proof's type in a run that checks nothing (lead63, docs/31 D357)

The attack on the principle "AN UNCHECKED RUN CERTIFIES NOTHING" (the orchestrator's, RULING-62-F3U's task 1): programs in
which a proposition whose truth is established only inside a body run in place (untyped, `Machine.runBody`) would reach
a checked position, at each place where the INSTANCE's types could differ from the generic check's.

(1) A DEFERRED PARAMETER TYPE read after a write through a borrow parameter (`F1`–`F3`, `G2`). The generic check
(`checkFix`) evaluates every parameter type at binding (`evalType`); the run in place defers a non-borrow parameter's
(`lazyTy := (piTy, ws, i)`) and computes it when read (`bindTy?` → `paramTypes P ws [j]`). It is computed at the CALL's
argument values `ws`, whose borrow value carries the content it had at the call: so after `*x := S(Z)` the read of `h`
in `G2`'s run of `F2` computes `Eq(Nat, 0, 0)` = `⊤`, the generic type at the instance, not `Eq(Nat, 1, 0)`. No
divergence. (2) `declCallType` at the actual arguments after a write (`F4`): the argument `*x` is read at the call
point on both runs (rejected generically). (3) A data match refining a lemma's argument, run unchecked two calls deep
(`H5` runs `G5`, which runs `F5`): the lemma call's computed type at the instance is `⊤`. (4) The absurd: a proof of a
false proposition can be passed only where the generic check already had one (`F8`, `G8`: accepted, never callable).
No accepted closed definition of `False`; every type an unchecked run computed here is the generic type at the instance.
-/

open Ochr.Test

#guard_msgs (drop warning) in
ochr UCAtk {
  inductive PE := mkE(a : Nat, b : Nat, e : Eq(Nat, a, b))
  def H (e : False) : Nat := match e { }
  def Sy (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) : Eq(Nat, b, a) := symm(h)
  reject def F1 (x : &Nat) (h : Eq(Nat, *x, Z)) : False := (*x := S(Z); h)
  def F2 (x : &Nat) (h : Eq(Nat, *x, Z)) : Nat := (*x := S(Z); let q = h; Z)
  def G2 : Nat := (let n = Z; F2(&n, refl))
  reject def F3 (x : &Nat) (h : Eq(Nat, *x, Z)) : Nat := (*x := S(Z); H(h))
  reject def F4 (x : &Nat) (h : Eq(Nat, *x, Z)) : Nat := (*x := S(Z); let q = Sy(*x, Z, refl); Z)
  def F5 (x : PE) : Nat := match x { mkE(a, b, e) => (let q = Sy(a, b, e); a), }
  def G5 (y : Nat) (e : Eq(Nat, y, Z)) : Nat := F5(mkE(y, Z, e))
  def H5 : Nat := G5(Z, refl)
  reject def B5 : Nat := F5(mkE(Z, S(Z), refl))
  def F8 (n : Nat) (h : Eq(Nat, S(n), Z)) : Nat := H(h)
  def G8 (n : Nat) (h : Eq(Nat, S(n), Z)) : Nat := F8(n, h)
  reject def B8 : Nat := G8(Z, refl)
  reject def B8f : False := (let n = Z; F2(&n, refl); H(refl))
}

namespace Ochr.Meaning.Steps.UncheckedAttack

open Ochr

/-- Each program's verdict, with the rejection's message. -/
def verdicts : List (String × String) :=
  (Ochr.Test.runWith (some Prelude) "UCAtk" UCAtk {} (located := false)).rows.map fun r =>
    (r.name, match r.verdict with | .accepted => "accepted" | .rejected m _ => m | .undecided m => s!"undecided: {m}")

#guard verdicts.filter (fun r => r.2 != "accepted") == [
  ("F1", "the body of F1 has type Eq(Nat, σ0, 0), but the goal is False"),
  ("F3", "argument 1 (e) has type Eq(Nat, σ0, 0), expected False"),
  ("F4", "argument 3 (h) has type ⊤, expected False"),
  ("B5", "field e of mkE has type ⊤, expected False"),
  ("B8", "argument 2 (h) has type ⊤, expected False"),
  ("B8f", "argument 1 (e) has type ⊤, expected False")]

#guard verdicts.length == 16

/-- The deep log (call depth above 0, private copies included). -/
def deepOf (nm : String) : List LogEntry :=
  let r := Ochr.Test.runWith (some Prelude) "UCAtk" UCAtk { recordDeep := true, recordDeepPrivate := true }
    (located := true)
  match r.rows.find? (·.name == nm) with
  | some row => row.trace.toList
  | none => []

/-- The types an unchecked run returned with `⋆`. -/
def deepProofTys (nm : String) : List (Option String) :=
  (deepOf nm).filterMap fun e => match e with
    | .deep true (some (.proof, T)) _ => some (T.map Value.pp)
    | _ => none

-- (1) `G2` runs `F2`'s body in place: the read of `h` after `*x := S(Z)` computes its deferred type at the call's
-- arguments: `⊤` (`Eq(Nat, 0, 0)`), the generic type `Eq(Nat, σ0, 0)` at the instance.
#guard deepProofTys "G2" == [some "⊤"]
-- (3) `H5` runs `G5`, which runs `F5`, both in place: the lemma call `Sy(a, b, e)` at the refined fields: `⊤`.
#guard deepProofTys "H5" == [none, some "Π(a : Nat) (b : Nat) (h : Eq(Nat, a, b)). Eq(Nat, b, a)", none, some "⊤"]

end Ochr.Meaning.Steps.UncheckedAttack
