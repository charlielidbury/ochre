import Ochr.Test

/-!
# The GIVEN type, attacked where it can be STALE (lead60, 2026-11-30; docs/31 D342; the brief's task 1 (a))

Main's D157 checks a match on a proof of a non-subsingleton against a GIVEN type `E`. `E` is evaluated BEFORE the term it
is handed to, and is handed down past a `let` whose right-hand side may refine an unknown in place (`etaInPlace`, a
one-constructor match on data), so when the match compares an arm's type with it, `E` may name the unknown the arms'
types see refined. Stale means rejecting MORE (the brief's measured `T2`, a fault of completeness only); the question is
whether staleness can make the comparison ACCEPT something false. Each attempt below is a function into `False` whose
annotation claims `Fst(x) = 1` (or `IsZ(n) = 1`) where the arms prove `= 0`, the right-hand side refining `x` in place
first; accepted, `trans` would give `0 = 1`. ALL ARE REJECTED, each at the comparison inside the match, with its message
pinned: the stale `⌈Fst(σ0)⌉` is compared with the arm's refined `σ1` and conversion does not identify them.

Why staleness cannot accept a falsehood (the proof's side, D342): `E` names only unknowns below the counter where it was
evaluated (`OptTyClean`, `EvalAt`'s entry condition on `given`); a refinement `σ := r` in place holds at every
assignment the simulation uses after it (the reference's own value of `σ` is `⟦r⟧` there), so `E` means at the refined
state exactly what its refreshed form means, and conversion's soundness (N3, `ArmConvG`) at the refined state transfers.
-/

open Ochr.Test

#guard_msgs (drop warning) in
ochr GivenStale {
  inductive Pr := MkP(a : Nat, b : Nat)
  inductive Or2 (P : Prop) (Q : Prop) : Prop := inl(p : P) | inr(q : Q)
  def Fst (x : Pr) : Nat := match x { MkP(a, b) => a, }
  def IsZ (n : Nat) : Nat := match n { Z => Z, S(k) => S(Z), }
  inductive EqP (x : Pr) : Prop := MkEqP(e : Eq(Nat, Fst(x), Z), n : Nat)
  -- the brief's measured program (a TRUE annotation, rejected: completeness only)
  reject def T2 (x : Pr) (h : Or2(Eq(Nat, Fst(x), Z), Eq(Nat, Fst(x), Z))) : Nat := (let r : Eq(Nat, Fst(x), Z) = (let y = match x { MkP(a, b) => a, }; match h { inl(p) => p, inr(q) => q, }); Z)
  -- two constructors, `x` refined in place by the right-hand side before the match
  reject def G1 (x : Pr) (h : Or2(Eq(Nat, Fst(x), Z), Eq(Nat, Fst(x), Z))) : False := (let r : Eq(Nat, Fst(x), S(Z)) = (let y = match x { MkP(a, b) => a, }; match h { inl(p) => p, inr(q) => q, }); let q0 : Eq(Nat, Fst(x), Z) = match h { inl(p) => p, inr(q) => q, }; let z : Eq(Nat, Z, S(Z)) = trans(symm(q0), r); match z {})
  -- a match on DATA in the right-hand side (a split, not refined in place: the stale and the fresh types agree on `σ0`)
  reject def G2 (n : Nat) (h : Or2(Eq(Nat, IsZ(n), Z), Eq(Nat, IsZ(n), Z))) : False := (let r : Eq(Nat, IsZ(n), S(Z)) = (let y = match n { Z => Z, S(k) => k, }; match h { inl(p) => p, inr(q) => q, }); let q0 : Eq(Nat, IsZ(n), Z) = match h { inl(p) => p, inr(q) => q, }; let z : Eq(Nat, Z, S(Z)) = trans(symm(q0), r); match z {})
  -- ONE constructor with a data field (the branch that returned its arm's type before D157)
  reject def G3 (x : Pr) (h : EqP(x)) : False := (let r : Eq(Nat, Fst(x), S(Z)) = (let y = match x { MkP(a, b) => a, }; match h { MkEqP(e, n) => e, }); let q0 : Eq(Nat, Fst(x), Z) = match h { MkEqP(e, n) => e, }; let z : Eq(Nat, Z, S(Z)) = trans(symm(q0), r); match z {})
}

namespace Ochr.Meaning.Steps.GivenAttack

open Ochr

def verdicts : List (String × String) :=
  (Ochr.Test.runWith (some Prelude) "GivenStale" GivenStale {} (located := false)).rows.map fun r =>
    (r.name, match r.verdict with | .accepted => "accepted" | .rejected m _ => m | .undecided m => s!"undecided: {m}")

#guard (Ochr.Test.runWith (some Prelude) "GivenStale" GivenStale {} (located := false)).allAsExpected

-- each rejection at the comparison inside the match: the stale annotation's `⌈Fst(σ0)⌉` against the arm's refined `σ1`
#guard verdicts.filter (fun r => r.2 != "accepted") == [
  ("T2", "an arm of the annotated match has type Eq(Nat, σ1, 0), but the annotation is Eq(Nat, ⌈Fst(σ0)⌉, 0)"),
  ("G1", "an arm of the annotated match has type Eq(Nat, σ1, 0), but the annotation is Eq(Nat, ⌈Fst(σ0)⌉, 1)"),
  ("G2", "an arm of the annotated match has type Eq(Nat, ⌈IsZ(σ0)⌉, 0), but the annotation is Eq(Nat, ⌈IsZ(σ0)⌉, 1)"),
  ("G3", "an arm of the annotated match has type Eq(Nat, σ1, 0), but the annotation is Eq(Nat, ⌈Fst(σ0)⌉, 1)")]

end Ochr.Meaning.Steps.GivenAttack
