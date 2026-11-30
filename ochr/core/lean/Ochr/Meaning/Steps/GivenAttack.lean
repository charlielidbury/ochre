import Ochr.Test
import Ochr.Meaning.Steps.CleanDefs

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

/-! ## The rewrite's goal, a supplier of the given type (the orchestrator's RULING-MERGE-60, item 2)

`rewrite h in u` checks `u` against the rewritten goal `G' = rewriteGoal … h G` (D157: `eval fuel' true u (some G')
(some G')`). `rewriteGoal` is not one of `MachineClean`'s fields: it evaluates `h` typed (`MachineClean.eval`: its type
`Eq(A, a, b)` a clean type, so are `A`, `a`, `b` inside it), makes a fresh unknown at `A` (`MachineClean.freshAbsR`), and
substitutes twice with `substV` (a VALUE function, not `substEnv`: no field covers it): the source side by the new unknown,
then the new unknown by the other side. Read: the output names only unknowns below the counter (the goal's, the sides',
`σ`), holds no loan (none of the three does), and has no misplaced `&` unless a side is a borrow type substituted at a
`&`-sensitive position, which a CLEAN equation excludes (its sides sit at `&`-sensitive positions already). NAMED, not
proved: `RewriteGoalCleanG` (below), guarded at two states: a goal holding an unknown (`R1`) and a rewritten side that is a
stuck call (`R2`). -/

open Ochr.Test in
#guard_msgs (drop warning) in
ochr RwClean {
  def R1 (n : Nat) (h : Eq(Nat, n, Z)) : Eq(Nat, n, Z) := rewrite h in refl
  def R2 (f : Π(x : Nat). Nat) (h : Eq(Nat, Z, f(Z))) : Eq(Nat, f(Z), Z) := rewrite h in refl
}

namespace Ochr.Meaning.Steps.GivenAttack

open Ochr Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master

/-- A clean TYPE at the counter `n`, decided: no unknown at or above `n`, no misplaced `&`, no loan anywhere. -/
def tyCleanB (n : Nat) (T : Value) : Bool :=
  !(T.anyAtom fun | .abs σ => decide (n ≤ σ) | _ => false) && !T.refMisplaced && !T.loanMisplaced && !(T.anyAtom loanAtom)

/-- The body's entry state of `nm` (`np` parameters): the first recorded state with the parameters bound. -/
def entryRw (nm : String) (np : Nat) : Option MState :=
  let r := Ochr.Test.runWith (some Prelude) "RwClean" RwClean { recordStates := true } (located := true)
  match r.rows.find? (·.name == nm) with
  | some row => (row.trace.toList.filterMap fun e => match e with
      | .state _ false _ st => if st.env.size == 2 && st.env[1]!.binds.size == np + 1 then some st else none
      | _ => none).head?
  | none => none

/-- The rewritten goal at the body's entry (`h` the last parameter), with the end state's counter. -/
def rwGoal (nm : String) (np : Nat) : Option (Value × Nat × Value) :=
  (entryRw nm np).bind fun st => st.goal.bind fun G =>
    match runMachine (Ochr.rewriteGoal 10000 false (.place (.var 0)) G) st 1000000 with
    | (.ok G' st', _, _) => some (G, st'.absTy.size, G')
    | _ => none

#guard (Ochr.Test.runWith (some Prelude) "RwClean" RwClean {} (located := false)).allAsExpected
-- `R1`: the goal `Eq(Nat, σ0, 0)` holds the parameter's unknown; `R2`: the rewritten side `f(0)` is a stuck call (a
-- sealed program in the goal). Both goals and both rewritten goals are clean types
#guard (rwGoal "R1" 2).any fun (G, n, G') => tyCleanB n G && tyCleanB n G' && G.anyAtom (· == .abs 0)
#guard (rwGoal "R2" 2).any fun (G, n, G') => tyCleanB n G && tyCleanB n G' && G != G'

end Ochr.Meaning.Steps.GivenAttack

/-! ## An arm's fresh unknowns are not in the given type's support (task 2; `ProofMatchDerive.given_support`, PROVED)

Guarded where the annotation is evaluated at a state that ALREADY holds an unknown: `GS`'s annotation names the
parameter's `σ0`; at the match's entry the counter is `1`, and the arm's data locals are the fresh `σ1`, `σ2`. -/

open Ochr.Test in
#guard_msgs (drop warning) in
ochr GivenSupp {
  inductive Or2 (P : Prop) (Q : Prop) : Prop := inl(p : P) | inr(q : Q)
  inductive ExW2 : Prop := W2(m : Nat, k : Nat)
  def GS (n : Nat) (h : ExW2) : True := (let r : Or2(Eq(Nat, n, Z), True) = match h { W2(m, k) => (inr(refl) : Or2(Eq(Nat, n, Z), True)), }; refl)
}

namespace Ochr.Meaning.Steps.GivenAttack

open Ochr

/-- Every recorded state of `GS`'s check. -/
def statesGS : List MState :=
  let r := Ochr.Test.runWith (some Prelude) "GivenSupp" GivenSupp { recordStates := true } (located := true)
  match r.rows.find? (·.name == "GS") with
  | some row => row.trace.toList.filterMap fun e => match e with
      | .state _ _ _ st => some st
      | _ => none
  | none => []

#guard (Ochr.Test.runWith (some Prelude) "GivenSupp" GivenSupp {} (located := false)).allAsExpected
-- at the body's entry (the parameters bound) the counter is 1: the annotation can name only `σ0`
#guard statesGS.any fun st => st.env.size == 2 && st.env[1]!.binds.size == 3 && st.absTy.size == 1
-- inside the arm the data locals `m`, `k` are unknowns at or above 1, never `σ0`
#guard (statesGS.filter fun st => st.env.size == 2 && st.env[1]!.binds.toList.any (·.hint.name == "m")).all fun st =>
  st.env[1]!.binds.toList.all fun b =>
    !(b.hint.name == "m" || b.hint.name == "k") || match b.val with | .abs σ => decide (1 ≤ σ) | _ => false
#guard statesGS.any fun st => st.env.size == 2 && st.env[1]!.binds.toList.any (·.hint.name == "m")

end Ochr.Meaning.Steps.GivenAttack
