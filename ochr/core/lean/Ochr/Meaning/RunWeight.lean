import Ochr.Basic

set_option autoImplicit false

/-!
# The weight the reference run decreases (`runT`'s termination measure)

The reference run `runT` (`Run.lean`) is defined by well-founded recursion on `2 * wt t + (if tl then 0 else 1)`
(`tl` its tail flag), not by structural recursion on the term: a match's block (D183, D184, D187) runs its body, the
match ITSELF with its places renamed to the block's parameters (`Term.mapFreePlace` after `Term.selectArms`), in tail
position. That body is no subterm and has the match's size, so structural recursion cannot reach it; the weight here
counts every place as `1`, so the renaming keeps it and the arm selection does not raise it, and the lower tail flag
makes the measure drop (lead95's design study, `Lead95Block.lean`; lead96's re-foundation).

The weight counts an embedded value's terms (`wtV`): `meanV`, in the same mutual block as `runT`, runs a closure's,
a Π-closure's and a sealed program's term. Each list element counts `1` more than its own weight, so a list's tail
weighs strictly less than the list whatever its head.
-/

namespace Ochr.Meaning

open Ochr

mutual
/-- The weight of a term: every place, constant and leaf counts `1`, an embedded value its own weight plus `1`. -/
def wt : Term → Nat
  | .place _ => 1
  | .borrow _ => 1
  | .assign _ t => wt t + 1
  | .letIn _ t u => wt t + wt u + 1
  | .seq t u => wt t + wt u + 1
  | .matchNat _ z s => wt z + wt s + 1
  | .const _ => 1
  | .val v => wtV v + 1
  | .sort _ => 1
  | .pi _ ds c => wtL ds + wt c + 1
  | .fix _ _ ds c _ b => wtL ds + wt c + wt b + 1
  | .call f as _ => wt f + wtL as + 1
  | .nat => 1
  | .zero => 1
  | .succ t => wt t + 1
  | .unit => 1
  | .tt => 1
  | .eq a b d => wt a + wt b + wt d + 1
  | .cong a b => wt a + wt b + 1
  | .ref a => wt a + 1
  | .id a b d => wt a + wt b + wt d + 1
  | .ascribe a b => wt a + wt b + 1
  | .prim _ as => wtL as + 1
  | .tind _ as => wtL as + 1
  | .ctor _ _ _ ps as => wtL ps + wtL as + 1
  | .matchInd _ _ as => wtA as + 1
termination_by structural t => t

/-- A list of terms: each element its weight plus `1`. -/
def wtL : List Term → Nat
  | [] => 0
  | a :: as => wt a + wtL as + 1
termination_by structural as => as

/-- A match's arms: each arm its term's weight plus `1`. -/
def wtA : List (Hint × Term) → Nat
  | [] => 0
  | (_, a) :: as => wt a + wtA as + 1
termination_by structural as => as

/-- The weight of a value: the terms it embeds (a closure's, a Π-closure's, a sealed program's) by their weight. -/
def wtV : Value → Nat
  | .zero => 1
  | .succ v => wtV v + 1
  | .unit => 1
  | .gfn _ => 1
  | .clo caps t rd => wtVL caps + wt t + wtRd rd + 1
  | .borrow _ v => wtV v + 1
  | .loan _ => 1
  | .gloan _ v => wtV v + 1
  | .bot => 1
  | .abs _ => 1
  | .sealed t => wt t + 1
  | .proof => 1
  | .tNat => 1
  | .tUnit => 1
  | .tEq A a b => wtV A + wtV a + wtV b + 1
  | .tRef A => wtV A + 1
  | .tPi caps t rd => wtVL caps + wt t + wtRd rd + 1
  | .sort _ => 1
  | .ind _ _ _ ps fs => wtVL ps + wtVL fs + 1
  | .tInd _ args => wtVL args + 1
termination_by structural v => v

/-- A list of values: each element its weight plus `1`. -/
def wtVL : List Value → Nat
  | [] => 0
  | v :: vs => wtV v + wtVL vs + 1
termination_by structural vs => vs

/-- A closure's recorded readings and types: each type its weight plus `1`. -/
def wtRd : List (DeclInfo × Value) → Nat
  | [] => 0
  | (_, v) :: rest => wtV v + wtRd rest + 1
termination_by structural rest => rest
end

/-- The decreasing proofs of the reference run's mutual block (`Run.lean`): every goal is linear in the weights once
they are unfolded one layer, the tail flags' `if` an atom on both sides or decided. -/
macro "run_decreasing" : tactic => `(tactic| (
  all_goals (try simp only [wt, wtL, wtA, wtV, wtVL, wtRd, Bool.false_eq_true, if_false, if_true] at *)
  all_goals first | omega | (split <;> omega)))

end Ochr.Meaning
