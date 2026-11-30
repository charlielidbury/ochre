import Ochr.Machine

/-!
# The formers whose evaluation does not read the GIVEN type (lead60, docs/31 D342)

Main's D157 gave `eval`/`evalAt`/`evalCore` a parameter `given` (the type a term is checked against where every run
knows it by that type: an annotation, the end of a body, a constant's body, a rewrite's term). Only a match on a proof
reads it (and the positional projection that is one, a place read, borrow or assignment through `projIn`); a `let`'s and
a `;`'s tail and the operand of `clone`/`peek`/`inplace` hand it on. At every other former `evalCore`'s clause does not
mention it, so the run at any given type IS the run at none: each equation below is `rfl` after one unfolding. The steps
for those formers are stated over every `given` (`EvalAt`, `CoreSimK`) and rewrite their run here to the run their
column lemmas were proved at.
-/

namespace Ochr.Meaning.Steps.GivenFree

open Ochr

variable (n : Nat) (typed : Bool) (hint given : Option Value)

theorem zero : evalCore (n + 1) typed .zero hint given = evalCore (n + 1) typed .zero hint none := by
  unfold evalCore; rfl
theorem tt : evalCore (n + 1) typed .tt hint given = evalCore (n + 1) typed .tt hint none := by
  unfold evalCore; rfl
theorem unit : evalCore (n + 1) typed .unit hint given = evalCore (n + 1) typed .unit hint none := by
  unfold evalCore; rfl
theorem nat : evalCore (n + 1) typed .nat hint given = evalCore (n + 1) typed .nat hint none := by
  unfold evalCore; rfl
theorem succ (u : Term) : evalCore (n + 1) typed (.succ u) hint given = evalCore (n + 1) typed (.succ u) hint none := by
  unfold evalCore; rfl
theorem const (c : String) :
    evalCore (n + 1) typed (.const c) hint given = evalCore (n + 1) typed (.const c) hint none := by
  unfold evalCore; rfl
theorem val (v : Value) : evalCore (n + 1) typed (.val v) hint given = evalCore (n + 1) typed (.val v) hint none := by
  unfold evalCore; rfl
theorem sort (l : Nat) : evalCore (n + 1) typed (.sort l) hint given = evalCore (n + 1) typed (.sort l) hint none := by
  unfold evalCore; rfl
theorem matchNat (p : Place) (z s : Term) :
    evalCore (n + 1) typed (.matchNat p z s) hint given = evalCore (n + 1) typed (.matchNat p z s) hint none := by
  unfold evalCore; rfl
theorem call (f : Term) (as : List Term) (hd : Bool) :
    evalCore (n + 1) typed (.call f as hd) hint given = evalCore (n + 1) typed (.call f as hd) hint none := by
  unfold evalCore; rfl
theorem ctor (ty : String) (c : Nat) (h : Hint) (ps as : List Term) :
    evalCore (n + 1) typed (.ctor ty c h ps as) hint given = evalCore (n + 1) typed (.ctor ty c h ps as) hint none := by
  unfold evalCore; rfl
theorem tind (c : String) (as : List Term) :
    evalCore (n + 1) typed (.tind c as) hint given = evalCore (n + 1) typed (.tind c as) hint none := by
  unfold evalCore; rfl
theorem eq (A a b : Term) :
    evalCore (n + 1) typed (.eq A a b) hint given = evalCore (n + 1) typed (.eq A a b) hint none := by
  unfold evalCore; rfl
theorem cong (f h : Term) :
    evalCore (n + 1) typed (.cong f h) hint given = evalCore (n + 1) typed (.cong f h) hint none := by
  unfold evalCore; rfl

end Ochr.Meaning.Steps.GivenFree
