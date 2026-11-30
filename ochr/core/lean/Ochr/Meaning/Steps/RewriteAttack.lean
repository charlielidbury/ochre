import Ochr.Test

/-!
# The rewriting primitives, attacked on the real checker (lead58, 2026-11-30; docs/31 D324)

`rewrite h in t` / `rewrite ← h in t` (`Machine.rewriteGoal`): with `h : Eq(A, a, b)`, every occurrence of `b`'s normal
form in the goal `G` is generalised to a fresh `σ` (`substV`, matching by `Value.exact`: a sealed program's recorded
parameters and binder names count, and a constructor value's recorded parameters), `a` substituted for `σ`, the
substitution re-normalising `Eq` (`mkEqM`) and sealed programs (`nfSealed`); `t` is checked against the result. Each
attempt is a definition of type `False` (a lemma proved by a rewrite, then applied): ALL REJECTED, each message pinned.
* `RW1` the forward direction where `←` is meant (rewrites `0` to `n`: the goal keeps its unknown);
* `RW2` an occurrence inside a sealed program (`⌈IsZero(σ0)⌉` re-run at `0`: the goal computes to `False`);
* `RW3` an equation between FUNCTIONS (the closure generalised; the head of a stuck call is the unknown);
* `RW4` an equation between TYPES (`Unit` generalised to the type unknown: no η at an unknown type);
* `RW7` an occurrence UNDER A BINDER (a Π-type's capture of `n` generalised; its body then computes to `False`);
* `RW8` an equation between PROOFS (its type computes to `True`: it rewrites nothing).
Accepted probes (true lemmas), their rewritten goals pinned from the trace: `RP2` (an occurrence of `Nil` at ANOTHER
TYPE, `L(Unit)`, is NOT generalised: `exact` compares the recorded parameter), `RP3` (at the same type it is, inside the
argument of a stuck call of an unknown function). `RP1` (the type of an unknown mentions the rewritten unknown: `u v :
U2(n)`, rewritten at `n := 0`, gives `Eq(Unit, σ1, σ2)`, which `mkEqM` does not decide by η: rejected, a true lemma the
checker cannot prove this way; incompleteness, not a fault).
-/

open Ochr.Test

#guard_msgs (drop warning) in
ochr RWAtk {
  inductive L (A : Type) := Nil | Cons(x : A, t : L(A))
  def IsZero (n : Nat) : Nat := match n { Z => Z, S(k) => S(Z), }
  def U2 (n : Nat) : Type := match n { Z => Unit, S(k) => Nat, }
  reject def RW1 : False := (let f = (λ(n : Nat) (h : Eq(Nat, n, Z)) : Eq(Nat, n, S(Z)) => rewrite h in refl); match f(Z, refl) {})
  reject def RW2 : False := (let f = (λ(n : Nat) (h : Eq(Nat, n, Z)) : Eq(Nat, IsZero(n), S(Z)) => rewrite ← h in refl); match f(Z, refl) {})
  reject def RW3 : False := (let f = (λ(g : Π(x : Nat). Nat) (h : Eq(Π(x : Nat). Nat, g, (λ(x : Nat) : Nat => Z))) : Eq(Nat, g(S(Z)), S(Z)) => rewrite h in refl); match f((λ(x : Nat) : Nat => Z), refl) {})
  reject def RW4 : False := (let f = (λ(B : Type) (h : Eq(Type, B, Unit)) (x : B) (y : B) : Eq(B, x, y) => rewrite h in refl); let e : Eq(Nat, Z, S(Z)) = f(Nat, ?, Z, S(Z)); match e {})
  reject def RW7 : False := (let f = (λ(n : Nat) (h : Eq(Nat, Z, n)) : (Π(m : Nat). Eq(Nat, n, S(m))) => rewrite h in (λ(m : Nat) : Eq(Nat, Z, S(m)) => refl)); match f(Z, refl)(Z) {})
  reject def RW8 : False := (let f = (λ(p : True) (q : True) (h : Eq(True, p, q)) : False => rewrite h in refl); f(refl, refl, refl))
  reject def RP1 (n : Nat) (u : U2(n)) (v : U2(n)) (h : Eq(Nat, n, Z)) : Eq(U2(n), u, v) := rewrite ← h in refl
  def RP2 (xs : L(Nat)) (g : Π(l : L(Unit)). Nat) (h : Eq(L(Nat), xs, (Nil : L(Nat)))) (k : Eq(Nat, g((Nil : L(Unit))), Z)) : Eq(Nat, g((Nil : L(Unit))), Z) := rewrite h in k
  def RP3 (xs : L(Nat)) (g : Π(l : L(Nat)). Nat) (h : Eq(L(Nat), xs, (Nil : L(Nat)))) (k : Eq(Nat, g(xs), Z)) : Eq(Nat, g((Nil : L(Nat))), Z) := rewrite h in k
}

namespace Ochr.Meaning.Steps.RewriteAtk

open Ochr

/-- Each definition's verdict (a rejection's message) and the goals its rewrites produced (`[Rewrite]` trace lines). -/
def verdicts : List (String × String × List String) :=
  (Ochr.Test.runWith (some Prelude) "RWAtk" RWAtk { trace := true } (located := false)).rows.map fun r =>
    (r.name, (match r.verdict with | .accepted => "accepted" | .rejected m _ => m | .undecided m => s!"undecided: {m}"),
      r.trace.toList.filterMap fun e => match e with
        | .line s => if s.startsWith "[Rewrite]" then some s else none
        | _ => none)

#guard (Ochr.Test.runWith (some Prelude) "RWAtk" RWAtk {} (located := false)).allAsExpected

#guard verdicts.drop 3 == [
  ("RW1", "the body of _ has type ⊤, but the goal is Eq(Nat, σ0, S(σ0))", ["[Rewrite] 0 ↦ σ0: goal Eq(Nat, σ0, S(σ0))"]),
  ("RW2", "the body of _ has type ⊤, but the goal is False", ["[Rewrite] σ0 ↦ 0: goal False"]),
  ("RW3", "the body of _ has type ⊤, but the goal is Eq(Nat, ⌈σ1(1)⌉, 1)",
    ["[Rewrite] fix _ (x : Nat) : Nat := 0 ↦ σ1: goal Eq(Nat, ⌈σ1(1)⌉, 1)"]),
  ("RW4", "the body of _ has type ⊤, but the goal is Eq(σ0, σ1, σ2)", ["[Rewrite] Unit ↦ σ0: goal Eq(σ0, σ1, σ2)"]),
  ("RW7", "the body of _ has type ⊤, but the goal is False",
    ["[Rewrite] σ0 ↦ 0: goal Π(m : Nat). Eq(Nat, κ1, S(m)) where κ1 = 0"]),
  ("RW8", "the body of _ has type ⊤, but the goal is False", []),
  ("RP1", "the body of RP1 has type ⊤, but the goal is Eq(Unit, σ1, σ2)", ["[Rewrite] σ0 ↦ 0: goal Eq(Unit, σ1, σ2)"]),
  ("RP2", "accepted", ["[Rewrite] Nil ↦ σ0: goal Eq(Nat, ⌈σ2(Nil)⌉, 0)"]),
  ("RP3", "accepted", ["[Rewrite] Nil ↦ σ0: goal Eq(Nat, ⌈σ2(σ0)⌉, 0)"])]

end Ochr.Meaning.Steps.RewriteAtk
