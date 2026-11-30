import Ochr.Test

/-!
# `J`, `cong`, `symm`, `trans`, attacked on the real checker (lead58, 2026-11-30; docs/31 D325)

Each attempt is a definition of type `False`: ALL REJECTED, each message pinned.
* `J` (a motive into `Prop`: `J` is a proof, typed by [T-J]'s premises: `h` against `Eq(A, a, b)` at the endpoints'
  values, `t` against `P(a)`, the type `P(b)`): `J1` an equation between two closures with the same code shape whose
  heads differ (`IsZero`, `IsZero2`), `J2` two closures equal at every generic call's TYPE but not convertible (a constant
  and a match returning it): `refl` does not prove either equation, so nothing is transported; `J3` the motive's second
  endpoint where the first was meant (the transported term checked at `P(a)`); `J4` endpoints with effects, each on its
  own private copy: the equation is asked at the values the copies computed (`1`, `2`), which `refl` does not prove;
  `J5` a motive into DATA under an absurd hypothesis (`Eq(Type, Nat, Unit)`): the cast is stuck, the function
  accepted, nothing follows; `J6` the transported term is checked at `P(a)` (here the stuck `Eq(Nat, ⌈IsZero(σ0)⌉, 1)`), not at the goal.
* `cong`, `symm`, `trans`: `C1`/`C4` a function whose two runs share a borrow (closures capture no borrows); `C2` a
  closure writing its own copy of a capture: both runs give the same value (`cong`'s equation is `⊤`); `C3` a function
  with an effect through a borrow argument, called in `Eq`'s sides: each side on its own copy, both `1`; `S1` `symm` of
  an equation of pairs, which `mkEqM` splits into an `And` ("symm: not an equation": incompleteness); `T1` `trans`
  across sides that do not meet.
-/

open Ochr.Test

#guard_msgs (drop warning) in
ochr EqPAtk {
  def IsZero (n : Nat) : Nat := match n { Z => Z, S(k) => S(Z), }
  def IsZero2 (n : Nat) : Nat := match n { Z => Z, S(k) => S(Z), }
  def Bump (r : &Nat) (x : Nat) : Nat := (*r := S(clone(*r)); clone(*r))
  reject def J1 : False := (let f = (λ(x : Nat) : Nat => IsZero(x)); let g = (λ(x : Nat) : Nat => IsZero2(x)); let h : Eq(Π(x : Nat). Nat, f, g) = refl; let t : Eq(Nat, f(S(Z)), S(Z)) = refl; let u : Eq(Nat, g(S(Z)), Z) = J(Π(x : Nat). Nat, f, g, λ(k : Π(x : Nat). Nat) : Prop => Eq(Nat, k(S(Z)), Z), h, t); match u {})
  reject def J2 : False := (let f = (λ(x : Nat) : Nat => Z); let g = (λ(x : Nat) : Nat => match x { Z => Z, S(k) => Z, }); let h : Eq(Π(x : Nat). Nat, f, g) = refl; let t : Eq(Nat, f(Z), Z) = refl; let u : Eq(Nat, g(Z), S(Z)) = J(Π(x : Nat). Nat, f, g, λ(k : Π(x : Nat). Nat) : Prop => Eq(Nat, k(Z), S(Z)), h, t); match u {})
  reject def J3 : False := (let h : Eq(Nat, Z, Z) = refl; let t : Eq(Nat, Z, Z) = refl; let u : Eq(Nat, S(Z), Z) = J(Nat, Z, Z, λ(z : Nat) : Prop => Eq(Nat, S(z), Z), h, t); match u {})
  reject def J4 : False := (let x = Z; let h : Eq(Nat, S(Z), S(S(Z))) = refl; let t : True = refl; J(Nat, (x := S(Z); clone(x)), (x := S(S(Z)); clone(x)), λ(z : Nat) : Prop => Eq(Nat, z, S(Z)), h, t))
  reject def J5 : False := (let f = (λ(h : Eq(Type, Nat, Unit)) : Unit => J(Type, Nat, Unit, λ(X : Type) : Type => X, h, S(Z))); refl)
  reject def J6 : False := (let f = (λ(n : Nat) (h : Eq(Nat, IsZero(n), Z)) : Eq(Nat, IsZero(n), S(Z)) => J(Nat, IsZero(n), Z, λ(z : Nat) : Prop => Eq(Nat, z, S(Z)), h, refl)); refl)
  reject def C1 : False := (let n = Z; let r = &n; let f = (λ(x : Nat) : Nat => (*r := S(clone(*r)); clone(*r))); let h : Eq(Nat, Z, Z) = refl; let c = cong(f, h); match c {})
  reject def C2 : False := (let n = Z; let f = (λ(x : Nat) : Nat => (n := S(clone(n)); clone(n))); let h : Eq(Nat, Z, Z) = refl; let c = cong(f, h); match c {})
  reject def C3 : False := (let n = Z; let r = &n; let h : Eq(Nat, Z, Z) = refl; let c : Eq(Nat, Bump(&*r, Z), Bump(&*r, Z)) = refl; let d : Eq(Nat, Bump(&*r, Z), S(Z)) = refl; let e : Eq(Nat, Bump(&*r, Z), S(S(Z))) = refl; let z : Eq(Nat, S(Z), S(S(Z))) = trans(symm(d), trans(c, e)); match z {})
  reject def C4 : False := (let n = Z; let r = &n; let h : Eq(Nat, Z, Z) = refl; let c = cong((λ(x : Nat) : Nat => Bump(&*r, x)), h); match c {})
  reject def S1 : False := (let f = (λ(a : Nat) (b : Nat) (c : Nat) (d : Nat) (h : Eq(Pair(Nat, Nat), (a, b), (c, d))) : Eq(Pair(Nat, Nat), (c, d), (a, b)) => symm(h)); let k : Eq(Pair(Nat, Nat), (Z, Z), (Z, S(Z))) = f(Z, S(Z), Z, Z, refl); match k {})
  reject def T1 : False := (let h : Eq(Nat, Z, Z) = refl; let k : Eq(Nat, S(Z), S(Z)) = refl; let z : Eq(Nat, Z, S(Z)) = trans(h, k); match z {})
}

namespace Ochr.Meaning.Steps.EqPrimAtk

open Ochr

def verdicts : List (String × String) :=
  (Ochr.Test.runWith (some Prelude) "EqPAtk" EqPAtk {} (located := false)).rows.map fun r =>
    (r.name, match r.verdict with | .accepted => "accepted" | .rejected m _ => m | .undecided m => s!"undecided: {m}")

#guard (Ochr.Test.runWith (some Prelude) "EqPAtk" EqPAtk {} (located := false)).allAsExpected

#guard verdicts.drop 3 == [
  ("J1", "the ascribed term has type ⊤, expected Eq(Π(x : Nat). Nat, fix _ (x : Nat) : Nat := IsZero(x), fix _ (x : Nat) : Nat := IsZero2(x))"),
  ("J2", "the ascribed term has type ⊤, expected Eq(Π(x : Nat). Nat, fix _ (x : Nat) : Nat := 0, fix _ (x : Nat) : Nat := match x { Z => 0, S _ => 0 })"),
  ("J3", "the transported term has type ⊤, expected False"),
  ("J4", "the ascribed term has type ⊤, expected False"),
  ("J5", "the body of J5 has type ⊤, but the goal is False"),
  ("J6", "the transported term has type ⊤, expected Eq(Nat, ⌈IsZero(σ0)⌉, 1)"),
  ("C1", "a closure or Π-type captures the borrow r (closures capture no borrows, RULES §1)"),
  ("C2", "a match with no arms on c : True, which has constructors"),
  ("C3", "the ascribed term has type ⊤, expected False"),
  ("C4", "a closure or Π-type captures the borrow r (closures capture no borrows, RULES §1)"),
  ("S1", "symm: not an equation"),
  ("T1", "the ascribed term has type ⊤, expected False")]

end Ochr.Meaning.Steps.EqPrimAtk
