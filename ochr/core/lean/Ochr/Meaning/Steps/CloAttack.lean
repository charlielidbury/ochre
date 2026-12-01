import Ochr.Test

/-!
# A function formed in a body, on the real checker: the smallest programs and the attacks (lead67, 2026-12-01; docs/31 D369)

**The programs of the closure's smallest instances, ACCEPTED** (each block's `def`s; spelling adjusted until accepted):
(a) `A`; (b) `B2` (`B` as briefed is REJECTED, [D53]: a closure's body that returns a captured number moves it out of a
closure that may run again: `clone(k)`); (c) `C` (a captured PROOF); (d) `MkC2`, `UseMk` (a closure returned and called;
`MkC` with a bare `k` rejected likewise); (e) `Ap` at a λ (`E1`) and at a global (`E2`); (f) `F` (a borrow parameter
written through, called on a local); (g) `G1` (a λ formed in a λ), `G2` (a λ formed in each arm of a match on the
parameter, called after the join: the match closes off as a stuck block whose result is the function, so `f(n)` calls a
SEALED value, `⌈⌈…⌉(σ0)⌉`); (h) `H` (a proof-valued λ, a local lemma, called).

**The attacks: definitions of `False` through a closure, ALL REJECTED** (block `CloAtk`, each for its own reason): a
captured TYPE (copy) written after the formation (`K1`, `K1b`, `K15` through a join); a captured number written after
(`K2`); capturing a moved place (`K3`); a closure compared with a second one formed after a write to the capture (`K4`:
the captured values differ, `0` against `1`); a local recursion through the λ's own name (`K5`, `K12`: not in scope) or
`by` (`K6`, D136); a codomain depending on the capture, written after (`K7`); capturing a borrow (`K8`); the captured
place lent and written through the borrow AFTER the formation (`K9`: the capture's access ended the borrow) and BEFORE
it (`K10`: the closure sees the written value, `K10t` accepted); a λ's value per arm (`K13`); a closure applied at a
wrong claimed value (`K14`). Accepted controls: `K10t`, `K11` (two closures returning a borrow, equal).
-/

open Ochr.Test

#guard_msgs (drop warning) in
ochr CloA {
  def A (n : Nat) : Nat := (let f = (λ(x : Nat) : Nat => x); f(n))
}

#guard_msgs (drop warning) in
ochr CloB {
  reject def B (n : Nat) : Nat := (let k = S(n); let f = (λ(x : Nat) : Nat => k); f(Z))
  def B2 (n : Nat) : Nat := (let k = S(n); let f = (λ(x : Nat) : Nat => clone(k)); f(Z))
}

#guard_msgs (drop warning) in
ochr CloC {
  def C (n : Nat) (h : Eq(Nat, n, Z)) : Eq(Nat, n, Z) := (let f = (λ(x : Nat) : Eq(Nat, n, Z) => h); f(Z))
}

#guard_msgs (drop warning) in
ochr CloD {
  reject def MkC (k : Nat) : (Π(x : Nat). Nat) := (λ(x : Nat) : Nat => k)
  def MkC2 (k : Nat) : (Π(x : Nat). Nat) := (λ(x : Nat) : Nat => clone(k))
  def UseMk (n : Nat) : Nat := (let g = MkC2(n); g(Z))
}

#guard_msgs (drop warning) in
ochr CloE {
  def Ap (f : Π(x : Nat). Nat) (n : Nat) : Nat := f(n)
  def Idn (n : Nat) : Nat := n
  def E1 (n : Nat) : Nat := Ap((λ(x : Nat) : Nat => x), n)
  def E2 (n : Nat) : Nat := Ap(Idn, n)
}

#guard_msgs (drop warning) in
ochr CloF {
  def F (n : Nat) : Nat := (let m = n; let w = (λ(x : &Nat) : Unit => *x := S(Z)); w(&m); m)
}

#guard_msgs (drop warning) in
ochr CloG {
  def G1 (n : Nat) : Nat := (let f = (λ(x : Nat) : Nat => (let g = (λ(y : Nat) : Nat => y); g(x))); f(n))
  def G2 (n : Nat) : Nat := (let f = match n { Z => (λ(x : Nat) : Nat => x), S(p) => (λ(x : Nat) : Nat => Z), }; f(n))
}

#guard_msgs (drop warning) in
ochr CloH {
  def H (n : Nat) : Eq(Nat, n, n) := (let f = (λ(x : Nat) : Eq(Nat, x, x) => refl); f(n))
}

#guard_msgs (drop warning) in
ochr CloAtk {
  inductive Bx := MkB(n : Nat)
  def IsZ (n : Nat) : Nat := match n { Z => Z, S(k) => S(Z), }
  -- K1: a captured TYPE (copy) changed after the closure is formed; the closure's codomain/body reads it
  reject def K1 : False := (let X = Unit; let f = (λ(x : Nat) : Type => X); X := Nat; let e : Eq(Type, f(Z), Nat) = refl; match e {})
  reject def K1b : False := (let X = Unit; let f = (λ(x : Nat) : Type => X); X := Nat; let e : Eq(Type, f(Z), Unit) = refl; let g : Eq(Type, X, Unit) = refl; match g {})
  -- K2: a captured copy number changed after formation, the closure's value compared with the new one
  reject def K2 (n : Nat) : False := (let k = Z; let f = (λ(x : Nat) : Nat => clone(k)); k := S(Z); let e : Eq(Nat, f(Z), k) = refl; match e {})
  -- K3: capturing a moved place
  reject def K3 (n : Nat) : Nat := (let k = S(n); let j = k; let f = (λ(x : Nat) : Nat => clone(k)); f(Z))
  -- K4: a closure compared with itself before and after a write to its capture
  reject def K4 : False := (let k = Z; let f = (λ(x : Nat) : Nat => clone(k)); k := S(Z); let g = (λ(x : Nat) : Nat => clone(k)); let e : Eq(Π(x : Nat). Nat, f, g) = refl; match e {})
  -- K5: a recursive local function through its own name
  reject def K5 (n : Nat) : Nat := (let f = (λ(x : Nat) : Nat => f(x)); f(n))
  -- K6: a local function declaring `by` (D136)
  reject def K6 (n : Nat) : False := (let f = (fix F (x : Nat) : False by x := match x { Z => F(Z), S(p) => F(p), }); f(n))
  -- K7: a closure whose codomain depends on its captured value, the captured value written after
  reject def K7 (n : Nat) : False := (let k = Z; let f = (λ(x : Nat) : Eq(Nat, k, Z) => refl); k := S(Z); let e : Eq(Nat, k, Z) = f(Z); match e {})
  -- K8: a closure capturing a borrow (Landin's knot needs one)
  reject def K8 (n : Nat) : Nat := (let c = Z; let r = &c; let f = (λ(x : Nat) : Nat => clone(*r)); f(Z))
  -- K9: a closure whose captured value is lent when it is formed, and written through the borrow after
  reject def K9 : False := (let k = Z; let r = &k; let f = (λ(x : Nat) : Nat => clone(k)); *r := S(Z); let e : Eq(Nat, f(Z), S(Z)) = refl; match e {})
  -- K10: lent and written BEFORE the formation: the closure must see the written value
  reject def K10 : False := (let k = Z; let r = &k; *r := S(Z); let f = (λ(x : Nat) : Nat => clone(k)); let e : Eq(Nat, f(Z), Z) = refl; match e {})
  def K10t : Eq(Nat, S(Z), S(Z)) := (let k = Z; let r = &k; *r := S(Z); let f = (λ(x : Nat) : Nat => clone(k)); let e : Eq(Nat, f(Z), S(Z)) = refl; e)
  -- K11: a closure returning a borrow formed twice, compared
  def K11 : Eq(Nat, Z, Z) := (let f = (λ(x : &Nat) : &Nat => x); let g = (λ(x : &Nat) : &Nat => x); let e : Eq(Π(x : &Nat). &Nat, f, g) = refl; refl)
  -- K12: a proof-valued local lemma with a false codomain, never called
  reject def K12 (n : Nat) : False := (let f = (λ(x : Nat) : False => match x { Z => f(Z), S(p) => f(p), }); f(n))
  -- K13: a λ formed in one arm, the join; then compared
  reject def K13 (n : Nat) : False := (let f = match n { Z => (λ(x : Nat) : Nat => Z), S(p) => (λ(x : Nat) : Nat => S(Z)), }; let e : Eq(Nat, f(Z), Z) = refl; match e {})
  -- K14: a closure applied via a higher-order lemma whose parameter type depends on the closure
  reject def K14 : False := (let f = (λ(x : Nat) : Nat => S(x)); let e : Eq(Nat, f(Z), Z) = refl; match e {})
  -- K15: capture of a copy value inside a match arm, written after the join
  reject def K15 (n : Nat) : False := (let X = Unit; let f = match n { Z => (λ(x : Nat) : Type => X), S(p) => (λ(x : Nat) : Type => X), }; X := Nat; let e : Eq(Type, f(Z), Nat) = refl; match e {})
}

