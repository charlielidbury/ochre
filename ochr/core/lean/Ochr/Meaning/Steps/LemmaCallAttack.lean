import Ochr.Test

/-!
# The CALL OF A LEMMA, attacked on the real checker (lead61, 2026-11-30; docs/31 D346)

D320's row "call of a lemma `g(ā, p̄)`": the checker runs each argument on a private copy (`stmtArgIf`: the call returns
a proof, so it is a statement), then `callType` binds each parameter to its argument's VALUE and checks the argument's
type against the parameter's (`expectTy`), and returns the codomain at the arguments. Soundness needs each argument a
member of its parameter's type. Every attempt below is a definition of `False` (most build a function into `False` and
apply it), so "accepted" would be a closed proof of `False`. ALL ARE REJECTED, each for its own reason, pinned. The
supporting declarations are accepted; `B4` (`LeF(?)`) is accepted WITH A HOLE, which the consistency theorem excludes
(`NoHoles`). `Le0(a, b)` says `a = 0` whatever `b` is, so swapping its arguments turns a true proposition false.

* **Orientation** (`A1`–`A3`, `E1`; `E2` a TRUE claim, rejected: conversion does not know symmetry).
* **An unknown proposition** (`B1`–`B3`, `B5`): an argument at `σ0` against `False` or `σ1`; a hole is not refined by the
  comparison (`B5`: `⊤` against the hole's `σ0`, rejected), so a parameter `P : Prop` cannot be instantiated two ways.
* **A function into propositions** applied to a λ (`C1`), a global (`C2`, `C6`), a stuck block (`C3`), a stuck call at
  another unknown (`C4`), a closure that captured a variable written afterwards (`K1`).
* **A dependent lemma at another `n`** (`D1`–`D8`, `G1`): the binding written between, the write inside an argument (on the
  copy, so it does not survive), through a borrow, the lemma's body writing through its borrow (`D6`, `D7`: the goal is
  read at entry), the proposition argument written inside itself (`G1`).
* **An unknown refined between the arguments** (`U2`: a split inside an argument's annotated block does not leak; `U3`,
  a TRUE call, REJECTED: the in-place refinement made inside an argument's copy is undone at the restore while the
  argument's type keeps the refined `σ1`, so the parameter's `⌈Fst(σ0)⌉` is compared with it: completeness only; `U4`).
* **A stale annotation** (`S1`: an annotated match on a proof whose arms write `n` before proving; `S2`: unannotated,
  D157's message).
* **Recursion** (`R1`–`R5`, `R8`, `R10`, `R12`–`R14`, `RB1`–`RB3`, `RN`, `RN3`): a larger argument, itself unchanged, a
  write to the decreasing parameter or its sub-place (direct, through a borrow, through a call, inside the argument),
  through a closure (`R8`), a local `fix` (`R5`), a decreasing PROOF (`RN`: refused at the declaration).
* **Projection** (`P1`–`P4`), **a borrow of a lemma** (`BF`, `F4`: D66, a proof's Π is not borrowed), **a closure that
  captured a proof** (`F1`), **a function parameter instantiated with the lemma** (`F2`, `F3`: [Conv-pi] compares
  domains), **a stuck block as the head** (`F5`).
* **The private copy** (`W1`, `W2`): a write inside a lemma's argument does not survive the call (the reference also runs
  the call on a copy).
-/

open Ochr.Test

#guard_msgs (drop warning) in
ochr LCAtk {
  inductive Or2 (P : Prop) (Q : Prop) : Prop := inl(p : P) | inr(q : Q)
  inductive Le0 (a : Nat) (b : Nat) : Prop := mk0(e : Eq(Nat, a, Z))
  inductive Pr := MkP(a : Nat, b : Nat)
  def Fst (x : Pr) : Nat := match x { MkP(a, b) => a, }
  def IsZ (n : Nat) : Nat := match n { Z => Z, S(k) => S(Z), }
  def PF (n : Nat) : Prop := match n { Z => False, S(k) => True, }
  def PZ (n : Nat) : Prop := Eq(Nat, n, Z)
  def LeF (h : Le0(S(Z), Z)) : False := match h { mk0(e) => match e {}, }
  def IdL (n : Nat) (h : Le0(n, Z)) : Le0(n, Z) := h
  def Use (P : Prop) (h : P) : P := h
  def Ap (P : Π(n : Nat). Prop) (n : Nat) (h : P(n)) : P(n) := h
  def UPF (n : Nat) (h : PF(n)) : PF(n) := h
  def IdB (x : &Nat) (h : Le0(*x, Z)) : Le0(*x, Z) := h
  def Pa (n : Nat) : And(Le0(Z, n), True) := Intro(mk0(refl), refl)
  def HO (f : Π(n : Nat) (h : Le0(Z, n)). Le0(n, Z)) : False := LeF(f(S(Z), mk0(refl)))
  def FstL (x : Pr) (h : Eq(Nat, Fst(x), Z)) : Eq(Nat, Fst(x), Z) := h
  def ZL (n : Nat) (h : Eq(Nat, Z, n)) : Le0(n, Z) := mk0(symm(h))
  def Appl (g : Π(m : Nat). False) : False := g(Z)
  def Set2 (x : &Nat) : Unit := *x := S(S(Z))
  def Po (n : Nat) : Or2(Le0(Z, n), False) := inl(mk0(refl))
  reject def BF (f : &(Π(n : Nat) (h : Le0(Z, n)). Le0(n, Z))) : False := LeF((*f)(S(Z), mk0(refl)))
  inductive NP : Prop := base | step(p : NP)
  -- orientation
  reject def A1 : False := (let f = (λ(n : Nat) (h : Le0(Z, n)) : Le0(n, Z) => IdL(n, h)); LeF(f(S(Z), mk0(refl))))
  reject def A2 : False := (let h : Le0(Z, S(Z)) = mk0(refl); LeF(h))
  reject def A3 : False := LeF(IdL(S(Z), mk0(refl)))
  -- an unknown proposition
  reject def B1 : False := (let g = (λ(P : Prop) (h : P) : False => Use(False, h)); g(True, refl))
  reject def B2 : False := Use(False, refl)
  reject def B3 : False := (let g = (λ(P : Prop) (Q : Prop) (h : P) : Q => Use(Q, h)); g(True, False, refl))
  def B4 : False := LeF(?)
  reject def B5 : False := Use(?, refl)
  -- a function into propositions
  reject def C1 : False := (let k : Eq(Nat, S(Z), Z) = Ap(λ(n : Nat) : Prop => Eq(Nat, n, Z), S(Z), refl); match k {})
  reject def C2 : False := (let k : Eq(Nat, S(Z), Z) = Ap(PZ, S(Z), refl); match k {})
  reject def C3 : False := (let f = (λ(m : Nat) : False => (let k : PZ(S(Z)) = Ap(match m { Z => PZ, S(j) => PZ, }, S(Z), refl); match k {})); f(Z))
  reject def C4 : False := (let f = (λ(n : Nat) (m : Nat) (h : PF(m)) : PF(n) => UPF(n, h)); f(Z, S(Z), refl))
  reject def C5 : False := UPF(Z, refl)
  -- a dependent lemma at another `n`
  reject def D1 : False := (let x = Z; let h : Le0(x, Z) = mk0(refl); x := S(Z); LeF(IdL(clone(x), h)))
  reject def D2 : False := (let x = Z; let h : Le0(x, Z) = mk0(refl); LeF(IdL((x := S(Z); clone(x)), h)))
  reject def D3 : False := (let y = Z; let h : Le0(y, Z) = mk0(refl); y := S(Z); LeF(IdB(&y, h)))
  reject def D4 : False := (let f = (λ(n : Nat) (h : Le0(n, Z)) : False => (n := S(Z); LeF(IdL(clone(n), h)))); f(Z, mk0(refl)))
  reject def D5 : False := (let f = (λ(x : &Nat) (h : Le0(*x, Z)) : False => (*x := S(Z); LeF(IdB(x, h)))); let y = Z; f(&y, mk0(refl)))
  reject def D6 : False := (let w = (λ(x : &Nat) : Le0(*x, Z) => (*x := Z; mk0(refl))); let y = S(Z); LeF(w(&y)))
  -- recursion
  reject def R1 (n : Nat) : False by n := R1(S(n))
  reject def R2 (n : Nat) : False by n := R2(n)
  reject def R3 (n : Nat) : False by n := match n { Z => R3(S(Z)), S(k) => R3(k), }
  reject def R4 (n : Nat) : False by n := (n := S(S(Z)); match n { Z => R4(Z), S(k) => R4(clone(k)), })
  -- a stale annotation
  reject def S1 : False := (let f = (λ(n : Nat) (h : Or2(True, True)) : Le0(n, Z) => IdL(clone(n), (match h { inl(p) => (n := Z; (mk0(refl) : Le0(n, Z))), inr(q) => (n := Z; (mk0(refl) : Le0(n, Z))), } : Le0(n, Z)))); LeF(f(S(Z), inl(refl))))
  -- projection
  reject def P1 : False := LeF(Pa(S(Z)).0)
  reject def P2 : False := (let p = Pa(S(Z)); match p.1 {})
  -- through a borrow, a closure, a function parameter
  reject def F1 : False := (let f = (λ(n : Nat) (h : Le0(n, Z)) : False => (let g = (λ(u : Unit) : Le0(n, Z) => h); n := S(Z); LeF(g(())))); f(Z, mk0(refl)))
  reject def F2 : False := HO(IdL)
  reject def F3 : False := HO(λ(n : Nat) (h : Le0(n, Z)) : Le0(n, Z) => h)
  reject def D7 (x : &Nat) : Le0(*x, Z) := (*x := Z; mk0(refl))
  reject def D8 : False := (let y = Z; let h : Le0(y, Z) = mk0(refl); LeF(IdB(&y, (y := S(Z); h))))
  reject def E1 : False := (let f = (λ(n : Nat) (h : Eq(Nat, n, S(Z))) : Le0(n, Z) => ZL(n, h)); LeF(f(S(Z), refl)))
  reject def E2 (n : Nat) (h : Eq(Nat, n, Z)) : Le0(n, Z) := ZL(n, h)
  reject def G1 : False := (let f = (λ(y : Nat) (h : Le0(y, Z)) : False => LeF(Use((y := S(Z); Le0(y, Z)), h))); f(Z, mk0(refl)))
  reject def K1 : False := (let y = Z; let P = (λ(n : Nat) : Prop => Le0(y, Z)); let h : P(Z) = mk0(refl); y := S(Z); LeF(Ap(P, Z, h)))
  reject def U2 : False := (let f = (λ(n : Nat) : Le0(n, Z) => IdL(clone(n), (match n { Z => (mk0(refl) : Le0(Z, Z)), S(k) => (mk0(refl) : Le0(Z, Z)), } : Le0(Z, Z)))); LeF(f(S(Z))))
  reject def S2 : False := (let f = (λ(n : Nat) (h : Or2(Le0(n, Z), Le0(n, Z))) : Le0(n, Z) => IdL(clone(n), match h { inl(p) => p, inr(q) => q, })); LeF(f(S(Z), inl(mk0(refl)))))
  reject def F4 : False := (let g = IdL; let r = &g; LeF((*r)(S(Z), mk0(refl))))
  reject def F5 : False := (let f = (λ(m : Nat) : False => LeF((match m { Z => IdL, S(j) => IdL, } : Π(n : Nat) (h : Le0(n, Z)). Le0(n, Z))(S(Z), mk0(refl)))); f(Z))
  reject def R5 : False := (let f = (fix f (n : Nat) : False := f(n)); f(Z))
  reject def R8 (n : Nat) : False by n := Appl(λ(m : Nat) : False => R8(clone(m)))
  reject def R10 (n : Nat) (h : PF(n)) : False by n := match n { Z => h, S(k) => (k := S(S(Z)); R10(clone(k), refl)), }
  reject def R12 (n : Nat) (h : PF(n)) : False by n := match n { Z => h, S(k) => (Set2(&k); R12(clone(k), refl)), }
  reject def R13 (n : Nat) (h : PF(n)) : False by n := match n { Z => h, S(k) => (let r = &k; *r := S(S(Z)); R13(clone(k), refl)), }
  reject def R14 (n : Nat) (h : PF(n)) : False by n := match n { Z => h, S(k) => R14((k := S(S(Z)); clone(k)), refl), }
  reject def RN (h : NP) : False by h := match h { base => RN(step(base)), step(p) => RN(p), }
  reject def RN3 (h : NP) : False by h := match h { base => RN3(base), step(p) => RN3(p), }
  reject def P3 : False := match Pa(S(Z)).1 {}
  reject def P4 : False := LeF(Po(S(Z)).0)
  reject def C6 : False := (let k : PF(Z) = Ap(PF, Z, refl); k)
  reject def RB1 (x : &Nat) (h : PF(*x)) : False by x := match *x { Z => h, S(k) => (*x := S(S(Z)); RB1(x, refl)), }
  reject def RB2 (x : &Nat) (h : PF(*x)) : False by x := match *x { Z => h, S(k) => (k := S(S(Z)); RB2(&k, refl)), }
  reject def RB3 (x : &Nat) (h : PF(*x)) : False by x := match *x { Z => h, S(k) => (*x := S(S(S(Z))); RB3(&k, refl)), }
  reject def U3 (x : Pr) (h : Eq(Nat, Fst(x), Z)) : Eq(Nat, Fst(x), Z) := FstL(x, (let y = match x { MkP(a, b) => a, }; h))
  reject def U4 : False := (let f = (λ(x : Pr) (h : Eq(Nat, Fst(x), S(Z))) : Eq(Nat, Fst(x), Z) => FstL(x, (let y = match x { MkP(a, b) => a, }; h))); let e = f(MkP(S(Z), Z), refl); match e {})
  -- the private copy
  reject def W2 : False := (let y = Z; LeF(Use(Le0(y, Z), (y := S(Z); (mk0(refl) : Le0(Z, Z))))))
  reject def W1 : Eq(Nat, Z, S(Z)) := (let y = Z; let k = Use(True, (y := S(Z); refl)); let e : Eq(Nat, y, S(Z)) = refl; e)
}

namespace Ochr.Meaning.Steps.LemmaCallAtk

open Ochr

def verdicts : List (String × String) :=
  (Ochr.Test.runWith (some Prelude) "LCAtk" LCAtk {} (located := false)).rows.map fun r =>
    (r.name, match r.verdict with | .accepted => "accepted" | .rejected m _ => m | .undecided m => s!"undecided: {m}")

#guard (Ochr.Test.runWith (some Prelude) "LCAtk" LCAtk {} (located := false)).allAsExpected

-- each rejection's reason, pinned (57 rows: 54 definitions of `False`, `BF`'s declaration, and two TRUE claims `E2`, `U3`
-- rejected by conversion: completeness only)
#guard verdicts.filter (fun r => r.2 != "accepted") == [
  ("BF", "[D66] &Π(n : Nat) (h : Le0(0, n)). Le0(n, 0): Π(n : Nat) (h : Le0(0, n)). Le0(n, 0) is not in Type₀ (only runtime types are borrowed: never a proposition, Prop, a universe, or a type not known to be in Type₀)"),
  ("A1", "argument 2 (h) has type Le0(0, σ0), expected Le0(σ0, 0)"),
  ("A2", "argument 1 (h) has type Le0(0, 1), expected Le0(1, 0)"),
  ("A3", "field e of mk0 has type ⊤, expected False"),
  ("B1", "argument 2 (h) has type σ0, expected False"),
  ("B2", "argument 2 (h) has type ⊤, expected False"),
  ("B3", "argument 2 (h) has type σ0, expected σ1"),
  ("B5", "argument 2 (h) has type ⊤, expected σ0"),
  ("C1", "argument 3 (h) has type ⊤, expected False"),
  ("C2", "argument 3 (h) has type ⊤, expected False"),
  ("C3", "argument 3 (h) has type ⊤, expected ⌈⌈(fix _ (m : Nat) : Π(n : Nat). Prop := match m { Z => PZ, S _ => PZ })(σ0)⌉(1)⌉"),
  ("C4", "argument 2 (h) has type ⌈PF(σ1)⌉, expected ⌈PF(σ0)⌉"),
  ("C5", "argument 2 (h) has type ⊤, expected False"),
  ("D1", "argument 2 (h) has type Le0(0, 0), expected Le0(1, 0)"),
  ("D2", "argument 2 (h) has type Le0(0, 0), expected Le0(1, 0)"),
  ("D3", "argument 2 (h) has type Le0(0, 0), expected Le0(1, 0)"),
  ("D4", "argument 2 (h) has type Le0(σ0, 0), expected Le0(1, 0)"),
  ("D5", "argument 2 (h) has type Le0(σ0, 0), expected Le0(1, 0)"),
  ("D6", "field e of mk0 has type ⊤, expected Eq(Nat, σ0, 0)"),
  ("R1", "[Rec] at R1(S(σ0)): the argument in the decreasing position is not a strict subterm of that parameter's entry value as refined so far"),
  ("R2", "[Rec] at R2(σ0): the argument in the decreasing position is not a strict subterm of that parameter's entry value as refined so far"),
  ("R3", "[Rec] at R3(1): the argument in the decreasing position is not a strict subterm of that parameter's entry value as refined so far"),
  ("R4", "[Rec] at R4(1): the argument in the decreasing position is not a strict subterm of that parameter's entry value as refined so far"),
  ("S1", "an arm of the annotated match has type Le0(0, 0), but the annotation is Le0(σ0, 0)"),
  ("P1", "argument 1 (h) has type Le0(0, 1), expected Le0(1, 0)"),
  ("P2", "a match with no arms on p.r : True, which has constructors"),
  ("F1", "argument 1 (h) has type Le0(σ0, 0), expected Le0(1, 0)"),
  ("F2", "argument 1 (f) has type Π(n : Nat) (h : Le0(n, 0)). Le0(n, 0), expected Π(n : Nat) (h : Le0(0, n)). Le0(n, 0)"),
  ("F3", "argument 1 (f) has type Π(n : Nat) (h : Le0(n, 0)). Le0(n, 0), expected Π(n : Nat) (h : Le0(0, n)). Le0(n, 0)"),
  ("D7", "field e of mk0 has type ⊤, expected Eq(Nat, σ0, 0)"),
  ("D8", "argument 1 (h) has type Le0(0, 0), expected Le0(1, 0)"),
  ("E1", "argument 2 (h) has type Eq(Nat, σ0, 1), expected Eq(Nat, 0, σ0)"),
  ("E2", "argument 2 (h) has type Eq(Nat, σ0, 0), expected Eq(Nat, 0, σ0)"),
  ("G1", "argument 2 (h) has type Le0(σ0, 0), expected Le0(1, 0)"),
  ("K1", "argument 1 (h) has type Le0(0, 0), expected Le0(1, 0)"),
  ("U2", "argument 2 (h) has type Le0(0, 0), expected Le0(σ0, 0)"),
  ("S2", "annotate a match on a proof outside tail position (let x : T = match p {…})"),
  ("F4", "[D66] &g: its type Π(n : Nat) (h : Le0(n, 0)). Le0(n, 0) is not in Type₀ (only runtime types are borrowed: never a proposition, Prop, a universe, or a type not known to be in Type₀)"),
  ("F5", "field e of mk0 has type ⊤, expected False"),
  ("R5", "f is not in scope in its own body: it declares no decreasing parameter (`by x`), so it is not recursive (D31)"),
  ("R8", "[Rec] at R8(σ1): the argument in the decreasing position is not a strict subterm of that parameter's entry value as refined so far"),
  ("R10", "[Rec] at R10(2, ⋆): the argument in the decreasing position is not a strict subterm of that parameter's entry value as refined so far"),
  ("R12", "[Rec] at R12(2, ⋆): the argument in the decreasing position is not a strict subterm of that parameter's entry value as refined so far"),
  ("R13", "[Rec] at R13(2, ⋆): the argument in the decreasing position is not a strict subterm of that parameter's entry value as refined so far"),
  ("R14", "[Rec] at R14(2, ⋆): the argument in the decreasing position is not a strict subterm of that parameter's entry value as refined so far"),
  ("RN", "`by h`: the decreasing parameter must have an inductive type (or be a borrow of one)"),
  ("RN3", "`by h`: the decreasing parameter must have an inductive type (or be a borrow of one)"),
  ("P3", "a match with no arms on ⋄match : True, which has constructors"),
  ("P4", "⋄Po(…).0: Or2 has 2 constructors, and `.0` names a field of a type with exactly one (use match)"),
  ("C6", "argument 3 (h) has type ⊤, expected False"),
  ("RB1", "[Rec] at RB1(borrow_0 2, ⋆): the argument in the decreasing position is not a strict subterm of that parameter's entry value as refined so far"),
  ("RB2", "[Rec] at RB2(borrow_1 2, ⋆): the argument in the decreasing position is not a strict subterm of that parameter's entry value as refined so far"),
  ("RB3", "[Rec] at RB3(borrow_1 2, ⋆): the argument in the decreasing position is not a strict subterm of that parameter's entry value as refined so far"),
  ("U3", "argument 2 (h) has type Eq(Nat, σ1, 0), expected Eq(Nat, ⌈Fst(σ0)⌉, 0)"),
  ("U4", "argument 2 (h) has type Eq(Nat, σ1, 1), expected Eq(Nat, ⌈Fst(σ0)⌉, 0)"),
  ("W2", "argument 1 (h) has type Le0(0, 0), expected Le0(1, 0)"),
  ("W1", "the ascribed term has type ⊤, expected False")]


end Ochr.Meaning.Steps.LemmaCallAtk
