import Ochr.Meaning.Conv.Probe

/-!
# Attacks on `ReflQ`'s recorded-parameter half (conv3, 2026-12-01; RULING-C3-T4, task 1)

`==` (`Value.beq`) ignores the parameters a constructor value records (and its hint); the run reads them (a constructor
value's meaning is a tree carrying its type's record). Verdicts and reasons asserted. NO false equation is accepted.
- `R2` (ACCEPTED, true): two closures with the same code whose captures are `MkPh[Nat](Z)` and `MkPh[Unit](Z)`. `==`
  identifies the captures (guarded below), whose meanings DIFFER (different records); the closures are not `==`
  (their recorded capture types, `Ph(Nat)` and `Ph(Unit)`, differ: guarded), so [Conv-fun] runs: both observe `0`.
  True: both mean `λk. 0`. The captures are alike only VACUOUSLY (no type has both as members: membership pins the
  record), which is all N3's claim says and all [Conv-fun] uses of them.
- A returned constructor value's parameters are pinned by the codomain, compared first (`R3` phantom, `R3L` `Nil` at
  `Li(Nat)` and at `Li(Unit)`: rejected at the Π-types). At a position of one type the parameters are the type's
  (`R4`, `R6b`, `R9`: rejected at typing). Through an unknown function, the type or value parameter is an argument
  too (`R5`, `R6`: rejected). Through a refinement in place, the recorded parameter is substituted with the rest
  (`R8` true, accepted; `R8f` false, rejected). An annotation records the type's parameters (`R7`, true).
- An unchecked run records them too: the generic calls of `NilF` (`Nil`) and `NilG` (`Nil[Nat]`) both observe `Nil`
  recording one parameter, equal (`AccConvAt`, `ENil`).

**The rule that makes the ignored parameters determined** (for `ReflQ`'s statement): a constructor value's type is its
declaration applied to its RECORDED parameters (`ctorType`; D88, D105: the parameters are written, inferred from the
fields' types, or taken from the expected type), and every position a value enters compares that type with the
position's by conversion ([Call-type] at an argument, the field check at a constructor's field, `Eq`'s and `Id`'s
sides, an ascription, a `let` with a type, a body's leaf against the goal); a capture's position is its recorded type
(`rd`), which `==` on closures and Π-closures DOES compare. So two `==` values at one position record parameters
convertible with that position's type's, hence with each other (N3 at types), hence mean the same; at two different
positions `==` may identify values with different meanings, which N3's claim (`Alike`: at ONE type) does not cover and
no consumer needs.
-/

open Ochr Ochr.Test Ochr.Meaning.Conv

ochr ConvAtkRec uses Nats, Fixtures {
  inductive Ph (A : Type) := MkPh(n : Nat)
  inductive VN (n : Nat) := MkV(x : Nat)
  inductive Li (A : Type) := Nil | Cons(h : A, t : Li(A))
  def MkC (A : Type) (p : Ph(A)) : (Π(k : Nat). Nat) := λ(k : Nat) : Nat => (let q = clone(p); match q { MkPh(n) => n })
  def MkC2 (A : Type) (p : Ph(A)) : (Π(k : Nat). Ph(A)) := λ(k : Nat) : Ph(A) => clone(p)
  def MkL (A : Type) (l : Li(A)) : (Π(k : Nat). Li(A)) := λ(k : Nat) : Li(A) => clone(l)
  def R2 : Eq(Π(k : Nat). Nat, MkC(Nat, MkPh[Nat](Z)), MkC(Unit, MkPh[Unit](Z))) := refl
  reject def R3 : Eq(Π(k : Nat). Ph(Nat), MkC2(Nat, MkPh[Nat](Z)), MkC2(Unit, MkPh[Unit](Z))) := refl
  reject def R3L : Eq(Π(k : Nat). Li(Nat), MkL(Nat, Nil[Nat]), MkL(Unit, Nil[Unit])) := refl
  reject def R4 : Eq(Ph(Nat), MkPh[Nat](Z), MkPh[Unit](Z)) := refl
  reject def R5 (f : Π(A : Type) (p : Ph(A)). Nat) : Eq(Nat, f(Nat, MkPh[Nat](Z)), f(Unit, MkPh[Unit](Z))) := refl
  reject def R6 (f : Π(m : Nat) (v : VN(m)). Nat) : Eq(Nat, f(S(S(Z)), MkV[S(S(Z))](Z)), f(S(Z), MkV[S(Z)](Z))) := refl
  reject def R6b (g : Π(v : VN(S(Z))). Nat) : Eq(Nat, g(MkV[S(Z)](Z)), g(MkV[S(S(Z))](Z))) := refl
  def R7 : Eq(Ph(Nat), (MkPh(Z) : Ph(Nat)), MkPh[Nat](Z)) := refl
  def R8 (n : Nat) (f : Π(m : Nat) (v : VN(m)). Nat) : Nat := (let a = f(clone(n), MkV[clone(n)](Z)); match n { Z => (let e : Eq(Nat, a, f(Z, MkV[Z](Z))) = refl; Z), S(k) => Z })
  reject def R8f (n : Nat) (f : Π(m : Nat) (v : VN(m)). Nat) : Nat := (let a = f(clone(n), MkV[clone(n)](Z)); match n { Z => Z, S(k) => (let e : Eq(Nat, a, f(S(k), MkV[Z](Z))) = refl; Z) })
  reject def R9 (A : Type) (h : Eq(Type, A, Nat)) : Eq(Π(k : Nat). Ph(A), MkC2(A, MkPh[A](Z)), MkC2(A, MkPh[Nat](Z))) := refl
}

#guard (run "ConvAtkRec" ConvAtkRec).rejectedWith [
  ("R3", "the right side of Eq has type Π(k : Nat). Ph(κ1) where κ1 = Unit, expected Π(k : Nat). Ph(Nat)"),
  ("R4", "the right side of Eq has type Ph(Unit), expected Ph(Nat)"),
  ("R5", "the body of R5 has type ⊤, but the goal is Eq(Nat, ⌈σ2(Nat, MkPh(0))⌉, ⌈σ2(Unit, MkPh(0))⌉)"),
  ("R6", "the body of R6 has type ⊤, but the goal is Eq(Nat, ⌈σ2(2, MkV(0))⌉, ⌈σ2(1, MkV(0))⌉)"),
  ("R6b", "argument 1 (v) has type VN(2), expected VN(1)"),
  ("R9", "argument 2 (p) has type Ph(Nat), expected Ph(σ0)")]

namespace Ochr.Meaning.Conv.Rec
open Ochr
def phAt (A : Value) : Value := .ind "Ph" 0 ⟨"MkPh"⟩ [A] [.zero]
-- `==` ignores the recorded parameter: the two captures of `R2` are identified
#guard Value.beq (phAt .tNat) (phAt .tUnit)
-- ... but not the closures: their recorded capture types differ (the position's type carries the parameter)
def cloAt (A : Value) : Value :=
  .clo [phAt A] (.val .zero) [(.other, .tInd "Ph" [A])]
#guard !(Value.beq (cloAt .tNat) (cloAt .tUnit))
end Ochr.Meaning.Conv.Rec
