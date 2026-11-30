import Ochr.Examples.Nat

open Ochr.Test

-- theory10: the programs carrying the findings of 28 to 30 November, run on main's checker.

-- Proof terms: where consistency's content sits; the acceptance tests' programs.
ochr T10Proofs uses Nats {
  reject def Ctl : Eq(Nat, Z, S(Z)) := refl
  def tt : True := refl
  def L (n : Nat) : Eq(Nat, n, n) := refl
  def Idp (P : Prop) (h : P) : P := h
  def Uc (P : Prop) (h : P) : And(True, P) := h
  def IsZ (n : Nat) : Nat := match n { Z => Z, S(m) => Z, }
  def IsZ0 (n : Nat) : Eq(Nat, IsZ(n), Z) := match n { Z => refl, S(m) => refl, }
  inductive ExZ : Prop := WZ(n : Nat, e : Eq(Nat, n, Z))
  def Q (h : ExZ) : Nat := (let q = match h { WZ(n, e) => e, }; Z)
  reject def BM1 : False := (let h : ExZ = WZ(Z, refl); match h { WZ(n, e) => (n := S(Z); match h { WZ(n2, e2) => match e2 {}, }), })
  inductive DS3 : Prop := MkDS3(p : True, q : Eq(True, p, p))
  def UseDS3 (d : DS3) : Nat := match d { MkDS3(p, q) => (let k : Eq(True, p, p) = q; S(Z)) }
  def UseDS3Run : Eq(Nat, UseDS3(MkDS3(I, refl)), 1) := refl
  reject def WrP (d : DS3) : Nat := match d { MkDS3(p, q) => (p := I; Z) }
  inductive And2 (P : Prop) (Q : Prop) : Prop := Intro2(l : P, r : Q)
  def AndRd (P : Prop) (Q : Prop) (h : And2(P, Q)) : Q := match h { Intro2(a, b) => b }
  reject def AndWr (P : Prop) (Q : Prop) (h : And2(P, Q)) (q : P) : P := match h { Intro2(a, b) => (a := q; a) }
}

-- One decision, one function: the end of a body against the evaluator; hints.
ochr T10OneFn uses Nats {
  reject def Ctl : Eq(Nat, Z, S(Z)) := refl
  def Lc (x : &Nat) : True := (*x; refl)
  def Dc (x : &Nat) : Unit := (let h : True = (*x; refl); ())
  def TW (x : &Nat) : Type := (*x := 5; Nat)
  def UseTW (n : Nat) : Nat := (let T = TW(&n); n)
  def UseTW0 : Eq(Nat, UseTW(0), 0) := refl
  inductive Box := MkBox(v : Nat)
  def TB (b : Box) : Nat := match b.0 { Z => 0, S(m) => 1, }
  def TB2 (b : Box) : Nat := (let r = match b.0 { Z => 0, S(m) => 1, }; r)
  reject def GL (n : Nat) : (let z = 0; Type) := Nat
  def P0 : Type₁ := Prop
  def GP (n : Nat) : P0 := True
  def one : Nat := S(Z)
  def H1 (n : Nat) : Nat := S(?)
  inductive Bx := MkBx(v : Nat)
  def Id1 (x : Nat) : Nat := x
  def HI (n : Nat) : Nat := Id1(?)
  def HC (n : Nat) : Bx := MkBx(?)
}

-- Declarations: an earlier parameter's reading.
ochr T10Decls uses Nats {
  reject def Ctl : Eq(Nat, Z, S(Z)) := refl
  inductive CPT (F : Π(n : Nat). Type) (B : F(Z)) := MkCPT
  def AppU (U : Type₁) (F : Π(x : U). Type) (a : U) : Type := F(a)
  inductive LB (U : Type₁) (F : Π(x : U). Type) (a : U) := MkLB(y : AppU(U, F, a))
  reject inductive BadLB := MkBadLB(x : LB(Type, λ(X : Type) : Type => (Π(b : X). Nat), BadLB))
}

-- Recursion and its self; the doors' program.
ochr T10Rec uses Nats {
  reject def Ctl : Eq(Nat, Z, S(Z)) := refl
  def R2 (n : Nat) : Nat by n := match n { Z => Z, S(m) => (let g = (λ(u : Unit) : Nat => R2(clone(m))); g(())) }
  def R2Run : Eq(Nat, R2(3), 0) := refl
  def NR (n : Nat) : Nat := S(n)
  def NRRuns : Eq(Nat, NR(0), 1) := refl
  reject def NSelf (n : Nat) : Nat := NSelf(n)
  def Pick (n : Nat) (x : &Nat) (y : &Nat) : &Nat := match n { Z => x, S(m) => y, }
  def E (n : Nat) (b : Nat) : Unit := (let a = 0; let q = Pick(n, &a, &b); ())
  def EA (n : Nat) (b : Nat) : Nat := (let a = 0; let q = Pick(n, &a, &b); let t : Eq(Nat, a, a) = refl; a)
}
