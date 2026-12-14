import Ochr.Test

/-! # 14. Universes

`Prop` and `Type` both live in `Type₁`, side by side, as `Prop` and `Set` do in Coq (D66):
`Type` holds only types that exist at runtime, which is what lets every `A : Type` be
borrowed (`BorrowTypes`). There is no `Type : Type`, and universes are not cumulative, so a
proposition is not a `Type` (RULES preamble). Non-cumulativity matters for erasure: with
`Prop ≤ Type`, a function declared to return a `Type` could return a proposition, and whether
its calls are erased would depend on the value (D28).

Defined in the preamble of RULES, in P2 and in D66. -/

open Ochr.Test

ochr Universes {
  -- `Prop` and `Type` are types in `Type₁` ...
  def PropInType1 : Type₁ := Prop
  def TypeInType1 : Type₁ := Type

  -- ... but neither is a `Type`: `Prop` is not in `Type` (D66) ...
  reject def PropInType : Type := Prop
  reject def TypeInType : Type := Type

  -- ... and a proposition is not a `Type`.
  reject def NonCumul (P : Prop) : Type := P

  -- ## What goes wrong with borrows of types
  -- A borrow of a type would make `Type` impredicative (D48 (1)): `Impred` quantifies over all
  -- of `Type` and is itself in `Type`, and `SelfApp` applies the polymorphic identity to
  -- itself. An impredicative `Type` with the impredicative `Prop` beside it admits Hurkens'
  -- paradox, a proof of `False`, and has no set-theoretic model. So only what is in `Type`
  -- may be borrowed, and `Type` itself is in `Type₁` (see `BorrowTypes`).
  reject def Impred : Type := Π(x : &Type) (a : *x). *x
  -- twin of Impred: the borrow is of a `Nat`, which is in `Type`, not of `Type` itself, so the dependent `*x` becomes `Nat`
  def ImpredOk : Type := Π(x : &Nat) (a : Nat). Nat
  reject def PolyId (x : &Type) (a : *x) : *x := a
  -- twin of PolyId: borrows a `Nat` instead of `Type`
  def PolyIdOk (x : &Nat) (a : Nat) : Nat := a

  reject def SelfApp (u : Unit) : Impred := (
    let T = Impred;
    PolyId(&T, PolyId)
  )

  -- twin of SelfApp: applies the twin identity to a borrowed `Nat`, no self-application at a borrowed `Type`
  def SelfAppOk (u : Unit) : Nat := (
    let c = 0;
    PolyIdOk(&c, 3)
  )

  reject def SelfAppEq (n : Nat) :
      Id(Nat, let T = Impred; let f = PolyId(&T, PolyId); let N = Nat; f(&N, n), n) := refl

  -- twin of SelfAppEq: the twin identity applied to a borrowed `Nat` returns its argument
  def SelfAppEqOk (n : Nat) :
      Id(Nat, let f = PolyIdOk; let c = 0; f(&c, n), n) := refl

  reject def PolyTy : Type := Π(x : &Type) (a : Nat). Nat
  -- twin of PolyTy: borrows a `Nat` instead of `Type`
  def PolyTyOk : Type := Π(x : &Nat) (a : Nat). Nat
}


/-! ## Sorts are syntactic

A term written where a type is expected must have a *declared* type that is a sort, read
from the declared types of its heads without normalising (D55). `T(Z)` computes to `⊤`, but
its declared type is `P(Z)`, which is a sort only by computation, so it cannot be written as a
type. Before D55 Ochr had two notions of "proposition", the declared sort (erasure) and the
computed one (conversion), and moving values between them gave closed proofs of `False`
(reviewer-4 W1: `Boom`, `Boom2`, `Boom4`) and a proposition with two distinguishable proofs
(W2: `TT`, `K1`, `K2`). The programs are reviewer-4's, verbatim except that `P` is declared in `Type₁`, where `Prop` lives since D66; with D55 each falls where
`T(Z)` is written as a type (D54 alone already rejects `Boom`,
`Boom2`, `RunIs` and `Lie4` at their arguments).

Defined in RULES P2 ("Sorts are syntactic"). -/

ochr Sorts {
  def P (n : Nat) : Type₁ := match n { Z => Prop, S _ => Prop }
  def T (n : Nat) : P(n) := match n { Z => ⊤, S _ => ⊤ }
  reject def W (u : Unit) : T(Z) := refl
  -- twin of W: the type is written `⊤`, whose declared type is a sort, instead of `T(Z)`
  def WOk (u : Unit) : ⊤ := refl
  reject def f (x : &Nat) : T(Z) := (*x := S(Z); W(()))
  -- twin of f: result type written `⊤` instead of `T(Z)`
  def fOk (x : &Nat) : ⊤ := (*x := S(Z); WOk(()))
  def RunK (k : Π(x : &Nat). ⊤) (x : &Nat) : Unit := (k(x); ())
  def Stmt (k : Π(x : &Nat). ⊤) (x : &Nat) : Id(Unit, RunK(k, &*x), ()) := refl
  reject def Boom : False := (let c = 0; Stmt(f, &c))

  def RunGen (k : Π(x : &Nat). ⊤) : Id(Nat, let c = 0; RunK(k, &c); c, 0) := refl
  reject def Boom2 : False := RunGen(f)
  reject def RunIs : Id(Nat, let c = 0; RunK(f, &c); c, 1) := refl

  reject def Lie4 (n : Nat) : Id(Nat, (let c = Z; match n {
      Z => (let q : (Π(x : &Nat). ⊤) = f; q(&c); ()),
      S _ => (let q : (Π(x : &Nat). ⊤) = f; q(&c); ()) }; c), 1) := match n { Z => refl, S _ => refl }
  reject def Boom4 : False := Lie4(0)

  reject def TT : Prop := Π(x : &Nat). T(Z)
  -- twin of TT: `⊤` instead of `T(Z)`
  def TTOk : Prop := Π(x : &Nat). ⊤
  reject def g2 (x : &Nat) : T(Z) := W(())
  -- twin of g2: result type written `⊤` instead of `T(Z)`
  def g2Ok (x : &Nat) : ⊤ := WOk(())
  reject def k (h : Π(x : &Nat). T(Z)) : Nat := (let c = Z; h(&c); c)
  -- twin of k: the argument's result type is written `⊤` instead of `T(Z)`
  def kOk (h : Π(x : &Nat). ⊤) : Nat := (let c = Z; h(&c); c)
  reject def K1 : Eq(Nat, k(f), 1) := refl
  -- twin of K1: the `⊤`-typed `kOk` and `fOk`, whose call is erased, so the count stays 0 rather than 1
  def K1Ok : Eq(Nat, kOk(fOk), 0) := refl
  reject def K2 : Eq(Nat, k(g2), 0) := refl
  -- twin of K2: the `⊤`-typed `kOk` and `g2Ok`
  def K2Ok : Eq(Nat, kOk(g2Ok), 0) := refl
}



/-! ## A Π-type inside a type (D86)

The sort of a Π-type is read from the declared sorts of its parameter types and codomain
(RULES P2), and a parameter type or codomain that is itself a Π-type is no exception.
`Π(x : Nat). Prop` is in `Type₁`, so a Π over it is in `Type₁` too, and
`Π(y : Nat). Eq(Nat, y, y)` is a proposition, so a Π into it is a proposition. Before D86
the readers read every Π-type written inside a type, or bound by a `let`, as `Type`. Typing
rejected `Pred1` and `Curried` with its INTERNAL [D55] assertion, and `LetProp` and `LetCod`,
whose `A` was then not a proposition, with its INTERNAL [pre-pass] assertion. A function's type
is never asserted, so D66 borrowed a function in `Type₁` (`BorrowG`), a proof (`BorrowQ`) and
the place of a stuck match (`StuckG`), while the same types written through `Pow` were
rejected (`BorrowG2`, `StuckG2`).

Defined in RULES P2 ("The sort of a Π-type is read from declared sorts") and D66. -/

ochr PiSorts {
  -- A Π over predicates on `Nat` is in `Type₁` ...
  def Pred1 : Type₁ := Π(f : Π(x : Nat). Prop). Nat
  -- twin of Pred1: universes are not cumulative, so it is not in `Type₂` ...
  reject def Pred2 : Type₂ := Π(f : Π(x : Nat). Prop). Nat
  -- ... and not in `Type`
  reject def Pred0 : Type := Π(f : Π(x : Nat). Prop). Nat
  -- twin of Pred0: a Π over functions into data is in `Type`
  def Fn0 : Type := Π(f : Π(x : Nat). Nat). Nat
  -- A Π-type in a Π-type in a domain.
  def PredPred1 : Type₁ := Π(f : Π(g : Π(x : Nat). Prop). Nat). Nat
  reject def PredPred0 : Type := Π(f : Π(g : Π(x : Nat). Prop). Nat). Nat
  -- twin of PredPred0: data all the way in
  def FnFn0 : Type := Π(f : Π(g : Π(x : Nat). Nat). Nat). Nat
  def UnivUniv2 : Type₂ := Π(f : Π(g : Π(A : Type₁). Nat). Nat). Nat
  reject def UnivUniv1 : Type₁ := Π(f : Π(g : Π(A : Type₁). Nat). Nat). Nat
  -- A proposition over a Π-type domain is still a proposition (impredicativity), and so is a
  -- curried one, whose codomain is a Π-type into `Prop`.
  def AllPred : Prop := Π(f : Π(x : Nat). Prop). Π(y : Nat). Eq(Nat, y, y)
  reject def AllPred1 : Type₁ := Π(f : Π(x : Nat). Prop). Π(y : Nat). Eq(Nat, y, y)
  def AllPredPred : Prop := Π(f : Π(g : Π(x : Nat). Prop). Nat). Eq(Nat, 0, 0)
  def Curried : Prop := Π(x : Nat). Π(y : Nat). Eq(Nat, y, y)
  reject def CurriedT : Type := Π(x : Nat). Π(y : Nat). Eq(Nat, y, y)
  def CurriedProp : Type₁ := Π(x : Nat). Π(y : Nat). Prop

  -- ## Borrows (D66)
  -- A function's type is read as a written Π-type is: `g`'s is in `Type₁` and `q`'s is a
  -- proposition (`q` is a proof), so neither is borrowed, as `g2`'s, written through `Pow`, is not.
  def g (f : Π(x : Nat). Prop) : Nat := 0
  def q (x : Nat) : (Π(y : Nat). Eq(Nat, y, y)) := λ(y : Nat) : Eq(Nat, y, y) => refl
  def Pow (X : Type) : Type₁ := Π(a : X). Prop
  def g2 (f : Pow(Nat)) : Nat := 0
  reject def BorrowG (n : Nat) : Unit := (let r = g; let b = &r; ())
  reject def BorrowG2 (n : Nat) : Unit := (let r = g2; let b = &r; ())
  reject def BorrowQ (n : Nat) : Unit := (let r = q; let b = &r; ())
  -- twins of BorrowG, BorrowG2 and BorrowQ: functions in `Type`, over functions into data or
  -- returning functions into data
  def h (f : Π(x : Nat). Nat) : Nat := 0
  def k (x : Nat) : (Π(y : Nat). Nat) := λ(y : Nat) : Nat => y
  def BorrowH (n : Nat) : Unit := (let r = h; let b = &r; ())
  def BorrowK (n : Nat) : Unit := (let r = k; let b = &r; ())
  -- The same for a closure's type, and for the borrow type `&A` ...
  reject def BorrowPredClo (n : Nat) : Unit := (let f = (λ(p : Π(x : Nat). Prop) : Nat => 0); let b = &f; ())
  reject def BorrowFamId (n : Nat) : Unit := (let f = (λ(T : Π(x : Nat). Type) (m : Nat) (a : T(m)) : T(m) => a); let b = &f; ())
  reject def BorrowCurriedClo (n : Nat) : Unit := (let f = (λ(x : Nat) : (Π(y : Nat). Eq(Nat, y, y)) => (λ(y : Nat) : Eq(Nat, y, y) => refl)); let b = &f; ())
  reject def RefPredFn (f : &(Π(p : Π(x : Nat). Prop). Nat)) : Nat := 0
  -- twins of BorrowPredClo, BorrowFamId, BorrowCurriedClo and RefPredFn: closures and a Π-type
  -- in `Type`
  def BorrowFnClo (n : Nat) : Unit := (let f = (λ(p : Π(x : Nat). Nat) : Nat => 0); let b = &f; ())
  def BorrowFamApp (n : Nat) : Unit := (let f = (λ(t : Π(x : Nat). Nat) (m : Nat) : Nat => t(m)); let b = &f; ())
  def BorrowCurriedDataClo (n : Nat) : Unit := (let f = (λ(x : Nat) : (Π(y : Nat). Nat) => (λ(y : Nat) : Nat => y)); let b = &f; ())
  def RefFnFn (f : &(Π(p : Π(x : Nat). Nat). Nat)) : Nat := 0
  -- ... and for the place a stuck match borrows, here because an arm assigns it.
  reject def StuckG (n : Nat) : Nat := (let r = g; match n { Z => (r := g), S _ => () }; 0)
  reject def StuckG2 (n : Nat) : Nat := (let r = g2; match n { Z => (r := g2), S _ => () }; 0)
  -- twin of StuckG and StuckG2: the place holds a function in `Type`
  def StuckH (n : Nat) : Nat := (let r = h; match n { Z => (r := h), S _ => () }; 0)

  -- ## Proofs
  -- A proof annotated with a `let`-bound proposition is a proof: its write is erased with it.
  def LetProp (x : &Nat) : Id(Nat, (let A = (Π(y : Nat). ⊤); let p : A = (*x := 5; λ(y : Nat) : ⊤ => refl); clone(*x)), clone(*x)) := refl
  -- twin of LetProp: the write is not seen
  reject def LetPropWrites (x : &Nat) : Id(Nat, (let A = (Π(y : Nat). ⊤); let p : A = (*x := 5; λ(y : Nat) : ⊤ => refl); clone(*x)), 5) := refl
  -- A closure into a `let`-bound proposition is a proof, so its call is erased, write and all.
  def LetCod (n : Nat) : Id(Nat, (let c = 0; let A = (Π(y : Nat). ⊤); let f = (λ(x : &Nat) : A => (*x := 1; λ(y : Nat) : ⊤ => refl)); f(&c); c), 0) := refl
  -- twin of LetCod: the write is not seen
  reject def LetCodRuns (n : Nat) : Id(Nat, (let c = 0; let A = (Π(y : Nat). ⊤); let f = (λ(x : &Nat) : A => (*x := 1; λ(y : Nat) : ⊤ => refl)); f(&c); c), 1) := refl
  -- So is a closure into a curried proposition. Its class is read from its codomain's syntax,
  -- so this held before D86 too.
  def CurriedErased (n : Nat) : Id(Nat, (let c = 0; let f = (λ(x : &Nat) : (Π(y : Nat). Eq(Nat, y, y)) => (*x := 1; λ(y : Nat) : Eq(Nat, y, y) => refl)); f(&c); c), 0) := refl
  -- twin of CurriedErased: the write is not seen
  reject def CurriedRuns (n : Nat) : Id(Nat, (let c = 0; let f = (λ(x : &Nat) : (Π(y : Nat). Eq(Nat, y, y)) => (*x := 1; λ(y : Nat) : Eq(Nat, y, y) => refl)); f(&c); c), 1) := refl
}

#guard (run "PiSorts" PiSorts).rejectedWith [
  ("Pred2", "the body of Pred2 has type Type₁, but the goal is Type₂"),
  ("Pred0", "the body of Pred0 has type Type₁, but the goal is Type"),
  ("PredPred0", "the body of PredPred0 has type Type₁, but the goal is Type"),
  ("UnivUniv1", "the body of UnivUniv1 has type Type₂, but the goal is Type₁"),
  ("AllPred1", "the body of AllPred1 has type Prop, but the goal is Type₁"),
  ("CurriedT", "the body of CurriedT has type Prop, but the goal is Type"),
  ("BorrowG", "[D66] &r: its type Π(f : Π(x : Nat). Prop). Nat is not in Type₀"),
  ("BorrowG2", "[D66] &r: its type Π(f : Pow(Nat)). Nat is not in Type₀"),
  ("BorrowQ", "[D66] &r: its type Π(x : Nat). Π(y : Nat). Eq(Nat, y, y) is not in Type₀"),
  ("BorrowPredClo", "[D66] &f: its type Π(p : Π(x : Nat). Prop). Nat is not in Type₀"),
  ("BorrowFamId", "[D66] &f: its type Π(T : Π(x : Nat). Type) (m : Nat) (a : T(m)). T(m) is not in Type₀"),
  ("BorrowCurriedClo", "[D66] &f: its type Π(x : Nat). Π(y : Nat). Eq(Nat, y, y) is not in Type₀"),
  ("RefPredFn", "[D66] &Π(p : Π(x : Nat). Prop). Nat: Π(p : Π(x : Nat). Prop). Nat is not in Type₀"),
  ("StuckG", "[D66] a stuck match would borrow r, whose type Π(f : Π(x : Nat). Prop). Nat is not known to be in Type₀"),
  ("StuckG2", "[D66] a stuck match would borrow r, whose type Π(f : Pow(Nat)). Nat is not known to be in Type₀"),
  ("LetPropWrites", "the body of LetPropWrites has type ⊤, but the goal is Eq(Nat, σ0, 5)"),
  ("LetCodRuns", "the body of LetCodRuns has type ⊤, but the goal is False"),
  ("CurriedRuns", "the body of CurriedRuns has type ⊤, but the goal is False")]

/-! ## A binding's reading agrees with its type and its value (D131)

The declared-type readers see a sort only where one is written (D55). Behind a call of a function
whose body is a sort (`PropF(x)` with `PropF (n : Nat) : Type₁ := Prop`), an ascription, a
constant, a call under `;` or `let`, or a match whose arms disagree, a type reads as data, and so
does a proof whose type is formed from it (a `J` through a motive with such a codomain). The
decisions that consume a reading (the join, copy or move, a capture) then disagreed with the run:
`V1` was accepted and its call `V1(Z)` rejected, because the join moved the proof `⋆` read as data
at the instance, where the read never moves `⋆`. Since D131, at every binding a typed run makes (a
`let`, a parameter, a λ's parameter) the reading's class (a proof, a type, data) agrees with the
class of the stored type (a proposition, a sort, anything else) and with the class of the value (a
proof value `⋆` is read as a proof). Each hidden form by each binder is rejected, the `J` whose
type is stuck on the hidden sort (`SJ…`, `SCap…`, `SMove…`) by the value; with `Prop` written,
each is accepted, with its instance and a generic caller. Generated by
`ochr/core/probes/hidden-sorts/gen.py`. -/

ochr HiddenSorts {
  def PropF (n : Nat) : Type₁ := Prop
  def PC : Type₁ := Prop
  def GHCall (n : Nat) : PropF(n) := ⊤
  def GHAsc (n : Nat) : (Prop : Type₁) := ⊤
  def GHConst (n : Nat) : PC := ⊤
  def GHSeq (n : Nat) : ((); PropF(n)) := ⊤
  def GHLet (n : Nat) : (let z = 0; PropF(n)) := ⊤
  def GHPlain (n : Nat) : Prop := ⊤
  -- the proof lane's example (`FitProofCE.V1`), and its control with the codomain written `Prop`
  reject def V1 (k : Nat) : Unit := (let y = J(Nat, Z, Z, λ(x : Nat) : PropF(x) => ⊤, refl, refl); match k { Z => (let z = y; ()), S(j) => (), }; let w = y; ())
  def V3 (k : Nat) : Unit := (let y = J(Nat, Z, Z, λ(x : Nat) : Prop => ⊤, refl, refl); match k { Z => (let z = y; ()), S(j) => (), }; let w = y; ())
  def V4 : Unit := V3(Z)
  reject def GJCall (k : Nat) : Unit := (let y = J(Nat, Z, Z, (λ(x : Nat) : PropF(x) => ⊤), refl, refl); match k { Z => (let z = y; ()), S(j) => () }; let w = y; ())
  reject def GCapCall (k : Nat) : Unit := (let y = J(Nat, Z, Z, (λ(x : Nat) : PropF(x) => ⊤), refl, refl); let g = (λ(u : Unit) : Unit => (let a = y; u)); match k { Z => g(()), S(j) => () }; let w = y; ())
  reject def GAnnCall (k : Nat) : Unit := (let y : PropF(k) = ⊤; match k { Z => (let z = y; ()), S(j) => () }; let w = y; ())
  reject def GRetCall (k : Nat) : Unit := (let y = GHCall(k); match k { Z => (let z = y; ()), S(j) => () }; let w = y; ())
  reject def GParCall (k : Nat) (P : PropF(k)) : Unit := (match k { Z => (let z = P; ()), S(j) => () }; let w = P; ())
  reject def GLamCall (k : Nat) : Unit := (let f = (λ(P : PropF(k)) : Unit => (match k { Z => (let z = P; ()), S(j) => () }; let w = P; ())); f(⊤))
  reject def GSJCall (k : Nat) (e : Eq(Nat, Z, k)) : Unit := (let y = J(Nat, Z, k, (λ(x : Nat) : PropF(x) => match x { Z => ⊤, S(m) => ⊤ }), e, refl); match k { Z => (let z = y; ()), S(j) => () }; let w = y; ())
  reject def GSCapCall (k : Nat) (e : Eq(Nat, Z, k)) : Unit := (let y = J(Nat, Z, k, (λ(x : Nat) : PropF(x) => match x { Z => ⊤, S(m) => ⊤ }), e, refl); let g = (λ(u : Unit) : Unit => (let a = y; u)); match k { Z => g(()), S(j) => () }; let w = y; ())
  reject def GSMoveCall (k : Nat) (e : Eq(Nat, Z, k)) : Unit := (let y = J(Nat, Z, k, (λ(x : Nat) : PropF(x) => match x { Z => ⊤, S(m) => ⊤ }), e, refl); let a = y; let b = y; ())
  reject def GJAsc (k : Nat) : Unit := (let y = J(Nat, Z, Z, (λ(x : Nat) : (Prop : Type₁) => ⊤), refl, refl); match k { Z => (let z = y; ()), S(j) => () }; let w = y; ())
  reject def GCapAsc (k : Nat) : Unit := (let y = J(Nat, Z, Z, (λ(x : Nat) : (Prop : Type₁) => ⊤), refl, refl); let g = (λ(u : Unit) : Unit => (let a = y; u)); match k { Z => g(()), S(j) => () }; let w = y; ())
  reject def GAnnAsc (k : Nat) : Unit := (let y : (Prop : Type₁) = ⊤; match k { Z => (let z = y; ()), S(j) => () }; let w = y; ())
  reject def GRetAsc (k : Nat) : Unit := (let y = GHAsc(k); match k { Z => (let z = y; ()), S(j) => () }; let w = y; ())
  reject def GParAsc (k : Nat) (P : (Prop : Type₁)) : Unit := (match k { Z => (let z = P; ()), S(j) => () }; let w = P; ())
  reject def GLamAsc (k : Nat) : Unit := (let f = (λ(P : (Prop : Type₁)) : Unit => (match k { Z => (let z = P; ()), S(j) => () }; let w = P; ())); f(⊤))
  reject def GSJAsc (k : Nat) (e : Eq(Nat, Z, k)) : Unit := (let y = J(Nat, Z, k, (λ(x : Nat) : (Prop : Type₁) => match x { Z => ⊤, S(m) => ⊤ }), e, refl); match k { Z => (let z = y; ()), S(j) => () }; let w = y; ())
  reject def GSCapAsc (k : Nat) (e : Eq(Nat, Z, k)) : Unit := (let y = J(Nat, Z, k, (λ(x : Nat) : (Prop : Type₁) => match x { Z => ⊤, S(m) => ⊤ }), e, refl); let g = (λ(u : Unit) : Unit => (let a = y; u)); match k { Z => g(()), S(j) => () }; let w = y; ())
  reject def GSMoveAsc (k : Nat) (e : Eq(Nat, Z, k)) : Unit := (let y = J(Nat, Z, k, (λ(x : Nat) : (Prop : Type₁) => match x { Z => ⊤, S(m) => ⊤ }), e, refl); let a = y; let b = y; ())
  reject def GJConst (k : Nat) : Unit := (let y = J(Nat, Z, Z, (λ(x : Nat) : PC => ⊤), refl, refl); match k { Z => (let z = y; ()), S(j) => () }; let w = y; ())
  reject def GCapConst (k : Nat) : Unit := (let y = J(Nat, Z, Z, (λ(x : Nat) : PC => ⊤), refl, refl); let g = (λ(u : Unit) : Unit => (let a = y; u)); match k { Z => g(()), S(j) => () }; let w = y; ())
  reject def GAnnConst (k : Nat) : Unit := (let y : PC = ⊤; match k { Z => (let z = y; ()), S(j) => () }; let w = y; ())
  reject def GRetConst (k : Nat) : Unit := (let y = GHConst(k); match k { Z => (let z = y; ()), S(j) => () }; let w = y; ())
  reject def GParConst (k : Nat) (P : PC) : Unit := (match k { Z => (let z = P; ()), S(j) => () }; let w = P; ())
  reject def GLamConst (k : Nat) : Unit := (let f = (λ(P : PC) : Unit => (match k { Z => (let z = P; ()), S(j) => () }; let w = P; ())); f(⊤))
  reject def GSJConst (k : Nat) (e : Eq(Nat, Z, k)) : Unit := (let y = J(Nat, Z, k, (λ(x : Nat) : PC => match x { Z => ⊤, S(m) => ⊤ }), e, refl); match k { Z => (let z = y; ()), S(j) => () }; let w = y; ())
  reject def GSCapConst (k : Nat) (e : Eq(Nat, Z, k)) : Unit := (let y = J(Nat, Z, k, (λ(x : Nat) : PC => match x { Z => ⊤, S(m) => ⊤ }), e, refl); let g = (λ(u : Unit) : Unit => (let a = y; u)); match k { Z => g(()), S(j) => () }; let w = y; ())
  reject def GSMoveConst (k : Nat) (e : Eq(Nat, Z, k)) : Unit := (let y = J(Nat, Z, k, (λ(x : Nat) : PC => match x { Z => ⊤, S(m) => ⊤ }), e, refl); let a = y; let b = y; ())
  reject def GJSeq (k : Nat) : Unit := (let y = J(Nat, Z, Z, (λ(x : Nat) : ((); PropF(x)) => ⊤), refl, refl); match k { Z => (let z = y; ()), S(j) => () }; let w = y; ())
  reject def GCapSeq (k : Nat) : Unit := (let y = J(Nat, Z, Z, (λ(x : Nat) : ((); PropF(x)) => ⊤), refl, refl); let g = (λ(u : Unit) : Unit => (let a = y; u)); match k { Z => g(()), S(j) => () }; let w = y; ())
  reject def GAnnSeq (k : Nat) : Unit := (let y : ((); PropF(k)) = ⊤; match k { Z => (let z = y; ()), S(j) => () }; let w = y; ())
  reject def GRetSeq (k : Nat) : Unit := (let y = GHSeq(k); match k { Z => (let z = y; ()), S(j) => () }; let w = y; ())
  reject def GParSeq (k : Nat) (P : ((); PropF(k))) : Unit := (match k { Z => (let z = P; ()), S(j) => () }; let w = P; ())
  reject def GLamSeq (k : Nat) : Unit := (let f = (λ(P : ((); PropF(k))) : Unit => (match k { Z => (let z = P; ()), S(j) => () }; let w = P; ())); f(⊤))
  reject def GSJSeq (k : Nat) (e : Eq(Nat, Z, k)) : Unit := (let y = J(Nat, Z, k, (λ(x : Nat) : ((); PropF(x)) => match x { Z => ⊤, S(m) => ⊤ }), e, refl); match k { Z => (let z = y; ()), S(j) => () }; let w = y; ())
  reject def GSCapSeq (k : Nat) (e : Eq(Nat, Z, k)) : Unit := (let y = J(Nat, Z, k, (λ(x : Nat) : ((); PropF(x)) => match x { Z => ⊤, S(m) => ⊤ }), e, refl); let g = (λ(u : Unit) : Unit => (let a = y; u)); match k { Z => g(()), S(j) => () }; let w = y; ())
  reject def GSMoveSeq (k : Nat) (e : Eq(Nat, Z, k)) : Unit := (let y = J(Nat, Z, k, (λ(x : Nat) : ((); PropF(x)) => match x { Z => ⊤, S(m) => ⊤ }), e, refl); let a = y; let b = y; ())
  reject def GJLet (k : Nat) : Unit := (let y = J(Nat, Z, Z, (λ(x : Nat) : (let z = 0; PropF(x)) => ⊤), refl, refl); match k { Z => (let z = y; ()), S(j) => () }; let w = y; ())
  reject def GCapLet (k : Nat) : Unit := (let y = J(Nat, Z, Z, (λ(x : Nat) : (let z = 0; PropF(x)) => ⊤), refl, refl); let g = (λ(u : Unit) : Unit => (let a = y; u)); match k { Z => g(()), S(j) => () }; let w = y; ())
  reject def GAnnLet (k : Nat) : Unit := (let y : (let z = 0; PropF(k)) = ⊤; match k { Z => (let z = y; ()), S(j) => () }; let w = y; ())
  reject def GRetLet (k : Nat) : Unit := (let y = GHLet(k); match k { Z => (let z = y; ()), S(j) => () }; let w = y; ())
  reject def GParLet (k : Nat) (P : (let z = 0; PropF(k))) : Unit := (match k { Z => (let z = P; ()), S(j) => () }; let w = P; ())
  reject def GLamLet (k : Nat) : Unit := (let f = (λ(P : (let z = 0; PropF(k))) : Unit => (match k { Z => (let z = P; ()), S(j) => () }; let w = P; ())); f(⊤))
  reject def GSJLet (k : Nat) (e : Eq(Nat, Z, k)) : Unit := (let y = J(Nat, Z, k, (λ(x : Nat) : (let z = 0; PropF(x)) => match x { Z => ⊤, S(m) => ⊤ }), e, refl); match k { Z => (let z = y; ()), S(j) => () }; let w = y; ())
  reject def GSCapLet (k : Nat) (e : Eq(Nat, Z, k)) : Unit := (let y = J(Nat, Z, k, (λ(x : Nat) : (let z = 0; PropF(x)) => match x { Z => ⊤, S(m) => ⊤ }), e, refl); let g = (λ(u : Unit) : Unit => (let a = y; u)); match k { Z => g(()), S(j) => () }; let w = y; ())
  reject def GSMoveLet (k : Nat) (e : Eq(Nat, Z, k)) : Unit := (let y = J(Nat, Z, k, (λ(x : Nat) : (let z = 0; PropF(x)) => match x { Z => ⊤, S(m) => ⊤ }), e, refl); let a = y; let b = y; ())
  reject def GParMatch (k : Nat) (P : match k { Z => Prop, S(m) => PropF(m) }) : Unit := (match k { Z => (let z = P; ()), S(j) => () }; let w = P; ())
  reject def GLamMatch (k : Nat) : Unit := (let f = (λ(P : match k { Z => Prop, S(m) => PropF(m) }) : Unit => (match k { Z => (let z = P; ()), S(j) => () }; let w = P; ())); f(⊤))
  reject def GSJMatch (k : Nat) (e : Eq(Nat, Z, k)) : Unit := (let y = J(Nat, Z, k, (λ(x : Nat) : match x { Z => Prop, S(m) => PropF(m) } => match x { Z => ⊤, S(m) => ⊤ }), e, refl); match k { Z => (let z = y; ()), S(j) => () }; let w = y; ())
  reject def GSCapMatch (k : Nat) (e : Eq(Nat, Z, k)) : Unit := (let y = J(Nat, Z, k, (λ(x : Nat) : match x { Z => Prop, S(m) => PropF(m) } => match x { Z => ⊤, S(m) => ⊤ }), e, refl); let g = (λ(u : Unit) : Unit => (let a = y; u)); match k { Z => g(()), S(j) => () }; let w = y; ())
  reject def GSMoveMatch (k : Nat) (e : Eq(Nat, Z, k)) : Unit := (let y = J(Nat, Z, k, (λ(x : Nat) : match x { Z => Prop, S(m) => PropF(m) } => match x { Z => ⊤, S(m) => ⊤ }), e, refl); let a = y; let b = y; ())
  def GJPlain (k : Nat) : Unit := (let y = J(Nat, Z, Z, (λ(x : Nat) : Prop => ⊤), refl, refl); match k { Z => (let z = y; ()), S(j) => () }; let w = y; ())
  def CJPlain : Unit := GJPlain(Z)
  def HJPlain (k : Nat) : Unit := GJPlain(k)
  def GCapPlain (k : Nat) : Unit := (let y = J(Nat, Z, Z, (λ(x : Nat) : Prop => ⊤), refl, refl); let g = (λ(u : Unit) : Unit => (let a = y; u)); match k { Z => g(()), S(j) => () }; let w = y; ())
  def CCapPlain : Unit := GCapPlain(Z)
  def HCapPlain (k : Nat) : Unit := GCapPlain(k)
  def GAnnPlain (k : Nat) : Unit := (let y : Prop = ⊤; match k { Z => (let z = y; ()), S(j) => () }; let w = y; ())
  def CAnnPlain : Unit := GAnnPlain(Z)
  def HAnnPlain (k : Nat) : Unit := GAnnPlain(k)
  def GRetPlain (k : Nat) : Unit := (let y = GHPlain(k); match k { Z => (let z = y; ()), S(j) => () }; let w = y; ())
  def CRetPlain : Unit := GRetPlain(Z)
  def HRetPlain (k : Nat) : Unit := GRetPlain(k)
  def GParPlain (k : Nat) (P : Prop) : Unit := (match k { Z => (let z = P; ()), S(j) => () }; let w = P; ())
  def CParPlain : Unit := GParPlain(Z, ⊤)
  def HParPlain (k : Nat) (P : Prop) : Unit := GParPlain(k, P)
  def GLamPlain (k : Nat) : Unit := (let f = (λ(P : Prop) : Unit => (match k { Z => (let z = P; ()), S(j) => () }; let w = P; ())); f(⊤))
  def CLamPlain : Unit := GLamPlain(Z)
  def HLamPlain (k : Nat) : Unit := GLamPlain(k)
  def GSJPlain (k : Nat) (e : Eq(Nat, Z, k)) : Unit := (let y = J(Nat, Z, k, (λ(x : Nat) : Prop => match x { Z => ⊤, S(m) => ⊤ }), e, refl); match k { Z => (let z = y; ()), S(j) => () }; let w = y; ())
  def CSJPlain : Unit := GSJPlain(Z, refl)
  def HSJPlain (k : Nat) (e : Eq(Nat, Z, k)) : Unit := GSJPlain(k, e)
  def GSCapPlain (k : Nat) (e : Eq(Nat, Z, k)) : Unit := (let y = J(Nat, Z, k, (λ(x : Nat) : Prop => match x { Z => ⊤, S(m) => ⊤ }), e, refl); let g = (λ(u : Unit) : Unit => (let a = y; u)); match k { Z => g(()), S(j) => () }; let w = y; ())
  def CSCapPlain : Unit := GSCapPlain(Z, refl)
  def HSCapPlain (k : Nat) (e : Eq(Nat, Z, k)) : Unit := GSCapPlain(k, e)
  def GSMovePlain (k : Nat) (e : Eq(Nat, Z, k)) : Unit := (let y = J(Nat, Z, k, (λ(x : Nat) : Prop => match x { Z => ⊤, S(m) => ⊤ }), e, refl); let a = y; let b = y; ())
  def CSMovePlain : Unit := GSMovePlain(Z, refl)
  def HSMovePlain (k : Nat) (e : Eq(Nat, Z, k)) : Unit := GSMovePlain(k, e)
}

#guard (run "HiddenSorts" HiddenSorts).rejectedWith [
  ("V1", "[D131] y is a proof"),
  ("GJCall", "[D131] y is a proof"),
  ("GCapCall", "[D131] y is a proof"),
  ("GAnnCall", "[D131] y is a type"),
  ("GRetCall", "[D131] y is a type"),
  ("GParCall", "[D131] P is a type"),
  ("GLamCall", "[D131] P is a type"),
  ("GSJCall", "[D131] y holds a proof"),
  ("GSCapCall", "[D131] y holds a proof"),
  ("GSMoveCall", "[D131] y holds a proof"),
  ("GJAsc", "[D131] y is a proof"),
  ("GCapAsc", "[D131] y is a proof"),
  ("GAnnAsc", "[D131] y is a type"),
  ("GRetAsc", "[D131] y is a type"),
  ("GParAsc", "[D131] P is a type"),
  ("GLamAsc", "[D131] P is a type"),
  ("GSJAsc", "[D131] y holds a proof"),
  ("GSCapAsc", "[D131] y holds a proof"),
  ("GSMoveAsc", "[D131] y holds a proof"),
  ("GJConst", "[D131] y is a proof"),
  ("GCapConst", "[D131] y is a proof"),
  ("GAnnConst", "[D131] y is a type"),
  ("GRetConst", "[D131] y is a type"),
  ("GParConst", "[D131] P is a type"),
  ("GLamConst", "[D131] P is a type"),
  ("GSJConst", "[D131] y holds a proof"),
  ("GSCapConst", "[D131] y holds a proof"),
  ("GSMoveConst", "[D131] y holds a proof"),
  ("GJSeq", "[D131] y is a proof"),
  ("GCapSeq", "[D131] y is a proof"),
  ("GAnnSeq", "[D131] y is a type"),
  ("GRetSeq", "[D131] y is a type"),
  ("GParSeq", "[D131] P is a type"),
  ("GLamSeq", "[D131] P is a type"),
  ("GSJSeq", "[D131] y holds a proof"),
  ("GSCapSeq", "[D131] y holds a proof"),
  ("GSMoveSeq", "[D131] y holds a proof"),
  ("GJLet", "[D131] y is a proof"),
  ("GCapLet", "[D131] y is a proof"),
  ("GAnnLet", "[D131] y is a type"),
  ("GRetLet", "[D131] y is a type"),
  ("GParLet", "[D131] P is a type"),
  ("GLamLet", "[D131] P is a type"),
  ("GSJLet", "[D131] y holds a proof"),
  ("GSCapLet", "[D131] y holds a proof"),
  ("GSMoveLet", "[D131] y holds a proof"),
  ("GParMatch", "[D131] z is a type"),
  ("GLamMatch", "[D131] z is a type"),
  ("GSJMatch", "[D131] y holds a proof"),
  ("GSCapMatch", "[D131] y holds a proof"),
  ("GSMoveMatch", "[D131] y holds a proof")]

/-! ## A type bound at a reading of data (D159)

D159 tests, in every run, that a value fits the declared reading of the binding it enters, but it
must not test a value's class against a reading of data: a TYPE is bound at a reading of data by
accepted programs, where a type variable of `Type₁`, or a type whose sort is computed, is
instantiated at a sort (lead66's scan). Nor may D131's type half run unchecked: at `JCa` the stored
type is `SortOf(σ)` at the generic check, classed data, and `Prop`, a sort, at the instance. Each of
these is accepted, with its instance (the others: `Inductives.FrozenReadings`, `IdT(Prop, True, 1)`
and `KeepTS(Z, True, 1)`). -/

ochr TypesReadAsData {
  def GMix (n : Nat) : match n { Z => Type, S(m) => Prop } := match n { Z => Nat, S(m) => True }
  -- the `let` binds a type at a reading of data: `True` at the instance
  def H8 (n : Nat) : Unit := (let T = GMix(n); ())
  def H8a : Unit := H8(S(Z))
  def H8b : Unit := H8(Z)
  def SortOf (s : Nat) : Type₁ := match s { Z => Prop, S(k) => Type }
  -- a transport whose motive computes the sort: `y` is the type `True`, stored at `SortOf(k)`
  def JC (k : Nat) (e : Eq(Nat, Z, k)) : Unit := (let y = J(Nat, Z, k, λ(x : Nat) : Type₁ => SortOf(x), e, True); ())
  def JCa : Unit := JC(Z, refl)
  -- a type parameter of `Type₁` instantiated at a sort
  def T1 (A : Type₁) (x : A) : Unit := (let y = x; ())
  def T1a : Unit := T1(Prop, True)
}

/-! ## A borrow hidden from the reading (D172)

The checker reads a binding's declared type for the decisions about borrows (whether an assignment
re-points it, for [Id-typestate]; whether a side of `Id` consumes it; the join's moves and grain; the
static ends), and before D172 a reading could lose the borrow: `y = (p.0)(&w)` with
`p : Pair((Π(n : &Nat). &Nat), Nat)` read as data, so an `Id` whose left side re-points `y` and whose
right side does not was accepted (`RB1`; its twin through a parameter `f`, `RBf`, rejected). D172
tests, at every binding a typed run makes, that the stored type is a borrow type exactly when the
reading is one, and gives the borrow back to the readers that lost it. Each origin of such a reading,
with the hole (`RB…`), the way out by annotation (`AB…`), and the program a user writes (`NB…`):
a field declared at a type parameter (1), a constructor whose type arguments are inferred (2), a call
of a function whose result type is a type parameter (3), a field of a type a match computes, naming
two inductives (4), a dependent field whose type function has arms of different kinds (5), a match
whose arms are borrows or functions returning one whose types read differently (6, 7), and a
parameter whose function type is written under an ascription (8). (1), (3), (4), (6) and (7) are
read now; (2), (5) and (8) are rejected by D172 with the way out its message names. Then the uses of a hidden borrow that no
`let` the user writes binds: written and read through (the checker's own temporary of `*f(ā)`),
passed as an argument, as a statement's argument, re-pointed to, inside a side of `Id`, as the
value of a match (stuck and run), and in the arm of a match not in tail position. -/

ochr HiddenBorrows {
  inductive Bx (A : Type) := MkBx(x : A)
  inductive By (A : Type) := MkBy(y : A)
  inductive Bit := B0 | B1
  def Id1 (n : &Nat) : &Nat := n
  def IdT (A : Type) (a : A) : A := a
  def Rd (n : &Nat) : Nat := clone(*n)
  def Wr (n : &Nat) : Unit := *n := 9
  def LemW (n : &Nat) : Eq(Nat, 0, 0) := (*n := 7; refl)
  def S2 (b : Nat) : Type := match b { Z => Bx((Π(n : &Nat). &Nat)), S _ => By((Π(n : &Nat). &Nat)) }
  def NF (b : Bit) : Type := match b { B0 => Π(n : &Nat). &Nat, B1 => Unit }
  inductive DF := MkDF(b : Bit, f : NF(b))
  def BxF (b : Bit) : Type := Bx(NF(b))
  def G1 (r : &Bx(Bx(Nat))) : &Bx(Bx(Nat)) := r
  def G2 (r : &Bx(Bx(Nat))) : &Bx((Bx(Nat) : Type)) := r
  inductive Vd : Type
  -- the twin: the function a parameter, its reading a borrow's
  reject def RBf (f : Π(n : &Nat). &Nat) : Unit := (let x = 0; let w = 0; let y = f(&w); let h : Id(Unit, (y := &x; ()), ()) = refl; ())
  -- (1) a field declared at a type parameter
  reject def RB1 (p : Pair((Π(n : &Nat). &Nat), Nat)) : Unit := (let x = 0; let w = 0; let y = (p.0)(&w); let h : Id(Unit, (y := &x; ()), ()) = refl; ())
  reject def RB1t (p : Pair((Π(n : &Nat). &Nat), Nat)) : Unit := (let x = 0; let z = 0; let w = 0; let y = (p.0)(&w); let h : Id(Unit, (y := &x; ()), (y := &z; ())) = refl; ())
  reject def RB1m (p : Bx((Π(n : &Nat). &Nat))) : Unit := (let x = 0; let w = 0; match p { MkBx(g) => (let y = g(&w); let h : Id(Unit, (y := &x; ()), ()) = refl; ()) })
  def AB1 (p : Pair((Π(n : &Nat). &Nat), Nat)) : Nat := (let w = 3; let y : &Nat = (p.0)(&w); *y := 5; w)
  def AB1r : Eq(Nat, AB1((Id1, 0)), 5) := refl
  def NB1 (p : Pair((Π(n : &Nat). &Nat), Nat)) : Nat := (let w = 3; let y = (p.0)(&w); *y := 5; w)
  -- (2) a constructor whose type arguments are inferred: still hidden (D80 reads them as unknown); the
  -- ways out: the binding annotated (`AB2`), or the parameters written (`RW2`, `NW2`, `AW2`)
  reject def RB2 (z : Nat) : Unit := (let p = MkBx(Id1); let x = 0; let w = 0; let y = (p.0)(&w); let h : Id(Unit, (y := &x; ()), ()) = refl; ())
  reject def RB2p (z : Nat) : Unit := (let p = (Id1, 0); let x = 0; let w = 0; let y = (p.0)(&w); let h : Id(Unit, (y := &x; ()), ()) = refl; ())
  def AB2 (z : Nat) : Nat := (let p = MkBx(Id1); let w = 3; let y : &Nat = (p.0)(&w); *y := 5; w)
  def AB2r : Eq(Nat, AB2(0), 5) := refl
  -- the way out at (2): the constructor's parameters written (the field then reads through, (1))
  reject def RW2 (z : Nat) : Unit := (let p = MkBx[(Π(n : &Nat). &Nat)](Id1); let x = 0; let w = 0; let y = (p.0)(&w); let h : Id(Unit, (y := &x; ()), ()) = refl; ())
  def NW2 (z : Nat) : Nat := (let p = MkBx[(Π(n : &Nat). &Nat)](Id1); let w = 3; let y = (p.0)(&w); *y := 5; w)
  def AW2 (z : Nat) : Nat := (let p = MkBx[(Π(n : &Nat). &Nat)](Id1); let w = 3; *((p.0)(&w)) := 5; w)
  def AW2r : Eq(Nat, AW2(0), 5) := refl
  reject def NB2 (z : Nat) : Nat := (let p = MkBx(Id1); let w = 3; let y = (p.0)(&w); *y := 5; w)
  -- (3) a call of a function whose result type is a type parameter
  reject def RB3 (z : Nat) : Unit := (let g = IdT((Π(n : &Nat). &Nat), Id1); let x = 0; let w = 0; let y = g(&w); let h : Id(Unit, (y := &x; ()), ()) = refl; ())
  def AB3 (z : Nat) : Nat := (let g = IdT((Π(n : &Nat). &Nat), Id1); let w = 3; let y : &Nat = g(&w); *y := 5; w)
  def AB3r : Eq(Nat, AB3(0), 5) := refl
  def NB3 (z : Nat) : Nat := (let g = IdT((Π(n : &Nat). &Nat), Id1); let w = 3; let y = g(&w); *y := 5; w)
  def NB3r : Eq(Nat, NB3(0), 5) := refl
  -- (4) a field of a type a match computes, naming two inductives
  reject def RB4 (q : S2(0)) : Unit := (let x = 0; let w = 0; let y = (q.0)(&w); let h : Id(Unit, (y := &x; ()), ()) = refl; ())
  def AB4 (q : S2(0)) : Nat := (let w = 3; let y : &Nat = (q.0)(&w); *y := 5; w)
  def AB4r : Eq(Nat, AB4(MkBx(Id1)), 5) := refl
  def NB4 (q : S2(0)) : Nat := (let w = 3; let y = (q.0)(&w); *y := 5; w)
  def NB4r : Eq(Nat, NB4(MkBx(Id1)), 5) := refl
  -- (5) a dependent field whose type function has arms of different kinds: still hidden
  reject def RB5 (z : Nat) : Unit := (let d = MkDF(B0, Id1); let x = 0; let w = 0; let y = (d.1)(&w); let h : Id(Unit, (y := &x; ()), ()) = refl; ())
  reject def RB5b (q : BxF(B0)) : Unit := (let x = 0; let w = 0; let y = (q.0)(&w); let h : Id(Unit, (y := &x; ()), ()) = refl; ())
  def AB5 (z : Nat) : Nat := (let d = MkDF(B0, Id1); let w = 3; let y : &Nat = (d.1)(&w); *y := 5; w)
  def AB5r : Eq(Nat, AB5(0), 5) := refl
  reject def NB5 (z : Nat) : Nat := (let d = MkDF(B0, Id1); let w = 3; let y = (d.1)(&w); *y := 5; w)
  -- (6) a match whose arms are borrows whose types read differently
  reject def RB6 (b : Nat) : Unit := (let q : Bx(Bx(Nat)) = MkBx(MkBx(1)); let r : Bx((Bx(Nat) : Type)) = MkBx(MkBx(2)); let x : Bx(Bx(Nat)) = MkBx(MkBx(3)); let y = match b { Z => &q, S _ => &r }; let h : Id(Unit, (y := &x; ()), ()) = refl; ())
  def NB6 (b : Nat) : Nat := (let q : Bx(Bx(Nat)) = MkBx(MkBx(1)); let r : Bx((Bx(Nat) : Type)) = MkBx(MkBx(2)); let y = match b { Z => &q, S _ => &r }; *y := MkBx(MkBx(5)); 0)
  -- (7) a match whose arms are functions returning a borrow, whose types read differently
  reject def RB7 (b : Nat) : Unit := (let x : Bx(Bx(Nat)) = MkBx(MkBx(3)); let w : Bx(Bx(Nat)) = MkBx(MkBx(4)); let g = match b { Z => G1, S _ => G2 }; let y = g(&w); let h : Id(Unit, (y := &x; ()), ()) = refl; ())
  def NB7 (b : Nat) : Nat := (let w : Bx(Bx(Nat)) = MkBx(MkBx(4)); let g = match b { Z => G1, S _ => G2 }; let y = g(&w); *y := MkBx(MkBx(5)); 0)
  -- (8) a parameter whose function type is written under an ascription: still hidden
  reject def RB8 (f : ((Π(n : &Nat). &Nat) : Type)) : Unit := (let x = 0; let w = 0; let y = f(&w); let h : Id(Unit, (y := &x; ()), ()) = refl; ())
  def AB8 (f : ((Π(n : &Nat). &Nat) : Type)) : Nat := (let w = 3; let y : &Nat = f(&w); *y := 5; w)
  def AB8r : Eq(Nat, AB8(Id1), 5) := refl
  reject def NB8 (f : ((Π(n : &Nat). &Nat) : Type)) : Nat := (let w = 3; let y = f(&w); *y := 5; w)
  -- written and read through, not bound: the checker's own temporary of `*f(ā)`
  def W1 (p : Pair((Π(n : &Nat). &Nat), Nat)) : Nat := (let w = 3; *((p.0)(&w)) := 5; w)
  reject def W2 (z : Nat) : Nat := (let p = MkBx(Id1); let w = 3; *((p.0)(&w)) := 5; w)
  def W3 (z : Nat) : Nat := (let w = 3; *(IdT((Π(n : &Nat). &Nat), Id1)(&w)) := 5; w)
  def W3r : Eq(Nat, W3(0), 5) := refl
  reject def R2 (z : Nat) : Nat := (let p = MkBx(Id1); let w = 3; clone(*((p.0)(&w))))
  reject def B2b (z : Nat) : Nat := (let p = MkBx(Id1); let w = 3; let r : &Nat = &*((p.0)(&w)); *r := 5; w)
  reject def M2m (z : Nat) : Nat := (let p = MkBx(Id1); let w = 3; match *((p.0)(&w)) { Z => 0, S _ => 1 })
  reject def W8 (f : ((Π(n : &Nat). &Nat) : Type)) : Nat := (let w = 3; *(f(&w)) := 5; w)
  def W8a (f : ((Π(n : &Nat). &Nat) : Type)) : Nat := (let w = 3; let r : &Nat = f(&w); *r := 5; w)
  -- a match on a call returning a borrow (the checker's temporary `⋄f(…)`), and its twin
  reject def MC (z : Nat) : Nat := (let p = MkBx(Id1); let w = 3; match (p.0)(&w) { Z => 0, S _ => 1 })
  reject def MCf (f : Π(n : &Nat). &Nat) : Nat := (let w = 3; match f(&w) { Z => 0, S _ => 1 })
  reject def MC8 (f : ((Π(n : &Nat). &Nat) : Type)) : Nat := (let w = 3; match f(&w) { Z => 0, S _ => 1 })
  -- passed as an argument: the argument's reading (a borrow argument's type demanded; [Close]'s fill)
  def P2 (z : Nat) : Nat := (let p = MkBx(Id1); let w = 3; Rd((p.0)(&w)))
  def P2r : Eq(Nat, P2(0), 3) := refl
  def P2w (z : Nat) : Nat := (let p = MkBx(Id1); let w = 3; Wr((p.0)(&w)); w)
  def P2wr : Eq(Nat, P2w(0), 9) := refl
  def P8 (f : ((Π(n : &Nat). &Nat) : Type)) : Nat := (let w = 3; Wr(f(&w)); w)
  def P8r : Eq(Nat, P8(Id1), 9) := refl
  def P8i (f : ((Π(n : &Nat). &Nat) : Type)) : Nat := (let w = 3; *(Id1(f(&w))) := 5; w)
  def P8u (g : Π(n : &Nat). Unit) (f : ((Π(n : &Nat). &Nat) : Type)) : Nat := (let w = 3; g(f(&w)); w)
  def P8ui : Nat := P8u(Wr, Id1)
  def P8ur : Eq(Nat, P8u(Wr, Id1), 9) := refl
  -- a statement's borrow argument (a lemma's, which writes through it)
  def L2 (z : Nat) : Nat := (let p = MkBx(Id1); let w = 3; let e = LemW((p.0)(&w)); w)
  def L2r : Eq(Nat, L2(0), 3) := refl
  def L8 (f : ((Π(n : &Nat). &Nat) : Type)) : Nat := (let w = 3; let e = LemW(f(&w)); w)
  def L8r : Eq(Nat, L8(Id1), 3) := refl
  def L8m (f : ((Π(n : &Nat). &Nat) : Type)) (r : &Nat) : Nat := (let e = LemW(f(r)); clone(*r))
  def L8mf (f : Π(n : &Nat). &Nat) (r : &Nat) : Nat := (let e = LemW(f(r)); clone(*r))
  -- re-pointed to, on one side of an `Id` and on both
  reject def I1 (z : Nat) : Unit := (let p = MkBx(Id1); let x = 0; let w = 0; let y = &w; let h : Id(Unit, (y := (p.0)(&x); ()), ()) = refl; ())
  reject def I8 (f : ((Π(n : &Nat). &Nat) : Type)) : Unit := (let x = 0; let w = 0; let y = &w; let h : Id(Unit, (y := f(&x); ()), ()) = refl; ())
  reject def I8b (f : ((Π(n : &Nat). &Nat) : Type)) : Unit := (let x = 0; let v = 0; let w = 0; let y = &w; let h : Id(Unit, (y := f(&x); ()), (y := f(&v); ())) = refl; ())
  -- made and written inside a side of `Id`
  reject def I3 (z : Nat) : Unit := (let p = MkBx(Id1); let x = 0; let h : Id(Unit, (*((p.0)(&x)) := 5; ()), ()) = refl; ())
  reject def I4 (f : ((Π(n : &Nat). &Nat) : Type)) : Unit := (let x = 0; let h : Id(Unit, (Wr(f(&x)); ()), ()) = refl; ())
  -- moved on one side of an `Id`, passed to a call on the other (the type-state's consumed borrows)
  reject def I5 (f : ((Π(n : &Nat). &Nat) : Type)) : Unit := (let x = 0; let y = f(&x); let h : Id(Unit, (let a = y; ()), (Rd(y); ())) = refl; ())
  def I5a (f : ((Π(n : &Nat). &Nat) : Type)) : Unit := (let x = 0; let y : &Nat = f(&x); let h : Id(Unit, (let a = y; ()), (Rd(y); ())) = refl; ())
  -- the value of a match not bound: passed (stuck at the generic check, and run), returned
  def M1 (b : Nat) (p : Pair((Π(n : &Nat). &Nat), Nat)) (x : Nat) : Nat := (Wr(match b { Z => (p.0)(&x), S _ => (p.0)(&x) }); x)
  def M1k (p : Pair((Π(n : &Nat). &Nat), Nat)) (x : Nat) : Nat := (let b = 0; Wr(match b { Z => (p.0)(&x), S _ => (p.0)(&x) }); x)
  def M1kr : Eq(Nat, M1k((Id1, 0), 3), 9) := refl
  reject def M8 (b : Nat) (f : ((Π(n : &Nat). &Nat) : Type)) (x : Nat) : Nat := (Wr(match b { Z => f(&x), S _ => f(&x) }); x)
  def M8a (b : Nat) (f : ((Π(n : &Nat). &Nat) : Type)) (x : Nat) : Nat := (Wr(match b { Z => (f(&x) : &Nat), S _ => (f(&x) : &Nat) }); x)
  -- D183: rejected (accepted before), as at an unknown `b`: the match is its block's call, whose type is a
  -- borrow the declared reading does not see (D172)
  reject def M8k (f : ((Π(n : &Nat). &Nat) : Type)) (x : Nat) : Nat := (let b = 0; Wr(match b { Z => f(&x), S _ => f(&x) }); x)
  def M2 (b : Nat) (p : Pair((Π(n : &Nat). &Nat), Nat)) (x : &Nat) : &Nat := match b { Z => (p.0)(x), S _ => (p.0)(x) }
  def M2l (b : Nat) (p : Pair((Π(n : &Nat). &Nat), Nat)) (x : &Nat) : &Nat := (let r = 0; match b { Z => (p.0)(x), S _ => (p.0)(x) })
  -- bound by a match's `let` not in tail position, stuck: the static ends
  def SN (b : Nat) (p : Pair((Π(n : &Nat). &Nat), Nat)) (x : Nat) : Nat := (let r = match b { Z => (p.0)(&x), S _ => (p.0)(&x) }; *r := 5; 0)
  reject def S8 (b : Nat) (f : ((Π(n : &Nat). &Nat) : Type)) (x : Nat) : Nat := (let r = match b { Z => f(&x), S _ => f(&x) }; *r := 5; 0)
  def S8a (b : Nat) (f : ((Π(n : &Nat). &Nat) : Type)) (x : Nat) : Nat := (let r = match b { Z => (f(&x) : &Nat), S _ => (f(&x) : &Nat) }; *r := 5; 0)
  reject def S8w (b : Nat) (f : ((Π(n : &Nat). &Nat) : Type)) (x : Nat) : Nat := (let r : &Nat = match b { Z => f(&x), S _ => f(&x) }; *r := 5; 0)
  -- in the arm of a match not in tail position (the arm is checked)
  def K1 (b : Nat) (p : Pair((Π(n : &Nat). &Nat), Nat)) (x : Nat) : Nat := (let r = match b { Z => (let y = (p.0)(&x); *y := 5; 0), S _ => 0 }; x)
  def K1i : Nat := K1(0, (Id1, 0), 3)
  reject def K2 (b : Nat) (p : Pair((Π(n : &Nat). &Nat), Nat)) : Unit := (let x = 0; let w = 0; let r = match b { Z => (let y = (p.0)(&w); let h : Id(Unit, (y := &x; ()), ()) = refl; ()), S _ => () }; ())
  reject def K8 (b : Nat) (f : ((Π(n : &Nat). &Nat) : Type)) (x : Nat) : Nat := (let r = match b { Z => (let y = f(&x); *y := 5; 0), S _ => 0 }; x)
  def K8a (b : Nat) (f : ((Π(n : &Nat). &Nat) : Type)) (x : Nat) : Nat := (let r = match b { Z => (let y : &Nat = f(&x); *y := 5; 0), S _ => 0 }; x)
  -- the readings the test returns before: `conflict` (never at a binding: D63 at the term, D77 at
  -- a parameter) and `any` (a match with no arms: agreeing with every type, at the static ends too)
  reject def C5 (z : Nat) : Unit := (let g : NF(B0) = Id1; ())
  reject def C5p (g : NF(B0)) : Unit := ()
  reject def E0 (v : Vd) : Unit := (let x = 0; let w = 0; let y = match v {}; let h : Id(Unit, (y := &x; ()), ()) = refl; ())
  reject def E0a (v : Vd) : Unit := (let x = 0; let w = 0; let y : &Nat = match v {}; let h : Id(Unit, (y := &x; ()), ()) = refl; ())
  def E0b (v : Vd) : Unit := (let y : &Nat = match v {}; *y := 5)
}

#guard (run "HiddenBorrows" HiddenBorrows).rejectedWith [
  ("RBf", "[Id-typestate] the left side of Id re-points the borrow y, the right side does not"),
  ("RB1", "[Id-typestate] the left side of Id re-points the borrow y, the right side does not"),
  ("RB1t", "the ascribed term has type ⊤, expected Eq(Nat, σ4, 0) ∧ Eq(Nat, 0, σ4)"),
  ("RB1m", "[Id-typestate] the left side of Id re-points the borrow y, the right side does not"),
  ("RB2", "[D172] y is a borrow (its type &Nat), but its declared type does not read as one"),
  ("RB2p", "[D172] y is a borrow (its type &Nat), but its declared type does not read as one"),
  ("RB3", "[Id-typestate] the left side of Id re-points the borrow y, the right side does not"),
  ("RB4", "[Id-typestate] the left side of Id re-points the borrow y, the right side does not"),
  ("RB5", "[D172] y is a borrow (its type &Nat), but its declared type does not read as one"),
  ("RB5b", "[D172] y is a borrow (its type &Nat), but its declared type does not read as one"),
  ("NB5", "[D172] y is a borrow (its type &Nat), but its declared type does not read as one"),
  ("RB6", "[Id-typestate] the left side of Id re-points the borrow y, the right side does not"),
  ("RB7", "[Id-typestate] the left side of Id re-points the borrow y, the right side does not"),
  ("RB8", "[D172] y is a borrow (its type &Nat), but its declared type does not read as one: a borrow is hidden from the reading, behind a function whose type it does not see through (a field of a value whose constructor's type parameters are inferred: write them, as in MkBx[(Π(n : &Nat). &Nat)](f); a function type written under an ascription; or one computed by a type function whose arms are not all function types); annotate the binding with its type: let y : &Nat = …"),
  ("NB8", "[D172] y is a borrow (its type &Nat), but its declared type does not read as one"),
  ("W8", "[D172] f(…) returns a borrow (its type &Nat), dereferenced here, but its declared type does not read as one: a borrow is hidden from the reading, behind a function whose type it does not see through (a field of a value whose constructor's type parameters are inferred: write them, as in MkBx[(Π(n : &Nat). &Nat)](f); a function type written under an ascription; or one computed by a type function whose arms are not all function types); bind it first with its type: let r : &Nat = f(…); … *r …"),
  ("MC", "[D172] p.0(…) is a borrow (its type &Nat), but its declared type does not read as one"),
  ("MCf", "[Match] on ⋄f(…) with `Z`/`S`, but its type &Nat is not Nat"),
  ("MC8", "[D172] f(…) is a borrow (its type &Nat), but its declared type does not read as one: a borrow is hidden from the reading, behind a function whose type it does not see through (a field of a value whose constructor's type parameters are inferred: write them, as in MkBx[(Π(n : &Nat). &Nat)](f); a function type written under an ascription; or one computed by a type function whose arms are not all function types); bind it first with its type: let r : &Nat = f(…); …"),
  ("I1", "[Id-typestate] the left side of Id re-points the borrow y, the right side does not"),
  ("I8", "[Id-typestate] the left side of Id re-points the borrow y, the right side does not"),
  ("I8b", "the ascribed term has type ⊤, expected Eq(Nat, ⌈let c1 = 0; let r = σ1(&c1); *r := σ2; c1⌉, 0) ∧ Eq(Nat, 0, ⌈let c1 = 0; let r = σ1(&c1); *r := σ2; c1⌉)"),
  ("I3", "[D172] p.0(…) returns a borrow (its type &Nat), dereferenced here, but its declared type does not read as one"),
  ("I4", "the ascribed term has type ⊤, expected Eq(Nat, ⌈let c1 = 0; let r = σ1(&c1); *r := 9; c1⌉, 0)"),
  ("I5", "[D172] y is a borrow (its type &Nat), but its declared type does not read as one"),
  ("M8", "[D172] the match is a borrow (its type &Nat), but its declared type does not read as one"),
  ("S8", "[D172] the match is a borrow (its type &Nat), but its declared type does not read as one: a borrow is hidden from the reading, behind a function whose type it does not see through (a field of a value whose constructor's type parameters are inferred: write them, as in MkBx[(Π(n : &Nat). &Nat)](f); a function type written under an ascription; or one computed by a type function whose arms are not all function types), called in an arm; annotate each arm with its type: (… : &Nat)"),
  ("S8w", "[D172] the match is a borrow (its type &Nat), but its declared type does not read as one"),
  ("K2", "[Id-typestate] the left side of Id re-points the borrow y, the right side does not"),
  ("K8", "[D172] y is a borrow (its type &Nat), but its declared type does not read as one"),
  ("C5", "[D63] the arms of a match in (Id1 : NF(B0)) disagree about being proofs"),
  ("C5p", "[D77] this binding's type is computed by a type function whose arms are Π-types"),
  ("E0", "annotate a match with no arms outside tail position"),
  ("E0a", "[Id-typestate] the left side of Id re-points the borrow y, the right side does not"),
  ("NB2", "[D172] y is a borrow (its type &Nat), but its declared type does not read as one: a borrow is hidden from the reading, behind a function whose type it does not see through (a field of a value whose constructor's type parameters are inferred: write them, as in MkBx[(Π(n : &Nat). &Nat)](f); a function type written under an ascription; or one computed by a type function whose arms are not all function types); annotate the binding with its type: let y : &Nat = …"),
  ("W2", "[D172] p.0(…) returns a borrow (its type &Nat), dereferenced here, but its declared type does not read as one"),
  ("R2", "[D172] p.0(…) returns a borrow (its type &Nat), dereferenced here, but its declared type does not read as one"),
  ("B2b", "[D172] p.0(…) returns a borrow (its type &Nat), dereferenced here, but its declared type does not read as one"),
  ("M2m", "[D172] p.0(…) returns a borrow (its type &Nat), dereferenced here, but its declared type does not read as one"),
  ("RW2", "[Id-typestate] the left side of Id re-points the borrow y, the right side does not"),
  ("M8k", "[D172] the match is a borrow (its type &Nat), but its declared type does not read as one")]
