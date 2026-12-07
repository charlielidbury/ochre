import Ochr.Examples.Nat
import Ochr.Examples.List
import Ochr.Examples.Box
import Ochr.Examples.Bool
import Ochr.Examples.Word

/-! # 15. Borrow types: what may be borrowed, and where `&` may appear

`&A` is a type exactly when `A : Type` (D66). `Prop` lives in `Type₁`, beside `Type`, so
everything in `Type` exists at runtime: data (`Nat`, `Unit`, an inductive type in `Type` at any
parameters, pairs included: a pair is the library's `Pair`, D52), function types into data or
functions, and a type variable declared in `Type`. A proposition, `Prop` and the universes are
not in `Type`, so they are never borrowed. The borrow term `&p` needs the same of the
borrowed place's type. And `&A` may appear only as the whole declared type of a parameter, a
result or an annotated term: never inside another type, so there are no borrows inside data,
and never as the value of a type-level computation (D48 (2)). These are the core's limits;
Rust's iterators of borrows (`IterM`) are outside it.

Defined in RULES §1 (the scope paragraph), D48 and D66. -/

open Ochr.Test

ochr BorrowTypes uses Nats, Lists, Boxes {
  -- Data may be borrowed: an inductive type at any parameter (`Lists`' `List(A)`), a pair ...
  def RefList (A : Type) (xs : &List(A)) : Unit := ()
  def RefPair (p : &(Nat × Unit)) : Unit := *p := (0, ())

  -- ... and so may functions and type variables: everything in `Type` exists at runtime.
  def RefFun (f : &(Π(n : Nat). Nat)) : Nat := 0
  def SwapT (A : Type) (x : &A) (y : &A) : Unit := ()

  -- `&` at the top of a result (`Nats`' `TailM`), an annotation, and the parts of a Π-type.
  def Ann (x : &Nat) : Unit := (
    let r : &Nat = TailM(x);
    *r := 1
  )

  def HO (f : Π(x : &Nat). &Nat) (y : &Nat) : Unit := (
    let r = f(y);
    *r := 2
  )

  -- Not the universe of propositions, not a proposition, and not a universe: none is in
  -- `Type`. A box of propositions is not even a type: `Box`'s parameter is in `Type`, and
  -- `Prop` is not (it was data before D66).
  reject def PIref (x : &Prop) (h1 : *x) (h2 : *x) : Id(*x, h1, h2) := refl
  -- twin of PIref: the proposition is a plain parameter, not borrowed
  def PIrefOk (x : Prop) (h1 : x) (h2 : x) : Id(x, h1, h2) := refl
  reject def RefTrue (x : &True) : Nat := 0
  -- twin of RefTrue: borrows data (`Nat`) instead of a proposition
  def RefTrueOk (x : &Nat) : Nat := 0
  reject def RefType (x : &Type) : Nat := 0
  -- twin of RefType: borrows data (`Nat`) instead of a universe
  def RefTypeOk (x : &Nat) : Nat := 0
  reject def RefBoxProp (x : &Box(Prop)) : Unit := ()
  -- twin of RefBoxProp: a box of data (`Nat`), not of propositions
  def RefBoxPropOk (x : &Box(Nat)) : Unit := ()

  -- ... and the same holds for the borrow term `&p` (reviewer-6's A12: the check was made
  -- only for the type former): a proposition, a universe and a proof are not borrowed; an
  -- inhabitant of a type variable and a function are.
  reject def BorrowProp (x : Prop) : Unit := (let r = &x; ())
  -- twin of BorrowProp: borrows a data place (`Nat`) instead of a proposition
  def BorrowPropOk (x : Nat) : Unit := (let r = &x; ())
  def BorrowVar (A : Type) (x : A) : Unit := (let r = &x; ())
  reject def BorrowType (A : Type) : Unit := (let r = &A; *r := Nat)
  -- twin of BorrowType: borrows and assigns a `Nat` place instead of the universe-valued `A`
  def BorrowTypeOk (A : Type) (n : Nat) : Unit := (let r = &n; *r := 0)
  reject def BorrowTypeUse (A : Type) (a : A) : Nat := (let r = &A; *r := Nat; let b : *r = 5; b)
  -- twin of BorrowTypeUse: the borrowed place is a `Nat`, so `*r` is data and the annotation is plain `Nat`
  def BorrowTypeUseOk (A : Type) (a : A) (n : Nat) : Nat := (let r = &n; *r := 7; let b : Nat = 5; b)
  def BorrowFn (f : Π(n : Nat). Nat) : Nat := (let r = &f; *r := (λ(n : Nat) : Nat => 0); f(3))
  reject def BorrowProof (P : Prop) (h : P) : Unit := (let r = &h; ())
  -- twin of BorrowProof: borrows a data place instead of the proof `h`
  def BorrowProofOk (P : Prop) (h : P) (n : Nat) : Unit := (let r = &n; ())

  -- A place whose type is known only by computation is borrowed by its type's declared
  -- universe. `TP(n)` is declared in `Type₁` (it is `Prop` at `0`), so neither the arm nor
  -- the stuck match around it may borrow `x : TP(n)`; `TN(n)` is declared in `Type`, so every
  -- instance is in `Type`, and the stuck match borrows `x`. A `Type` that is `Prop` at some
  -- instance is not a `Type` (`TPType`).
  def TP (n : Nat) : Type₁ := match n { Z => Prop, S _ => Type }
  reject def BorrowStuck (n : Nat) (x : TP(n)) : Nat := (match n { Z => (let r = &x; ()), S _ => () }; 0)
  def TN (n : Nat) : Type := match n { Z => Nat, S _ => Nat }
  def BlockBorrowStuck (n : Nat) (x : TN(n)) : Nat := (match n { Z => (x := 5), S _ => () }; 0)
  -- twin of BorrowStuck: `x : TN(n)` with `TN` declared in `Type`, so the stuck match may borrow it
  def BorrowStuckOk (n : Nat) (x : TN(n)) : Nat := (match n { Z => (let r = &x; ()), S _ => () }; 0)
  reject def TPType (n : Nat) : Type := match n { Z => Prop, S _ => Nat }
  -- twin of TPType: the `Z` arm is `Unit`, which is in `Type`, instead of `Prop`
  def TPTypeOk (n : Nat) : Type := match n { Z => Unit, S _ => Nat }
  def BorrowData (x : Nat × Nat) : Unit := (let r = &x; ())

  -- No `&` inside another type: not in a pair, in `Id`'s type, a list, or a field.
  reject def InPair (p : Nat × &Nat) : Nat := 0
  reject def InId (x : &Nat) (h : Id(&Nat, x, x)) : Nat := 0
  reject def IterM (xs : &List(Nat)) : List(&Nat) := Nil
  reject inductive RefCell := MkRef(r : &Nat)

  -- ## What goes wrong without this rule
  -- A result type that computes to `&Nat` at `n = 0` but is not written `&A`. [Close] reads
  -- the row from the declared result type, so at the generic call `F` returns data, while at
  -- `n = 0` it returns a live borrow of `a`. `G` then reads `a`: at the generic call that is
  -- fine, but at `n = 0` it ends the borrow `r`, so `G`'s read of `r` after it is of a dead
  -- borrow, and `UseG` reads `⊥` when run. (Until D53, `G` read `r` twice,
  -- which copied data but moved a borrow; reads of data move now too, so that witness was
  -- caught by D53 itself.)
  reject def F (n : Nat) (x : &Nat) : match n { Z => &Nat, S _ => Nat } := (
    match n {
      Z => x,
      S _ => 0,
    }
  )

  -- twin of F: the result is written `&Nat` (both arms return the borrow), not computed from `n`
  def FOk (n : Nat) (x : &Nat) : &Nat by x := (
    match n {
      Z => x,
      S _ => x,
    }
  )

  reject def G (n : Nat) (a : Nat) : Unit := (
    let r = F(n, &a);
    let b = a;
    let r2 = r;
    ()
  )

  -- twin of G: calls the honest `FOk`, and reads `r` before `a` ends the borrow
  def GOk (n : Nat) (a : Nat) : Unit := (
    let r = FOk(n, &a);
    let r2 = r;
    let b = a;
    ()
  )

  reject def UseG : Unit := G(0, 5)
  -- twin of UseG: runs `GOk`
  def UseGOk : Unit := GOk(0, 5)
}

/-! ## A stuck block's row cannot become `&` (D48 (2))

A stuck block's [Close] row is read from its match's type, a value. If that type were an
unknown `T : Type` that an instance makes a borrow type, the generic call would close the block
off as data while the instance returned a live borrow (`F` above, through a type variable). It
cannot happen: `&` is only ever the whole declared type of a parameter, result or annotated
term, never an argument. On the surface `&Nat` in an argument is a borrow of a place named
`Nat` (`UseBlkRef`), and a borrow type inside a type argument is D48's rejection (`UseBlkBox`).
`Stability.DecisionsCommute` relies on this for blocks. -/

ochr BlockRow uses Nats, Boxes {
  def Blk (T : Type) (n : Nat) (a : T) (b : T) : T := (let r : T = match n { Z => a, S _ => b }; r)
  -- the same block at a data type
  def UseBlkNat (n : Nat) : Nat := Blk(Nat, n, 0, S(Z))
  reject def UseBlkRef (n : Nat) (x : &Nat) (y : &Nat) : &Nat := Blk(&Nat, n, x, y)
  reject def UseBlkBox (n : Nat) (x : Box(&Nat)) (y : Box(&Nat)) : Box(&Nat) := Blk(Box(&Nat), n, x, y)
}

#guard (run "BlockRow" BlockRow).rejectedWith [
  ("UseBlkRef", "(surface) Nat is not a place (not a local variable)"),
  ("UseBlkBox", "[D48] UseBlkBox: & appears only as the whole declared type")]


/-! ## Borrowing functions and type variables (D66)

A function in a place is a closure like any other value: [Access], [Borrow], [End] and
[Assign] do not look at what a place holds, and a call through a borrow reads the place
without consuming it (D53's Fn rule). A stuck function with a function-typed borrow parameter
closes off as any other does: the final content of the borrowed place is a sealed program of
function type, and a later call of it is a call with an unknown head, which closes off too
(D26). Code generic over `V : Type` borrows `V`s: a swap, and the hash map's bucket lookup
with a generic value type. Functions are still compared by their generic calls (D30), with
no extensionality. -/

ochr FnBorrows uses Bools, Nats, Words, Boxes {
  -- Borrow a closure, write another through the borrow, and call through it; the new
  -- closure may capture (a closure's body copies its captures: the Fn rule).
  def SetSucc (f : &(Π(n : Nat). Nat)) : Unit := *f := (λ(n : Nat) : Nat => S(n))
  def SetAdder (f : &(Π(n : Nat). Nat)) (k : Nat) : Unit := *f := (λ(n : Nat) : Nat => Add(clone(k), n))
  def CallThrough (f : &(Π(n : Nat). Nat)) (n : Nat) : Nat := (*f)(n)
  def RunSucc : Id(Nat, let g = (λ(n : Nat) : Nat => 0); SetSucc(&g); CallThrough(&g, 4), 5) := refl
  def RunAdder : Id(Nat, let g = (λ(n : Nat) : Nat => 0); SetAdder(&g, 3); g(4), 7) := refl
  def RunAdderGen (k : Nat) : Id(Nat, let g = (λ(n : Nat) : Nat => 0); SetAdder(&g, k); g(0), Add(k, 0)) := refl

  -- A function with a function-typed borrow parameter, stuck at an abstract `n`: `g`'s final
  -- content is a sealed program, and `g(3)` is a call with an unknown head.
  def SetIf (n : Nat) (f : &(Π(m : Nat). Nat)) : Unit := match n { Z => (), S _ => *f := (λ(m : Nat) : Nat => S(m)) }
  def UseSetIf (n : Nat) : Nat := (let g = (λ(m : Nat) : Nat => m); SetIf(n, &g); g(3))
  def UseSetIf0 : Id(Nat, UseSetIf(0), 3) := refl
  def UseSetIfS (n : Nat) : Id(Nat, UseSetIf(S(clone(n))), 4) := refl
  reject def UseSetIfWrong (n : Nat) : Id(Nat, UseSetIf(clone(n)), 3) := refl

  -- A generic swap, at data and at functions.
  def Swap (V : Type) (a : &V) (b : &V) : Unit := (let t = *a; *a := *b; *b := t)
  def SwapNats : Id(Nat × Nat, let x = 1; let y = 2; Swap(Nat, &x, &y); (x, y), (2, 1)) := refl
  def SwapFns : Id(Nat, 
    let f = (λ(n : Nat) : Nat => 0);
    let g = (λ(n : Nat) : Nat => S(n));
    Swap(Π(n : Nat). Nat, &f, &g);
    f(6), 7) := refl

  -- A bucket generic in its value type, and the borrow of a present key's value (keys are
  -- compared by `Words`' `EqB`).
  inductive GBucket (V : Type) := GNil | GCons(k : Word, v : V, t : GBucket(V))
  def GContains (V : Type) (b : &GBucket(V)) (k : Word) : Bool by b := (
    match *b {
      GNil => false,
      GCons(k', v', t) => (
        let e = EqB(k', k);
        match e { false => GContains(V, &t, k), true => true }
      ),
    }
  )
  -- presence, on a copy, for statements (as the hash map case study's lookup on a copy)
  def GFind (V : Type) (b : GBucket(V)) (k : Word) : Bool := GContains(V, &b, k)
  def GHas (V : Type) (b : GBucket(V)) (k : Word) : Prop := IsTrue(GFind(V, b, k))
  def GGetMut (V : Type) (b : &GBucket(V)) (k : Word) (h : GHas(V, *b, k)) : &V by b := (
    match *b {
      GNil => match h {},
      GCons(k', v', t) => (
        let e = EqB(k', k);
        match e { false => GGetMut(V, &t, k, h), true => &v' }
      ),
    }
  )
  def RunGGetMut : Id(Nat, (
    let b = GCons(Zero, (λ(n : Nat) : Nat => n), GNil);
    let r = GGetMut(Π(n : Nat). Nat, &b, Zero, refl);
    *r := (λ(n : Nat) : Nat => S(n));
    match b { GNil => 0, GCons(k, v, t) => v(4) }), 5) := refl

  -- Still not: a proposition, `Prop`, or a type variable in `Type₁`; and code generic over
  -- `A : Type` is not applied to `Prop`, which is in `Type₁`.
  reject def SwapProps (p : Prop) (q : Prop) : Unit := Swap(Prop, &p, &q)
  -- twin of SwapProps: swaps data (`Nat`) instead of propositions
  def SwapPropsOk (p : Nat) (q : Nat) : Unit := Swap(Nat, &p, &q)
  reject def SwapT1 (A : Type₁) (x : &A) (y : &A) : Unit := ()
  -- twin of SwapT1: the type variable is declared in `Type`, not `Type₁`
  def SwapT1Ok (A : Type) (x : &A) (y : &A) : Unit := ()
  def IdT (A : Type) (a : A) : A := a
  reject def IdAtProp (P : Prop) : Prop := IdT(Prop, P)
  -- twin of IdAtProp: `IdT` (code in `Type`) applied at data (`Nat`), not at `Prop`
  def IdAtPropOk (n : Nat) : Nat := IdT(Nat, n)
  def IdT1 (A : Type₁) (a : A) : A := a
  def IdAtProp1 (P : Prop) : Prop := IdT1(Prop, P)

  -- A function type's universe: a Π over a proposition is in `Type₁`, so neither borrowed
  -- nor boxed; a Π over a proof, or returning a borrow, is in `Type`.
  reject def RefPropFn (f : &(Π(P : Prop). Nat)) : Nat := 0
  -- twin of RefPropFn: the Π ranges over data (`Nat`), not over a proposition
  def RefPropFnOk (f : &(Π(n : Nat). Nat)) : Nat := 0
  reject def BoxPropFn : Box(Π(P : Prop). Nat) := MkBox(λ(P : Prop) : Nat => 0)
  -- twin of BoxPropFn: the Π ranges over a proof (`⊤`), so it is in `Type` and boxable
  def BoxPropFnOk : Box(Π(h : ⊤). Nat) := MkBox(λ(h : ⊤) : Nat => 0)
  def RefProofFn (f : &(Π(h : ⊤). Nat)) : Nat := 0
  def RefRetFn (f : &(Π(x : &Nat). &Nat)) (y : &Nat) : Unit := (let r = (*f)(y); *r := 1)
  def BoxFn : Box(Π(n : Nat). Nat) := MkBox(λ(n : Nat) : Nat => n)
}


/-! ## No computation brings a borrow type to a door (D163)

D48 (2) keeps `&` at the top of declared types, and the parser reads `&X` in a term as a borrow
of the place `X`; between them no surface term computes a borrow type. The core also tests it
itself, at the doors where a computed value lands in a position a borrow type may not hold: a
sealed program's re-run (its value goes back where the program stood), an equation's type and
sides, and a data type's or a constructor's parameters (every run, checked or not). Those tests
are internal errors, pinned on hand-built states in `Units.lean` (`BorrowDoors`): no program
reaches them. These are the attempts from the surface, each rejected before it gets there, with
the mechanism that rejects it. -/

ochr BorrowDoors uses Nats, Boxes {
  -- a re-run: a type function returning a borrow type in one arm (the parser), or given one
  reject def RetRef (b : Nat) : Type := match b { Z => &Nat, S _ => Nat }
  def NatOrUnit (b : Nat) : Type := match b { Z => Nat, S _ => Unit }
  reject def RetRefArg (n : Nat) (x : NatOrUnit(&Nat)) : Nat := 0
  def TyOr (X : Type) (b : Nat) : Type := match b { Z => X, S _ => Nat }
  reject def TyOrRef (n : Nat) (y : TyOr(&Nat, n)) : Nat := 0
  -- ... a stuck type under a declared `&`, refined: the re-run computes `Nat`, under the `&`
  def RefStuck (n : Nat) (x : &NatOrUnit(n)) : Nat := match n { Z => clone(*x), S _ => 0 }
  def RefStuckAt (y : Nat) : Nat := (let z = 0; RefStuck(z, &y))
  -- `Eq`: at a borrow type (D48 (2)), a borrow type as a side (the parser), through a parameter
  reject def EqSide : Prop := Eq(Type, &Nat, Nat)
  reject def EqSide2 : Prop := Eq(Type, Nat, &Nat)
  def EqNat (T : Type) : Prop := Eq(Type, T, Nat)
  reject def EqArg : Prop := EqNat(&Nat)
  reject def EqAt (x : &Nat) : Prop := Eq(&Nat, x, x)
  reject def EqAtTy (x : &Nat) : Eq(&Nat, x, x) := refl
  -- ... an equation between the contents of borrows is not one
  def EqThrough (x : &Nat) (y : &Nat) : Prop := Eq(Nat, *x, *y)
  -- parameters: a data type's, through a type function, a generic function's, a constructor's
  -- given, inferred, annotated, a Π-type's or a λ's domain, a match's refinement
  reject def BoxRef : Type := Box(&Nat)
  def BoxOf (X : Type) : Type := Box(X)
  reject def BoxOfRef : Type := BoxOf(&Nat)
  def IdX (X : Type) (x : X) : X := x
  reject def IdRef (y : &Nat) : &Nat := IdX(&Nat, y)
  def Wrap (X : Type) (y : X) : Box(X) := MkBox(y)
  reject def WrapRef (x : &Nat) : Nat := (let b = Wrap(&Nat, x); 0)
  reject def MkRef (x : &Nat) : Box(&Nat) := MkBox(x)
  reject def MkRefInf (x : &Nat) : Nat := (let b = MkBox(x); 0)
  reject def MkRefGiven (x : &Nat) : Nat := (let b = MkBox[&Nat](x); 0)
  reject def MkRefLet (x : &Nat) : Nat := (let b : Box(&Nat) = MkBox(x); 0)
  reject def MkRefAsc (x : &Nat) : Nat := (let b = (MkBox(x) : Box(&Nat)); 0)
  reject def PiDom (f : Π(x : Box(&Nat)). Nat) : Nat := 0
  reject def LamDom : Nat := (let f = (λ(b : Box(&Nat)) : Nat => 0); 0)
  reject def Refine (x : Box(&Nat)) : Nat := match x { MkBox(y) => 0 }
  -- ... a function type over a borrow is data, so it may be a parameter
  def BoxPi : Type := Box(Π(x : &Nat). Nat)
}

#guard (run "BorrowDoors" BorrowDoors).rejectedWith [
  ("RetRef", "(surface) Nat is not a place (not a local variable)"),
  ("RetRefArg", "(surface) Nat is not a place (not a local variable)"),
  ("TyOrRef", "(surface) Nat is not a place (not a local variable)"),
  ("EqSide", "(surface) Nat is not a place (not a local variable)"),
  ("EqSide2", "(surface) Nat is not a place (not a local variable)"),
  ("EqArg", "(surface) Nat is not a place (not a local variable)"),
  ("EqAt", "[D48] EqAt: & appears only as the whole declared type of a parameter, result or annotated term, never inside a type or produced by computation"),
  ("EqAtTy", "[D48] EqAtTy: & appears only as the whole declared type"),
  ("BoxRef", "[D48] BoxRef: & appears only as the whole declared type"),
  ("BoxOfRef", "(surface) Nat is not a place (not a local variable)"),
  ("IdRef", "(surface) Nat is not a place (not a local variable)"),
  ("WrapRef", "(surface) Nat is not a place (not a local variable)"),
  ("MkRef", "[D48] MkRef: & appears only as the whole declared type"),
  ("MkRefInf", "Box at &Nat: no borrows inside data (a parameter may not be a borrow type)"),
  ("MkRefGiven", "[D48] MkRefGiven: & appears only as the whole declared type"),
  ("MkRefLet", "[D48] MkRefLet: & appears only as the whole declared type"),
  ("MkRefAsc", "[D48] MkRefAsc: & appears only as the whole declared type"),
  ("PiDom", "[D48] PiDom: & appears only as the whole declared type"),
  ("LamDom", "[D48] LamDom: & appears only as the whole declared type"),
  ("Refine", "[D48] Refine: & appears only as the whole declared type")]

/-! ## The doors where a constructor's parameters are solved (D164)

With no parameter written, a constructor application's parameters are SOLVED, from its fields'
types or the type the context requires, and recorded in the value; and the type of a value that
records none is solved from its fields' values' types (`indValType?`). A checked run tests what it
solves (`noBorrowParam`, the user's error); the core also tests both itself, each an internal
error, pinned on hand-built states in `Units.lean` (D164). These are the attempts from the surface:
a constructor applied to a borrow with no parameter written, in a body a call runs in place, in a
stuck match's arm (closed off, re-run once refined), in a type function and in a declared type;
the type the context requires naming a borrow type; and a constructor value holding a borrow whose
type is then asked for (a `let` without annotation, a match on it, a projection, nested). Each is
rejected before it reaches either test: by `noBorrowParam` at the solved parameter, by D48 (2), or
by the parser. -/

ochr BorrowDoorsSolved uses Nats, Boxes {
  inductive Ph (A : Type) := MkPh
  def NatOrUnit (b : Nat) : Type := match b { Z => Nat, S _ => Unit }
  -- an unchecked run's solved parameters: run in place, at a generic function's instance
  reject def BoxIn (x : &Nat) : Nat := (let b = MkBox(x); 0)
  def BoxGen (X : Type) (y : X) : Nat := (let b = MkBox(y); 0)
  def BoxGenNat (y : Nat) : Nat := BoxGen(Nat, y)
  reject def BoxGenRef (X : Type) (y : X) : Nat := (let b = MkBox(&y); 0)
  reject def BoxGenAt (y : Nat) : Nat := BoxGen(&Nat, &y)
  -- ... re-run: a stuck match's arm, a type function's (a borrow of its own local), a declared type
  reject def SealBox (n : Nat) (x : &Nat) : Nat := match n { Z => (let b = MkBox(x); 0), S _ => 0 }
  reject def SealLocal (n : Nat) : Type := match n { Z => (let y = 0; let b = MkBox(&y); Nat), S _ => Unit }
  reject def SealTy (x : &Nat) (n : Nat) (y : NatOrUnit((let b = MkBox(x); n))) : Nat := 0
  -- ... a type function
  reject def TyBox (x : &Nat) : Type := (let b = MkBox(x); Nat)
  reject def TyBoxM (n : Nat) (x : &Nat) : Type := match n { Z => (let b = MkBox(x); Nat), S _ => Unit }
  -- ... the parameters from the type the context requires
  reject def PhRef : Nat := (let p : Ph(&Nat) = MkPh; 0)
  -- a constructor value holding a borrow, its type asked for
  reject def LetBox (y : Nat) : Nat := (let b = MkBox(&y); 0)
  reject def MatchBox (x : &Nat) : Nat := match MkBox(x) { MkBox(z) => 0 }
  reject def ProjBox (x : &Nat) : Nat := (let r = MkBox(x).0; 0)
  reject def NestBox (x : &Nat) : Nat := (let b = MkBox(MkBox(x)); 0)
  -- ... control: a value's solved type at `Nat`
  def BoxNat (y : Nat) : Nat := (let b = MkBox(y); match b { MkBox(z) => z })
}

#guard (run "BorrowDoorsSolved" BorrowDoorsSolved).rejectedWith [
  ("BoxIn", "Box at &Nat: no borrows inside data (a parameter may not be a borrow type)"),
  ("BoxGenRef", "Box at &σ0: no borrows inside data (a parameter may not be a borrow type)"),
  ("BoxGenAt", "(surface) Nat is not a place (not a local variable)"),
  ("SealBox", "Box at &Nat: no borrows inside data (a parameter may not be a borrow type)"),
  ("SealLocal", "Box at &Nat: no borrows inside data (a parameter may not be a borrow type)"),
  ("SealTy", "Box at &Nat: no borrows inside data (a parameter may not be a borrow type)"),
  ("TyBox", "Box at &Nat: no borrows inside data (a parameter may not be a borrow type)"),
  ("TyBoxM", "Box at &Nat: no borrows inside data (a parameter may not be a borrow type)"),
  ("PhRef", "[D48] PhRef: & appears only as the whole declared type"),
  ("LetBox", "Box at &Nat: no borrows inside data (a parameter may not be a borrow type)"),
  ("MatchBox", "Box at &Nat: no borrows inside data (a parameter may not be a borrow type)"),
  ("ProjBox", "Box at &Nat: no borrows inside data (a parameter may not be a borrow type)"),
  ("NestBox", "Box at &Nat: no borrows inside data (a parameter may not be a borrow type)")]

/-! ## A borrow of a borrow type (D166)

The checker builds a borrow type in one function, `refTy`, which tests that what it borrows is not
itself a borrow type (an internal error: no borrow of a borrow, D48). Before D166 the test stood
where a borrow is made in a checked run (`&p` of a borrow-typed place) and at the type former
`&A`; a body run in place, a re-run or a stuck match's capture by reference built `&T` untested.
These are the attempts from the surface to reach those: a borrow of a borrow-typed parameter or
local in a body a call runs in place, in a stuck match in a type (closed off, re-run), in a sealed
program in a declared type, and in a stuck match's arm (captured by reference); and a generic
function that borrows its `X`-typed parameter, with every way found to make `X` a borrow type.
Each is rejected before it is run unchecked: the borrow of a borrow-typed place by the checked
run's own test, `&Nat` as an argument by the parser, a borrow of a type variable by D66, `&` inside
a type by D48 (2). Controls: the generic function's instances at `Nat` and at a function type
returning a borrow (a function type, not a borrow type). -/

ochr BorrowOfBorrow uses Nats {
  def NatOrUnit (b : Nat) : Type := match b { Z => Nat, S _ => Unit }
  def Id1 (x : &Nat) : &Nat := x
  -- a borrow of a borrow-typed parameter or local, in a body a call runs in place
  reject def RefParam (x : &Nat) : Nat := (let r = &x; 0)
  reject def RefParamAt : Nat := (let y = 0; RefParam(&y))
  reject def RefLocal (y : Nat) : Nat := (let x = &y; let r = &x; 0)
  reject def RefReturned (y : Nat) : Nat := (let q = Id1(&y); let r = &q; 0)
  -- ... in a closed-off block's re-run (a type function's stuck match; a sealed program in a declared type)
  reject def RefSealTy (n : Nat) (x : &Nat) : Type := match n { Z => (let r = &x; Nat), S _ => Unit }
  reject def RefSealDecl (x : &Nat) (n : Nat) (y : NatOrUnit((let r = &x; n))) : Nat := 0
  -- ... in a stuck match's arm (a capture by reference)
  reject def RefArm (n : Nat) (x : &Nat) : Nat := match n { Z => (let r = &x; 0), S _ => 0 }
  reject def RefArmLocal (n : Nat) (y : Nat) : Nat := (let x = &y; match n { Z => (let r = &x; 0), S _ => 0 })
  -- a generic function borrowing its X-typed parameter, and its instances
  def GenRef (X : Type) (y : X) : Nat := (let r = &y; 0)
  def GenRefNat (z : Nat) : Nat := GenRef(Nat, z)
  def GenRefNatRuns : Eq(Nat, GenRefNat(3), 0) := refl
  reject def GenRefAt (z : Nat) : Nat := GenRef(&Nat, &z)
  def Pass (Y : Type) (w : Y) : Nat := GenRef(Y, w)
  reject def PassAt (z : Nat) : Nat := Pass(&Nat, &z)
  def IdT (A : Type) : Type := A
  reject def GenRefIdT (z : Nat) : Nat := GenRef(IdT(&Nat), &z)
  reject def GenRefTyVar (Y : Type) (w : Y) : Nat := GenRef(&Y, &w)
  reject def GenRefLetTy (z : Nat) : Nat := (let T = Nat; GenRef(&T, &z))
  reject def RefTyC : Type := &Nat
  reject def GenRefC (z : Nat) : Nat := GenRef(RefTyC, &z)
  reject def RefOrNat (b : Nat) : Type := match b { Z => &Nat, S _ => Nat }
  reject def GenRefFn (z : Nat) : Nat := GenRef(RefOrNat(0), &z)
  reject def GenRefRef (X : Type) (y : &X) : Nat := (let r = &y; 0)
  -- ... control: at a function type returning a borrow, which is not a borrow type
  def GenRefPi (f : Π(z : &Nat). &Nat) : Nat := GenRef(Π(z : &Nat). &Nat, f)
  -- the type former over a borrow type
  reject def RefRef (x : &(&Nat)) : Nat := 0
}

#guard (run "BorrowOfBorrow" BorrowOfBorrow).rejectedWith [
  ("RefParam", "&x: a borrow of a borrow-typed place"),
  ("RefParamAt", "unknown constant RefParam"),
  ("RefLocal", "&x: a borrow of a borrow-typed place"),
  ("RefReturned", "&q: a borrow of a borrow-typed place"),
  ("RefSealTy", "&x: a borrow of a borrow-typed place"),
  ("RefSealDecl", "&x: a borrow of a borrow-typed place"),
  ("RefArm", "&x: a borrow of a borrow-typed place"),
  ("RefArmLocal", "&x: a borrow of a borrow-typed place"),
  ("GenRefAt", "(surface) Nat is not a place (not a local variable)"),
  ("PassAt", "(surface) Nat is not a place (not a local variable)"),
  ("GenRefIdT", "(surface) Nat is not a place (not a local variable)"),
  ("GenRefTyVar", "[D66] &Y: its type Type is not in Type₀"),
  ("GenRefLetTy", "[D66] &T: its type Type is not in Type₀"),
  ("RefTyC", "(surface) Nat is not a place (not a local variable)"),
  ("GenRefC", "unknown constant RefTyC"),
  ("RefOrNat", "(surface) Nat is not a place (not a local variable)"),
  ("GenRefFn", "unknown constant RefOrNat"),
  ("GenRefRef", "&y: a borrow of a borrow-typed place"),
  ("RefRef", "[D48] RefRef: & appears only as the whole declared type")]

/-! ## Abstract and unsized types (K2, K3)

A library may keep a type's representation to itself. The constructors of an `abstract`
type, and matches on them, occur at runtime only in model code: the body of a function
`implemented by` native code (the checker runs the body, the compiler calls the native), or
of a model function, one that takes or returns an `unsized` value, which runtime code never
holds. In erased positions (types, statements, proofs) the model is unrestricted. At
runtime outside model code, a place of an `unsized` type is only borrowed: never read, moved,
assigned or matched. The arrays case study keeps its views this way (`Array.lean`,
reviewer-7's `Suffix`, `TwoParts`, `Rebuild`). -/

ochr Abstraction {
  unsized abstract inductive View := MkView(v : Nat)
  -- a model function (a view by value)
  def ViewVal (w : View) : Nat := match w { MkView(v) => v }
  -- natives: their bodies are the models the checker runs
  def Get (s : &View) : Nat := ViewVal(clone(*s)) implemented by "view_get"
  def Put (s : &View) (n : Nat) : Unit := (*s := MkView(n)) implemented by "view_put"
  -- runtime code goes through the natives ...
  def Bump (s : &View) : Unit := (let n = Get(&*s); Put(s, S(n)))
  -- ... and statements see the model
  def GetIs (s : &View) : Id(Nat, Get(&*s), ViewVal(clone(*s))) := refl
  -- matching, building, reading or assigning a view at runtime is not allowed
  reject def Peek (s : &View) : Nat := match *s { MkView(v) => clone(v) }
  -- twin of Peek: the same match, as the model body of a native (`implemented by`)
  def PeekOk (s : &View) : Nat := (match *s { MkView(v) => clone(v) }) implemented by "view_peek"
  reject def Poke (s : &View) : Unit := *s := MkView(0)
  reject def Take (s : &View) : Nat := ViewVal(clone(*s))
  -- twin of Take: the same read, as the model body of a native (`implemented by`)
  def TakeOk (s : &View) : Nat := ViewVal(clone(*s)) implemented by "view_take"
  -- ... nor is reading one, moving one into a call, or assigning one view to another (the
  -- paper's "only ever borrowed, never read, moved, assigned, cloned or matched")
  reject def ReadV (s : &View) : Unit := (let w = *s; *s := w)
  -- twin of ReadV: the same read and write-back, as the model body of a native (`implemented by`)
  def ReadVOk (s : &View) : Unit := (let w = *s; *s := w) implemented by "view_readv"
  reject def PassV (s : &View) : Nat := ViewVal(*s)
  reject def AssignV (s : &View) (t : &View) : Unit := *s := *t
}

