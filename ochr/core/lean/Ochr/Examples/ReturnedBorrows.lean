import Ochr.Examples.Nat
import Ochr.Examples.Fixtures
import Ochr.Examples.Word
import Ochr.Examples.List

/-! # 3. Functions that return a borrow

A function may return a borrow into one of its borrow arguments, like Rust's
`fn tail(x: &mut Nat) -> &mut Nat`. `TailM(x)` returns a borrow of the `Z` at the bottom of
`*x`, and writing through it changes `*x`. When such a call gets stuck on an abstract
number, both what it returns and what it leaves in `*x` become sealed programs, with a
hole where the returned borrow's contents will go (RULES §3 [Close], its `&T` row).

A returned borrow always comes from a borrow argument: a function type that returns `&T`
must take a borrow (D44). This is Rust's lifetime-elision rule; Ochr has no `'static`
borrows.

Defined in RULES §1 (D44), §3 [Close] and §7. -/

open Ochr.Test

ochr ReturnedBorrows uses Nats, Fixtures {
  -- `Nats`' `TailM(x)` returns a borrow of the final `Z` of `*x`. Addition by writing
  -- through it ...
  def AddM' (x : &Nat) (y : Nat) : Unit := (
    let t = TailM(x);
    *t := y
  )

  -- ... is the same as `AddM`, in its result and in what it leaves in `*x`. The proof is the
  -- same bare recursion as `AddMZero`'s.
  def AddMEq (x : &Nat) (y : Nat) : Id(Unit, AddM(x, y), AddM'(x, y)) by x := (
    match *x {
      Z => refl,
      S p => AddMEq(&p, y),
    }
  )

  def AddMEqOwned (x : Nat) : Id(Unit, AddM(&x, 0), AddM'(&x, 0)) := AddMEq(&x, 0)

  -- Reading through the returned borrow, and not using it at all.
  def AddM1 (x : &Nat) : Id(Unit, AddM(x, 1), let t = TailM(x); *t := S(*t)) by x := (
    match *x {
      Z => refl,
      S p => AddM1(&p),
    }
  )

  def TailNoop (x : &Nat) : Id(Unit, let t = TailM(&*x); (), ()) by x := (
    match *x {
      Z => refl,
      S p => TailNoop(&p),
    }
  )

  -- A returned borrow into a local would outlive the local.
  reject def DanglingTail (n : Nat) : &Nat := (
    let z = n;
    TailM(&z)
  )

  -- A function type that returns a borrow must have a borrow parameter for it to come from.
  def Keep (x : &Nat) (n : Nat) : &Nat := x
  def KeepT : Type := Π(x : &Nat) (n : Nat). &Nat
  reject def LeakT : Type := Π(n : Nat). &Nat
  -- twin of LeakT: a borrow parameter added, which the returned borrow can come from
  def LeakTOk : Type := Π(n : Nat) (x : &Nat). &Nat

  -- Every function of type `Π(x : &Nat). &Nat` returns a borrow into `*x`, so writing
  -- different numbers through its result leaves different numbers in `*x`. True, and since D186
  -- not provable: `e`, formed at `Inj`'s own check, compares `x`'s cell, which holds `g`'s fill
  -- around what is written through `r`, `Eq(Nat, F(0), F(1))`; `L`'s parameter type at `r` is
  -- observed detached from `Inj`'s frame and compares `r`'s own cell, `Eq(Nat, 0, 1)`, which is
  -- `False`. Passing `e` there needs `g`'s backward function `F` to be injective, which nothing
  -- in Ochr proves; before D186 the observation at `L`'s call followed `r`'s loan into `Inj`'s
  -- frame, to `x`'s cell, and got `e`'s type back. The same for `QOk`, `QFOk` and `BoomOk` below.
  def L (x : &Nat) (e : Id(Unit, *x := 0, *x := 1)) : False := e

  reject def Inj (g : Π(x : &Nat). &Nat) (x : &Nat) (e : Id(Unit, let r = g(x); *r := 0, let r = g(x); *r := 1)) :
      False := (
    let r = g(x);
    L(r, e)
  )

  -- ## What goes wrong without these rules
  -- Without D44 a function type could return a borrow that comes from nowhere. Closing off
  -- `g(5)` would give a borrow whose hole is in no place at all; before D186 an `Id` about
  -- writes through it observed no owner and was trivially true, so `Q` refuted
  -- `Π(n : Nat). &Nat`, which Rust inhabits with `Box::leak`, and given such a function as an
  -- opaque `leak`, `Boom` was a closed proof of `Empty`. Since D186 a borrow with no site is
  -- observed at a cell of its own, so that `Id` is `Eq(Nat, 0, 1)`, `False`; D44 stays as the
  -- language's rule (no `'static` borrows).
  def M (n : Nat) : Type := (
    match n {
      Z => Unit,
      S _ => Empty,
    }
  )

  def P (x : &Nat) (e : Id(Unit, *x := 0, *x := 1)) : Empty := J(Nat, 0, 1, M, e, ())
  reject def Q (g : Π(n : Nat). &Nat) : Empty := P(g(5), refl)
  -- twin of Q: `g` takes a borrow, and the hypothesis is the `Id` about writes through its result, not `refl`
  reject def QOk (g : Π(x : &Nat). &Nat) (x : &Nat) (e : Id(Unit, let r = g(x); *r := 0, let r = g(x); *r := 1)) : Empty := (
    let r = g(x);
    P(r, e)
  )
  reject def Boom (leak : Π(n : Nat). &Nat) : Empty := Q(leak)
  -- twin of Boom: `leak` takes a borrow, so it is a borrow into `*x` and the contradiction needs the `Id` hypothesis
  reject def BoomOk (leak : Π(x : &Nat). &Nat) (x : &Nat) (e : Id(Unit, let r = leak(x); *r := 0, let r = leak(x); *r := 1)) : Empty :=
    QOk(leak, x, e)
  -- the same with the library's `False`
  def PF (x : &Nat) (e : Id(Unit, *x := 0, *x := 1)) : False := e
  reject def QF (g : Π(n : Nat). &Nat) : False := PF(g(5), refl)
  -- twin of QF: `g` takes a borrow, and the hypothesis is the `Id` about writes through its result, not `refl`
  reject def QFOk (g : Π(x : &Nat). &Nat) (x : &Nat) (e : Id(Unit, let r = g(x); *r := 0, let r = g(x); *r := 1)) : False := (
    let r = g(x);
    PF(r, e)
  )

  -- Matching on a place ends every borrow whose hole is inside the sealed program the
  -- place holds (D29). Here `*x` holds `TailM`'s sealed program, with the hole of `t` inside
  -- it, so `match *x` ends `t`, as the concrete run does when `*x` is `Z`. Without that
  --, `Bad` is accepted, and `Main(0)` writes through an ended
  -- borrow when run.
  reject def Bad (x : &Nat) : Unit := (
    let t = TailM(&*x);
    match *x {
      Z => (
        *t := S(Z);
        let h : Id(Nat, clone(*x), Z) = refl;
        ()
      ),
      S _ => (),
    }
  )

  -- twin of Bad: `t` is not written through after `match *x` has ended it
  def BadOk (x : &Nat) : Unit := (
    let t = TailM(&*x);
    match *x {
      Z => (
        let h : Id(Nat, clone(*x), Z) = refl;
        ()
      ),
      S _ => (),
    }
  )

  reject def Main (n : Nat) : Nat := (
    let c = n;
    Bad(&c);
    c
  )

  -- twin of Main: calls `BadOk`
  def MainOk (n : Nat) : Nat := (
    let c = n;
    BadOk(&c);
    c
  )

  reject def Main0 : Nat := Main(0)
}


/-! ## Moving a borrow down: reborrow and replace (D67)

`x := &(*x).f` moves the cursor `x` down into what it borrows. Before an assignment to `x`,
[Access] ends only the loans in the part of `content(x)` that `x` owns. The new borrow's loan
sits *behind* the borrow `x` held, so it survives: [Drop] of the old borrow carries it back to
its owner, where it stays live. Rust allows the same, since a reborrow of `*x` lives as long
as the reference `x` held, not the variable `x`. Reads, moves and borrows of `x` still end every
loan inside, so a borrow passed to a call carries no live loan ([Close]'s precondition). -/

ochr Reborrows uses WordType, Lists, Fixtures {
  -- meta-order's `Trav`: step down one `S`, then write there
  def Trav (x : &Nat) : Unit := (
    match *x {
      Z => (),
      S p => (
        x := &p;
        *x := 0
      ),
    }
  )
  def TravRun : Id(Nat, let a = 5; Trav(&a); a, 1) := refl
  reject def TravRunWrong : Id(Nat, let a = 5; Trav(&a); a, 0) := refl

  -- a list cursor walks to the last node and writes there
  def WriteLast (x : &List(Word)) (v : Word) : Unit by x := (
    match *x {
      Nil => (),
      Cons(h, t) => match t {
        Nil => h := v,
        Cons(h2, t2) => (
          x := &t;
          WriteLast(x, v)
        ),
      },
    }
  )
  def WriteLastRun : Id(List(Word), 
      let l = Cons(Zero, Cons(Succ(Zero), Cons(Succ(Succ(Zero)), Nil)));
      WriteLast(&l, Zero);
      l, Cons(Zero, Cons(Succ(Zero), Cons(Zero, Nil)))) := refl

  -- Rust allows this: `y` reborrows behind `x`'s borrow, and `x` is then pointed elsewhere
  def ReplaceKeep (x : &Nat) (other : &Nat) : Unit := (
    match *x {
      Z => (),
      S p => (
        let y = &p;
        x := other;
        *y := 0
      ),
    }
  )
  def ReplaceKeepRun : Id(Nat × Nat, let a = 3; let b = 7; ReplaceKeep(&a, &b); (a, b), (1, 7)) := refl

  -- a neutral behind the held borrow travels back with it: which of `*x` and `*b` the cursor
  -- ends up at is not known at an abstract `n`
  def PickMove (n : Nat) (x : &Nat) (b : &Nat) : Unit := (
    x := Pick(n, &*x, &*b);
    *x := 0
  )
  def PickMoveRun0 : Id(Nat × Nat, let a = 3; let c = 7; PickMove(0, &a, &c); (a, c), (0, 7)) := refl
  def PickMoveRun1 : Id(Nat × Nat, let a = 3; let c = 7; PickMove(1, &a, &c); (a, c), (3, 0)) := refl

  -- still rejected: `x` used after it was moved
  reject def UseMoved (x : &Nat) : Unit := (
    match *x {
      Z => (),
      S p => (
        x := &p;
        let z = x;
        *x := 0
      ),
    }
  )
  -- still rejected: `x` passed to a call while a reborrow behind it is still wanted (reading
  -- `x` ends every loan inside it, conservatively)
  def Nop (x : &Nat) : Unit := ()
  reject def PassWhileReborrowed (x : &Nat) : Unit := (
    match *x {
      Z => (),
      S p => (
        let y = &p;
        Nop(x);
        *y := 0
      ),
    }
  )

  -- twin of PassWhileReborrowed: `x` is not passed to a call while `y` is still wanted
  def PassWhileReborrowedOk (x : &Nat) : Unit := (
    match *x {
      Z => (),
      S p => (
        let y = &p;
        *y := 0
      ),
    }
  )
}

#guard (run "Reborrows" Reborrows).rejectedWith [
  ("TravRunWrong", "the body of TravRunWrong has type ⊤, but the goal is False"),
  ("UseMoved", "no such place *x: its path does not exist in ⊥"),
  ("PassWhileReborrowed", "no such place *y: its path does not exist in ⊥")]

/-! ## Borrow ends are static

When a borrow ends is decided as Rust decides it, from the program and the declared types, never
from where a run leaves it pointing, so a definition's generic call and every closed call of it
have the same borrows live at every point. A call that returns a borrow lends it every place its
borrow arguments lend, whether the call runs or closes off (rule 1: `Fixtures`' `Pick(Z, &a, &b)`
lends `a` and `b`, as Rust's `fn pick<'a>(n, x: &'a mut T, y: &'a mut T) -> &'a mut T` does). A
match that is not in tail position ends and lends as the stuck block it closes off as on an
unknown scrutinee, whichever arm runs (rule 2), and so does `J`'s transported term; since D183 such
a match is that block's call on every path, so rule 2 is `J`'s alone. Before this,
the generic call ended a borrow wherever a stuck call's hole or a stuck block's capture said it
might, and a closed call only where its run said it did, so an accepted definition could fail
when called: `EI`, `EJ`, `EIB`, `EJB`, `EJJ` and `GJI` below were accepted and their closed calls
rejected. -/

ochr StaticEnds uses Nats, Fixtures {
  def PickP (n : Nat) (x : &(Nat × Nat)) (y : &(Nat × Nat)) : &(Nat × Nat) := (
    match n { Z => x, S _ => y }
  )
  def MN (z : Nat) : Type := Nat

  -- A stuck call's hole: at an unknown `n`, reading `a` ends `r`, so the `Id`'s side ends
  -- nothing; at `n = 1` it ends `r` too, as `a` is lent to it whatever `n` is
  def EI (n : Nat) (a : Nat) (b : Nat) : Unit := (
    let r = Pick(n, &a, &b);
    let a1 = a;
    let T = Id(Unit, (let z = clone(b); ()), ());
    ()
  )
  -- ... and the join of a match on a known constructor drops nothing through the dead `r`
  -- (its arm `Z` does not run), at an unknown `n` and at every `n`. Since D183 every arm of a match
  -- not in tail position is checked, as at an unknown `k`: the arm `Z` uses the dead `r` (as Rust
  -- refuses), and `EJ`, `EJ2`, `EJB`, `EJJ` are rejected; their closed calls are gone
  reject def EJ (n : Nat) (a : Nat × Nat) (b : Nat × Nat) : Nat × Nat := (
    let r = PickP(n, &a, &b);
    let a1 = a;
    let k = S(Z);
    match k { Z => (let z = (*r).0; Z), S m => Z };
    let bb = b;
    bb
  )
  -- the arm that runs ends the borrow (reading `a`), before the join drops through it
  reject def EJ2 (n : Nat) (a : Nat × Nat) (b : Nat × Nat) : Nat × Nat := (
    let r = PickP(n, &a, &b);
    let k = S(Z);
    match k { Z => (let z = (*r).0; Z), S m => (let a2 = clone(a); Z) };
    let bb = b;
    bb
  )
  -- A stuck block's captures: the block over `k` reads `a`, ending `r`; the arm that runs at
  -- `k = 1` does not read it, but the match ends what the block would
  def EIB (k : Nat) (a : Nat) : Unit := (
    let r = &a;
    match k { Z => (let z = clone(a); ()), S _ => () };
    let T = Id(Unit, (let z = clone(a); ()), ());
    ()
  )
  reject def EJB (k : Nat) (a : Nat × Nat) : Nat × Nat := (
    let r = &a;
    match k { Z => (let z = clone(a); ()), S _ => () };
    let m = S(Z);
    match m { Z => (let z = (*r).0; Z), S _ => Z };
    let aa = a;
    aa
  )
  -- The same through `J`: at an unknown `m` the `J` closes off as a block that reads `a`; at
  -- `m = 0` it is its transported term, which ends what the block would
  def GJI (m : Nat) (k : Nat) (h : Eq(Nat, m, Z)) (a : Nat) : Unit := (
    let r = &a;
    let v = J(Nat, m, Z, MN, h, (match k { Z => (let z = clone(a); Z), S _ => Z }));
    let T = Id(Unit, (let z = clone(a); ()), ());
    ()
  )
  reject def EJJ (m : Nat) (h : Eq(Nat, m, Z)) (k : Nat) (a : Nat × Nat) : Nat × Nat := (
    let r = &a;
    let v = J(Nat, m, Z, MN, h, (match k { Z => (let z = clone(a); Z), S _ => Z }));
    let j = S(Z);
    match j { Z => (let z = (*r).0; Z), S _ => Z };
    let aa = a;
    aa
  )
  -- A computed call lends every place its borrow arguments lend: `Pick(Z, &a, &b)` points
  -- into `a`, and reading `b` ends it, as in Rust
  reject def PickZ (a : Nat) (b : Nat) : Unit := (
    let r = Pick(Z, &a, &b);
    let z = clone(b);
    *r := 5;
    ()
  )
  -- twin of PickZ: `b` is read after the write through `r`
  def PickZOk (a : Nat) (b : Nat) : Unit := (
    let r = Pick(Z, &a, &b);
    *r := 5;
    let z = clone(b);
    ()
  )
  -- A stuck block's by-move capture of `a.0` reaches `a`'s content, which holds `r`'s hole,
  -- by ending `r`, as the arm that moves it does. Before, it generalised the content and lost
  -- the hole: `G1` was accepted and `G1(0, 1, (1, 2), (3, 4))` rejected
  reject def G1 (n : Nat) (k : Nat) (a : Nat × Nat) (b : Nat × Nat) : Unit := (
    let r = PickP(n, &a, &b);
    match k { Z => (let z = a.0; ()), S _ => () };
    *r := (Z, Z);
    ()
  )
  -- twin of G1: the write through `r` comes before the match
  def G1Ok (n : Nat) (k : Nat) (a : Nat × Nat) (b : Nat × Nat) : Unit := (
    let r = PickP(n, &a, &b);
    *r := (Z, Z);
    match k { Z => (let z = a.0; ()), S _ => () };
    ()
  )
  -- A match in tail position is split at the generic call, not closed off, so the arm that
  -- runs uses `r` though the other ends it (Rust accepts this too)
  def G4 (k : Nat) (a : Nat) : Unit := (
    let r = &a;
    match k { Z => (a := 1; ()), S _ => (*r := 2; ()) }
  )
  -- not in tail position, the match ends what its block would: `a`'s borrower `r`
  reject def G5 (k : Nat) (a : Nat) : Unit := (
    let r = &a;
    match k { Z => (a := 1; ()), S _ => (*r := 2; ()) };
    ()
  )
  -- A match that returns a borrow lends it what its block's result would be: `a` and `b`
  reject def G3 (k : Nat) (a : Nat) (b : Nat) : Unit := (
    let r = match k { Z => &a, S _ => &b };
    let z = clone(a);
    *r := 5;
    ()
  )
  -- twin of G3: neither lender is read before the write
  def G3Ok (k : Nat) (a : Nat) (b : Nat) : Unit := (
    let r = match k { Z => &a, S _ => &b };
    *r := 5;
    let z = clone(a);
    ()
  )
  -- A stuck block accesses all its captures before it takes any, as a direct run's entry does:
  -- here `c`'s access ends `b`, through which arm `S` reads. Taking the read of `*b` first would
  -- let the block's arm read a copy that the direct run at `k = 1`, which reads `*b` after the
  -- entry, cannot (on main, without the entry, both were accepted; Rust accepts `EK`, its arms
  -- being separate paths)
  reject def EK (k : Nat) (a : Nat) : Unit := (
    let b = &a;
    let c = 5;
    b := &c;
    match k { Z => (c := 1; ()), S _ => (let z = clone(*b); ()) };
    ()
  )
  -- ... at a known constructor too
  reject def G3K (a : Nat) (b : Nat) : Unit := (
    let k = S(Z);
    let r = match k { Z => &a, S _ => &b };
    let z = clone(a);
    *r := 5;
    ()
  )
}

-- Closed calls of the definitions above: each is accepted, as its definition is
ochr StaticEndsRuns uses Nats, Fixtures, StaticEnds {
  def EIRun : Unit := EI(1, 2, 3)
  def EIRun0 : Unit := EI(0, 2, 3)
  def EIBRun : Unit := EIB(1, 0)
  def GJIRun : Unit := GJI(0, 1, refl, 5)
  def G1OkRun : Unit := G1Ok(0, 1, (1, 2), (3, 4))
  -- the closed call of the rejected G1 (accepted on main, where G1 was, and rejected there by
  -- its run: the fault)
  reject def G1Run : Unit := G1(0, 1, (1, 2), (3, 4))
  def G4Run : Unit := G4(1, 0)
  def G4Run0 : Unit := G4(0, 0)
  def G3OkRun : Unit := G3Ok(1, 0, 0)
}

#guard (run "StaticEndsRuns" StaticEndsRuns).rejectedWith [("G1Run", "unknown constant G1")]

#guard (run "StaticEnds" StaticEnds).rejectedWith [
  ("PickZ", "no such place *r: its path does not exist in ⊥"),
  ("G1", "no such place *r: its path does not exist in ⊥"),
  ("G5", "no such place *r: its path does not exist in ⊥"),
  ("G3", "no such place *r: its path does not exist in ⊥"),
  ("G3K", "no such place *r: its path does not exist in ⊥"),
  ("EK", "no such place *b: its path does not exist in ⊥"),
  ("EJ", "[Read] r was moved out or its borrow ended (reading ⊥)"),
  ("EJ2", "no such place *r: its path does not exist in ⊥"),
  ("EJB", "[Read] r was moved out or its borrow ended (reading ⊥)"),
  ("EJJ", "[Read] r was moved out or its borrow ended (reading ⊥)")]

/-! ## A stuck block's arms are checked after its entry (D91)

A stuck block computes its captures from syntax and declared types, accesses them all, and only
then checks its arms, from the state a direct run's arm starts from (D90's entry). Before D91 it
checked its arms first, in a state where the borrows its entry would end were still live, so the
generic call was stricter inside an arm than every instance: `IA`, `JA` and `IAPick` were
rejected by [Id-typestate]'s no-ending clause (the `Id`'s side ends `r`), while at each instance
the entry had already ended `r`. -/

ochr BlockEntry uses Nats, Fixtures, StaticEnds {
  -- an `Id` side in an arm reads `a`, whose borrower `r` the block's entry has ended
  def IA (k : Nat) (a : Nat) : Unit := (
    let r = &a;
    match k { Z => (let T = Id(Unit, (let z = clone(a); ()), ()); ()), S _ => () };
    ()
  )
  -- twin of IA: `r` is used after the match, which the entry has ended
  reject def IAUse (k : Nat) (a : Nat) : Unit := (
    let r = &a;
    match k { Z => (let T = Id(Unit, (let z = clone(a); ()), ()); ()), S _ => () };
    *r := 1;
    ()
  )
  -- the `J` form: [T-J-stuck]'s block
  def JA (m : Nat) (h : Eq(Nat, m, Z)) (a : Nat) : Nat := (
    let r = &a;
    J(Nat, m, Z, MN, h, (let T = Id(Unit, (let z = clone(a); ()), ()); Z))
  )
  -- an arm that uses a borrow the entry ends is rejected, now inside the arm
  reject def ArmUsesEnded (k : Nat) (a : Nat) : Unit := (
    let r = &a;
    match k { Z => (a := 1; ()), S _ => (*r := 2; ()) };
    ()
  )
  -- through a returned borrow: the entry reads `b`, a place lent to `r`
  def IAPick (n : Nat) (k : Nat) (a : Nat) (b : Nat) : Unit := (
    let r = Pick(n, &a, &b);
    match k { Z => (let T = Id(Unit, (let z = clone(b); ()), ()); ()), S _ => () };
    ()
  )
  -- the entry η-refines the scrutinee itself (its one arm moves a field of it), and the arm is
  -- checked at that refinement
  def EtaScrut (x : Nat × Nat) : Nat := (let v = match x { Mk(a, b) => a, }; v)
  def EtaScrut2 (x : Nat × Nat) : Nat × Nat := (let v = match x { Mk(a, b) => (b, a), }; v)
}

-- Closed calls: each is accepted, as its definition is
ochr BlockEntryRuns uses Nats, Fixtures, StaticEnds, BlockEntry {
  def IARun : Unit := IA(0, 5)
  def IARun1 : Unit := IA(1, 5)
  def JARun : Nat := JA(0, refl, 5)
  def IAPickRun : Unit := IAPick(1, 0, 2, 3)
  def EtaScrutRun : Id(Nat, EtaScrut((1, 2)), 1) := refl
  def EtaScrut2Run : Id(Nat × Nat, EtaScrut2((1, 2)), (2, 1)) := refl
}

#guard (run "BlockEntry" BlockEntry).rejectedWith [
  ("IAUse", "no such place *r: its path does not exist in ⊥"),
  ("ArmUsesEnded", "no such place *r: its path does not exist in ⊥")]

/-! ## The join's mark never wraps a borrow (D180), reversed by D183

D180: a match not in tail position whose result is a borrow lent it, when it ran on a known
constructor, the places the stuck block it would close off as takes by `&` (rule 2); an arm that no
run took could say `&q` of a borrow variable `q`, and D180 marked through `q`'s borrow instead of
around it. D183 makes such a match its block's call on every path, every arm checked: the dead arm
`&q` is refused by D48 where it is checked, as at an unknown scrutinee (`U1`), so the rows that say
`&q` (`F5`, `G1d`, `G3d`, `G4d`, `G5k`, `P2`, `H4n`, `H5`, `F1`, accepted by D180) are rejected again,
and so are the rejected ones, now for `&q` (`F5z`, `H4`, `H5z`, `H1`, `H2`, `E1`); their closed calls
are gone. Each `…c` twin, the dead arm written `&*q`, keeps its verdict: the result is lent what
the block's call lends it (rule 1). -/

ochr JoinMarks uses Nats {
  def Pass (x : &Nat) : Nat := clone(*x)
  def Keep (x : &Nat) : &Nat := x
  -- an internal error became acceptance: `q`'s scope ends while the result lives (the [Drop] assertion)
  reject def F5 (m : Nat) : Nat := (let z = 0; let y = 0; let r = (let q = &z; let n = 0; let s = match n { Z => &y, S _ => &q }; s); clone(*r))
  def F5c (m : Nat) : Nat := (let z = 0; let y = 0; let r = (let q = &z; let n = 0; let s = match n { Z => &y, S _ => &*q }; s); clone(*r))
  -- ... the taken arm a borrow of `*q`; a pair of borrow variables; nested matches; the match as a call's
  -- argument; `q` a parameter (`P2`)
  reject def G1d (m : Nat) : Nat := (let z = 0; let r = (let q = &z; let n = 0; let s = match n { Z => &*q, S _ => &q }; s); clone(*r))
  def G1dc (m : Nat) : Nat := (let z = 0; let r = (let q = &z; let n = 0; let s = match n { Z => &*q, S _ => &*q }; s); clone(*r))
  reject def G3d (m : Nat) : Nat := (let z = 0; let w = 0; let y = 0; let r = (let q = &z; let q2 = &w; let n = 0; let s = match n { Z => &y, S _ => match m { Z => &q, S _ => &q2 } }; s); clone(*r))
  def G3dc (m : Nat) : Nat := (let z = 0; let w = 0; let y = 0; let r = (let q = &z; let q2 = &w; let n = 0; let s = match n { Z => &y, S _ => match m { Z => &*q, S _ => &*q2 } }; s); clone(*r))
  reject def G4d (m : Nat) : Nat := (let z = 0; let y = 0; let r = (let q = &z; let n = 0; let k = 0; let s = match n { Z => match k { Z => &y, S _ => &q }, S _ => &q }; s); clone(*r))
  def G4dc (m : Nat) : Nat := (let z = 0; let y = 0; let r = (let q = &z; let n = 0; let k = 0; let s = match n { Z => match k { Z => &y, S _ => &*q }, S _ => &*q }; s); clone(*r))
  reject def G5k (m : Nat) : Nat := (let z = 0; let y = 0; let r = (let q = &z; let n = 0; let s = Keep(match n { Z => &y, S _ => &q }); s); clone(*r))
  def G5kc (m : Nat) : Nat := (let z = 0; let y = 0; let r = (let q = &z; let n = 0; let s = Keep(match n { Z => &y, S _ => &*q }); s); clone(*r))
  reject def P2 (q : &Nat) (y : &Nat) : &Nat := (let n = 0; let r = match n { Z => y, S _ => &q }; r)
  def P2c (q : &Nat) (y : &Nat) : &Nat := (let n = 0; let r = match n { Z => y, S _ => &*q }; r)
  -- ... `q`'s lender read, the result unused (D175's assertion: `q`'s borrow was hidden under the mark)
  reject def H4n (m : Nat) : Nat := (let z = 0; let q = &z; let y = 0; let n = 0; let r = match n { Z => &y, S _ => &q }; let a = clone(z); 0)
  def H4nc (m : Nat) : Nat := (let z = 0; let q = &z; let y = 0; let n = 0; let r = match n { Z => &y, S _ => &*q }; let a = clone(z); 0)
  -- an internal error became the user's rejection: what `q` points to is lent to the result, so reading
  -- it ends the result, after `q`'s scope and before
  reject def F5z (m : Nat) : Nat := (let z = 0; let y = 0; let r = (let q = &z; let n = 0; let s = match n { Z => &y, S _ => &q }; s); let a = clone(z); clone(*r))
  reject def F5zc (m : Nat) : Nat := (let z = 0; let y = 0; let r = (let q = &z; let n = 0; let s = match n { Z => &y, S _ => &*q }; s); let a = clone(z); clone(*r))
  reject def H4 (m : Nat) : Nat := (let z = 0; let q = &z; let y = 0; let n = 0; let r = match n { Z => &y, S _ => &q }; let a = clone(z); clone(*r))
  reject def H4c (m : Nat) : Nat := (let z = 0; let q = &z; let y = 0; let n = 0; let r = match n { Z => &y, S _ => &*q }; let a = clone(z); clone(*r))
  -- a rejection became acceptance: re-pointing `q` hands what it pointed to back, still lent to the
  -- result (D67), which lives on; reading that place afterwards ends the result, as before
  reject def H5 (m : Nat) : Nat := (let z = 0; let w = 0; let q = &z; let y = 0; let n = 0; let r = match n { Z => &y, S _ => &q }; q := &w; clone(*r))
  def H5c (m : Nat) : Nat := (let z = 0; let w = 0; let q = &z; let y = 0; let n = 0; let r = match n { Z => &y, S _ => &*q }; q := &w; clone(*r))
  reject def H5z (m : Nat) : Nat := (let z = 0; let w = 0; let q = &z; let y = 0; let n = 0; let r = match n { Z => &y, S _ => &q }; q := &w; let a = clone(z); clone(*r))
  reject def H5zc (m : Nat) : Nat := (let z = 0; let w = 0; let q = &z; let y = 0; let n = 0; let r = match n { Z => &y, S _ => &*q }; q := &w; let a = clone(z); clone(*r))
  -- as before: `q` read whole, or its pointee read, ends the result; the entry ends a reborrow of `*q`
  reject def F1 (m : Nat) : Nat := (let z = 0; let q = &z; let y = 0; let n = 0; let r = match n { Z => &y, S _ => &q }; clone(*r))
  def F1c (m : Nat) : Nat := (let z = 0; let q = &z; let y = 0; let n = 0; let r = match n { Z => &y, S _ => &*q }; clone(*r))
  reject def H1 (m : Nat) : Nat := (let z = 0; let q = &z; let y = 0; let n = 0; let r = match n { Z => &y, S _ => &q }; let q3 = q; clone(*r))
  reject def H1c (m : Nat) : Nat := (let z = 0; let q = &z; let y = 0; let n = 0; let r = match n { Z => &y, S _ => &*q }; let q3 = q; clone(*r))
  reject def H2 (m : Nat) : Nat := (let z = 0; let q = &z; let y = 0; let n = 0; let r = match n { Z => &y, S _ => &q }; let a = clone(*q); clone(*r))
  reject def H2c (m : Nat) : Nat := (let z = 0; let q = &z; let y = 0; let n = 0; let r = match n { Z => &y, S _ => &*q }; let a = clone(*q); clone(*r))
  reject def E1 (m : Nat) : Nat := (let z = 0; let q = &z; let s = &*q; let y = 0; let n = 0; let r = match n { Z => &y, S _ => &q }; clone(*s))
  reject def E1c (m : Nat) : Nat := (let z = 0; let q = &z; let s = &*q; let y = 0; let n = 0; let r = match n { Z => &y, S _ => &*q }; clone(*s))
  -- ... an arm a run takes, or an unknown scrutinee, refuses `&q` (D48)
  reject def U1 (m : Nat) : Nat := (let z = 0; let q = &z; let y = 0; let r = match m { Z => &y, S _ => &q }; 0)
  reject def U2 (m : Nat) : Nat := (let z = 0; let q = &z; let y = 0; let n = 1; let r = match n { Z => &y, S _ => &q }; 0)
  def U1c (m : Nat) : Nat := (let z = 0; let q = &z; let y = 0; let r = match m { Z => &y, S _ => &*q }; 0)
  -- closed calls agree
}

#guard (run "JoinMarks" JoinMarks).rejectedWith [
  ("F5z", "&q: a borrow of a borrow-typed place"),
  ("F5zc", "no such place *r: its path does not exist in ⊥"),
  ("H4", "&q: a borrow of a borrow-typed place"),
  ("H4c", "no such place *r: its path does not exist in ⊥"),
  ("H5z", "&q: a borrow of a borrow-typed place"),
  ("H5zc", "no such place *r: its path does not exist in ⊥"),
  ("H1", "&q: a borrow of a borrow-typed place"),
  ("H1c", "no such place *r: its path does not exist in ⊥"),
  ("H2", "&q: a borrow of a borrow-typed place"),
  ("H2c", "no such place *r: its path does not exist in ⊥"),
  ("E1", "&q: a borrow of a borrow-typed place"),
  ("E1c", "no such place *s: its path does not exist in ⊥"),
  ("U1", "&q: a borrow of a borrow-typed place"),
  ("U2", "&q: a borrow of a borrow-typed place"),
  ("F5", "&q: a borrow of a borrow-typed place"),
  ("G1d", "&q: a borrow of a borrow-typed place"),
  ("G3d", "&q: a borrow of a borrow-typed place"),
  ("G4d", "&q: a borrow of a borrow-typed place"),
  ("G5k", "&q: a borrow of a borrow-typed place"),
  ("P2", "&q: a borrow of a borrow-typed place"),
  ("H4n", "&q: a borrow of a borrow-typed place"),
  ("H5", "&q: a borrow of a borrow-typed place"),
  ("F1", "&q: a borrow of a borrow-typed place")]

/-! ## A match not in tail position is its block's call on every path (D183)

On a known constructor as on an unknown one, such a match is the call of the block it closes off as
(`closeBlock`): the call runs on a known constructor and closes off on an unknown one, and in a
type-checking run every arm is checked first, each with the scrutinee forgotten in its world. So each
program `…K` below (the scrutinee known) has the verdict of its twin `…U` (the same program with the
scrutinee a parameter). Before D183, `EkK`, `RecBadK` and `DeadK` were accepted while their twins were
rejected: an arm that no run took was not checked, and the arm that ran ended and lent only what it
touched, through a rule that mimicked the block (static ends, rule 2). One pair still differs, in the
strict direction: `TrapK`'s dead arm refutes itself through a hypothesis about the known value (`h`'s
type, read while `n` was known, is `True`), which the arm, checked with only `n`'s place forgotten,
cannot do; `TrapU` can. A match in tail position keeps "an arm no run takes is not checked" for this
reason (its goal and hypotheses read the known value). -/

ochr KnownBlocks uses Nats, Fixtures {
  def Pass (x : &Nat) : Nat := clone(*x)
  def Keep (x : &Nat) : &Nat := x
  inductive Tri := TA | TB(n : Nat) | TC
  -- moves: the block takes `a` and `b` by move (the join's places); reading `a` after is refused
  def MvK (a : Nat) (b : Nat) : Nat := (let k = 0; let r = match k { Z => a, S _ => b }; r)
  def MvU (k : Nat) (a : Nat) (b : Nat) : Nat := (let r = match k { Z => a, S _ => b }; r)
  reject def MvAK (a : Nat) (b : Nat) : Nat := (let k = 0; let r = match k { Z => a, S _ => b }; a)
  reject def MvAU (k : Nat) (a : Nat) (b : Nat) : Nat := (let r = match k { Z => a, S _ => b }; a)
  -- a borrow returned: lent `a` and `b` (rule 1, the block's call); reading `b` while it lives ends it
  def BrK (u : Unit) : Nat := (let a = 0; let b = 0; let k = 0; let r = match k { Z => &a, S _ => &b }; *r := 1; a)
  def BrU (k : Nat) : Nat := (let a = 0; let b = 0; let r = match k { Z => &a, S _ => &b }; *r := 1; a)
  reject def BrLiveK (u : Unit) : Nat := (let a = 0; let b = 0; let k = 0; let r = match k { Z => &a, S _ => &b }; let c = clone(b); clone(*r))
  reject def BrLiveU (k : Nat) : Nat := (let a = 0; let b = 0; let r = match k { Z => &a, S _ => &b }; let c = clone(b); clone(*r))
  -- a declared inductive with a field
  def TrK (u : Unit) : Nat := (let a = 0; let t = TB(5); let r = match t { TA => &a, TB(m) => &a, TC => &a }; *r := 2; a)
  def TrU (t : Tri) : Nat := (let a = 0; let r = match t { TA => &a, TB(m) => &a, TC => &a }; *r := 2; a)
  -- assignments in every arm, the place read after
  def AsK (u : Unit) : Nat := (let a = 0; let k = 1; match k { Z => a := 1, S _ => a := 2 }; a)
  def AsU (k : Nat) : Nat := (let a = 0; match k { Z => a := 1, S _ => a := 2 }; a)
  -- D90's gap EK, now on both: the block's entry reads `c` (arm `S`), ending `x`, which arm `Z` uses
  reject def EkK (u : Unit) : Unit := (let c = 0; let x = &c; let k = 1; match k { Z => (*x := 1; ()), S _ => (let d = clone(c); ()) }; ())
  reject def EkU (k : Nat) : Unit := (let c = 0; let x = &c; match k { Z => (*x := 1; ()), S _ => (let d = clone(c); ()) }; ())
  -- nested; inside a call's argument; inside a closure; under `J`
  def NeK (u : Unit) : Nat := (let a = 0; let b = 0; let k = 0; let j = 1; let r = match k { Z => match j { Z => &a, S _ => &b }, S _ => &b }; *r := 3; clone(b))
  def NeU (k : Nat) (j : Nat) : Nat := (let a = 0; let b = 0; let r = match k { Z => match j { Z => &a, S _ => &b }, S _ => &b }; *r := 3; clone(b))
  def ArK (u : Unit) : Nat := (let a = 0; let b = 0; let k = 0; Pass(match k { Z => &a, S _ => &b }))
  def ArU (k : Nat) : Nat := (let a = 0; let b = 0; Pass(match k { Z => &a, S _ => &b }))
  reject def ArLiveK (u : Unit) : Nat := (let a = 0; let b = 0; let k = 0; let r = Keep(match k { Z => &a, S _ => &b }); let c = clone(a); clone(*r))
  reject def ArLiveU (k : Nat) : Nat := (let a = 0; let b = 0; let r = Keep(match k { Z => &a, S _ => &b }); let c = clone(a); clone(*r))
  def ClK (u : Unit) : Nat := (let f = (λ(v : Unit) : Nat => (let k = 0; let r = match k { Z => 1, S _ => 2 }; r)); f(()))
  def ClU (u : Unit) : Nat := (let f = (λ(k : Nat) : Nat => (let r = match k { Z => 1, S _ => 2 }; r)); f(0))
  def JjK (n : Nat) (h : Eq(Nat, n, n)) : Nat := J(Nat, n, n, (λ(z : Nat) : Type => Nat), h, (let a = 0; let k = 0; let r = match k { Z => &a, S _ => &a }; clone(*r)))
  def JjU (n : Nat) (k : Nat) (h : Eq(Nat, n, n)) : Nat := J(Nat, n, n, (λ(z : Nat) : Type => Nat), h, (let a = 0; let r = match k { Z => &a, S _ => &a }; clone(*r)))
  -- [Rec] through the block's call: every arm's recursive call is tested, the dead one's too
  def RecGoodK (n : Nat) : Nat by n := match n { Z => Z, S m => (let k = 0; let r = match k { Z => RecGoodK(clone(m)), S _ => RecGoodK(clone(m)) }; r) }
  def RecGoodU (n : Nat) (k : Nat) : Nat by n := match n { Z => Z, S m => (let r = match k { Z => RecGoodU(clone(m), Z), S _ => RecGoodU(clone(m), Z) }; r) }
  reject def RecBadK (n : Nat) : Nat by n := match n { Z => Z, S m => (let k = 0; let r = match k { Z => RecBadK(clone(m)), S _ => RecBadK(clone(n)) }; r) }
  reject def RecBadU (n : Nat) (k : Nat) : Nat by n := match n { Z => Z, S m => (let r = match k { Z => RecBadU(clone(m), Z), S _ => RecBadU(clone(n), Z) }; r) }
  -- a dead arm that is ill-typed
  reject def DeadK (u : Unit) : Nat := (let k = 0; let r = match k { Z => 1, S _ => &k }; 0)
  reject def DeadU (k : Nat) : Nat := (let r = match k { Z => 1, S _ => &k }; 0)
  -- the one pair that differs (the doc comment): the known value's hypothesis
  reject def TrapK (u : Unit) : Nat := (let n = 0; let h : Eq(Nat, n, 0) = refl; let x = match n { Z => 1, S _ => (let e : Nat = match h {}; e) }; x)
  def TrapU (n : Nat) (h : Eq(Nat, n, 0)) : Nat := (let x = match n { Z => 1, S _ => (let e : Nat = match h {}; e) }; x)
  -- closed calls: the block's call in a run that is not type-checking, its type its body's (the `Eq`
  -- reads it), its row its reading's (a borrow, lent as a call's)
  def BrURun : Eq(Nat, BrU(0), 1) := refl
  def ArURun : Eq(Nat, ArU(0), 0) := refl
  def TrURun : Eq(Nat, TrU(TB(1)), 2) := refl
  def RecGoodURun : Eq(Nat, RecGoodU(3, 0), 0) := refl
  def RecGoodKRun : Eq(Nat, RecGoodK(3), 0) := refl
  def ClKRun : Eq(Nat, ClK(()), 1) := refl
}

#guard (run "KnownBlocks" KnownBlocks).rejectedWith [
  ("MvAK", "[Read] a was moved out or its borrow ended (reading ⊥)"),
  ("MvAU", "[Read] a was moved out or its borrow ended (reading ⊥)"),
  ("BrLiveK", "no such place *r: its path does not exist in ⊥"),
  ("BrLiveU", "no such place *r: its path does not exist in ⊥"),
  ("EkK", "no such place *x: its path does not exist in ⊥"),
  ("EkU", "no such place *x: its path does not exist in ⊥"),
  ("ArLiveK", "no such place *r: its path does not exist in ⊥"),
  ("ArLiveU", "no such place *r: its path does not exist in ⊥"),
  ("RecBadK", "[Rec] at RecBadK(S(σ1)): the argument in the decreasing position is not a strict subterm"),
  ("RecBadU", "[Rec] at RecBadU(S(σ2), 0): the argument in the decreasing position is not a strict subterm"),
  ("DeadK", "the arms of a non-tail match have different types (Nat and &Nat)"),
  ("DeadU", "the arms of a non-tail match have different types (Nat and &Nat)"),
  ("TrapK", "a match with no arms on h : True, which has constructors")]

/-! ## A computing `J` is its block's call too (D184)

`J(A, a, b, P, h, t)` with convertible endpoints computes to `t`; with endpoints that are not, it
closes off as a block ([T-J-stuck]) whose body is the `J`. Since D184 a computing `J` is the call
of the block of its transported term `t`, with the stuck block's captures, entry and join, so each
`…K` below (endpoints `0` and `0`) has the verdict of its twin `…U` (an endpoint a parameter, the
`J` stuck at the definition's check, computing at its closed call). Before D184, `RiK` was accepted
while `RiU` was rejected: the computing `J` ran `t` in place, after an entry that mimicked the
block's (static ends, rule 2, which has no user left). -/

ochr KnownJ uses Nats, Fixtures {
  def MvK (a : Nat) : Nat := (let r = J(Nat, 0, 0, (λ(z : Nat) : Type => Nat), refl, a); r)
  def MvU (n : Nat) (h : Eq(Nat, n, 0)) (a : Nat) : Nat := (let r = J(Nat, n, 0, (λ(z : Nat) : Type => Nat), h, a); r)
  reject def MvAK (a : Nat) : Nat := (let r = J(Nat, 0, 0, (λ(z : Nat) : Type => Nat), refl, a); a)
  reject def MvAU (n : Nat) (h : Eq(Nat, n, 0)) (a : Nat) : Nat := (let r = J(Nat, n, 0, (λ(z : Nat) : Type => Nat), h, a); a)
  def AsK (u : Unit) : Nat := (let a = 0; J(Nat, 0, 0, (λ(z : Nat) : Type => Unit), refl, a := 1); a)
  def AsU (n : Nat) (h : Eq(Nat, n, 0)) : Nat := (let a = 0; J(Nat, n, 0, (λ(z : Nat) : Type => Unit), h, a := 1); a)
  -- the block's entry reads `c`, ending `x`
  reject def EnK (u : Unit) : Nat := (let c = 0; let x = &c; J(Nat, 0, 0, (λ(z : Nat) : Type => Unit), refl, (let d = clone(c); ())); *x := 1; c)
  reject def EnU (n : Nat) (h : Eq(Nat, n, 0)) : Nat := (let c = 0; let x = &c; J(Nat, n, 0, (λ(z : Nat) : Type => Unit), h, (let d = clone(c); ())); *x := 1; c)
  -- re-initialising a moved place in the transported term: the block takes `a` by `&` (D183's known limit)
  reject def RiK (a : Nat) : Nat := (let y = a; J(Nat, 0, 0, (λ(z : Nat) : Type => Unit), refl, a := 5); a)
  reject def RiU (n : Nat) (h : Eq(Nat, n, 0)) (a : Nat) : Nat := (let y = a; J(Nat, n, 0, (λ(z : Nat) : Type => Unit), h, a := 5); a)
  -- in tail position; inside a match's arm; [Rec] through the block's call
  def TlK (a : Nat) : Nat := J(Nat, 0, 0, (λ(z : Nat) : Type => Nat), refl, a)
  def TlU (n : Nat) (h : Eq(Nat, n, 0)) (a : Nat) : Nat := J(Nat, n, 0, (λ(z : Nat) : Type => Nat), h, a)
  def MaK (k : Nat) : Nat := (let a = 0; let r = match k { Z => J(Nat, 0, 0, (λ(z : Nat) : Type => Nat), refl, clone(a)), S _ => 1 }; r)
  def MaU (k : Nat) (n : Nat) (h : Eq(Nat, n, 0)) : Nat := (let a = 0; let r = match k { Z => J(Nat, n, 0, (λ(z : Nat) : Type => Nat), h, clone(a)), S _ => 1 }; r)
  def RecK (m : Nat) : Nat by m := match m { Z => Z, S p => J(Nat, 0, 0, (λ(z : Nat) : Type => Nat), refl, RecK(clone(p))) }
  def RecU (m : Nat) (n : Nat) (h : Eq(Nat, n, 0)) : Nat by m := match m { Z => Z, S p => J(Nat, n, 0, (λ(z : Nat) : Type => Nat), h, RecU(clone(p), n, h)) }
  -- closed calls of the stuck twins, which compute there
  def MvURun : Eq(Nat, MvU(0, refl, 3), 3) := refl
  def AsURun : Eq(Nat, AsU(0, refl), 1) := refl
  def TlURun : Eq(Nat, TlU(0, refl, 4), 4) := refl
  def MaURun : Eq(Nat, MaU(0, 0, refl), 0) := refl
  def RecURun : Eq(Nat, RecU(2, 0, refl), 0) := refl
}

#guard (run "KnownJ" KnownJ).rejectedWith [
  ("MvAK", "[Read] a was moved out or its borrow ended (reading ⊥)"),
  ("MvAU", "[Read] a was moved out or its borrow ended (reading ⊥)"),
  ("EnK", "no such place *x: its path does not exist in ⊥"),
  ("EnU", "no such place *x: its path does not exist in ⊥"),
  ("RiK", "[Borrow] a was moved out (borrowing ⊥)"),
  ("RiU", "[Borrow] a was moved out (borrowing ⊥)")]

/-! ## D188: tail position inside a block (lane checker39)

A block's call runs its body at tail, so a match at the tail of an arm runs IN PLACE with its join. Before D188 the
block's check checked the arm as a non-tail term, so that match was checked as a nested block of its own (every arm
checked, captures, a frame): it checked one construction and ran another (`T1`, rejected, against its inline twin `T2`,
accepted, both run the same way). Since D188 the arm is checked as the tail of the block's body (`checkTail` in the
block's frame, at the block's goal: its annotation, `J`'s `P(a)`, or none), the frame's return made at the end of each
path. `TailKin`: a match at an arm's tail on a scrutinee known at the check (its dead arm ill-typed, moving, returning
a borrow of a moved place: now not checked, as in a function body's tail), on an unknown, on the block's own scrutinee's
field (forgotten at its parameter, D183: split), an annotation refined by the inner split, absurd arms. `TailHints`: a
constructor taking its parameters from the block's goal. `TailGoal`: every way a WRONG goal could be read in a block's
frame (the enclosing function's, an enclosing block's, a closure's) and accept, through an annotated, an unannotated
(the goal as a hint), a known-scrutinee, a nested, a `J` and a closure's block, and through `rewrite` and `split` (which
read the goal) with their twins against the right goal; and after the block, the restore (the enclosing body's leaf
fits the block's goal, not the function's). -/
ochr TailKin uses Nats, Logic {
  def T1 (n : Nat) : Nat := (let k2 = 0; let a = match n { Z => match k2 { Z => 0, S _ => (let h : Eq(Nat, 0, 1) = refl; 7) }, S _ => 2 }; a)
  def T2 (n : Nat) : Nat := (let k2 = 0; match n { Z => match k2 { Z => 0, S _ => (let h : Eq(Nat, 0, 1) = refl; 7) }, S _ => 2 })
  -- the false statement in the LIVE inner arm: refused in both positions
  reject def T1F (n : Nat) : Nat := (let k2 = 0; let a = match n { Z => match k2 { Z => (let h : Eq(Nat, 0, 1) = refl; 0), S _ => 7 }, S _ => 2 }; a)
  reject def T2F (n : Nat) : Nat := (let k2 = 0; match n { Z => match k2 { Z => (let h : Eq(Nat, 0, 1) = refl; 0), S _ => 7 }, S _ => 2 })
  -- a dead inner arm that MOVES a captured place: the move is static (K1's join is syntax), so `x` is gone after
  reject def MvD (n : Nat) (x : Nat) : Nat := (let k2 = 0; let a = match n { Z => match k2 { Z => 0, S _ => (let y = x; y) }, S _ => 2 }; let z = x; a)
  def MvDOk (n : Nat) (x : Nat) : Nat := (let k2 = 0; let a = match n { Z => match k2 { Z => 0, S _ => (let y = x; y) }, S _ => 2 }; a)
  -- the live inner arm moves it: the same
  reject def MvL (n : Nat) (x : Nat) : Nat := (let k2 = 0; let a = match n { Z => match k2 { Z => (let y = x; y), S _ => 0 }, S _ => 2 }; let z = x; a)
  -- D87: the LIVE inner arm returns a borrow of a place another inner arm moves (dropped at the inner join)
  reject def D87L (n : Nat) (a : Nat) (y : &Nat) : Nat := (let k = 0; let r : &Nat = match n { Z => match k { Z => &a, S _ => (let q = a; y) }, S _ => y }; clone(*r))
  -- D87 at the OUTER block: an outer arm returns a borrow of a by-move parameter
  reject def D87O (n : Nat) (a : Nat) (y : &Nat) : Nat := (let k = 0; let r : &Nat = match n { Z => match k { Z => &a, S _ => y }, S _ => (let q = a; y) }; clone(*r))
  -- the same borrow in the DEAD inner arm (no run returns it)
  def D87D (n : Nat) (a : Nat) (y : &Nat) : Nat := (let k = 0; let r : &Nat = match n { Z => match k { Z => (let q = a; y), S _ => &a }, S _ => y }; clone(*r))
  -- D183's class 2 one level down: a place moved in an arm and re-initialised in every arm of the match at its tail,
  -- on a known and on an unknown scrutinee (before D188 the inner match was a block taking `x` by `&` while it was moved:
  -- "[Borrow] x was moved out"; its tail twin `RIT` was accepted)
  def RI (n : Nat) (x : Nat) : Nat := (let a = match n { Z => (let y = x; let k = 0; match k { Z => (x := 5; y), S _ => (x := 6; y) }), S _ => 0 }; a)
  def RIU (n : Nat) (m : Nat) (x : Nat) : Nat := (let a = match n { Z => (let y = x; match m { Z => (x := 5; y), S _ => (x := 6; y) }), S _ => 0 }; a)
  def RIT (n : Nat) (x : Nat) : Nat := (let y = x; let k = 0; match k { Z => (x := 5; y), S _ => (x := 6; y) })
  -- a nested tail match on an UNKNOWN inside a block on an unknown and on a known scrutinee
  def NU (n : Nat) (m : Nat) : Nat := (let a = match n { Z => match m { Z => 0, S _ => 1 }, S _ => 2 }; a)
  reject def NUF (n : Nat) (m : Nat) : Nat := (let a = match n { Z => match m { Z => 0, S _ => (let h : Eq(Nat, 0, 1) = refl; 1) }, S _ => 2 }; a)
  def NK (m : Nat) : Nat := (let n = 0; let a = match n { Z => match m { Z => 0, S _ => 1 }, S _ => 2 }; a)
  reject def NKF (m : Nat) : Nat := (let n = 0; let a = match n { Z => match m { Z => 0, S _ => (let h : Eq(Nat, 0, 1) = refl; 1) }, S _ => 2 }; a)
  -- the inner match on the block's OWN scrutinee's field, known outside: forgotten at the parameter (D183), so split
  reject def OwnF (u : Unit) : Nat := (let n = S(Z); let a = match n { Z => 0, S m => match m { Z => 0, S _ => (let h : Eq(Nat, 0, 1) = refl; 1) } }; a)
  -- a refinement made by the outer arm reaches the inner arm: false there
  reject def DepF (n : Nat) : Nat := (let a = match n { Z => match n { Z => (let h : Eq(Nat, n, 1) = refl; 0), S _ => 7 }, S _ => 2 }; a)
  -- the annotation as the goal, refined by the inner split: true and false
  def GT (n : Nat) : Nat := (let h : Eq(Nat, n, n) = match n { Z => refl, S m => match m { Z => refl, S _ => refl } }; 0)
  reject def GF (n : Nat) : Nat := (let h : Eq(Nat, n, 0) = match n { Z => refl, S m => match m { Z => refl, S _ => refl } }; 0)
  reject def GF2 (n : Nat) : Nat := (let h : Eq(Nat, n, 0) = match n { Z => refl, S m => match m { Z => (let e : Eq(Nat, n, 0) = refl; e), S _ => refl } }; 0)
  -- an absurd inner arm, and a block every arm of which is absurd
  def Abs1 (n : Nat) (e : False) : Nat := (let a = match n { Z => 0, S _ => match e {} }; a)
  reject def Abs2 (n : Nat) (e : False) : Nat := (let a = match n { Z => match e {}, S _ => match e {} }; a)
  reject def Abs3 (n : Nat) (e : False) : False := (let a : False = match n { Z => match e {}, S _ => match e {} }; a)
  -- a block on an unknown whose arm proves False from nothing at its tail: refused
  reject def FalseT (n : Nat) : False := (let a : False = match n { Z => match n { Z => refl, S _ => refl }, S _ => refl }; a)
}

#guard (run "TailKin" TailKin).rejectedWith [
  ("T1F", "the ascribed term has type ⊤, expected False"),
  ("T2F", "the ascribed term has type ⊤, expected False"),
  ("MvD", "[Read] x was moved out or its borrow ended (reading ⊥)"),
  ("MvL", "[Read] x was moved out or its borrow ended (reading ⊥)"),
  ("D87L", "[Join] a is moved by another arm of the match, so it is dropped at the end of this one, while the ar"),
  ("D87O", "[Join] a is moved by another arm of the match, so it is dropped at the end of this one, while the ar"),
  ("NUF", "the ascribed term has type ⊤, expected False"),
  ("NKF", "the ascribed term has type ⊤, expected False"),
  ("OwnF", "the ascribed term has type ⊤, expected False"),
  ("DepF", "the ascribed term has type ⊤, expected False"),
  ("GF", "an arm of the annotated match has type ⊤, but the annotation refined to this arm is False"),
  ("GF2", "the ascribed term has type ⊤, expected False"),
  ("Abs2", "[Block] no arm of this match returns (each ends in a match with no arms), so the block has no type: "),
  ("Abs3", "[Block] no arm of this match returns (each ends in a match with no arms), so the block has no type: "),
  ("FalseT", "an arm of the annotated match has type ⊤, but the annotation refined to this arm is False")]

ochr TailHints uses Logic, Nats {
  inductive L (A : Type) := N | C(h : A, t : L(A))
  def JH (u : Unit) : L(Nat) := J(Nat, 0, 0, (λ(z : Nat) : Type => L(Nat)), refl, (let x = 0; N))
  def IJH : Eq(L(Nat), JH(()), N[Nat]) := refl
  def JH2 (n : Nat) : L(Nat) := (let r : L(Nat) = J(Nat, 0, 0, (λ(z : Nat) : Type => L(Nat)), refl, (let x = 0; N)); r)
  def IJH2 : Eq(L(Nat), JH2(3), N[Nat]) := refl
  def AH (n : Nat) : L(Nat) := (let r : L(Nat) = match n { Z => N, S _ => (let x = 0; N) }; r)
  def IAH : Eq(L(Nat), AH(3), N[Nat]) := refl
  def UH (n : Nat) : L(Nat) := (let r = match n { Z => N[Nat], S _ => (let x = 0; C(1, N)) }; r)
  def IUH : Eq(L(Nat), UH(3), C[Nat](1, N[Nat])) := refl
}

ochr TailGoal uses Logic, Nats, Bools {
  inductive L (A : Type) := N | C(h : A, t : L(A))
  def IsZ (n : Nat) : Bool := match n { Z => true, S _ => false }
  def Pick (n : Nat) : Nat := (let b = IsZ(n); match b { false => 1, true => 2 })
  -- a leaf of the ENCLOSING function's codomain, not the block's: annotated, and unannotated (the goal as a hint)
  reject def WGa (n : Nat) : Unit := (let a : Nat = match n { Z => (), S _ => () }; ())
  reject def WGu (n : Nat) : L(Nat) := (let a = match n { Z => N, S _ => N }; a)
  reject def WGk (u : Unit) : Unit := (let n = 0; let a : Nat = match n { Z => (), S _ => () }; ())
  -- through a nested block (its goal the inner annotation, not the outer block's or the function's)
  reject def WGn (n : Nat) (m : Nat) : Unit := (let a : Unit = match n { Z => (), S _ => (let b : Nat = match m { Z => (), S _ => () }; ()) }; ())
  reject def WGnu (n : Nat) (m : Nat) : L(Nat) := (let a : L(Nat) = match n { Z => N, S _ => (let b = match m { Z => N, S _ => N }; b) }; a)
  def WGnOk (n : Nat) (m : Nat) : L(Nat) := (let a : L(Nat) = match n { Z => N, S _ => (let b : L(Nat) = match m { Z => N, S _ => N }; b) }; a)
  -- through `J`'s block (its goal `P(a)`), alone and inside a block's arm
  reject def WGj (u : Unit) : Unit := (let a : Nat = J(Nat, 0, 0, (λ(z : Nat) : Type => Nat), refl, ()); ())
  reject def WGjb (n : Nat) : Unit := (let a : Unit = match n { Z => (), S _ => (let b : Nat = J(Nat, 0, 0, (λ(z : Nat) : Type => Nat), refl, ()); ()) }; ())
  -- through a block inside a closure (the closure's goal is its codomain)
  reject def WGc (n : Nat) : Unit := (let m = clone(n); let c = (λ(u : Unit) : Unit => (let a : Nat = match m { Z => (), S _ => () }; ())); c(()))
  -- `rewrite` and `split` at an arm's tail read the goal: the block's, true and false
  reject def WGr (n : Nat) (m : Nat) (h : Eq(Nat, n, 0)) : Eq(Nat, n, 0) := (let a : Eq(Nat, n, 1) = match m { Z => rewrite h in refl, S _ => rewrite h in refl }; h)
  def WGrOk (n : Nat) (m : Nat) (h : Eq(Nat, n, 0)) : Eq(Nat, n, 0) := (let a : Eq(Nat, n, 0) = match m { Z => rewrite h in refl, S _ => rewrite h in refl }; a)
  reject def WGs (n : Nat) (m : Nat) : Eq(Bool, IsZ(Pick(n)), false) := (let a : Eq(Bool, true, true) = match m { Z => split IsZ in refl, S _ => refl }; split IsZ in refl)
  def WGsOk (n : Nat) (m : Nat) : Eq(Bool, IsZ(Pick(n)), false) := (let a : Eq(Bool, IsZ(Pick(n)), false) = match m { Z => split IsZ in refl, S _ => split IsZ in refl }; a)
  -- AFTER the block: the enclosing body's leaf fits the block's goal, not the function's (the restore), after a plain
  -- block, after one whose arm split, after one whose arm rewrote its goal
  reject def WGx (n : Nat) : Unit := (let a : Nat = match n { Z => 0, S _ => 1 }; 5)
  reject def WGxs (n : Nat) (m : Nat) : Unit := (let a : Nat = match n { Z => match m { Z => 0, S _ => 1 }, S _ => 2 }; 5)
  reject def WGxr (n : Nat) (m : Nat) (h : Eq(Nat, n, 0)) : Eq(Nat, n, 1) := (let a : Eq(Nat, n, 0) = match m { Z => rewrite h in refl, S _ => h }; refl)
  reject def WGxt (n : Nat) (m : Nat) : Eq(Bool, IsZ(Pick(n)), true) := (let a : Eq(Bool, IsZ(Pick(n)), false) = match m { Z => split IsZ in refl, S _ => split IsZ in refl }; split IsZ in refl)
}

#guard (run "TailGoal" TailGoal).rejectedWith [
  ("WGa", "an arm of the annotated match has type Unit, but the annotation refined to this arm is Nat"),
  ("WGu", "cannot infer the parameter A of N: write it, N[…](…), or annotate, (N(…) : L(…))"),
  ("WGk", "an arm of the annotated match has type Unit, but the annotation refined to this arm is Nat"),
  ("WGn", "an arm of the annotated match has type Unit, but the annotation refined to this arm is Nat"),
  ("WGnu", "cannot infer the parameter A of N: write it, N[…](…), or annotate, (N(…) : L(…))"),
  ("WGj", "the transported term has type Unit, expected Nat"),
  ("WGjb", "the transported term has type Unit, expected Nat"),
  ("WGc", "an arm of the annotated match has type Unit, but the annotation refined to this arm is Nat"),
  ("WGr", "an arm of the annotated match has type ⊤, but the annotation refined to this arm is Eq(Nat, σ0, S(σ0"),
  ("WGs", "split IsZ: the goal ⊤ is not stuck on the result of a call of IsZ"),
  ("WGx", "the body of WGx has type Nat, but the goal is Unit"),
  ("WGxs", "the body of WGxs has type Nat, but the goal is Unit"),
  ("WGxr", "the body of WGxr has type ⊤, but the goal is Eq(Nat, σ0, 1)"),
  ("WGxt", "the body of WGxt has type ⊤, but the goal is False")]

/-! D188, amended (lane checker39): a block of the erased class (every arm a proof: an annotated match of proposition
type, `J`'s block with a motive into `Prop`, an unannotated match of proofs) whose arm's `let` prefix moves a place.
Checked as the tail of the block's body, that prefix's move was logged in the block's frame, while the static join,
which skips an erased term (it runs on its own copy, D68), records none: D84's internal assertion fired on these
programs (found by the proof line's probe programs). The arms of such a block are now checked as a lemma's body is, and
D84's assertion is made for blocks whose call runs. Every row has `main`-before-D188's verdict (D187's checker, run on
this file): a proof block's move is a statement's, so the code after it may still read the place (`EtaTR`); a data
block's move is real (`EtaNR`, refused); a false statement stays refused (`EtaF`, `EtaFU`). -/
ochr EtaClass {
  inductive PQ := MkPQ(a : Nat, b : Nat)
  inductive Two := Lo | Hi
  -- the four programs (the INTERNAL on D188)
  def EtaT (p : PQ) : Nat := (let k = Lo; let r : Eq(PQ, p, p) = match k { Lo => refl, Hi => (let a = p.0; refl), }; 0)
  def EtaU (p : PQ) (k : Two) : Nat := (let r : Eq(PQ, p, p) = match k { Lo => refl, Hi => (let a = p.0; refl), }; 0)
  def EtaP (p : PQ) : Nat := (let k = Lo; let r : Eq(Nat, 0, 0) = match k { Lo => refl, Hi => (let a = p.0; refl), }; 0)
  def EtaN (p : PQ) : Nat := (let k = Lo; let r : Nat = match k { Lo => 0, Hi => (let a = p.0; a), }; r)
  -- the code after the block reads the moved place: a proof block's move is a statement's (it never happens), a data
  -- block's is real
  def EtaTR (p : PQ) : Nat := (let k = Lo; let r : Eq(PQ, p, p) = match k { Lo => refl, Hi => (let a = p.0; refl), }; let b = p.0; b)
  def EtaUR (p : PQ) (k : Two) : Nat := (let r : Eq(PQ, p, p) = match k { Lo => refl, Hi => (let a = p.0; refl), }; let b = p.0; b)
  reject def EtaNR (p : PQ) : Nat := (let k = Lo; let r : Nat = match k { Lo => 0, Hi => (let a = p.0; a), }; let b = p.0; b)
  -- `J`'s block of proposition type
  def EtaJ (p : PQ) : Nat := (let r : Eq(PQ, p, p) = J(Nat, 0, 0, (λ(z : Nat) : Prop => Eq(Nat, z, z)), refl, (let a = p.0; refl)); 0)
  def EtaJR (p : PQ) : Nat := (let r : Eq(Nat, 0, 0) = J(Nat, 0, 0, (λ(z : Nat) : Prop => Eq(Nat, z, z)), refl, (let a = p.0; refl)); let b = p.0; b)
  -- an unannotated block of proof class
  def EtaA (p : PQ) : Nat := (let k = Lo; let r = match k { Lo => refl, Hi => (let a = p.0; refl), }; 0)
  def EtaAU (p : PQ) (k : Two) : Nat := (let r = match k { Lo => refl, Hi => (let a = p.0; refl), }; let b = p.0; b)
  -- the prefix moves a borrow, a data value, and uses it only in the proof
  def EtaBw (p : PQ) (q : &Nat) : Nat := (let k = Lo; let r : Eq(Nat, 0, 0) = match k { Lo => refl, Hi => (let q2 = q; refl), }; 0)
  def EtaBwR (p : PQ) (q : &Nat) : Nat := (let k = Lo; let r : Eq(Nat, 0, 0) = match k { Lo => refl, Hi => (let q2 = q; refl), }; *q := 1; 0)
  def EtaV (p : PQ) : Nat := (let k = Lo; let r : Eq(Nat, 0, 0) = match k { Lo => refl, Hi => (let a = p.0; let e : Eq(Nat, a, a) = refl; refl), }; 0)
  -- a proof block inside a data block's arm, and a data block inside a proof block's arm
  def EtaPD (p : PQ) (j : Two) : Nat := (let k = Lo; let r : Nat = match k { Lo => 0, Hi => (let h : Eq(PQ, p, p) = match j { Lo => refl, Hi => (let a = p.0; refl), }; 1), }; r)
  def EtaPDR (p : PQ) (j : Two) : Nat := (let k = Lo; let r : Nat = match k { Lo => 0, Hi => (let h : Eq(PQ, p, p) = match j { Lo => refl, Hi => (let a = p.0; refl), }; 1), }; let b = p.0; b)
  def EtaDP (p : PQ) (j : Two) : Nat := (let k = Lo; let h : Eq(Nat, 0, 0) = match k { Lo => refl, Hi => (let r : Nat = match j { Lo => 0, Hi => (let a = p.0; a), }; refl), }; 0)
  def EtaDPR (p : PQ) (j : Two) : Nat := (let k = Lo; let h : Eq(Nat, 0, 0) = match k { Lo => refl, Hi => (let r : Nat = match j { Lo => 0, Hi => (let a = p.0; a), }; refl), }; let b = p.0; b)
  -- a false statement through the prefix stays refused
  reject def EtaF (p : PQ) : Nat := (let k = Lo; let r : Eq(Nat, 0, 1) = match k { Lo => refl, Hi => (let a = p.0; refl), }; 0)
  reject def EtaFU (p : PQ) (k : Two) : Nat := (let r : Eq(Nat, 0, 1) = match k { Lo => (let a = p.0; refl), Hi => refl, }; 0)
}

#guard (run "EtaClass" EtaClass).rejectedWith [
  ("EtaNR", "[Read] p.a was moved out or its borrow ended (reading ⊥)"),
  ("EtaF", "an arm of the annotated match has type ⊤, but the annotation refined to this arm is False"),
  ("EtaFU", "an arm of the annotated match has type ⊤, but the annotation refined to this arm is False")]


/-! ## A match on a value of a one-constructor type never closes off (D93)

A projection `x.i` (D81), a destructuring `let` and an explicit one-arm match are matches on a
value of a type with one constructor. In a typed run an unknown scrutinee is refined in place to
that constructor (a sealed one is generalised first), and the one arm runs, as at an instance:
such a match is never a stuck block. With one arm there is no other path to agree with, so it has
no entry (D90's rule 2) and no join (D84) on any path. Before D93 the generic call closed it off
when it was not in tail position, and its entry read the whole value: `&x.1; x.0` ended the
borrow of `x.1` (D90's known gap F4: `F1`–`F4`, which Rust accepts), and `clone(x.0)`'s join
counted the clone's read as a move (`CL`, `CLrun`: `x` partly moved afterwards). A stuck block
whose arm borrows a field of a captured place reached an internal error ("stuck escaped to the
top"): the block's call took `&c.0` at an unrefined `c`. A block's captures are now refined in
place before its arms (`SB` and its variants). -/

ochr OneConstructor uses Nats, Fixtures, StaticEnds {
  def Whole (x : &(Nat × Nat)) : &(Nat × Nat) := x
  def IdN (x : &Nat) : &Nat := x
  -- disjoint fields (D90's gap F4; Rust accepts all four)
  def F1 (x : Nat × Nat) : Unit := (let r = &x.1; let y = x.0; *r := Z; ())
  def F2 (x : Nat × Nat) : Unit := (let r = &x.1; let y = clone(x.0); *r := Z; ())
  def F3 (x : &(Nat × Nat)) : Unit := (let r = &(*x).1; let y = clone((*x).0); *r := Z; ())
  def F4 : Unit := (let x = (Z, Z); let r = &x.1; let y = clone(x.0); *r := Z; ())
  -- two borrows of disjoint fields, live together (Rust accepts)
  def TwoBorrows (c : Nat × Nat) : Unit := (let a = &c.0; let b = &c.1; *a := Z; *b := Z; ())
  def TwoBorrowsRun : Unit := (let c = (Z, Z); let a = &c.0; let b = &c.1; *a := Z; *b := Z; ())
  -- control: the same field twice; the second borrow ends the first (Rust rejects too)
  reject def SameField (c : Nat × Nat) : Unit := (let a = &c.0; let b = &c.0; *a := Z; *b := Z; ())
  -- `clone` of a projection copies, and leaves the value whole (CloneProj)
  def CL : Nat × Nat := (let x = (Z, Z); let y = clone(x.0); x)
  def CLg (x : Nat × Nat) : Nat × Nat := (let y = clone(x.0); x)
  -- control: a read of a projection moves the field, so the value is partly moved
  reject def MoveProj (x : Nat × Nat) : Nat × Nat := (let y = x.0; x)
  -- a stuck block whose arm borrows a field of a captured place (an internal error before)
  def SB (k : Nat) (c : Nat × Nat) : Nat := (match k { Z => (let t = &c.0; ()), S _ => () }; 0)
  def SBRet1 (k : Nat) (c : Nat × Nat) : Nat := (let s = match k { Z => &c.0, S _ => &c.0 }; 0)
  def SBRet2 (k : Nat) (c : Nat × Nat) : Nat := (let s = match k { Z => &c.0, S _ => &c.1 }; 0)
  def SBRetMix (k : Nat) (c : Nat × Nat) (d : Nat) : Nat := (let s = match k { Z => &c.0, S _ => &d }; 0)
  def SBDeref (k : Nat) (c : Nat × Nat) : Nat := (let r = &c; let s = match k { Z => &(*r).0, S _ => &(*r).1 }; 0)
  def SBParam (k : Nat) (r : &(Nat × Nat)) : Nat := (let s = match k { Z => &(*r).0, S _ => &(*r).1 }; 0)
  def SBInBlock (k : Nat) (c : Nat × Nat) : Nat := (let s = (let r = Whole(&c); match k { Z => &(*r).0, S _ => &(*r).1 }); 0)
  -- ... and through `J`'s transported term at an unknown endpoint ([T-J-stuck]'s block)
  def SJ (m : Nat) (h : Eq(Nat, m, Z)) (c : Nat × Nat) : Nat × Nat := (
    let r = Whole(&c);
    let v = J(Nat, m, Z, MN, h, (let t = IdN(&(*r).0); *t := 1; Z));
    let d = c; d)
  -- a captured field under a fill over a live borrow: the block's entry ends the borrow first
  -- (D90), then the capture is refined (a fill is never generalised with its hole, D90's `G1`)
  def SFB (n : Nat) (k : Nat) (a : Nat × Nat) (b : Nat × Nat) : Unit := (
    let r = PickP(n, &a, &b); match k { Z => (let t = &a.0; ()), S _ => () }; ())
  reject def SFBUse (n : Nat) (k : Nat) (a : Nat × Nat) (b : Nat × Nat) : Unit := (
    let r = PickP(n, &a, &b); match k { Z => (let t = &a.0; ()), S _ => () }; *r := (Z, Z); ())
  -- a field of the place a returned borrow points to, borrowed in a block's arm
  def SFR (n : Nat) (k : Nat) (a : Nat × Nat) (b : Nat × Nat) : Unit := (
    let r = PickP(n, &a, &b); match k { Z => (let t = &(*r).0; ()), S _ => () }; *r := (Z, Z); ())
  -- the borrow a block returns of one field is still live after it, the other field free
  def SBUse (k : Nat) (c : Nat × Nat) : Nat × Nat := (let s = match k { Z => &c.0, S _ => &c.0 }; *s := 1; let d = c; d)
  reject def SBUseAfter (k : Nat) (c : Nat × Nat) : Nat × Nat := (let s = match k { Z => &c.0, S _ => &c.0 }; let d = c; *s := 1; d)
}

ochr OneConstructorRuns uses Nats, Fixtures, StaticEnds, OneConstructor {
  def F1Run : Unit := F1((Z, Z))
  def F2Run : Unit := F2((Z, Z))
  def F3Run : Unit := (let x = (Z, Z); F3(&x))
  def TwoBorrowsCall : Unit := TwoBorrows((Z, Z))
  def CLrun : Nat × Nat := CLg((Z, Z))
  def SBRun : Nat := SB(0, (Z, Z))
  def SBRet2Run : Nat := SBRet2(1, (Z, Z))
  def SBParamRun : Nat := (let c = (Z, Z); SBParam(0, &c))
  def SJRun : Nat × Nat := SJ(0, refl, (Z, Z))
  def SBUseRun : Nat × Nat := SBUse(1, (Z, Z))
  def SFBRun : Unit := SFB(0, 0, (Z, Z), (Z, Z))
  def SFRRun : Unit := SFR(0, 0, (Z, Z), (Z, Z))
  -- `SFBUse` at known values: the match on `k` runs directly, its entry ends `r` as the block's did
  reject def SFBUseRun : Unit := (
    let a = (Z, Z); let b = (Z, Z); let r = PickP(0, &a, &b); let k = 0;
    match k { Z => (let t = &a.0; ()), S _ => () }; *r := (Z, Z); ())
}

#guard (run "OneConstructor" OneConstructor).rejectedWith [
  ("SameField", "no such place *a"),
  ("MoveProj", "[Read] x was partly moved out (D53)"),
  ("SBUseAfter", "no such place *s"),
  ("SFBUse", "no such place *r")]

#guard (run "OneConstructorRuns" OneConstructorRuns).rejectedWith [
  ("SFBUseRun", "no such place *r")]

/-! ## The join's places exist, or the definition is rejected (D94)

A match on a known constructor runs one arm; the others are read for their moves (D84,
`Decide.jdMoves`) but never checked, so a place there can be ill-typed: a field its constructor
does not have (`(c.0).5`), or `*` of something that is not a borrow. Before D94 the join re-rooted
such a place to its longest existing prefix and dropped that whole (`c.0`), so `BadIdx` was
accepted and `BadIdxRead` rejected for reading the dropped `c.0`. The join's place is now dropped
when it exists, whatever made it exist; nothing is dropped when its longest existing prefix holds
`⊥` or `⋆`; and otherwise the definition is rejected where the match is, naming the place (found
by the meaning spine, docs/31 D41: `Regress/UnrunArmPlace.lean`, `ReRootExists.lean`). Since D101
a move through `*` of a place not declared a borrow is rejected before any run, from declared
types (`Decide.jdGrain`), so `BadDerefRead` is rejected statically. -/

ochr JoinPlaces uses Nats, Lists {
  inductive In := MkIn(a : List(Nat), b : List(Nat))
  inductive Out := MkOut(i : In, z : List(Nat))
  def Whole (x : &Out) : &Out := x
  -- an arm that is not run moves a field `In` does not have
  reject def BadIdx (xs : List(Nat)) (ys : List(Nat)) (zs : List(Nat)) : Unit := (
    let k = Z; let c = MkOut(MkIn(xs, ys), zs);
    match k { Z => (), S m => (let a = (c.0).5; ()) }; ())
  reject def BadIdxRead (xs : List(Nat)) (ys : List(Nat)) (zs : List(Nat)) : List(Nat) := (
    let k = Z; let c = MkOut(MkIn(xs, ys), zs);
    match k { Z => (), S m => (let a = (c.0).5; ()) }; (c.0).1)
  -- ... and `*` of a place that is not a borrow
  reject def BadDerefRead (xs : List(Nat)) (ys : List(Nat)) (zs : List(Nat)) : List(Nat) := (
    let k = Z; let c = MkOut(MkIn(xs, ys), zs);
    match k { Z => (), S m => (let a = (*(c.0)).0; ()) }; (c.0).1)
  -- control: a well-typed move of `(c.0).0` drops only it
  def GoodIdxRead (xs : List(Nat)) (ys : List(Nat)) (zs : List(Nat)) : List(Nat) := (
    let k = Z; let c = MkOut(MkIn(xs, ys), zs);
    match k { Z => (), S m => (let a = (c.0).0; ()) }; (c.0).1)
  -- at an unknown: the join's place through refined unknowns
  def GoodIdxGen (k : Nat) (c : Out) : List(Nat) := (match k { Z => (), S m => (let a = (c.0).0; ()) }; (c.0).1)
  -- a place under a value lent whole, in tail position (no entry): the join's access ends the
  -- lending, and the place itself is dropped (the ReRootExists shape; not observable here, since
  -- nothing follows the join)
  def LentTail (xs : List(Nat)) (ys : List(Nat)) (zs : List(Nat)) : Unit := (
    let k = Z; let c = MkOut(MkIn(xs, ys), zs); let rr = Whole(&c);
    match k { Z => (), S m => (let a = (c.0).0; ()) })
  -- the arm that lends `c` uses it whole: the join moves `c` whole (D84's grain)
  reject def LentRead (xs : List(Nat)) (ys : List(Nat)) (zs : List(Nat)) (us : List(Nat)) (vs : List(Nat)) (ws : List(Nat)) : List(Nat) := (
    let k = Z; let c = MkOut(MkIn(xs, ys), zs); let e = MkOut(MkIn(us, vs), ws); let rr = Whole(&e);
    match k { Z => (rr := Whole(&c); ()), S m => (let a = (c.0).0; ()) };
    (c.0).1)
  -- D183: rejected (accepted before), as at an unknown `k`: the block's entry borrows `e` (arm `Z`), ending `rr`,
  -- which the block takes by move (D90's gap EK: Rust accepts, a known limit of the block's captures)
  reject def NotLentRead (xs : List(Nat)) (ys : List(Nat)) (zs : List(Nat)) (us : List(Nat)) (vs : List(Nat)) (ws : List(Nat)) : List(Nat) := (
    let k = Z; let c = MkOut(MkIn(xs, ys), zs); let e = MkOut(MkIn(us, vs), ws); let rr = Whole(&e);
    match k { Z => (rr := Whole(&e); ()), S m => (let a = (c.0).0; ()) };
    (c.0).1)
}

#guard (run "JoinPlaces" JoinPlaces).rejectedWith [
  ("BadIdx", "[Join] an arm of the match moves c.0.5, which does not exist: c.0 holds a constructor value without that field"),
  ("BadIdxRead", "[Join] an arm of the match moves c.0.5, which does not exist: c.0 holds a constructor value without that field"),
  ("BadDerefRead", "[Join] an arm of the match moves a place through * of a place not declared a borrow"),
  ("LentRead", "[Match] on c, which was moved out"),
  ("NotLentRead", "[Read] rr was moved out or its borrow ended (reading ⊥)")]

/-! ### A move through `*` in an arm that is not run (D101)

The join's moves through `*` must go through a place declared a borrow (`&T`), decided from
declared types before any run, as Rust type-checks every arm. `*h` of a proof (`DP1`) and of a
proof field (`DP2` to `DP4`, the last two under a place lent to a returned borrow, where the
checker read through the borrow's mark and the model could not follow), or of a number
(`DData`), in an arm the run never takes, used to be accepted or caught only at run time. A
borrow read through a match (`ViaMatchLive`), returned by a call (`RetDead`) or a parameter
(`ParamDead`) is declared one. Moving through it in a dead arm is a move like any other: unless
it is refilled (`ParamDeadRefill`) or copied (`ParamDeadClone`), the borrow ends with its content
moved out ([D53]). A borrow variable moved earlier (`MovedBefore`, `MovedByArm`) and a reborrow
(`RebDead`) are still fine. A type function cannot compute a borrow type (`&` is only ever
written, D48), so no place is a borrow only through one. -/

ochr JoinDeref uses Nats {
  reject def DP1 (h : Eq(Nat, Z, Z)) : Unit := (
    let k = Z;
    match k { Z => (), S m => (let a = *h; ()) })
  inductive Tg := MkTg(n : Nat, h : Eq(Nat, 0, 0))
  def Get (s : &Tg) : &Nat := &(*s).0
  reject def DP2 (x : Tg) : Unit := (
    let r = Get(&x);
    let k = Z;
    match k { Z => (), S m => (let a = *(x.1); ()) })
  reject def DP3 : Unit := (
    let x = MkTg(0, refl);
    let r = Get(&x);
    let k = Z;
    match k { Z => (), S m => (let a = *(x.1); ()) })
  reject def DP4 (n : Nat) : Unit := (
    let x = MkTg(n, refl);
    let r = Get(&x);
    let k = Z;
    match k { Z => (), S m => (let a = *(x.1); ()) })
  reject def DData (x : Nat) : Unit := (let k = Z; match k { Z => (), S m => (let a = *x; ()) })
  def IdB (x : &Nat) : &Nat := x
  def Take (x : &Nat) : Unit := ()
  def ViaMatchLive (b : Nat) (x : Nat) (y : Nat) : Nat := (let r = match b { Z => &x, S _ => &y }; *r := 5; 0)
  def ViaMatchDead (b : Nat) (x : Nat) (y : Nat) : Unit := (let r = match b { Z => &x, S _ => &y }; let k = Z; match k { Z => (), S m => (let a = clone(*r); ()) })
  def RetDead (x : Nat) : Unit := (let r = IdB(&x); let k = Z; match k { Z => (), S m => (let a = clone(*r); ()) })
  reject def ParamDead (r : &Nat) : Unit := (let k = Z; match k { Z => (), S m => (let a = *r; ()) })
  def ParamDeadClone (r : &Nat) : Unit := (let k = Z; match k { Z => (), S m => (let a = clone(*r); ()) })
  def ParamDeadRefill (r : &Nat) : Unit := (let k = Z; match k { Z => (), S m => (let a = *r; *r := a; ()) })
  def MovedBefore (x : Nat) : Unit := (let r = &x; let s = r; let k = Z; match k { Z => (), S m => (let a = *r; ()) })
  def MovedByArm (k : Nat) (x : Nat) : Unit := (let r = &x; match k { Z => Take(r), S m => () }; let j = Z; match j { Z => (), S m => (let a = *r; ()) })
  def RebDead (x : Nat) : Unit := (let r = &x; let k = Z; match k { Z => (), S m => (let w = &*r; ()) })
}

#guard (run "JoinDeref" JoinDeref).rejectedWith [
  ("DP1", "[Join] an arm of the match moves a place through * of a place not declared a borrow"),
  ("DP2", "[Join] an arm of the match moves a place through * of a place not declared a borrow"),
  ("DP3", "[Join] an arm of the match moves a place through * of a place not declared a borrow"),
  ("DP4", "[Join] an arm of the match moves a place through * of a place not declared a borrow"),
  ("DData", "[Join] an arm of the match moves a place through * of a place not declared a borrow"),
  ("ParamDead", "[D53] a borrow ends while its content is partly moved out (⊥)")]

/-! ### A value in flight keeps its borrows across the join (D106)

At a match's join, the places another arm moves are dropped while the arm's result is in flight.
D65's check rejects a drop whose own value holds a loan of a borrow a value in flight holds; D106
makes the rule uniform: no drop at the join ends a borrow a value in flight holds, however it ends
it, including when the dropped place lies under a prefix lent to that borrow, which the drop
reaches by accessing the prefix (`movedPlace`). The same holds for the drop of a `let`'s binding
while its result is in flight and for a frame's pop while the body's result is (`dropTopBind`).
The proof's thirteen attempts (`Meaning/Regress/JoinPrefixBorrow.lean` on `spine-slice`): one arm
moves a non-copy field, the other returns a borrow of the whole, of a prefix one level down,
through a borrow parameter's content, through a local borrow or in a pair; known and unknown
scrutinee, tail and not. All were rejected before; in tail position on a known scrutinee (`TK`) the
join's access ended the result's borrow (the run returned `⊥ : &P`) and only D53 rejected it later.
It is now rejected where the join's access of the prefix would end the result's borrow ([Access], D106). `TU`, the same on an unknown scrutinee, is split
at the generic call; since D119 each world's arm ends with the join too, so it is rejected for
`TK`'s reason, in its world `Z` (before, by D53 in its world `S`). -/

ochr JoinPrefix uses Nats {
  inductive L := LNil | LCons(h : Nat, t : L)
  inductive P := MkP(a : L, b : L)
  inductive Q := MkQ(p : P, c : L)
  reject def NK1 (x : P) (y : P) : L := (
    let r0 = &x; let ry = &y; let k = Z;
    let r = match k { Z => r0, S m => (let a = x.1; ry) };
    clone((*r).1))
  reject def NK2 (x : P) (y : P) : L := (
    let k = Z;
    let r = match k { Z => &x, S m => (let a = x.1; &y) };
    clone((*r).1))
  reject def NU1 (n : Nat) (x : P) (y : P) : L := (
    let r0 = &x; let ry = &y;
    let r = match n { Z => r0, S m => (let a = x.1; ry) };
    clone((*r).1))
  reject def NU2 (n : Nat) (x : P) (y : P) : L := (
    let r = match n { Z => &x, S m => (let a = x.1; &y) };
    clone((*r).1))
  reject def NKW (x : P) (y : P) : P := (
    let r0 = &x; let ry = &y; let k = Z;
    let r = match k { Z => r0, S m => (let a = x.1; ry) };
    (*r).1 := LNil;
    x)
  reject def TK (x : &P) (y : &P) : &P := (
    let r0 = &*x; let k = Z;
    match k { Z => r0, S m => (let a = (*x).1; y) })
  reject def TU (n : Nat) (x : &P) (y : &P) : &P := (
    let r0 = &*x;
    match n { Z => r0, S m => (let a = (*x).1; y) })
  reject def ND (x : Q) (y : P) : L := (
    let r0 = &x.0; let ry = &y; let k = Z;
    let r = match k { Z => r0, S m => (let a = (x.0).1; ry) };
    clone((*r).1))
  reject def NP (x : P) (y : P) : L := (
    let r0 = &x; let ry = &y; let k = Z;
    let pr = match k { Z => (r0, Z), S m => (let a = x.1; (ry, Z)) };
    let r = pr.0;
    clone((*r).1))
  reject def ND2 (x : Q) (y : P) : L := (
    let k = Z;
    let r = match k { Z => &x.0, S m => (let a = (x.0).1; &y) };
    clone((*r).1))
  reject def NDR (x : &P) (y : &P) : L := (
    let k = Z;
    let r = match k { Z => &*x, S m => (let a = (*x).1; &*y) };
    clone((*r).1))
  reject def NLB (x : P) (y : P) : L := (
    let rx = &x; let k = Z;
    let r = match k { Z => &*rx, S m => (let a = x.1; &y) };
    clone((*r).1))
  reject def TPair (n : Nat) (x : &P) (y : &P) : &P := (
    let r0 = &*x;
    let pr = match n { Z => (r0, Z), S m => (let a = (*x).1; (y, Z)) };
    pr.0)
}

#guard (run "JoinPrefix" JoinPrefix).rejectedWith [
  ("NK1", "[Read] r0 was moved out or its borrow ended"),
  ("NU1", "[Read] r0 was moved out or its borrow ended"),
  ("NKW", "[Read] r0 was moved out or its borrow ended"),
  ("ND", "[Read] r0 was moved out or its borrow ended"),
  ("NP", "[Read] r0 was moved out or its borrow ended"),
  ("TPair", "[Read] r0 was moved out or its borrow ended"),
  ("NLB", "no such place *rx"),
  ("NK2", "[Join] x is moved by another arm of the match"),
  ("NU2", "[Join] x is moved by another arm of the match"),
  ("ND2", "[Join] x.0 is moved by another arm of the match"),
  ("NDR", "[Join] *x is moved by another arm of the match"),
  ("TK", "[Access] reading or writing *x ends a borrow that a value in flight holds"),
  ("TU", "[Access] reading or writing *x ends a borrow that a value in flight holds")]

/-! ### The join carries the places already moved at entry as they are (D129)

The join of a match (D84) takes each place its arms move at the grain of the declared types: a
move under the fields of a type with several constructors is a move of the value whole. It put
the places already moved when the match starts through the grain too, so an arm that had moved
`x.n` (`x : B2`, two constructors) before a nested match came back from that match's join with
the whole `x` moved, and `x.m` with it: `f3` was rejected, and `f`, accepted, could not be called
at a known argument (`callF`). The join now takes at their grain only the places the arms add.
The table: the outer part moved by a `let`, a call's argument, a constructor's field and a `;`'s
tail (`RLet…`, `RCall…`, `RFld…`, `RSeq…`), then a nested match on a known and an unknown number
(`…NK`, `…NU`), on a known and an unknown value of an inductive (`…IK`, `…IU`), none (`…No`), and
one at the end of the arm reading `m` in its arms (`…NT`, `…IT`); each a closed definition (`…I`,
the scrutinee known, the nested one's at its parameters) and a generic one (`…G`), with values by
`refl` (`…IV`, `…GZ`, `…GS`); a part two levels down (`DI`, `DG`). On main every `…NK`/`…IK`
definition was rejected and every instance of `…NU`/`…IU`/`D`. The reverse question, whether
the join now drops too little (`V…`): an arm of the nested match moves the rest, `m` (`VMv`,
`VMvR`: the block takes `x` whole, rejected on every path; `VMvK`: the arm not taken, the join
still drops `x`, so the read of `m` after it is rejected), or refills the moved part (`VRf`: a
stuck block cannot borrow `⊥`, rejected; `VRfK`, a known scrutinee: the arm refills `n`, the join
drops it again since the other arm leaves it moved, `m` is read after it, and `VRfKn`, reading `n`
after it, is rejected). Generated by `ochr/core/probes/join-entry/gen.py`. -/

ochr JoinEntry uses Nats {
  inductive L := LN | LC(h : Nat)
  inductive B2 := A0(n : L, m : L) | A1
  inductive LB := LBox(l : L)
  inductive L2 := LN2 | LC2(h : L)
  inductive B3 := A2(n : L2, m : L) | A3
  def UseL (l : L) : Nat := 0
  -- the lead's four
  def ok1 : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = n; m), A1 => LN, })
  def f3 : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = n; let w = match Z { Z => Z, S(j) => Z, }; m), A1 => LN, })
  def f (x : B2) (k : Nat) : L := match x { A0(n, m) => (let y = n; let w = match k { Z => Z, S(j) => Z, }; m), A1 => LN, }
  def callF : L := f(A0(LN, LC(3)), Z)
  def callFV : Eq(L, callF, LC(3)) := refl
  def RLetNKI (k : Nat) (l : L) : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = n; let w = match Z { Z => Z, S(j) => Z, }; m), A1 => LN, })
  def RLetNKIV : Eq(L, RLetNKI(Z, LN), LC(3)) := refl
  def RLetNKG (x : B2) (k : Nat) (l : L) : L := match x { A0(n, m) => (let y = n; let w = match Z { Z => Z, S(j) => Z, }; m), A1 => LN, }
  def RLetNKGZ : Eq(L, RLetNKG(A0(LN, LC(3)), Z, LN), LC(3)) := refl
  def RLetNKGS : Eq(L, RLetNKG(A0(LN, LC(4)), S(Z), LC(1)), LC(4)) := refl
  def RLetNUI (k : Nat) (l : L) : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = n; let w = match k { Z => Z, S(j) => Z, }; m), A1 => LN, })
  def RLetNUIV : Eq(L, RLetNUI(Z, LN), LC(3)) := refl
  def RLetNUG (x : B2) (k : Nat) (l : L) : L := match x { A0(n, m) => (let y = n; let w = match k { Z => Z, S(j) => Z, }; m), A1 => LN, }
  def RLetNUGZ : Eq(L, RLetNUG(A0(LN, LC(3)), Z, LN), LC(3)) := refl
  def RLetNUGS : Eq(L, RLetNUG(A0(LN, LC(4)), S(Z), LC(1)), LC(4)) := refl
  def RLetIKI (k : Nat) (l : L) : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = n; let w = match LN { LN => Z, LC(h) => Z, }; m), A1 => LN, })
  def RLetIKIV : Eq(L, RLetIKI(Z, LN), LC(3)) := refl
  def RLetIKG (x : B2) (k : Nat) (l : L) : L := match x { A0(n, m) => (let y = n; let w = match LN { LN => Z, LC(h) => Z, }; m), A1 => LN, }
  def RLetIKGZ : Eq(L, RLetIKG(A0(LN, LC(3)), Z, LN), LC(3)) := refl
  def RLetIKGS : Eq(L, RLetIKG(A0(LN, LC(4)), S(Z), LC(1)), LC(4)) := refl
  def RLetIUI (k : Nat) (l : L) : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = n; let w = match l { LN => Z, LC(h) => Z, }; m), A1 => LN, })
  def RLetIUIV : Eq(L, RLetIUI(Z, LN), LC(3)) := refl
  def RLetIUG (x : B2) (k : Nat) (l : L) : L := match x { A0(n, m) => (let y = n; let w = match l { LN => Z, LC(h) => Z, }; m), A1 => LN, }
  def RLetIUGZ : Eq(L, RLetIUG(A0(LN, LC(3)), Z, LN), LC(3)) := refl
  def RLetIUGS : Eq(L, RLetIUG(A0(LN, LC(4)), S(Z), LC(1)), LC(4)) := refl
  def RLetNoI (k : Nat) (l : L) : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = n; let w = Z; m), A1 => LN, })
  def RLetNoIV : Eq(L, RLetNoI(Z, LN), LC(3)) := refl
  def RLetNoG (x : B2) (k : Nat) (l : L) : L := match x { A0(n, m) => (let y = n; let w = Z; m), A1 => LN, }
  def RLetNoGZ : Eq(L, RLetNoG(A0(LN, LC(3)), Z, LN), LC(3)) := refl
  def RLetNoGS : Eq(L, RLetNoG(A0(LN, LC(4)), S(Z), LC(1)), LC(4)) := refl
  def RLetNTI (k : Nat) (l : L) : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = n; match k { Z => m, S(j) => m, }), A1 => LN, })
  def RLetNTIV : Eq(L, RLetNTI(Z, LN), LC(3)) := refl
  def RLetNTG (x : B2) (k : Nat) (l : L) : L := match x { A0(n, m) => (let y = n; match k { Z => m, S(j) => m, }), A1 => LN, }
  def RLetNTGZ : Eq(L, RLetNTG(A0(LN, LC(3)), Z, LN), LC(3)) := refl
  def RLetNTGS : Eq(L, RLetNTG(A0(LN, LC(4)), S(Z), LC(1)), LC(4)) := refl
  def RLetITI (k : Nat) (l : L) : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = n; match l { LN => m, LC(h) => m, }), A1 => LN, })
  def RLetITIV : Eq(L, RLetITI(Z, LN), LC(3)) := refl
  def RLetITG (x : B2) (k : Nat) (l : L) : L := match x { A0(n, m) => (let y = n; match l { LN => m, LC(h) => m, }), A1 => LN, }
  def RLetITGZ : Eq(L, RLetITG(A0(LN, LC(3)), Z, LN), LC(3)) := refl
  def RLetITGS : Eq(L, RLetITG(A0(LN, LC(4)), S(Z), LC(1)), LC(4)) := refl
  def RCallNKI (k : Nat) (l : L) : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = UseL(n); let w = match Z { Z => Z, S(j) => Z, }; m), A1 => LN, })
  def RCallNKIV : Eq(L, RCallNKI(Z, LN), LC(3)) := refl
  def RCallNKG (x : B2) (k : Nat) (l : L) : L := match x { A0(n, m) => (let y = UseL(n); let w = match Z { Z => Z, S(j) => Z, }; m), A1 => LN, }
  def RCallNKGZ : Eq(L, RCallNKG(A0(LN, LC(3)), Z, LN), LC(3)) := refl
  def RCallNKGS : Eq(L, RCallNKG(A0(LN, LC(4)), S(Z), LC(1)), LC(4)) := refl
  def RCallNUI (k : Nat) (l : L) : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = UseL(n); let w = match k { Z => Z, S(j) => Z, }; m), A1 => LN, })
  def RCallNUIV : Eq(L, RCallNUI(Z, LN), LC(3)) := refl
  def RCallNUG (x : B2) (k : Nat) (l : L) : L := match x { A0(n, m) => (let y = UseL(n); let w = match k { Z => Z, S(j) => Z, }; m), A1 => LN, }
  def RCallNUGZ : Eq(L, RCallNUG(A0(LN, LC(3)), Z, LN), LC(3)) := refl
  def RCallNUGS : Eq(L, RCallNUG(A0(LN, LC(4)), S(Z), LC(1)), LC(4)) := refl
  def RCallIKI (k : Nat) (l : L) : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = UseL(n); let w = match LN { LN => Z, LC(h) => Z, }; m), A1 => LN, })
  def RCallIKIV : Eq(L, RCallIKI(Z, LN), LC(3)) := refl
  def RCallIKG (x : B2) (k : Nat) (l : L) : L := match x { A0(n, m) => (let y = UseL(n); let w = match LN { LN => Z, LC(h) => Z, }; m), A1 => LN, }
  def RCallIKGZ : Eq(L, RCallIKG(A0(LN, LC(3)), Z, LN), LC(3)) := refl
  def RCallIKGS : Eq(L, RCallIKG(A0(LN, LC(4)), S(Z), LC(1)), LC(4)) := refl
  def RCallIUI (k : Nat) (l : L) : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = UseL(n); let w = match l { LN => Z, LC(h) => Z, }; m), A1 => LN, })
  def RCallIUIV : Eq(L, RCallIUI(Z, LN), LC(3)) := refl
  def RCallIUG (x : B2) (k : Nat) (l : L) : L := match x { A0(n, m) => (let y = UseL(n); let w = match l { LN => Z, LC(h) => Z, }; m), A1 => LN, }
  def RCallIUGZ : Eq(L, RCallIUG(A0(LN, LC(3)), Z, LN), LC(3)) := refl
  def RCallIUGS : Eq(L, RCallIUG(A0(LN, LC(4)), S(Z), LC(1)), LC(4)) := refl
  def RCallNoI (k : Nat) (l : L) : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = UseL(n); let w = Z; m), A1 => LN, })
  def RCallNoIV : Eq(L, RCallNoI(Z, LN), LC(3)) := refl
  def RCallNoG (x : B2) (k : Nat) (l : L) : L := match x { A0(n, m) => (let y = UseL(n); let w = Z; m), A1 => LN, }
  def RCallNoGZ : Eq(L, RCallNoG(A0(LN, LC(3)), Z, LN), LC(3)) := refl
  def RCallNoGS : Eq(L, RCallNoG(A0(LN, LC(4)), S(Z), LC(1)), LC(4)) := refl
  def RCallNTI (k : Nat) (l : L) : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = UseL(n); match k { Z => m, S(j) => m, }), A1 => LN, })
  def RCallNTIV : Eq(L, RCallNTI(Z, LN), LC(3)) := refl
  def RCallNTG (x : B2) (k : Nat) (l : L) : L := match x { A0(n, m) => (let y = UseL(n); match k { Z => m, S(j) => m, }), A1 => LN, }
  def RCallNTGZ : Eq(L, RCallNTG(A0(LN, LC(3)), Z, LN), LC(3)) := refl
  def RCallNTGS : Eq(L, RCallNTG(A0(LN, LC(4)), S(Z), LC(1)), LC(4)) := refl
  def RCallITI (k : Nat) (l : L) : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = UseL(n); match l { LN => m, LC(h) => m, }), A1 => LN, })
  def RCallITIV : Eq(L, RCallITI(Z, LN), LC(3)) := refl
  def RCallITG (x : B2) (k : Nat) (l : L) : L := match x { A0(n, m) => (let y = UseL(n); match l { LN => m, LC(h) => m, }), A1 => LN, }
  def RCallITGZ : Eq(L, RCallITG(A0(LN, LC(3)), Z, LN), LC(3)) := refl
  def RCallITGS : Eq(L, RCallITG(A0(LN, LC(4)), S(Z), LC(1)), LC(4)) := refl
  def RFldNKI (k : Nat) (l : L) : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = LBox(n); let w = match Z { Z => Z, S(j) => Z, }; m), A1 => LN, })
  def RFldNKIV : Eq(L, RFldNKI(Z, LN), LC(3)) := refl
  def RFldNKG (x : B2) (k : Nat) (l : L) : L := match x { A0(n, m) => (let y = LBox(n); let w = match Z { Z => Z, S(j) => Z, }; m), A1 => LN, }
  def RFldNKGZ : Eq(L, RFldNKG(A0(LN, LC(3)), Z, LN), LC(3)) := refl
  def RFldNKGS : Eq(L, RFldNKG(A0(LN, LC(4)), S(Z), LC(1)), LC(4)) := refl
  def RFldNUI (k : Nat) (l : L) : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = LBox(n); let w = match k { Z => Z, S(j) => Z, }; m), A1 => LN, })
  def RFldNUIV : Eq(L, RFldNUI(Z, LN), LC(3)) := refl
  def RFldNUG (x : B2) (k : Nat) (l : L) : L := match x { A0(n, m) => (let y = LBox(n); let w = match k { Z => Z, S(j) => Z, }; m), A1 => LN, }
  def RFldNUGZ : Eq(L, RFldNUG(A0(LN, LC(3)), Z, LN), LC(3)) := refl
  def RFldNUGS : Eq(L, RFldNUG(A0(LN, LC(4)), S(Z), LC(1)), LC(4)) := refl
  def RFldIKI (k : Nat) (l : L) : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = LBox(n); let w = match LN { LN => Z, LC(h) => Z, }; m), A1 => LN, })
  def RFldIKIV : Eq(L, RFldIKI(Z, LN), LC(3)) := refl
  def RFldIKG (x : B2) (k : Nat) (l : L) : L := match x { A0(n, m) => (let y = LBox(n); let w = match LN { LN => Z, LC(h) => Z, }; m), A1 => LN, }
  def RFldIKGZ : Eq(L, RFldIKG(A0(LN, LC(3)), Z, LN), LC(3)) := refl
  def RFldIKGS : Eq(L, RFldIKG(A0(LN, LC(4)), S(Z), LC(1)), LC(4)) := refl
  def RFldIUI (k : Nat) (l : L) : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = LBox(n); let w = match l { LN => Z, LC(h) => Z, }; m), A1 => LN, })
  def RFldIUIV : Eq(L, RFldIUI(Z, LN), LC(3)) := refl
  def RFldIUG (x : B2) (k : Nat) (l : L) : L := match x { A0(n, m) => (let y = LBox(n); let w = match l { LN => Z, LC(h) => Z, }; m), A1 => LN, }
  def RFldIUGZ : Eq(L, RFldIUG(A0(LN, LC(3)), Z, LN), LC(3)) := refl
  def RFldIUGS : Eq(L, RFldIUG(A0(LN, LC(4)), S(Z), LC(1)), LC(4)) := refl
  def RFldNoI (k : Nat) (l : L) : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = LBox(n); let w = Z; m), A1 => LN, })
  def RFldNoIV : Eq(L, RFldNoI(Z, LN), LC(3)) := refl
  def RFldNoG (x : B2) (k : Nat) (l : L) : L := match x { A0(n, m) => (let y = LBox(n); let w = Z; m), A1 => LN, }
  def RFldNoGZ : Eq(L, RFldNoG(A0(LN, LC(3)), Z, LN), LC(3)) := refl
  def RFldNoGS : Eq(L, RFldNoG(A0(LN, LC(4)), S(Z), LC(1)), LC(4)) := refl
  def RFldNTI (k : Nat) (l : L) : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = LBox(n); match k { Z => m, S(j) => m, }), A1 => LN, })
  def RFldNTIV : Eq(L, RFldNTI(Z, LN), LC(3)) := refl
  def RFldNTG (x : B2) (k : Nat) (l : L) : L := match x { A0(n, m) => (let y = LBox(n); match k { Z => m, S(j) => m, }), A1 => LN, }
  def RFldNTGZ : Eq(L, RFldNTG(A0(LN, LC(3)), Z, LN), LC(3)) := refl
  def RFldNTGS : Eq(L, RFldNTG(A0(LN, LC(4)), S(Z), LC(1)), LC(4)) := refl
  def RFldITI (k : Nat) (l : L) : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = LBox(n); match l { LN => m, LC(h) => m, }), A1 => LN, })
  def RFldITIV : Eq(L, RFldITI(Z, LN), LC(3)) := refl
  def RFldITG (x : B2) (k : Nat) (l : L) : L := match x { A0(n, m) => (let y = LBox(n); match l { LN => m, LC(h) => m, }), A1 => LN, }
  def RFldITGZ : Eq(L, RFldITG(A0(LN, LC(3)), Z, LN), LC(3)) := refl
  def RFldITGS : Eq(L, RFldITG(A0(LN, LC(4)), S(Z), LC(1)), LC(4)) := refl
  def RSeqNKI (k : Nat) (l : L) : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = (Z; n); let w = match Z { Z => Z, S(j) => Z, }; m), A1 => LN, })
  def RSeqNKIV : Eq(L, RSeqNKI(Z, LN), LC(3)) := refl
  def RSeqNKG (x : B2) (k : Nat) (l : L) : L := match x { A0(n, m) => (let y = (Z; n); let w = match Z { Z => Z, S(j) => Z, }; m), A1 => LN, }
  def RSeqNKGZ : Eq(L, RSeqNKG(A0(LN, LC(3)), Z, LN), LC(3)) := refl
  def RSeqNKGS : Eq(L, RSeqNKG(A0(LN, LC(4)), S(Z), LC(1)), LC(4)) := refl
  def RSeqNUI (k : Nat) (l : L) : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = (Z; n); let w = match k { Z => Z, S(j) => Z, }; m), A1 => LN, })
  def RSeqNUIV : Eq(L, RSeqNUI(Z, LN), LC(3)) := refl
  def RSeqNUG (x : B2) (k : Nat) (l : L) : L := match x { A0(n, m) => (let y = (Z; n); let w = match k { Z => Z, S(j) => Z, }; m), A1 => LN, }
  def RSeqNUGZ : Eq(L, RSeqNUG(A0(LN, LC(3)), Z, LN), LC(3)) := refl
  def RSeqNUGS : Eq(L, RSeqNUG(A0(LN, LC(4)), S(Z), LC(1)), LC(4)) := refl
  def RSeqIKI (k : Nat) (l : L) : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = (Z; n); let w = match LN { LN => Z, LC(h) => Z, }; m), A1 => LN, })
  def RSeqIKIV : Eq(L, RSeqIKI(Z, LN), LC(3)) := refl
  def RSeqIKG (x : B2) (k : Nat) (l : L) : L := match x { A0(n, m) => (let y = (Z; n); let w = match LN { LN => Z, LC(h) => Z, }; m), A1 => LN, }
  def RSeqIKGZ : Eq(L, RSeqIKG(A0(LN, LC(3)), Z, LN), LC(3)) := refl
  def RSeqIKGS : Eq(L, RSeqIKG(A0(LN, LC(4)), S(Z), LC(1)), LC(4)) := refl
  def RSeqIUI (k : Nat) (l : L) : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = (Z; n); let w = match l { LN => Z, LC(h) => Z, }; m), A1 => LN, })
  def RSeqIUIV : Eq(L, RSeqIUI(Z, LN), LC(3)) := refl
  def RSeqIUG (x : B2) (k : Nat) (l : L) : L := match x { A0(n, m) => (let y = (Z; n); let w = match l { LN => Z, LC(h) => Z, }; m), A1 => LN, }
  def RSeqIUGZ : Eq(L, RSeqIUG(A0(LN, LC(3)), Z, LN), LC(3)) := refl
  def RSeqIUGS : Eq(L, RSeqIUG(A0(LN, LC(4)), S(Z), LC(1)), LC(4)) := refl
  def RSeqNoI (k : Nat) (l : L) : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = (Z; n); let w = Z; m), A1 => LN, })
  def RSeqNoIV : Eq(L, RSeqNoI(Z, LN), LC(3)) := refl
  def RSeqNoG (x : B2) (k : Nat) (l : L) : L := match x { A0(n, m) => (let y = (Z; n); let w = Z; m), A1 => LN, }
  def RSeqNoGZ : Eq(L, RSeqNoG(A0(LN, LC(3)), Z, LN), LC(3)) := refl
  def RSeqNoGS : Eq(L, RSeqNoG(A0(LN, LC(4)), S(Z), LC(1)), LC(4)) := refl
  def RSeqNTI (k : Nat) (l : L) : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = (Z; n); match k { Z => m, S(j) => m, }), A1 => LN, })
  def RSeqNTIV : Eq(L, RSeqNTI(Z, LN), LC(3)) := refl
  def RSeqNTG (x : B2) (k : Nat) (l : L) : L := match x { A0(n, m) => (let y = (Z; n); match k { Z => m, S(j) => m, }), A1 => LN, }
  def RSeqNTGZ : Eq(L, RSeqNTG(A0(LN, LC(3)), Z, LN), LC(3)) := refl
  def RSeqNTGS : Eq(L, RSeqNTG(A0(LN, LC(4)), S(Z), LC(1)), LC(4)) := refl
  def RSeqITI (k : Nat) (l : L) : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = (Z; n); match l { LN => m, LC(h) => m, }), A1 => LN, })
  def RSeqITIV : Eq(L, RSeqITI(Z, LN), LC(3)) := refl
  def RSeqITG (x : B2) (k : Nat) (l : L) : L := match x { A0(n, m) => (let y = (Z; n); match l { LN => m, LC(h) => m, }), A1 => LN, }
  def RSeqITGZ : Eq(L, RSeqITG(A0(LN, LC(3)), Z, LN), LC(3)) := refl
  def RSeqITGS : Eq(L, RSeqITG(A0(LN, LC(4)), S(Z), LC(1)), LC(4)) := refl
  reject def VMvI (k : Nat) : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = n; let w = match k { Z => (let z = m; Z), S(j) => Z, }; LN), A1 => LN, })
  reject def VMvIV : Eq(L, VMvI(Z), LN) := refl
  reject def VMvG (x : B2) (k : Nat) : L := match x { A0(n, m) => (let y = n; let w = match k { Z => (let z = m; Z), S(j) => Z, }; LN), A1 => LN, }
  reject def VMvGZ : Eq(L, VMvG(A0(LN, LC(3)), Z), LN) := refl
  reject def VMvGS : Eq(L, VMvG(A0(LN, LC(3)), S(Z)), LN) := refl
  reject def VMvRI (k : Nat) : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = n; let w = match k { Z => (let z = m; Z), S(j) => Z, }; m), A1 => LN, })
  reject def VMvRIV : Eq(L, VMvRI(Z), LC(3)) := refl
  reject def VMvRG (x : B2) (k : Nat) : L := match x { A0(n, m) => (let y = n; let w = match k { Z => (let z = m; Z), S(j) => Z, }; m), A1 => LN, }
  reject def VMvRGZ : Eq(L, VMvRG(A0(LN, LC(3)), Z), LC(3)) := refl
  reject def VMvRGS : Eq(L, VMvRG(A0(LN, LC(3)), S(Z)), LC(3)) := refl
  reject def VMvKI (k : Nat) : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = n; let w = match Z { Z => Z, S(j) => (let z = m; Z), }; m), A1 => LN, })
  reject def VMvKIV : Eq(L, VMvKI(Z), LC(3)) := refl
  reject def VMvKG (x : B2) (k : Nat) : L := match x { A0(n, m) => (let y = n; let w = match Z { Z => Z, S(j) => (let z = m; Z), }; m), A1 => LN, }
  reject def VMvKGZ : Eq(L, VMvKG(A0(LN, LC(3)), Z), LC(3)) := refl
  reject def VMvKGS : Eq(L, VMvKG(A0(LN, LC(3)), S(Z)), LC(3)) := refl
  reject def VRfI (k : Nat) : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = n; let w = match k { Z => (n := LN; Z), S(j) => Z, }; m), A1 => LN, })
  reject def VRfIV : Eq(L, VRfI(Z), LC(3)) := refl
  reject def VRfG (x : B2) (k : Nat) : L := match x { A0(n, m) => (let y = n; let w = match k { Z => (n := LN; Z), S(j) => Z, }; m), A1 => LN, }
  reject def VRfGZ : Eq(L, VRfG(A0(LN, LC(3)), Z), LC(3)) := refl
  reject def VRfGS : Eq(L, VRfG(A0(LN, LC(3)), S(Z)), LC(3)) := refl
  -- D183: rejected (accepted before), as at an unknown scrutinee: the inner match is its block's call, which
  -- takes `n` by `&` for the assignment and cannot borrow the moved `n` (Rust accepts the re-initialisation)
  reject def VRfKI (k : Nat) : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = n; let w = match Z { Z => (n := LN; Z), S(j) => Z, }; m), A1 => LN, })
  reject def VRfKG (x : B2) (k : Nat) : L := match x { A0(n, m) => (let y = n; let w = match Z { Z => (n := LN; Z), S(j) => Z, }; m), A1 => LN, }
  reject def VRfKnI (k : Nat) : L := (let x = A0(LN, LC(3)); match x { A0(n, m) => (let y = n; let w = match Z { Z => (n := LN; Z), S(j) => Z, }; n), A1 => LN, })
  reject def VRfKnIV : Eq(L, VRfKnI(Z), LN) := refl
  reject def VRfKnG (x : B2) (k : Nat) : L := match x { A0(n, m) => (let y = n; let w = match Z { Z => (n := LN; Z), S(j) => Z, }; n), A1 => LN, }
  reject def VRfKnGZ : Eq(L, VRfKnG(A0(LN, LC(3)), Z), LN) := refl
  reject def VRfKnGS : Eq(L, VRfKnG(A0(LN, LC(3)), S(Z)), LN) := refl
  def DI (k : Nat) : L := (let x = A2(LC2(LC(5)), LC(3)); match x { A2(n, m) => match n { LN2 => m, LC2(h) => (let y = h; let w = match k { Z => Z, S(j) => Z, }; m), }, A3 => LN, })
  def DIV : Eq(L, DI(Z), LC(3)) := refl
  def DG (x : B3) (k : Nat) : L := match x { A2(n, m) => match n { LN2 => m, LC2(h) => (let y = h; let w = match k { Z => Z, S(j) => Z, }; m), }, A3 => LN, }
  def DGZ : Eq(L, DG(A2(LC2(LC(5)), LC(3)), Z), LC(3)) := refl
}

#guard (run "JoinEntry" JoinEntry).rejectedWith [
  ("VMvI", "[Read] x was partly moved out (D53)"),
  ("VMvIV", "unknown constant VMvI"),
  ("VMvG", "[Read] x was partly moved out (D53)"),
  ("VMvGZ", "unknown constant VMvG"),
  ("VMvGS", "unknown constant VMvG"),
  ("VMvRI", "[Read] x was partly moved out (D53)"),
  ("VMvRIV", "unknown constant VMvRI"),
  ("VMvRG", "[Read] x was partly moved out (D53)"),
  ("VMvRGZ", "unknown constant VMvRG"),
  ("VMvRGS", "unknown constant VMvRG"),
  ("VMvKI", "[Read] x was partly moved out (D53)"),
  ("VMvKIV", "unknown constant VMvKI"),
  ("VMvKG", "[Read] x was partly moved out (D53)"),
  ("VMvKGZ", "unknown constant VMvKG"),
  ("VMvKGS", "unknown constant VMvKG"),
  ("VRfI", "[Borrow] x.n was moved out (borrowing ⊥)"),
  ("VRfIV", "unknown constant VRfI"),
  ("VRfG", "[Borrow] x.n was moved out (borrowing ⊥)"),
  ("VRfGZ", "unknown constant VRfG"),
  ("VRfGS", "unknown constant VRfG"),
  ("VRfKnI", "[Borrow] x.n was moved out (borrowing ⊥)"),
  ("VRfKnIV", "unknown constant VRfKnI"),
  ("VRfKnG", "[Borrow] x.n was moved out (borrowing ⊥)"),
  ("VRfKnGZ", "unknown constant VRfKnG"),
  ("VRfKnGS", "unknown constant VRfKnG"),
  ("VRfKI", "[Borrow] x.n was moved out (borrowing ⊥)"),
  ("VRfKG", "[Borrow] x.n was moved out (borrowing ⊥)")]

/-! ### A split in tail position ends with the join (D119)

When a match is the last thing a body does, the checker meets it on three paths: on a known
constructor (`checkTailAt`: the arm, then the join, `joinCont`), in a call's run of the body
(`runBodyCore`: the arm, then the join, `joinDrop`), and on an unknown at the generic call
(the split, [Split]). Before D119 the split ran each world's arm with no join, so the generic call
of `Ag` ended its worlds with `n ↦ Z` and `n ↦ S(⊥)`, while the other two paths, and the
consistency proof's reference run, end with `n` moved. Each world's arm now ends with the join.

The table, one shape per letter: the generic definition (`…g`, the split), the same body with the
scrutinee a `let`-bound known constructor (`…i<C>`, one per constructor) and calls with known
arguments (`…c<C>`, each with its value by `refl`, `…c<C>_v`). The shapes: the lead's example
(`A`); arms that move different parts (`B`); a dependent return type that mentions the matched
parameter (`C`); a result that is a borrow passed in by a parameter, whole, reborrowed, through a
`let` or a field (`D`); nested tail matches (`F`, the calls fixing both scrutinees); a lambda's body (`M`); tail matches
under `let` and `;`, with local borrows and reborrows (`G`); `matchInd` with fields, through a borrow
and with a dependent field (`H`); a closure in an arm (`K`); a stuck program as scrutinee,
generalised and split (`J`); an `Id` result (`E`, an erased body: no join on any path); a match on
a proof (`I`, by type: no join on any path, as `evalMatchByType` has none). Every row is accepted
before and after, with the same values: the hunt found no verdict or value that differs between
the paths, only one message (`JoinPrefix.TU`, above). The guard reads the derivation's [Join]
lines: the generic definition's are its twins' in constructor order, and each call's run (at call
depth 1) drops what its twin drops. On main before D119, 30 of the 33 shapes' generic definitions
dropped nothing. Generated by `ochr/core/probes/split-join/gen.py`. -/

ochr SplitJoin uses Nats {
  def TF (n : Nat) : Type := match n { Z => Nat, S _ => Unit }
  def Ag (n : Nat) : Nat := match n { Z => Z, S m => m }
  def AiZ (u : Unit) : Nat := (let n = Z; match n { Z => Z, S m => m })
  def AiS (u : Unit) : Nat := (let n = S(S(Z)); match n { Z => Z, S m => m })
  def AcZ : Nat := Ag(Z)
  def AcZ_v : Eq(Nat, AcZ, Z) := refl
  def AcS : Nat := Ag(S(S(Z)))
  def AcS_v : Eq(Nat, AcS, S(Z)) := refl
  def Bg (n : Nat) (p : Nat × Nat) : Nat := match n { Z => p.0, S _ => p.1 }
  def BiZ (p : Nat × Nat) : Nat := (let n = Z; match n { Z => p.0, S _ => p.1 })
  def BiS (p : Nat × Nat) : Nat := (let n = S(Z); match n { Z => p.0, S _ => p.1 })
  def BcZ : Nat := Bg(Z, (1, 2))
  def BcZ_v : Eq(Nat, BcZ, 1) := refl
  def BcS : Nat := Bg(S(Z), (1, 2))
  def BcS_v : Eq(Nat, BcS, 2) := refl
  def B2g (n : Nat) (p : Nat × Nat) : Nat × Nat := match n { Z => (let a = p.0; (a, Z)), S _ => p }
  def B2iZ (p : Nat × Nat) : Nat × Nat := (let n = Z; match n { Z => (let a = p.0; (a, Z)), S _ => p })
  def B2iS (p : Nat × Nat) : Nat × Nat := (let n = S(Z); match n { Z => (let a = p.0; (a, Z)), S _ => p })
  def B2cZ : Nat × Nat := B2g(Z, (1, 2))
  def B2cZ_v : Eq(Nat × Nat, B2cZ, (1, 0)) := refl
  def B2cS : Nat × Nat := B2g(S(Z), (1, 2))
  def B2cS_v : Eq(Nat × Nat, B2cS, (1, 2)) := refl
  def B3g (n : Nat) (p : Nat × Nat) : Nat × Nat := match n { Z => (let a = p.0; p.0 := S(a); p), S _ => (let b = p.1; (Z, b)) }
  def B3iZ (p : Nat × Nat) : Nat × Nat := (let n = Z; match n { Z => (let a = p.0; p.0 := S(a); p), S _ => (let b = p.1; (Z, b)) })
  def B3iS (p : Nat × Nat) : Nat × Nat := (let n = S(Z); match n { Z => (let a = p.0; p.0 := S(a); p), S _ => (let b = p.1; (Z, b)) })
  def B3cZ : Nat × Nat := B3g(Z, (1, 2))
  def B3cZ_v : Eq(Nat × Nat, B3cZ, (2, 2)) := refl
  def B3cS : Nat × Nat := B3g(S(Z), (1, 2))
  def B3cS_v : Eq(Nat × Nat, B3cS, (0, 2)) := refl
  def Cg (n : Nat) (x : Nat) : TF(n) := match n { Z => x, S m => () }
  def CiZ (x : Nat) : TF(Z) := (let n = Z; match n { Z => x, S m => () })
  def CiS (x : Nat) : TF(S(Z)) := (let n = S(Z); match n { Z => x, S m => () })
  def CcZ : TF(Z) := Cg(Z, 5)
  def CcZ_v : Eq(TF(Z), CcZ, 5) := refl
  def CcS : TF(S(Z)) := Cg(S(Z), 5)
  def CcS_v : Eq(TF(S(Z)), CcS, ()) := refl
  def Dg (n : Nat) (x : &Nat) (y : &Nat) : &Nat := match n { Z => x, S _ => y }
  def DiZ (x : &Nat) (y : &Nat) : &Nat := (let n = Z; match n { Z => x, S _ => y })
  def DiS (x : &Nat) (y : &Nat) : &Nat := (let n = S(Z); match n { Z => x, S _ => y })
  def DcZ : Nat := (let a = 1; let b = 2; let r = Dg(Z, &a, &b); clone(*r))
  def DcZ_v : Eq(Nat, DcZ, 1) := refl
  def DcS : Nat := (let a = 1; let b = 2; let r = Dg(S(Z), &a, &b); clone(*r))
  def DcS_v : Eq(Nat, DcS, 2) := refl
  def D2g (n : Nat) (x : &Nat) (y : &Nat) : &Nat := match n { Z => &*x, S _ => (let q = x; y) }
  def D2iZ (x : &Nat) (y : &Nat) : &Nat := (let n = Z; match n { Z => &*x, S _ => (let q = x; y) })
  def D2iS (x : &Nat) (y : &Nat) : &Nat := (let n = S(Z); match n { Z => &*x, S _ => (let q = x; y) })
  def D2cZ : Nat := (let a = 1; let b = 2; let r = D2g(Z, &a, &b); clone(*r))
  def D2cZ_v : Eq(Nat, D2cZ, 1) := refl
  def D2cS : Nat := (let a = 1; let b = 2; let r = D2g(S(Z), &a, &b); clone(*r))
  def D2cS_v : Eq(Nat, D2cS, 2) := refl
  def D3g (n : Nat) (x : &Nat) (y : &Nat) : &Nat := (let r = x; match n { Z => r, S _ => y })
  def D3iZ (x : &Nat) (y : &Nat) : &Nat := (let n = Z; (let r = x; match n { Z => r, S _ => y }))
  def D3iS (x : &Nat) (y : &Nat) : &Nat := (let n = S(Z); (let r = x; match n { Z => r, S _ => y }))
  def D3cZ : Nat := (let a = 1; let b = 2; let r = D3g(Z, &a, &b); clone(*r))
  def D3cZ_v : Eq(Nat, D3cZ, 1) := refl
  def D3cS : Nat := (let a = 1; let b = 2; let r = D3g(S(Z), &a, &b); clone(*r))
  def D3cS_v : Eq(Nat, D3cS, 2) := refl
  def D4g (n : Nat) (x : &(Nat × Nat)) (y : &Nat) : &Nat := match n { Z => &(*x).0, S _ => (let q = x; y) }
  def D4iZ (x : &(Nat × Nat)) (y : &Nat) : &Nat := (let n = Z; match n { Z => &(*x).0, S _ => (let q = x; y) })
  def D4iS (x : &(Nat × Nat)) (y : &Nat) : &Nat := (let n = S(Z); match n { Z => &(*x).0, S _ => (let q = x; y) })
  def D4cZ : Nat := (let a = (1, 3); let b = 2; let r = D4g(Z, &a, &b); clone(*r))
  def D4cZ_v : Eq(Nat, D4cZ, 1) := refl
  def D4cS : Nat := (let a = (1, 3); let b = 2; let r = D4g(S(Z), &a, &b); clone(*r))
  def D4cS_v : Eq(Nat, D4cS, 2) := refl
  def D5g (n : Nat) (x : &(Nat × Nat)) (y : &Nat) : &Nat := (let r = &(*x).1; match n { Z => &(*x).0, S _ => (*r := Z; y) })
  def D5iZ (x : &(Nat × Nat)) (y : &Nat) : &Nat := (let n = Z; (let r = &(*x).1; match n { Z => &(*x).0, S _ => (*r := Z; y) }))
  def D5iS (x : &(Nat × Nat)) (y : &Nat) : &Nat := (let n = S(Z); (let r = &(*x).1; match n { Z => &(*x).0, S _ => (*r := Z; y) }))
  def D5cZ : Nat := (let a = (1, 3); let b = 2; let r = D5g(Z, &a, &b); clone(*r))
  def D5cZ_v : Eq(Nat, D5cZ, 1) := refl
  def D5cS : Nat := (let a = (1, 3); let b = 2; let r = D5g(S(Z), &a, &b); clone(*r))
  def D5cS_v : Eq(Nat, D5cS, 2) := refl
  def D6g (n : Nat) (x : &Nat) (y : &Nat) : &Nat := (let r = &*x; match n { Z => r, S _ => (let q = x; y) })
  def D6iZ (x : &Nat) (y : &Nat) : &Nat := (let n = Z; (let r = &*x; match n { Z => r, S _ => (let q = x; y) }))
  def D6iS (x : &Nat) (y : &Nat) : &Nat := (let n = S(Z); (let r = &*x; match n { Z => r, S _ => (let q = x; y) }))
  def D6cZ : Nat := (let a = 1; let b = 2; let r = D6g(Z, &a, &b); clone(*r))
  def D6cZ_v : Eq(Nat, D6cZ, 1) := refl
  def D6cS : Nat := (let a = 1; let b = 2; let r = D6g(S(Z), &a, &b); clone(*r))
  def D6cS_v : Eq(Nat, D6cS, 2) := refl
  def Gg (n : Nat) (a : Nat) : Nat := (let b = a; match n { Z => b, S _ => Z })
  def GiZ (a : Nat) : Nat := (let n = Z; (let b = a; match n { Z => b, S _ => Z }))
  def GiS (a : Nat) : Nat := (let n = S(Z); (let b = a; match n { Z => b, S _ => Z }))
  def GcZ : Nat := Gg(Z, 4)
  def GcZ_v : Eq(Nat, GcZ, 4) := refl
  def GcS : Nat := Gg(S(Z), 4)
  def GcS_v : Eq(Nat, GcS, 0) := refl
  def G2g (n : Nat) (a : Nat) (x : &Nat) : Nat := (*x := Z; match n { Z => a, S _ => Z })
  def G2iZ (a : Nat) (x : &Nat) : Nat := (let n = Z; (*x := Z; match n { Z => a, S _ => Z }))
  def G2iS (a : Nat) (x : &Nat) : Nat := (let n = S(Z); (*x := Z; match n { Z => a, S _ => Z }))
  def G2cZ : Nat := (let c = 1; G2g(Z, 4, &c))
  def G2cZ_v : Eq(Nat, G2cZ, 4) := refl
  def G2cS : Nat := (let c = 1; G2g(S(Z), 4, &c))
  def G2cS_v : Eq(Nat, G2cS, 0) := refl
  def G3g (n : Nat) (a : Nat) : Nat := (let r = &a; match n { Z => (*r := S(Z); Z), S _ => a })
  def G3iZ (a : Nat) : Nat := (let n = Z; (let r = &a; match n { Z => (*r := S(Z); Z), S _ => a }))
  def G3iS (a : Nat) : Nat := (let n = S(Z); (let r = &a; match n { Z => (*r := S(Z); Z), S _ => a }))
  def G3cZ : Nat := G3g(Z, 4)
  def G3cZ_v : Eq(Nat, G3cZ, 0) := refl
  def G3cS : Nat := G3g(S(Z), 4)
  def G3cS_v : Eq(Nat, G3cS, 4) := refl
  def G4g (n : Nat) (a : Nat) : Nat := (let r = &a; match n { Z => (let q = r; Z), S _ => a })
  def G4iZ (a : Nat) : Nat := (let n = Z; (let r = &a; match n { Z => (let q = r; Z), S _ => a }))
  def G4iS (a : Nat) : Nat := (let n = S(Z); (let r = &a; match n { Z => (let q = r; Z), S _ => a }))
  def G4cZ : Nat := G4g(Z, 4)
  def G4cZ_v : Eq(Nat, G4cZ, 0) := refl
  def G4cS : Nat := G4g(S(Z), 4)
  def G4cS_v : Eq(Nat, G4cS, 4) := refl
  def G5g (n : Nat) (x : &Nat) (a : Nat) : Nat := (let r = &*x; match n { Z => (let q = x; a), S _ => (*r := a; Z) })
  def G5iZ (x : &Nat) (a : Nat) : Nat := (let n = Z; (let r = &*x; match n { Z => (let q = x; a), S _ => (*r := a; Z) }))
  def G5iS (x : &Nat) (a : Nat) : Nat := (let n = S(Z); (let r = &*x; match n { Z => (let q = x; a), S _ => (*r := a; Z) }))
  def G5cZ : Nat := (let c = 1; let k = G5g(Z, &c, 7); clone(c))
  def G5cZ_v : Eq(Nat, G5cZ, 1) := refl
  def G5cS : Nat := (let c = 1; let k = G5g(S(Z), &c, 7); clone(c))
  def G5cS_v : Eq(Nat, G5cS, 7) := refl
  def G6g (n : Nat) (x : &Nat) (a : Nat) : Nat := (let r = x; match n { Z => (*r := a; Z), S _ => (let q = r; a) })
  def G6iZ (x : &Nat) (a : Nat) : Nat := (let n = Z; (let r = x; match n { Z => (*r := a; Z), S _ => (let q = r; a) }))
  def G6iS (x : &Nat) (a : Nat) : Nat := (let n = S(Z); (let r = x; match n { Z => (*r := a; Z), S _ => (let q = r; a) }))
  def G6cZ : Nat := (let c = 1; let k = G6g(Z, &c, 7); clone(c))
  def G6cZ_v : Eq(Nat, G6cZ, 7) := refl
  def G6cS : Nat := (let c = 1; let k = G6g(S(Z), &c, 7); clone(c))
  def G6cS_v : Eq(Nat, G6cS, 1) := refl
  def G7g (n : Nat) (a : Nat) : Nat := (let r = &a; let s = &*r; match n { Z => (*s := 5; Z), S _ => (let q = r; a) })
  def G7iZ (a : Nat) : Nat := (let n = Z; (let r = &a; let s = &*r; match n { Z => (*s := 5; Z), S _ => (let q = r; a) }))
  def G7iS (a : Nat) : Nat := (let n = S(Z); (let r = &a; let s = &*r; match n { Z => (*s := 5; Z), S _ => (let q = r; a) }))
  def G7cZ : Nat := G7g(Z, 4)
  def G7cZ_v : Eq(Nat, G7cZ, 0) := refl
  def G7cS : Nat := G7g(S(Z), 4)
  def G7cS_v : Eq(Nat, G7cS, 4) := refl
  def Fg (n : Nat) (k : Nat) (a : Nat) (b : Nat) : Nat := match n { Z => match k { Z => a, S _ => b }, S _ => Z }
  def FiZ (k : Nat) (a : Nat) (b : Nat) : Nat := (let n = Z; match n { Z => match k { Z => a, S _ => b }, S _ => Z })
  def FiS (k : Nat) (a : Nat) (b : Nat) : Nat := (let n = S(Z); match n { Z => match k { Z => a, S _ => b }, S _ => Z })
  def FcZZ : Nat := Fg(Z, Z, 1, 2)
  def FcZZ_v : Eq(Nat, FcZZ, 1) := refl
  def FcZS : Nat := Fg(Z, S(Z), 1, 2)
  def FcZS_v : Eq(Nat, FcZS, 2) := refl
  def FcSZ : Nat := Fg(S(Z), Z, 1, 2)
  def FcSZ_v : Eq(Nat, FcSZ, 0) := refl
  def F2g (n : Nat) (k : Nat) (x : &Nat) (y : &Nat) : &Nat := match n { Z => match k { Z => x, S _ => &*y }, S _ => (let q = x; y) }
  def F2iZ (k : Nat) (x : &Nat) (y : &Nat) : &Nat := (let n = Z; match n { Z => match k { Z => x, S _ => &*y }, S _ => (let q = x; y) })
  def F2iS (k : Nat) (x : &Nat) (y : &Nat) : &Nat := (let n = S(Z); match n { Z => match k { Z => x, S _ => &*y }, S _ => (let q = x; y) })
  def F2cZZ : Nat := (let a = 1; let b = 2; let r = F2g(Z, Z, &a, &b); clone(*r))
  def F2cZZ_v : Eq(Nat, F2cZZ, 1) := refl
  def F2cZS : Nat := (let a = 1; let b = 2; let r = F2g(Z, S(Z), &a, &b); clone(*r))
  def F2cZS_v : Eq(Nat, F2cZS, 2) := refl
  def F2cSZ : Nat := (let a = 1; let b = 2; let r = F2g(S(Z), Z, &a, &b); clone(*r))
  def F2cSZ_v : Eq(Nat, F2cSZ, 2) := refl
  def Mg (u : Unit) : Nat → Nat := λ(n : Nat) : Nat => match n { Z => Z, S m => m }
  def MiZ (u : Unit) : Nat → Nat := λ(k : Nat) : Nat => (let n = Z; match n { Z => Z, S m => m })
  def MiS (u : Unit) : Nat → Nat := λ(k : Nat) : Nat => (let n = S(S(Z)); match n { Z => Z, S m => m })
  def McZ : Nat := (let f = Mg(()); f(Z))
  def McZ_v : Eq(Nat, McZ, Z) := refl
  def McS : Nat := (let f = Mg(()); f(S(S(Z))))
  def McS_v : Eq(Nat, McS, S(Z)) := refl
}

ochr SplitJoinInd uses Nats {
  inductive Ch := L(u : Nat) | R(v : Nat)
  inductive NBox (k : Nat) := MkNBox(v : Nat)
  inductive DV := DNil | DCons(k : Nat, b : NBox(k))
  inductive Or2 (A : Prop) (B : Prop) : Prop := Inl(a : A) | Inr(b : B)
  def J1 (n : Nat) : Nat by n := match n { Z => Z, S m => S(J1(m)) }
  def Hg (c : Ch) (a : Nat) : Nat := match c { L(u) => u, R(v) => a }
  def HiL (a : Nat) : Nat := (let c = L(S(Z)); match c { L(u) => u, R(v) => a })
  def HiR (a : Nat) : Nat := (let c = R(S(Z)); match c { L(u) => u, R(v) => a })
  def HcL : Nat := Hg(L(S(Z)), 5)
  def HcL_v : Eq(Nat, HcL, 1) := refl
  def HcR : Nat := Hg(R(S(Z)), 5)
  def HcR_v : Eq(Nat, HcR, 5) := refl
  def H1g (c : &Ch) (a : Nat) : Nat := match *c { L(u) => clone(u), R(v) => a }
  def H1iL (a : Nat) : Nat := (let c0 = L(S(Z)); let c = &c0; match *c { L(u) => clone(u), R(v) => a })
  def H1iR (a : Nat) : Nat := (let c0 = R(S(Z)); let c = &c0; match *c { L(u) => clone(u), R(v) => a })
  def H1cL : Nat := (let c0 = L(S(Z)); H1g(&c0, 5))
  def H1cL_v : Eq(Nat, H1cL, 1) := refl
  def H1cR : Nat := (let c0 = R(S(Z)); H1g(&c0, 5))
  def H1cR_v : Eq(Nat, H1cR, 5) := refl
  def H2g (c : &Ch) (a : Nat) : Unit := match *c { L(u) => (u := a; ()), R(v) => () }
  def H2iL (a : Nat) : Unit := (let c0 = L(S(Z)); let c = &c0; match *c { L(u) => (u := a; ()), R(v) => () })
  def H2iR (a : Nat) : Unit := (let c0 = R(S(Z)); let c = &c0; match *c { L(u) => (u := a; ()), R(v) => () })
  def H2cL : Ch := (let c0 = L(S(Z)); H2g(&c0, 5); c0)
  def H2cL_v : Eq(Ch, H2cL, L(5)) := refl
  def H2cR : Ch := (let c0 = R(S(Z)); H2g(&c0, 5); c0)
  def H2cR_v : Eq(Ch, H2cR, R(1)) := refl
  def H3g (t : DV) (a : Nat) : Nat := match t { DNil => a, DCons(k, b) => k }
  def H3iN (a : Nat) : Nat := (let t = DNil; match t { DNil => a, DCons(k, b) => k })
  def H3iC (a : Nat) : Nat := (let t = DCons(S(Z), MkNBox[S(Z)](3)); match t { DNil => a, DCons(k, b) => k })
  def H3cN : Nat := H3g(DNil, 4)
  def H3cN_v : Eq(Nat, H3cN, 4) := refl
  def H3cC : Nat := H3g(DCons(S(Z), MkNBox[S(Z)](3)), 4)
  def H3cC_v : Eq(Nat, H3cC, 1) := refl
  def H4g (t : DV) (a : Nat) : Nat := match t { DNil => a, DCons(k, b) => match b { MkNBox(v) => v } }
  def H4iN (a : Nat) : Nat := (let t = DNil; match t { DNil => a, DCons(k, b) => match b { MkNBox(v) => v } })
  def H4iC (a : Nat) : Nat := (let t = DCons(S(Z), MkNBox[S(Z)](3)); match t { DNil => a, DCons(k, b) => match b { MkNBox(v) => v } })
  def H4cN : Nat := H4g(DNil, 4)
  def H4cN_v : Eq(Nat, H4cN, 4) := refl
  def H4cC : Nat := H4g(DCons(S(Z), MkNBox[S(Z)](3)), 4)
  def H4cC_v : Eq(Nat, H4cC, 3) := refl
  def H5g (t : &DV) (a : Nat) : Nat := match *t { DNil => a, DCons(k, b) => clone(k) }
  def H5iN (a : Nat) : Nat := (let t0 = DNil; let t = &t0; match *t { DNil => a, DCons(k, b) => clone(k) })
  def H5iC (a : Nat) : Nat := (let t0 = DCons(S(Z), MkNBox[S(Z)](3)); let t = &t0; match *t { DNil => a, DCons(k, b) => clone(k) })
  def H5cN : Nat := (let t0 = DNil; H5g(&t0, 4))
  def H5cN_v : Eq(Nat, H5cN, 4) := refl
  def H5cC : Nat := (let t0 = DCons(S(Z), MkNBox[S(Z)](3)); H5g(&t0, 4))
  def H5cC_v : Eq(Nat, H5cC, 1) := refl
  def H6g (t : &DV) (a : Nat) : Unit := match *t { DNil => (let q = a; ()), DCons(k, b) => (k := a; b := MkNBox[clone(k)](Z); ()) }
  def H6iN (a : Nat) : Unit := (let t0 = DNil; let t = &t0; match *t { DNil => (let q = a; ()), DCons(k, b) => (k := a; b := MkNBox[clone(k)](Z); ()) })
  def H6iC (a : Nat) : Unit := (let t0 = DCons(S(Z), MkNBox[S(Z)](3)); let t = &t0; match *t { DNil => (let q = a; ()), DCons(k, b) => (k := a; b := MkNBox[clone(k)](Z); ()) })
  def H6cN : DV := (let t0 = DNil; H6g(&t0, 4); t0)
  def H6cN_v : Eq(DV, H6cN, DNil) := refl
  def H6cC : DV := (let t0 = DCons(S(Z), MkNBox[S(Z)](3)); H6g(&t0, 4); t0)
  def H6cC_v : Eq(DV, H6cC, DCons(4, MkNBox[4](0))) := refl
  def Kg (n : Nat) (a : Nat) : Nat → Nat := match n { Z => λ(k : Nat) : Nat => clone(a), S _ => λ(k : Nat) : Nat => k }
  def KiZ (a : Nat) : Nat → Nat := (let n = Z; match n { Z => λ(k : Nat) : Nat => clone(a), S _ => λ(k : Nat) : Nat => k })
  def KiS (a : Nat) : Nat → Nat := (let n = S(Z); match n { Z => λ(k : Nat) : Nat => clone(a), S _ => λ(k : Nat) : Nat => k })
  def KcZ : Nat := (let f = Kg(Z, 4); f(2))
  def KcZ_v : Eq(Nat, KcZ, 4) := refl
  def KcS : Nat := (let f = Kg(S(Z), 4); f(2))
  def KcS_v : Eq(Nat, KcS, 2) := refl
  def K2g (n : Nat) (a : Nat) (b : Nat) : Nat × (Nat → Nat) := match n { Z => (b, λ(k : Nat) : Nat => clone(a)), S _ => (a, λ(k : Nat) : Nat => k) }
  def K2iZ (a : Nat) (b : Nat) : Nat × (Nat → Nat) := (let n = Z; match n { Z => (b, λ(k : Nat) : Nat => clone(a)), S _ => (a, λ(k : Nat) : Nat => k) })
  def K2iS (a : Nat) (b : Nat) : Nat × (Nat → Nat) := (let n = S(Z); match n { Z => (b, λ(k : Nat) : Nat => clone(a)), S _ => (a, λ(k : Nat) : Nat => k) })
  def K2cZ : Nat := (let p = K2g(Z, 4, 5); clone(p.0))
  def K2cZ_v : Eq(Nat, K2cZ, 5) := refl
  def K2cS : Nat := (let p = K2g(S(Z), 4, 5); clone(p.0))
  def K2cS_v : Eq(Nat, K2cS, 4) := refl
  def Jg (n : Nat) (a : Nat) : Nat := (let m = J1(n); match m { Z => a, S _ => Z })
  def JiZ (a : Nat) : Nat := (let n = Z; (let m = J1(n); match m { Z => a, S _ => Z }))
  def JiS (a : Nat) : Nat := (let n = S(Z); (let m = J1(n); match m { Z => a, S _ => Z }))
  def JcZ : Nat := Jg(Z, 5)
  def JcZ_v : Eq(Nat, JcZ, 5) := refl
  def JcS : Nat := Jg(S(Z), 5)
  def JcS_v : Eq(Nat, JcS, 0) := refl
  def MovesAt (n : Nat) (x : Nat) : Prop := Id(Unit, (let r = &x; match n { Z => (let y = x; ()), S _ => () }), (let r = &x; let y = x; ()))
  def Eg (n : Nat) (x : Nat) : MovesAt(n, x) := match n { Z => refl, S _ => (let q = x; refl) }
  def EiZ (x : Nat) : MovesAt(Z, x) := (let n = Z; match n { Z => refl, S _ => (let q = x; refl) })
  def EiS (x : Nat) : MovesAt(S(Z), x) := (let n = S(Z); match n { Z => refl, S _ => (let q = x; refl) })
  def EcS : MovesAt(S(Z), 3) := Eg(S(Z), 3)
  def Ig (h : Or2(True, True)) (x : Nat) : True := match h { Inl(a) => (let q = x; a), Inr(b) => b }
  def IiL (x : Nat) : True := (let h = Inl[True, True](I); match h { Inl(a) => (let q = x; a), Inr(b) => b })
  def IiR (x : Nat) : True := (let h = Inr[True, True](I); match h { Inl(a) => (let q = x; a), Inr(b) => b })
  def IcL : True := Ig(Inl[True, True](I), 3)
  def IcR : True := Ig(Inr[True, True](I), 3)
}

/-- The [Join] lines of `name`'s derivation (`Config.derivation`, two spaces a call level) at call
depth `d`, unindented. -/
def joinLinesAt (r : Report) (name : String) (d : Nat) : List String :=
  match r.rows.find? (·.name == name) with
  | some row => row.trace.toList.filterMap fun
      | .line s => if ("".pushn ' ' (2 * d) ++ "[Join]").isPrefixOf s then some (String.mk (s.toList.drop (2 * d))) else none
      | _ => none
  | none => ["no row " ++ name]

/-- D119's table: each generic definition, its inline twins in constructor order, and each twin
with the calls whose runs it agrees with. -/
def splitJoinTable : List (String × List String × List (String × List String)) := [
  ("Ag", ["AiZ", "AiS"], [("AiZ", ["AcZ"]), ("AiS", ["AcS"])]),
  ("Bg", ["BiZ", "BiS"], [("BiZ", ["BcZ"]), ("BiS", ["BcS"])]),
  ("B2g", ["B2iZ", "B2iS"], [("B2iZ", ["B2cZ"]), ("B2iS", ["B2cS"])]),
  ("B3g", ["B3iZ", "B3iS"], [("B3iZ", ["B3cZ"]), ("B3iS", ["B3cS"])]),
  ("Cg", ["CiZ", "CiS"], [("CiZ", ["CcZ"]), ("CiS", ["CcS"])]),
  ("Dg", ["DiZ", "DiS"], [("DiZ", ["DcZ"]), ("DiS", ["DcS"])]),
  ("D2g", ["D2iZ", "D2iS"], [("D2iZ", ["D2cZ"]), ("D2iS", ["D2cS"])]),
  ("D3g", ["D3iZ", "D3iS"], [("D3iZ", ["D3cZ"]), ("D3iS", ["D3cS"])]),
  ("D4g", ["D4iZ", "D4iS"], [("D4iZ", ["D4cZ"]), ("D4iS", ["D4cS"])]),
  ("D5g", ["D5iZ", "D5iS"], [("D5iZ", ["D5cZ"]), ("D5iS", ["D5cS"])]),
  ("D6g", ["D6iZ", "D6iS"], [("D6iZ", ["D6cZ"]), ("D6iS", ["D6cS"])]),
  ("Gg", ["GiZ", "GiS"], [("GiZ", ["GcZ"]), ("GiS", ["GcS"])]),
  ("G2g", ["G2iZ", "G2iS"], [("G2iZ", ["G2cZ"]), ("G2iS", ["G2cS"])]),
  ("G3g", ["G3iZ", "G3iS"], [("G3iZ", ["G3cZ"]), ("G3iS", ["G3cS"])]),
  ("G4g", ["G4iZ", "G4iS"], [("G4iZ", ["G4cZ"]), ("G4iS", ["G4cS"])]),
  ("G5g", ["G5iZ", "G5iS"], [("G5iZ", ["G5cZ"]), ("G5iS", ["G5cS"])]),
  ("G6g", ["G6iZ", "G6iS"], [("G6iZ", ["G6cZ"]), ("G6iS", ["G6cS"])]),
  ("G7g", ["G7iZ", "G7iS"], [("G7iZ", ["G7cZ"]), ("G7iS", ["G7cS"])]),
  ("Hg", ["HiL", "HiR"], [("HiL", ["HcL"]), ("HiR", ["HcR"])]),
  ("H1g", ["H1iL", "H1iR"], [("H1iL", ["H1cL"]), ("H1iR", ["H1cR"])]),
  ("H2g", ["H2iL", "H2iR"], [("H2iL", ["H2cL"]), ("H2iR", ["H2cR"])]),
  ("H3g", ["H3iN", "H3iC"], [("H3iN", ["H3cN"]), ("H3iC", ["H3cC"])]),
  ("H4g", ["H4iN", "H4iC"], [("H4iN", ["H4cN"]), ("H4iC", ["H4cC"])]),
  ("H5g", ["H5iN", "H5iC"], [("H5iN", ["H5cN"]), ("H5iC", ["H5cC"])]),
  ("H6g", ["H6iN", "H6iC"], [("H6iN", ["H6cN"]), ("H6iC", ["H6cC"])]),
  ("Kg", ["KiZ", "KiS"], [("KiZ", ["KcZ"]), ("KiS", ["KcS"])]),
  ("K2g", ["K2iZ", "K2iS"], [("K2iZ", ["K2cZ"]), ("K2iS", ["K2cS"])]),
  ("Jg", ["JiZ", "JiS"], [("JiZ", ["JcZ"]), ("JiS", ["JcS"])]),
  ("Fg", ["FiZ", "FiS"], [("FiZ", ["FcZZ", "FcZS"]), ("FiS", ["FcSZ"])]),
  ("F2g", ["F2iZ", "F2iS"], [("F2iZ", ["F2cZZ", "F2cZS"]), ("F2iS", ["F2cSZ"])]),
  ("Mg", ["MiZ", "MiS"], [("MiZ", ["McZ"]), ("MiS", ["McS"])]),
  ("Eg", ["EiZ", "EiS"], []),
  ("Ig", ["IiL", "IiR"], [])]

/-- The generic definitions of the table whose paths disagree (none), and their [Join] lines (50,
30 shapes dropping something; none on main before D119). -/
def splitJoinCheck : List String × Nat :=
  let r1 := run "SplitJoin" SplitJoin { derivation := true }
  let r2 := run "SplitJoinInd" SplitJoinInd { derivation := true }
  let r : Report := { program := "SplitJoin", rows := r1.rows ++ r2.rows }
  let bad := splitJoinTable.filterMap fun (g, inl, calls) =>
    let ok := joinLinesAt r g 0 == inl.flatMap (joinLinesAt r · 0) &&
      calls.all fun (i, cs) => cs.flatMap (joinLinesAt r · 1) == joinLinesAt r i 0
    if ok then none else some g
  (bad, splitJoinTable.foldl (fun n (g, _, _) => n + (joinLinesAt r g 0).length) 0)

#guard splitJoinCheck == ([], 50)

/-! The shape most likely to move a verdict: an arm whose result borrows a place another arm moves.
The join's drop of that place is rejected while the result borrows it (D65 at the join,
`dropAtJoin`); before D119 the split did not drop there, and the frame's pop rejected the same
body later, with [Drop]'s message (`Lg` rows), while the known twin (`LiZ`) got [Join]'s. Now both
get [Join]'s. A result that borrows a place only through a borrow another arm moves (a borrow
binding's, `&*r` or `&(*r).0`) is accepted on every path, with the same value (`W` rows), since a
reborrow outlives the binding it was made through. `L3` is the control: no arm moves `a`, so
there is no join, and the pop rejects it on both paths. -/
ochr SplitJoinLent uses Nats {
  reject def L1g (n : Nat) (a : Nat) (y : &Nat) : &Nat := match n { Z => &a, S _ => (let q = a; y) }
  reject def L1iZ (a : Nat) (y : &Nat) : &Nat := (let n = Z; match n { Z => &a, S _ => (let q = a; y) })
  reject def L2g (n : Nat) (y : &Nat) : &Nat := (let a = 5; match n { Z => &a, S _ => (let q = a; y) })
  reject def L2iZ (y : &Nat) : &Nat := (let a = 5; let n = Z; match n { Z => &a, S _ => (let q = a; y) })
  reject def L3g (n : Nat) (a : Nat) (y : &Nat) : &Nat := match n { Z => &a, S _ => y }
  reject def L3iZ (a : Nat) (y : &Nat) : &Nat := (let n = Z; match n { Z => &a, S _ => y })
  reject def L4g (n : Nat) (y : &Nat) : &Nat := (let a = 5; let r = &a; match n { Z => r, S _ => (let q = a; y) })
  reject def L4iZ (y : &Nat) : &Nat := (let a = 5; let r = &a; let n = Z; match n { Z => r, S _ => (let q = a; y) })
  def W2g (n : Nat) (x : &(Nat × Nat)) (y : &Nat) : &Nat := (let r = x; match n { Z => &(*r).0, S m => (let q = r; y) })
  def W2iZ (x : &(Nat × Nat)) (y : &Nat) : &Nat := (let r = x; let n = Z; match n { Z => &(*r).0, S m => (let q = r; y) })
  def W2cZ : Nat := (let a = (1, 3); let b = 2; let s = W2g(Z, &a, &b); clone(*s))
  def W2cZ_v : Eq(Nat, W2cZ, 1) := refl
  def W3g (n : Nat) (x : &(Nat × Nat)) (y : &Nat) : &Nat := (let r = &*x; match n { Z => &(*r).0, S m => (let q = r; y) })
  def W3iZ (x : &(Nat × Nat)) (y : &Nat) : &Nat := (let r = &*x; let n = Z; match n { Z => &(*r).0, S m => (let q = r; y) })
  def W3cZ : Nat := (let a = (1, 3); let b = 2; let s = W3g(Z, &a, &b); clone(*s))
  def W3cZ_v : Eq(Nat, W3cZ, 1) := refl
  def W5g (n : Nat) (x : &(Nat × Nat)) (y : &Nat) : &Nat := (let r = &(*x).0; match n { Z => r, S m => (let a = x; y) })
  def W5iZ (x : &(Nat × Nat)) (y : &Nat) : &Nat := (let r = &(*x).0; let n = Z; match n { Z => r, S m => (let a = x; y) })
  def W5cZ : Nat := (let a = (1, 3); let b = 2; let s = W5g(Z, &a, &b); clone(*s))
  def W5cZ_v : Eq(Nat, W5cZ, 1) := refl
  def W6g (n : Nat) (x : &(Nat × Nat)) (y : &(Nat × Nat)) : &(Nat × Nat) := (let r = x; match n { Z => &*r, S m => (let q = r; y) })
  def W6cZ : Nat := (let a = (1, 3); let b = (2, 4); let s = W6g(Z, &a, &b); clone((*s).0))
  def W6cZ_v : Eq(Nat, W6cZ, 1) := refl
}

#guard (run "SplitJoinLent" SplitJoinLent).rejectedWith [
  ("L1g", "[Join] a is moved by another arm of the match, so it is dropped at the end of this one, while the arm's result borrows it"),
  ("L1iZ", "[Join] a is moved by another arm of the match, so it is dropped at the end of this one, while the arm's result borrows it"),
  ("L2g", "[Join] a is moved by another arm of the match, so it is dropped at the end of this one, while the arm's result borrows it"),
  ("L2iZ", "[Join] a is moved by another arm of the match, so it is dropped at the end of this one, while the arm's result borrows it"),
  ("L3g", "[Drop] a dies while a value in flight borrows it"),
  ("L3iZ", "[Drop] a dies while a value in flight borrows it"),
  ("L4g", "[Join] a is moved by another arm of the match, so it is dropped at the end of this one, while the arm's result borrows it"),
  ("L4iZ", "[Join] a is moved by another arm of the match, so it is dropped at the end of this one, while the arm's result borrows it")]

/-! ## A sealed program whose text holds a loan is not run (D97)

A fill (what a stuck call or block leaves at a place it lends to a returned borrow) holds the
borrow's hole in its text. Running it would write the hole (`*r := loan_k`) in a nested state
that does not hold the borrow, and what it computed could not be observed anyway: the place is
lent, and an access ends the borrow first. So such a program is left sealed, and runs when its last
hole is filled. These programs hit each site that substitutes into a sealed program while a hole
is in its text: [Close] (its fills, and a second stuck call over a returned borrow), a split's
refinement and re-normalisation, [End] with a reborrow that outlives its borrow, and a neutral's
generalisation. They also try to observe a lent place without ending its borrow, through `Id`,
`Eq` and a call. Every verdict is the one main gave before D97. -/

ochr HoleSites uses Nats, Fixtures, StaticEnds {
  def IdN (x : &Nat) : &Nat := x
  def AddTo (x : &Nat) (k : Nat) : Unit := match k { Z => (), S _ => (*x := 7; ()) }
  -- endBorrow: a reborrow of *r outlives r (the content substituted holds a live loan)
  def Reb (n : Nat) (a : Nat) (b : Nat) : Nat := (
    let s = (let r = Pick(clone(n), &a, &b); &*r);
    *s := 3;
    let d = a; d)
  def RebRun : Nat := Reb(0, 1, 2)
  -- a split after a stuck borrow-returning call (refine's substitution and renormAll, with fills)
  def SplitAfter (n : Nat) (a : Nat) (b : Nat) : Nat := (
    let r = Pick(clone(n), &a, &b);
    let z = match n { Z => 0, S m => 1 };
    *r := z;
    let d = a; d)
  def SplitAfterRun0 : Nat := SplitAfter(0, 1, 2)
  def SplitAfterRun1 : Nat := SplitAfter(1, 1, 2)
  -- the same in tail position (the split's arms run to the return)
  def SplitTail (n : Nat) (a : Nat) (b : Nat) : Nat := (
    let r = Pick(clone(n), &a, &b);
    match n { Z => (*r := 5; let d = a; d), S m => (*r := 6; let d = b; d) })
  -- a second stuck call over a returned borrow (closeCall's &T row puts a new hole in old fills)
  def Second (n : Nat) (m : Nat) (a : Nat) (b : Nat) (c : Nat) : Nat := (
    let r = Pick(clone(n), &a, &b);
    let s = Pick(clone(m), r, &c);
    *s := 4;
    let d = a; d)
  def SecondRun : Nat := Second(0, 0, 1, 2, 3)
  def SecondSplit (n : Nat) (m : Nat) (a : Nat) (b : Nat) (c : Nat) : Nat := (
    let r = Pick(clone(n), &a, &b);
    let s = Pick(clone(m), r, &c);
    let z = match m { Z => 0, S k => 1 };
    *s := z;
    let d = c; d)
  -- a neutral substitution into a fill: a stuck call's result generalised by a later match,
  -- while a fill over a live borrow mentions the same program
  def NeutralIn (n : Nat) (a : Nat) (b : Nat) : Nat := (
    let r = Pick(clone(n), &a, &b);
    let k = Add(clone(n), 0);
    let z = match k { Z => 0, S m => 1 };
    *r := z;
    let d = a; d)
  -- reading a lent place without ending its borrow: an Id over the lender in a split world
  reject def ObsLent (n : Nat) (a : Nat) (b : Nat) : Prop := (
    let r = Pick(clone(n), &a, &b);
    match n { Z => Id(Nat, clone(a), 1), S m => True })
  -- ... and an Eq, and a stuck call given the lent place (both end the borrow first)
  def EqLent (n : Nat) (a : Nat) (b : Nat) : Prop := (
    let r = Pick(clone(n), &a, &b);
    let z = match n { Z => 0, S m => 1 };
    Eq(Nat, clone(a), z))
  def CallLent (n : Nat) (k : Nat) (a : Nat) (b : Nat) : Nat := (
    let r = Pick(clone(n), &a, &b);
    AddTo(&a, k);
    let d = a; d)
  reject def CallLentUse (n : Nat) (k : Nat) (a : Nat) (b : Nat) : Nat := (
    let r = Pick(clone(n), &a, &b);
    AddTo(&a, k);
    *r := 1;
    let d = a; d)
}

#guard (run "HoleSites" HoleSites).rejectedWith [
  ("ObsLent", "[Id-typestate] a side of Id ends the borrow r"),
  ("CallLentUse", "no such place *r")]

/-! ## A borrow never ends over a moved-out content, in an observation as anywhere (D98)

Observing a side of `Id` ends every borrow ([Obs]). A side that leaves a borrow's content moved
out (`let z = *r; ()`) is rejected there, as the same code is when it runs (`RunAfterCall`):
[End] requires the content to be whole (D53). Until D98 an observation read such a part as `⊥`
instead; the semantic model cannot follow that through a borrow a call returned, whose backward
function is defined only on whole contents (`ObsBorrowThrough`, found by the proof). Copying with
`clone`, as runtime code must, or refilling the place, is accepted. A statement that ends no
borrow (a side of `Eq`) is unaffected: its moves are undone with its copy. -/

ochr ObsMoved uses Nats, Lists {
  def IdL (x : &List(Nat)) : &List(Nat) := &*x
  -- the witness: both sides reborrow through a borrow a call returned, then move its content out
  reject def ObsBorrowThrough (y : List(Nat)) : Unit := (let r = IdL(&y); let p : Id(Unit, (let w = &*r; let z = *r; ()), (let w = &*r; let z = *r; ())) = refl; ())
  -- its neighbours, changed alike: without the reborrow, after a plain borrow, through a parameter
  reject def ObsAfterCall (y : List(Nat)) : Unit := (let r = IdL(&y); let p : Id(Unit, (let z = *r; ()), (let z = *r; ())) = refl; ())
  reject def ObsAfterBorrow (y : List(Nat)) : Unit := (let r = &y; let p : Id(Unit, (let z = *r; ()), (let z = *r; ())) = refl; ())
  reject def ObsR (r : &List(Nat)) : Id(Unit, (let z = *r; ()), (let z = *r; ())) := refl
  -- ... a result that carries the content out, a field, a side split on an unknown, a nested Id
  reject def TakeBoth (r : &List(Nat)) : Id(List(Nat), *r, *r) := refl
  reject def FieldOpen (r : &Pair(List(Nat), Nat)) : Id(Unit, (let z = (*r).0; ()), (let z = (*r).0; ())) := refl
  reject def SplitSide (n : Nat) (y : List(Nat)) : Unit := (let r = IdL(&y); let p : Id(Unit, match clone(n) { Z => (let z = *r; ()), S m => (let z = *r; ()) }, (let z = *r; ())) = refl; ())
  reject def Nested (r : &List(Nat)) : Id(Prop, Id(Unit, (let z = *r; ()), (let z = *r; ())), True) := refl
  -- unchanged: sides that differ are told apart by the type-state first; a borrow that ends
  -- inside a side, and the same code run rather than observed, were always rejected
  reject def ObsAfterCallCtl (y : List(Nat)) : Unit := (let r = IdL(&y); let p : Id(Unit, (let z = *r; ()), ()) = refl; ())
  reject def ObsInSide (y : List(Nat)) : Id(Unit, (let r = IdL(&y); let z = *r; ()), (let r = IdL(&y); let z = *r; ())) := refl
  reject def ThroughW (y : List(Nat)) : Unit := (let r = IdL(&y); let p : Id(Unit, (let w = &*r; let z = *w; ()), (let w = &*r; let z = *w; ())) = refl; ())
  reject def RunAfterCall (y : List(Nat)) : Unit := (let r = IdL(&y); let z = *r; ())
  -- the rewrites: copy (D68's idiom) or refill
  def ObsBorrowThroughClone (y : List(Nat)) : Unit := (let r = IdL(&y); let p : Id(Unit, (let w = &*r; let z = clone(*r); ()), (let w = &*r; let z = clone(*r); ())) = refl; ())
  def ObsAfterCallClone (y : List(Nat)) : Unit := (let r = IdL(&y); let p : Id(Unit, (let z = clone(*r); ()), (let z = clone(*r); ())) = refl; ())
  def ObsAfterCallRefill (y : List(Nat)) : Unit := (let r = IdL(&y); let p : Id(Unit, (let z = *r; *r := z; ()), (let z = *r; *r := z; ())) = refl; ())
  def ObsRRefill (r : &List(Nat)) : Id(Unit, (let z = *r; *r := Cons(0, z); ()), (let z = *r; *r := Cons(0, z); ())) := refl
  def TakeBothClone (r : &List(Nat)) : Id(List(Nat), clone(*r), clone(*r)) := refl
  def FieldRefill (r : &Pair(List(Nat), Nat)) : Id(Unit, (let z = (*r).0; (*r).0 := z; ()), (let z = (*r).0; (*r).0 := z; ())) := refl
  -- a side of Eq ends no borrow: its move is undone with its copy
  def EqSideVal (r : &List(Nat)) : Eq(List(Nat), *r, *r) := refl
  -- a partial move refilled, another variable read in between (the proof's check 2)
  def PartMove (p : Pair(List(Nat), Nat)) (q : Nat) : Nat := (let r = &p; let z = (*r).0; let w = q; (*r).0 := z; w)
}

#guard (run "ObsMoved" ObsMoved).rejectedWith [
  ("ObsBorrowThrough", "[D53] a borrow ends while its content is partly moved out (⊥)"),
  ("ObsAfterCall", "[D53] a borrow ends while its content is partly moved out (⊥)"),
  ("ObsAfterBorrow", "[D53] a borrow ends while its content is partly moved out (⊥)"),
  ("ObsR", "[D53] a borrow ends while its content is partly moved out (⊥)"),
  ("TakeBoth", "[D53] a borrow ends while its content is partly moved out (⊥)"),
  ("FieldOpen", "[D53] a borrow ends while its content is partly moved out ((⊥, σ"),
  ("SplitSide", "[D53] a borrow ends while its content is partly moved out (⊥)"),
  ("Nested", "[D53] a borrow ends while its content is partly moved out (⊥)"),
  ("ObsAfterCallCtl", "[Id-typestate] the left side of Id leaves moved, through a borrow, *r, the right side does not"),
  ("ObsInSide", "[D53] a borrow ends while its content is partly moved out (⊥)"),
  ("ThroughW", "[D53] a borrow ends while its content is partly moved out (⊥)"),
  ("RunAfterCall", "[D53] a borrow ends while its content is partly moved out (⊥)")]

/-! ## A call's returned borrow is always fresh (D99)

A call whose declared result is a borrow returns the label it reserves for [Lend], whether its
body runs or it closes off. The borrow the body returned is ended into that label: its loans and
marks become the label's. That borrow may be a borrow argument, made before the call (`IdP`, a
`let` of one in `LetP`), a reborrow made in the call (`Reb`), one of several (`PickN`), or the
result of an inner call (`Via`, `IdP(IdP(&y))`). So after the call no label made before it is the
result's, on every path, as in the call's meaning. Before D99 a call that ran returned the
argument's own label, and one that closed off a fresh one (found by the proof:
`Meaning/Regress/ReturnParam.lean`). A renaming of labels changes no value. -/

ochr FreshResult uses Nats {
  def IdP (x : &Nat) : &Nat := x
  def Reb (x : &Nat) : &Nat := &*x
  def LetP (x : &Nat) : &Nat := (let z = x; z)
  def Via (x : &Nat) : &Nat := IdP(x)
  def PickN (n : Nat) (x : &Nat) (y : &Nat) : &Nat := match n { Z => x, S _ => y }
  -- the proof's witness: the callee returns its borrow parameter
  def UseIdP (u : Unit) : Nat := (let y = 2; let r = IdP(&y); *r := 5; y)
  def UseIdP5 : Eq(Nat, UseIdP(()), 5) := refl
  reject def UseIdP2 : Eq(Nat, UseIdP(()), 2) := refl
  -- a reborrow, a `let` of the parameter, through two calls, through a call in the body
  def UseReb : Eq(Nat, (let y = 2; let r = Reb(&y); *r := 5; y), 5) := refl
  def UseLetP : Eq(Nat, (let y = 2; let r = LetP(&y); *r := 5; y), 5) := refl
  def UseTwice : Eq(Nat, (let y = 2; let r = IdP(IdP(&y)); *r := 5; y), 5) := refl
  def UseVia : Eq(Nat, (let y = 2; let r = Via(&y); *r := 5; y), 5) := refl
  -- one of several, computed: both places are lent to the result
  def UsePick (n : Nat) : Nat := (let a = 1; let b = 2; let r = PickN(n, &a, &b); *r := 5; Add(a, b))
  def UsePick0 : Eq(Nat, UsePick(0), 7) := refl
  def UsePick1 : Eq(Nat, UsePick(1), 6) := refl
  reject def UsePickWrong : Eq(Nat, UsePick(0), 6) := refl
  -- the generic call closes `PickN(n, …)` off; a split on `n` refines it, and it runs
  def Pk (n : Nat) : Nat := match n { Z => 7, S _ => 6 }
  def UsePickSplit (n : Nat) : Eq(Nat, UsePick(n), Pk(n)) := match n { Z => refl, S m => refl }
}

#guard (run "FreshResult" FreshResult).rejectedWith [
  ("UseIdP2", "the body of UseIdP2 has type ⊤, but the goal is False"),
  ("UsePickWrong", "the body of UsePickWrong has type ⊤, but the goal is False")]

-- The property itself, read off the checker's state at a hole after the call: `&y` makes the
-- label 0, the call reserves 1, and the result is 1, not 0 (before D99: `lent_0 loan_0`,
-- `borrow_0 2`). Through two calls the result is the outer call's label 2; a reborrow made in
-- the callee (label 2) is ended into the call's label 1.
#guard_msgs (drop warning) in
ochr FreshResultAt uses Nats {
  def IdP (x : &Nat) : &Nat := x
  def Reb (x : &Nat) : &Nat := &*x
  def At1 (u : Unit) : Nat := (let y = 2; let r = IdP(&y); ?)
  def At2 (u : Unit) : Nat := (let y = 2; let r = IdP(IdP(&y)); ?)
  def At3 (u : Unit) : Nat := (let y = 2; let r = Reb(&y); ?)
}

/-- The values of the state at the first hole of `name` (`FreshResultAt`). -/
def freshResultAt (name : String) : List String :=
  let r := runWith (some Prelude) "FreshResultAt" FreshResultAt (located := true)
  match r.rows.find? (·.name == name) with
  | some row => (row.trace.toList.filterMap fun
      | .note _ _ (.hole _ Ω) => some (Ω.map (·.2.2.pp)) | _ => none).headD []
  | none => []

#guard freshResultAt "At1" == ["()", "lent_1 loan_1", "borrow_1 2"]
#guard freshResultAt "At2" == ["()", "lent_2 loan_2", "borrow_2 2"]
#guard freshResultAt "At3" == ["()", "lent_1 loan_1", "borrow_1 2"]
