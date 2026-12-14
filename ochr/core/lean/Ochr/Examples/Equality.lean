import Ochr.Examples.Bool
import Ochr.Examples.Nat
import Ochr.Examples.Fixtures
import Ochr.Runtime

/-! # 5. Observational equality: `Id` and `Eq`

`Id A t u` runs `t` and `u`, each on its own copy of the current environment, and
compares what they return together with what they leave in the places they may write.
Those places are the *footprint*: every place either side assigns or borrows, and the
places a borrow variable points into (its *owners*). `Id` is not a new primitive: it
computes to `Eq` between the two observations (RULES P6, §4).

`Eq` computes too: an equation between equal normal forms is `True` (proved by `refl`),
one between two values built by the same constructor is the conjunction of the equations
between their fields (injectivity, D52: `S a = S b` is `a = b`, and pairs compare component
by component), and one between different constructors is `False` (D47). An `Id` is the
conjunction of the equations over its result and each observed place, built directly (not
through a pair, D52). `J(A, a, b, P, h, t)` transports `t : P(a)` along `h : Eq A a b` to
`P(b)`.

Defined in RULES §4. -/

open Ochr.Test

ochr Equality uses Bools, Nats {
  -- The footprint is read from the syntax, so an unrelated `let` does not change what is
  -- compared, and the proof is the same as `AddMZero`'s.
  def AddMZeroLet (x : &Nat) : Id(Unit, let n = 0; AddM(&*x, n), ()) by x := (
    match *x {
      Z => refl,
      S p => AddMZeroLet(&p),
    }
  )

  -- The paper's first `Id` (§2): at a definition taking `x : &Nat`, `Id(Unit, AddM(&*x, 0), ())`
  -- is `Eq(Unit, ⌈…⌉, ()) ∧ Eq(Nat, N(σ), σ)`. The stuck call returns its sealed program `⌈…⌉`,
  -- which is also what `let c = *x; AddM(&c, 0)` returns, and leaves `N(σ)` in `x`'s owner,
  -- which is also what `Add(*x, 0)` computes. An equation at `Unit` is `⊤` (η for `Unit`,
  -- D59), whatever its sides, so the whole is the single equation `Eq(Nat, N(σ), σ)`, in both
  -- directions.
  def IdIsConjSealed (x : &Nat) (h : Id(Unit, AddM(&*x, 0), ())) : Eq(Unit, let c = *x; AddM(&c, 0), ()) ∧ Eq(Nat, Add(*x, 0), *x) := h
  def IdIsConj (x : &Nat) (h : Id(Unit, AddM(&*x, 0), ())) : Eq(Unit, (), ()) ∧ Eq(Nat, Add(*x, 0), *x) := h
  def IdIsEq (x : &Nat) (h : Id(Unit, AddM(&*x, 0), ())) : Eq(Nat, Add(*x, 0), *x) := h
  def EqIsId (x : &Nat) (h : Eq(Nat, Add(*x, 0), *x)) : Id(Unit, AddM(&*x, 0), ()) := h
  reject def IdIsWrong (x : &Nat) (h : Id(Unit, AddM(&*x, 0), ())) : Eq(Nat, Add(*x, 1), *x) := h

  -- Owned locals are observed too: `x := 6` and `()` differ in what they leave in `x` ...
  reject def OwnedLocal (x : Nat) : Id(Unit, x := 6, ()) := refl

  -- ... and assuming they agree gives exactly the equation between the two contents.
  def OwnedLocalNeq (x : Nat) (h : Id(Unit, x := 6, ())) : Eq(Nat, 6, x) := h

  -- `0 = 1` has no proof.
  reject def ZeroIsOne : Id(Nat, 0, 1) := refl

  -- Adding 0 and adding 1 in place differ, so no induction proves them equal ...
  reject def Add01 (x : Nat) : Id(Unit, AddM(&x, 0), AddM(&x, 1)) by x := (
    match x {
      Z => refl,
      S p => Add01(p),
    }
  )

  -- ... and their difference is provable by the same induction. The borrow of `p` inside
  -- `*x` puts the `S` back around both sides, so it does not need injectivity (see `Inj`).
  def NotAdd01 (x : &Nat) (h : Id(Unit, AddM(x, 0), AddM(x, 1))) : False by x := (
    match *x {
      Z => h,
      S p => NotAdd01(&p, h),
    }
  )

  -- Writing 0 and writing 1 leave different contents, so the `Id` is `False`: it can be
  -- eliminated by `match e {}` or used as a proof of `False` directly.
  def WriteNeq (x : &Nat) (e : Id(Unit, *x := 0, *x := 1)) : Nat := match e {}
  def WriteDisj (x : &Nat) (h : Id(Unit, *x := 0, *x := 1)) : False := h
  reject def WriteSame (x : &Nat) (h : Id(Unit, *x := 0, *x := 0)) : False := h

  -- Distinct constructors are disjoint: `Eq(Nat, Z, S(Z))` computes to `False`, in both
  -- directions and at any inductive type (D47).
  def NoConf (h : Eq(Nat, Z, S(Z))) : False := h
  def NoConfS (n : Nat) (h : Eq(Nat, Z, S(n))) : False := h
  def NoConfMatch (n : Nat) (h : Eq(Nat, S(n), Z)) : Nat := match h {}
  def NoConfBack (h : False) : Eq(Nat, 0, 1) := h
  def BoolDisj (h : Eq(Bool, false, true)) : False := h

  -- Equal constructors are taken apart (injectivity, D52): `Eq(Nat, S(a), S(b))` computes to
  -- `Eq(Nat, a, b)` ...
  def Inj (a : Nat) (b : Nat) (h : Eq(Nat, S(a), S(b))) : Eq(Nat, a, b) := h

  -- ... and not to anything else.
  reject def InjWrong (a : Nat) (b : Nat) (h : Eq(Nat, S(a), S(b))) : Eq(Nat, a, 0) := h

  -- On pairs: an equation between two pairs is the conjunction of the equations between
  -- their components ...
  def PairInj (a : Nat) (b : Nat) (h : Eq(Nat × Nat, (a, b), (1, 2))) : Eq(Nat, a, 1) ∧ Eq(Nat, b, 2) := h

  -- ... and not the other way round.
  reject def PairInjWrong (a : Nat) (b : Nat) (h : Eq(Nat × Nat, (a, b), (1, 2))) : Eq(Nat, a, 2) ∧ Eq(Nat, b, 1) := h

  -- `J` names both endpoints, because `Eq(A, a, a)` computes to `True` and would forget them.
  def Transport (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) (t : Id(Nat, Add(a, 0), a)) : Id(Nat, Add(b, 0), b) := (
    J(Nat, a, b, λ(z : Nat) : Prop => Id(Nat, Add(z, 0), z), h, t)
  )

  -- The transported proof must be about the first endpoint.
  reject def TransportBack (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) (t : Id(Nat, Add(b, 0), b)) :
      Id(Nat, Add(a, 0), a) := (
    J(Nat, a, b, λ(z : Nat) : Prop => Id(Nat, Add(z, 0), z), h, t)
  )

  -- An equation a refinement made impossible computes to `False`, and so does its symmetric
  -- one: `symm` of a proof of `False` is a proof of `False` (fuzz-port R7: here `n1 = S(p)`
  -- and `n0 = 0` make both `False`, and the branch is unreachable).
  def SymmUnreachable (n0 : Nat) (n1 : Nat) (h2 : Eq(Nat, n0, n1)) : Nat := (
    match n0 {
      Z => match n1 {
        Z => 0,
        S p => J(Nat, n1, n0, λ(z : Nat) : Type => Nat, symm(h2), p),
      },
      S _ => 0,
    }
  )

  -- `J` computes only when its endpoints are convertible (D56, Lean's rule for `Eq.rec`) ...
  def CastRefl (n : Nat) : Id(Nat, J(Nat, n, n, λ(z : Nat) : Type => Nat, refl, 5), 5) := refl

  -- ... and is otherwise a stuck cast. Under the false hypotheses that `Nat → Nat` and
  -- `(Nat → Nat) → Nat` are equal, `Om` applies a stuck cast instead of running forever, and
  -- `CastMatch` splits on the stuck cast of `5` instead of matching `5` against `Bool`'s
  -- constructors. Returning `t` whatever the endpoints is equality
  -- reflection: checking `Om` would not terminate (the checker's depth bound stops it), and
  -- `CastMatch` would meet a number where a `Bool` is due.
  def C1 (h : Eq(Type, Nat → Nat, (Nat → Nat) → Nat)) (x : Nat → Nat) : ((Nat → Nat) → Nat) := (
    J(Type, Nat → Nat, (Nat → Nat) → Nat, λ(X : Type) : Type => X, h, x)
  )

  def C2 (h : Eq(Type, (Nat → Nat) → Nat, Nat → Nat)) (f : (Nat → Nat) → Nat) : (Nat → Nat) := (
    J(Type, (Nat → Nat) → Nat, Nat → Nat, λ(X : Type) : Type => X, h, f)
  )

  def Om (h1 : Eq(Type, Nat → Nat, (Nat → Nat) → Nat)) (h2 : Eq(Type, (Nat → Nat) → Nat, Nat → Nat)) : Nat := (
    let f = (λ(x : Nat → Nat) : Nat => (C1(h1, clone(x)))(x));
    f(C2(h2, f))
  )

  def CastMatch (h : Eq(Type, Nat, Bool)) : Nat := (
    let b = J(Type, Nat, Bool, λ(X : Type) : Type => X, h, 5);
    match b {
      false => 0,
      true => 1,
    }
  )

  -- [J-stuck]: with endpoints that are not convertible, `J` does not run `t` at all. The run is
  -- stuck, and the call containing it closes off (D63, rule-audit item 5); typing checks `t`
  -- on a private copy and closes the `J` off as a stuck block. So at `JT`'s generic call `c`
  -- holds a sealed program, and `refl` does not prove the equation. The earlier checker ran
  -- `t` first and returned a stuck cast of its value, so `c` was already 5.
  def JF (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) (x : &Nat) : Nat := J(Nat, a, b, λ(z : Nat) : Type => Nat, h, (*x := 5; 0))
  reject def JT (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) : Id(Nat, let c = 0; JF(clone(a), clone(b), h, &c); c, 5) := refl
  -- twin of JT: the endpoints are convertible (both `0`, proved by `refl`), so `J` runs `t` and `c` is 5
  def JTOk : Id(Nat, let c = 0; JF(0, 0, refl, &c); c, 5) := refl

  -- `J`'s motive is erased: it runs on its own private copy, so a write to an outer place
  -- there lands on the copy and is discarded (D68; D41 made it an error, [Erase-err], until
  -- D68 deleted confinement). The earlier checker ran it in place, with copying reads.
  def JMotiveConf (x : Nat) : Nat := J(Nat, 0, 0, (x := 5; λ(z : Nat) : Type => Nat), refl, 7)

  -- `Id` computes the same way wherever it is evaluated ([Obs] is stated with the typing
  -- judgement): built in a function's body, run by the machine, its side's stuck match is
  -- closed off as a block, as when the same `Id` is formed directly (D63, rule-audit item 9).
  -- The earlier checker observed untyped there, so `FId(n, x)` was the stuck ⌈FId(σ0, σ1)⌉.
  def FId (n : Nat) (x : Nat) : Prop := Id(Nat, (match n { Z => x, S _ => x }), x)
  def Conv1 (n : Nat) (x : Nat) (h : Id(Nat, (match n { Z => x, S _ => x }), x)) : FId(n, x) := h

  -- Each side of `Eq` runs on its own private copy of the state, by the ordinary rules: a
  -- write in a side is seen by the rest of that side, and by nothing else; the other side
  -- starts from the state as it was. So mutating `*x` inside a side
  -- states what the mutated value is ...
  def EffInSide (x : &Nat) : Eq(Nat, *x := S(*x); *x, S(*x)) := refl
  def AddMInSide (x : &Nat) : Eq(Nat, AddM(&*x, 1); *x, Add(*x, 1)) := refl
  -- ... the right side does not see the left side's write ...
  def SideOld (x : &Nat) : Eq(Nat, let c = *x; *x := 7; c, *x) := refl
  -- ... so this is not provable: at `*x = 5` the left side is 1 and the right side is 6.
  reject def SideShared (x : &Nat) : Eq(Nat, *x := 0; 1, S(*x)) := refl
  -- twin of SideShared: the right side no longer reads `*x`, so it cannot disagree with the left
  def SideSharedOk (x : &Nat) : Eq(Nat, *x := 0; 1, S(Z)) := refl

  -- A move is definite (D84): a match leaves moved, on every path, what any of its arms moves
  -- (its join drops it in the others). So both sides below leave `x` moved at every `n`, at an
  -- instance as at the generic call, where a stuck block takes `x` by move, and `⊥ = ⊥` is `⊤`.
  -- (Until D84 a match on a known constructor ran only its arm, so at `n = 0` only the left side
  -- moved `x`, and D68 kept the equation stuck; fuzz case 11014.)
  def MovedBothSides (n : Nat) (x : Nat) :
      Id(Unit, (let r = &x; match n { Z => (let y = x; ()), S _ => () }), (let r = &x; match n { Z => (), S _ => (let y = x; ()) })) := refl
  -- twin of MovedBothSides: neither side moves `x` (the move is replaced by a clone), so `x` keeps its content
  def MovedBothSidesOk (n : Nat) (x : Nat) :
      Id(Unit, (let r = &x; match n { Z => (let y = clone(x); ()), S _ => () }), (let r = &x; match n { Z => (), S _ => (let y = clone(x); ()) })) := refl
}

/-! ## Moved places are definite: D83's tests under D84

D83 made a value holding `⊥` convertible with nothing, because `⊥` meant "lost track of": a
stuck block took a place by move if any arm moved it, while at an instance only the taken arm
ran. D84 drops at a match's join what any arm moves, so `⊥` means "moved on every path", on the
generic call and at every instance alike: it is a value of its own, `⊥ = ⊥` is `⊤` and `⊥ = v`
is `False` for every other `v`, and [Conv-bot] is retired. And an `Id` is well formed only when
its sides leave the same type-state ([Id-typestate]): here, the same places moved. Each side
below that matches on `n` moves `x` at every `n` (its arm `Z` moves it). -/

ochr BotConv uses Nats {
  -- True now: both sides of both `Id`s move `x` on every path, so both types are `⊤`.
  def Same (n : Nat) (x : Nat)
      (h : Id(Unit, match n { Z => (let y = x; ()), S _ => (x := 5; ()) }, match n { Z => (let y = x; ()), S _ => (x := 5; ()) }))
    : Id(Unit, match n { Z => (let y = x; ()), S _ => (x := 5; ()) }, match n { Z => (let y = x; ()), S _ => (x := 6; ()) }) := h
  -- ... and at `n = 1` its type is `⊤` too (arm `S` writes `x`, and the join drops it), not `False`
  reject def Boom : False := Same(S(Z), Z, refl)
  -- ill-formed now: one side moves `x`, the other writes it ([Id-typestate])
  reject def SelfBot (n : Nat) (x : Nat)
      (h : Id(Unit, match n { Z => (let y = x; ()), S _ => (x := 5; ()) }, (x := 5; ())))
    : Id(Unit, match n { Z => (let y = x; ()), S _ => (x := 5; ()) }, (x := 5; ())) := h
  -- twin of SelfBot: arm `Z` clones `x`, so neither side moves it, and the block takes it by `&`
  -- (arm `S` writes it): the stuck equation `Eq(Nat, ⌈…⌉, 5)` is convertible with itself
  def SelfKept (n : Nat) (x : Nat)
      (h : Id(Unit, match n { Z => (let y = clone(x); ()), S _ => (x := 5; ()) }, (x := 5; ())))
    : Id(Unit, match n { Z => (let y = clone(x); ()), S _ => (x := 5; ()) }, (x := 5; ())) := h

  -- ill-formed now, for the same reason: `h`'s right side moves `x`, its left side does not
  reject def TrBot (n : Nat) (x : Nat)
      (h : Id(Unit, (x := 5; ()), match n { Z => (let y = x; ()), S _ => (x := 5; ()) }))
      (k : Id(Unit, match n { Z => (let y = x; ()), S _ => (x := 6; ()) }, (x := 6; ())))
    : Id(Unit, (x := 5; ()), (x := 6; ())) := trans(h, k)
  reject def TrBotBoom : False := TrBot(S(Z), Z, refl, refl)
  -- twin of TrBot: with clones the middle points are the same sealed program, and compose
  def TrKept (n : Nat) (x : Nat)
      (h : Id(Unit, (x := 5; ()), match n { Z => (let y = clone(x); ()), S _ => (x := 5; ()) }))
      (k : Id(Unit, match n { Z => (let y = clone(x); ()), S _ => (x := 5; ()) }, (x := 5; ())))
    : Id(Unit, (x := 5; ()), (x := 5; ())) := trans(h, k)

  -- ill-formed now: `h`'s left side moves `x`
  reject def RwBot (n : Nat) (x : Nat)
      (h : Id(Unit, match n { Z => (let y = x; ()), S _ => (x := 5; ()) }, (x := 5; ())))
    : Id(Unit, match n { Z => (let y = x; ()), S _ => (x := 6; ()) }, (x := 5; ())) := rewrite ← h in refl
  reject def RwBotBoom : False := RwBot(S(Z), Z, refl)
  -- twin of RwBot: with a clone, `h : Eq(Nat, ⌈…⌉, 5)` rewrites the goal's `⌈…⌉`, the same
  -- sealed program, to 5
  def RwKept (n : Nat) (x : Nat)
      (h : Id(Unit, match n { Z => (let y = clone(x); ()), S _ => (x := 5; ()) }, (x := 5; ())))
    : Id(Unit, match n { Z => (let y = clone(x); ()), S _ => (x := 5; ()) }, (x := 5; ())) := rewrite ← h in refl
}

#guard (run "BotConv" BotConv).rejectedWith [
  ("Boom", "the body of Boom has type ⊤, but the goal is False"),
  ("SelfBot", "[Id-typestate] the left side of Id moves x, the right side does not"),
  ("TrBot", "[Id-typestate] the right side of Id moves x, the left side does not"),
  ("TrBotBoom", "unknown constant TrBot"),
  ("RwBot", "[Id-typestate] the left side of Id moves x, the right side does not"),
  ("RwBotBoom", "unknown constant RwBot")]

/-! ## Moves are definite; `Id` compares computations that leave the same type-state (D84)

A read of a place whose declared type is not a copy type moves it, and a match leaves moved,
on every path, what any of its arms moves: the arms that do not move it drop it at their end
([Join], the lattice join of the arms' end states, moved ⊔ whole = moved). The places are read
from the match's syntax and declared types, so the generic call (a stuck block takes them by
move) and every instance (one arm runs, the join drops the rest) agree, each at the grain the
declared types give: a field is named only through a value whose declared type is an inductive
with one constructor, not one computed by a match.

`Id(A, t, u)` is well formed only where `t` and `u` leave the same type-state
([Id-typestate]): the same places moved, the same borrows consumed, re-pointed and left moved
through. So a context that accepts one can accept the other as far as moves and borrows go. A
side may not end a borrow that a binding or a value in flight outside it holds. A borrow both
sides re-point is observed by where it points ([Obs-ref]). -/

ochr Moves84 uses Nats {
  def F (n : Nat) : Unit := ()
  -- `F(x)` consumes `x`, `F(y)` consumes `y`: not substitutable for each other
  reject def FxFy (x : Nat) (y : Nat) : Id(Unit, F(x), F(y)) := refl
  -- twin of FxFy: both sides consume `x`
  def FxFx (x : Nat) : Id(Unit, F(x), (let z = x; ())) := refl
  -- the same with the places bound in the statement, around the `Id` ...
  reject def FxFyLet : (let x = 5; let y = 5; Id(Unit, F(x), F(y))) := refl
  -- ... and inside each side, where each side's `x` and `y` die with it: nothing can tell them apart
  def FxFyLocal : Id(Unit, (let x = 5; let y = 5; F(x)), (let x = 5; let y = 5; F(y))) := refl

  -- A borrow passed whole is consumed; a reborrow is not
  reject def Consumes (x : &Nat) : Id(Unit, AddM(x, 0), ()) := AddMZero(x)
  def Reborrows (x : &Nat) : Id(Unit, AddM(&*x, 0), ()) := AddMZero(x)
  -- a side that moves out through a borrow and does not refill it leaves it open
  reject def LeftOpen (y : &Nat) : Id(Unit, (let a = *y; ()), ()) := refl
  -- changed by D98: both sides leave `*y` moved, and the observation ends `y` over it, an error
  -- as when the same code runs ([D53]); refilled, or copied with `clone`, it is accepted
  reject def LeftOpenBoth (y : &Nat) : Id(Unit, (let a = *y; ()), (let b = *y; ())) := refl
  def RefilledBoth (y : &Nat) : Id(Unit, (let a = *y; *y := a; ()), (let b = *y; *y := b; ())) := refl
  def ClonedBoth (y : &Nat) : Id(Unit, (let a = clone(*y); ()), (let b = clone(*y); ())) := refl
  -- re-pointing a borrow binding: on one side only, ill-formed; on both, observed by where it
  -- points ([Obs-ref]), so different targets are told apart and the same target is not
  reject def RePointOne (x : Nat) (y : &Nat) : Id(Unit, (y := &x; ()), ()) := refl
  reject def RePoint (x : Nat) (z : Nat) (y : &Nat) : Id(Unit, (y := &x; ()), (y := &z; ())) := refl
  def SameTarget (x : Nat) (y : &Nat) : Id(Unit, (y := &x; ()), (y := &x; ())) := refl
  reject def SwapB (y1 : &Nat) (y2 : &Nat) : Id(Unit, (let t = y1; y1 := y2; y2 := t), ()) := refl
  -- a side may not end a borrow a binding outside it holds: reading `x` ends `y`
  reject def KillRead (x : Nat) : Unit := (let y = &x; let h : Id(Unit, (let a = clone(x); ()), ()) = refl; *y := 5)
  def KillReadAfter (x : Nat) : Unit := (let h : Id(Unit, (let a = clone(x); ()), ()) = refl; let y = &x; *y := 5)
  -- ... nor one a value in flight holds: `&x`, `Put`'s first argument, is evaluated before the `Id`
  def Put (r : &Nat) (u : Unit) : Unit := (*r := 5; ())
  reject def KillTemp (x : Nat) : Unit := Put(&x, (let h : Id(Unit, (let a = clone(x); ()), ()) = refl; ()))
  def KillTempBefore (x : Nat) : Unit := (let h : Id(Unit, (let a = clone(x); ()), ()) = refl; Put(&x, ()))
  -- a constructor's parameters are types, evaluated on a copy: `MkNBox[n](0)` does not move `n`,
  -- so it and a side that moves `n` are not substitutable (D84 amendment)
  inductive NBox (k : Nat) := MkNBox(v : Nat)
  reject def CP (n : Nat) : Id(Unit, (let b = MkNBox[n](0); ()), (let z = n; ())) := refl
  -- twin of CP: both sides move `n`
  def CPok (n : Nat) : Id(Unit, (let b = MkNBox[clone(n)](0); let z = n; ()), (let z = n; ())) := refl
  def CL (n : Nat) : Nat := ((let b = MkNBox[n](0); ()); n)
  reject def CR (n : Nat) : Nat := ((let z = n; ()); n)
  -- with `n` in the footprint: was well formed and `False`, now ill-formed
  reject def C1 (n : Nat) : Id(Unit, (let r = &n; let b = MkNBox[n](0); ()), (let r = &n; let z = n; ())) := refl

  -- The join in a direct run: at `n = 1` arm `S` runs, and the join drops `x`, which arm `Z`
  -- moves, so the left side leaves `x` moved there as at the generic call
  def MovesAt (n : Nat) (x : Nat) : Prop := Id(Unit, (let r = &x; match n { Z => (let y = x; ()), S _ => () }), (let r = &x; let y = x; ()))
  def AtOneTrue (x : Nat) : MovesAt(S(Z), x) := refl
  def GenTrue (n : Nat) (x : Nat) : MovesAt(n, x) := refl

  -- The lattice join: `x` is moved before the match and refilled by one arm only, so it is
  -- moved after it on every path ...
  reject def RefillOne (x : Nat) : Nat := (let y = x; match Z { Z => (x := 5; ()), S _ => () }; x)
  -- ... and whole when every arm refills it
  -- D183: rejected (accepted before): the match, not in tail position, is its block's call, which takes `x`
  -- by `&` for the assignments and cannot borrow the moved `x`; at an unknown scrutinee as before. Rust
  -- accepts it (re-initialisation in every arm): a known limit of the block's captures (D183)
  reject def RefillBoth (x : Nat) : Nat := (let y = x; match Z { Z => (x := 5; ()), S _ => (x := 6; ()) }; x)

  -- The grain of a move, from declared types. `TF`'s arms agree on `Pr`, but its value is a
  -- stuck program at an unknown `k` (the generic call cannot name `x.a`) and `Pr` at an instance,
  -- so a move of `x.a` is a move of `x` at the join, on every path: `G` is well formed and true,
  -- and `Boom` (a closed proof of `False` on D84's viability prototype, which kept `x.a` at the
  -- instance) has type `⊤`. `&x` puts `x` in the footprint
  inductive Pr := MkPr(a : Nat, b : Nat)
  def TF (n : Nat) : Type := match n { Z => Pr, S _ => Pr }
  def G (k : Nat) (x : TF(k)) :
      Id(Unit, (let r = &x; match k { Z => match x { MkPr(a, b) => (let y = a; ()) }, S _ => () }), (let r = &x; let z = x; ())) := refl
  reject def Boom : False := G(Z, MkPr(1, 2))
  -- twin of G: declared `Pr`, `x`'s fields are named on every path, so only `x.a` is moved
  def GPr (k : Nat) (x : Pr) :
      Id(Unit, (let r = &x; match k { Z => match x { MkPr(a, b) => (let y = a; ()) }, S _ => () }), (let r = &x; let z = x.0; ())) := refl
  reject def GPrWhole (k : Nat) (x : Pr) :
      Id(Unit, (let r = &x; match k { Z => match x { MkPr(a, b) => (let y = a; ()) }, S _ => () }), (let r = &x; let z = x; ())) := refl
  -- a sealed value of a type with one constructor: generalised and refined, its fields named
  def MkPrF (n : Nat) : Pr := match n { Z => MkPr(0, 0), S _ => MkPr(1, 1) }
  def St (k : Nat) (n : Nat) : Prop :=
    (let x = MkPrF(n); Id(Unit, (let r = &x; match k { Z => match x { MkPr(a, b) => (let y = a; ()) }, S _ => () }), (let r = &x; let z = x.0; ())))
  def StTrue (k : Nat) (n : Nat) : St(k, n) := refl
  -- a field of an unknown constructor: the scrutinee is moved whole
  inductive Ch := L(u : Nat) | R(v : Nat)
  def Gc (k : Nat) (c : Ch) : Id(Unit, (let r = &c; match k { Z => match c { L(u) => (let y = u; ()), R(v) => () }, S _ => () }), (let r = &c; let z = c; ())) := refl
  -- a place lent at the join: its field is named as the arm that moves it names it (its borrow
  -- ended first), on the generic call as at an instance where the borrow is still live
  def LentField (k : Nat) (q : Pr) : Id(Unit, (let r = &q; match k { Z => (let y = q.0; ()), S _ => () }; ()), (let r = &q; let y = q.0; ())) := refl
  reject def LentWhole (k : Nat) (q : Pr) : Id(Unit, (let r = &q; match k { Z => (let y = q.0; ()), S _ => () }; ()), (let r = &q; let y = q; ())) := refl
  -- A stuck block takes `p` by move (arm `Z` moves it), so arm `S` may not return a borrow of
  -- it: the block's parameter dies where the arm returns, as a function's does (D65), and at a
  -- known constructor the join drops `p` at the end of arm `S` (D87)
  reject def JoinMv (n : Nat) (p : Nat) (q : Nat) : Nat := (let r = match n { Z => (let z = p; &q), S _ => &p }; *r := 1; q)
  -- twin of JoinMv: no arm moves `p`, so the block takes it by `&`, and a borrow of it may leave
  def JoinLent (n : Nat) (p : Nat) (q : Nat) : Nat := (let r = match n { Z => (let z = clone(p); &q), S _ => &p }; *r := 1; q)
  -- K1(g): a place one arm uses whole (here borrows) and another moves part of is moved whole
  def WholeUse (k : Nat) (q : Pr) : Id(Unit, (match k { Z => (let y = q.0; ()), S _ => (let r = &q; ()) }), (let r = &q; let y = q; ())) := refl
  reject def WholeUseField (k : Nat) (q : Pr) : Id(Unit, (match k { Z => (let y = q.0; ()), S _ => (let r = &q; ()) }), (let r = &q; let y = q.0; ())) := refl
}

#guard (run "Moves84" Moves84).rejectedWith [
  ("FxFy", "[Id-typestate] the left side of Id moves x, the right side does not"),
  ("FxFyLet", "[Id-typestate] the left side of Id moves x, the right side does not"),
  ("Consumes", "[Id-typestate] the left side of Id consumes the borrow x, the right side does not (pass a reborrow, &*x)"),
  ("LeftOpen", "[Id-typestate] the left side of Id leaves moved, through a borrow, *y, the right side does not"),
  ("LeftOpenBoth", "[D53] a borrow ends while its content is partly moved out (⊥)"),
  ("RePointOne", "[Id-typestate] the left side of Id re-points the borrow y, the right side does not"),
  ("RePoint", "the body of RePoint has type ⊤, but the goal is Eq(Nat, σ3, σ0) ∧ (Eq(Nat, σ1, σ3) ∧ Eq(Nat, σ0, σ1))"),
  ("SwapB", "[Id-typestate] the left side of Id re-points the borrow y1, the right side does not"),
  ("KillRead", "[Id-typestate] a side of Id ends the borrow y"),
  ("KillTemp", "[Id-typestate] a side of Id ends a borrow that a value in flight around the Id holds"),
  ("CP", "[Id-typestate] the right side of Id moves n, the left side does not"),
  ("JoinMv", "[Join] p is moved by another arm of the match, so it is dropped at the end of this one, while the arm's result borrows it"),
  ("CR", "[Read] n was moved out or its borrow ended (reading ⊥)"),
  ("C1", "[Id-typestate] the right side of Id moves n, the left side does not"),
  ("RefillOne", "[Borrow] x was moved out (borrowing ⊥)"),
  ("Boom", "the body of Boom has type ⊤, but the goal is False"),
  ("GPrWhole", "[Id-typestate] the left side of Id moves x.a, the right side does not"),
  ("LentWhole", "[Id-typestate] the left side of Id moves q.0, the right side does not"),
  ("WholeUseField", "[Id-typestate] the left side of Id moves q, the right side does not"),
  ("RefillBoth", "[Borrow] x was moved out (borrowing ⊥)")]

/-! ## What a re-pointed borrow points to (D113)

A borrow binding that both sides of `Id` re-point ([Obs-ref]) is observed as a borrow result is
([Obs-borrow]): by what it points to, its content as the side left it, one more component of the
conjunction; and by where it points, a fresh value put in its place in the borrow, which the
owners of its loan then show. D84 wrote the fresh value through the binding after the side ran,
over what the side had left in the target, unobserved: `Id(Unit, y := &x, (y := &x; *y := 5))`
was accepted (`HideHide`), although the same continuation, `y := &w; x`, gives 0 after one side
and 5 after the other (`HideL`, `HideR`). Each hiding `Id` of the red team's (a reborrow, a detour
that writes the binding's original target, a stuck call's fill, a parameter, a reborrow of a
second re-pointed binding, a field, different writes, a target `Pick` chooses, a refill with
another value) stands beside its honest twin, the same sides without the hidden write (`…Same`),
and the twin that writes on both sides (`…Both`). The content is moved out of the borrow, not
written through it, so a second re-pointed binding's reborrow of the first stays live until the
observation's ends, where it fills the first's component (`TwoSame`, `TwoBoth`: rejected before,
"no such place *y2"); and where it points still tells two sides apart (`TwoApart`). -/
ochr ObsRef uses Nats, Fixtures {
  def AddM0 (n : Nat) (r : &Nat) : Unit := match n { Z => (), S _ => *r := 7 }
  -- (1) re-point to x, write through it on one side
  reject def HideHide : Unit := (let x = 0; let w = 0; let y = &w; let h : Id(Unit, y := &x, (y := &x; *y := 5)) = refl; ())
  def HideSame : Unit := (let x = 0; let w = 0; let y = &w; let h : Id(Unit, y := &x, y := &x) = refl; ())
  def HideBoth : Unit := (let x = 0; let w = 0; let y = &w; let h : Id(Unit, (y := &x; *y := 5), (y := &x; *y := 5)) = refl; ())
  def HideL : Nat := (let x = 0; let w = 0; let y = &w; y := &x; y := &w; x)
  def HideR : Nat := (let x = 0; let w = 0; let y = &w; (y := &x; *y := 5); y := &w; x)
  def HideLv : Eq(Nat, HideL, 0) := refl
  def HideRv : Eq(Nat, HideR, 5) := refl
  -- (2) the same through a reborrow `y := &*z`
  reject def ReHide : Unit := (let x = 0; let z = &x; let w = 0; let y = &w; let h : Id(Unit, y := &*z, (y := &*z; *y := 5)) = refl; ())
  def ReSame : Unit := (let x = 0; let z = &x; let w = 0; let y = &w; let h : Id(Unit, y := &*z, y := &*z) = refl; ())
  def ReBoth : Unit := (let x = 0; let z = &x; let w = 0; let y = &w; let h : Id(Unit, (y := &*z; *y := 5), (y := &*z; *y := 5)) = refl; ())
  -- (3) a detour: a write to y's original target, then away and back
  reject def DetourHide : Unit := (let x = 0; let w = 0; let y = &w; let h : Id(Unit, (y := &x; y := &w), (*y := 5; y := &x; y := &w)) = refl; ())
  def DetourSame : Unit := (let x = 0; let w = 0; let y = &w; let h : Id(Unit, (y := &x; y := &w), (y := &x; y := &w)) = refl; ())
  def DetourBoth : Unit := (let x = 0; let w = 0; let y = &w; let h : Id(Unit, (*y := 5; y := &x; y := &w), (*y := 5; y := &x; y := &w)) = refl; ())
  def DetourL : Nat := (let x = 0; let w = 0; let y = &w; (y := &x; y := &w); y := &x; w)
  def DetourR : Nat := (let x = 0; let w = 0; let y = &w; (*y := 5; y := &x; y := &w); y := &x; w)
  def DetourLv : Eq(Nat, DetourL, 0) := refl
  def DetourRv : Eq(Nat, DetourR, 5) := refl
  -- (4) a stuck call's fill behind the re-pointed borrow (generic), and its closed instances
  reject def FillHide (n : Nat) : Unit := (let x = 0; let w = 0; let y = &w; let h : Id(Unit, y := &x, (y := &x; AddM0(clone(n), &*y))) = refl; ())
  def FillSame (n : Nat) : Unit := (let x = 0; let w = 0; let y = &w; let h : Id(Unit, y := &x, y := &x) = refl; ())
  def FillBoth (n : Nat) : Unit := (let x = 0; let w = 0; let y = &w; let h : Id(Unit, (y := &x; AddM0(clone(n), &*y)), (y := &x; AddM0(clone(n), &*y))) = refl; ())
  def FillHide0 : Unit := (let n = 0; let x = 0; let w = 0; let y = &w; let h : Id(Unit, y := &x, (y := &x; AddM0(clone(n), &*y))) = refl; ())
  reject def FillHide1 : Unit := (let n = 1; let x = 0; let w = 0; let y = &w; let h : Id(Unit, y := &x, (y := &x; AddM0(clone(n), &*y))) = refl; ())
  def FillBoth1 : Unit := (let n = 1; let x = 0; let w = 0; let y = &w; let h : Id(Unit, (y := &x; AddM0(clone(n), &*y)), (y := &x; AddM0(clone(n), &*y))) = refl; ())
  -- (5) a statement of a function, the re-pointed borrow a parameter, and a closed call
  reject def ParamHide (y : &Nat) (x : Nat) : Id(Unit, y := &x, (y := &x; *y := 5)) := refl
  def ParamSame (y : &Nat) (x : Nat) : Id(Unit, y := &x, y := &x) := refl
  def ParamBoth (y : &Nat) (x : Nat) : Id(Unit, (y := &x; *y := 5), (y := &x; *y := 5)) := refl
  def ParamSameC : Unit := (let w = 0; let x = 0; let y = &w; let h = ParamSame(&*y, 0); ())
  -- (6) two re-pointed borrows, the second a reborrow of the first
  reject def TwoHide : Unit := (let x = 0; let w = 0; let v = 0; let y1 = &w; let y2 = &v; let h : Id(Unit, (y1 := &x; y2 := &*y1), (y1 := &x; y2 := &*y1; *y2 := 5)) = refl; ())
  def TwoSame : Unit := (let x = 0; let w = 0; let v = 0; let y1 = &w; let y2 = &v; let h : Id(Unit, (y1 := &x; y2 := &*y1), (y1 := &x; y2 := &*y1)) = refl; ())
  def TwoBoth : Unit := (let x = 0; let w = 0; let v = 0; let y1 = &w; let y2 = &v; let h : Id(Unit, (y1 := &x; y2 := &*y1; *y2 := 5), (y1 := &x; y2 := &*y1; *y2 := 5)) = refl; ())
  -- y2 into y1's target on one side, elsewhere on the other: told apart
  reject def TwoApart : Unit := (let x = 0; let u = 0; let w = 0; let v = 0; let y1 = &w; let y2 = &v; let h : Id(Unit, (y1 := &x; y2 := &*y1), (y1 := &x; y2 := &u)) = refl; ())
  -- (7) re-point to a field of a pair
  reject def FldHide : Unit := (let p = (0, 0); let w = 0; let y = &w; let h : Id(Unit, y := &p.0, (y := &p.0; *y := 5)) = refl; ())
  def FldSame : Unit := (let p = (0, 0); let w = 0; let y = &w; let h : Id(Unit, y := &p.0, y := &p.0) = refl; ())
  def FldBoth : Unit := (let p = (0, 0); let w = 0; let y = &w; let h : Id(Unit, (y := &p.0; *y := 5), (y := &p.0; *y := 5)) = refl; ())
  -- (8) the same target, different writes
  reject def DiffHide : Unit := (let x = 0; let w = 0; let y = &w; let h : Id(Unit, (y := &x; *y := 6), (y := &x; *y := 5)) = refl; ())
  def DiffSame : Unit := (let x = 0; let w = 0; let y = &w; let h : Id(Unit, (y := &x; *y := 5), (y := &x; *y := 5)) = refl; ())
  -- the same write by two routes: before re-pointing (to the owner) and after (through y)
  def DiffRoutes : Unit := (let x = 0; let w = 0; let y = &w; let h : Id(Unit, (y := &x; *y := 5), (x := 5; y := &x)) = refl; ())
  -- (9) re-point through Pick: the target unknown
  reject def PickHide (n : Nat) : Unit := (let a = 0; let b = 0; let w = 0; let y = &w; let h : Id(Unit, y := Pick(clone(n), &a, &b), (y := Pick(clone(n), &a, &b); *y := 5)) = refl; ())
  def PickSame (n : Nat) : Unit := (let a = 0; let b = 0; let w = 0; let y = &w; let h : Id(Unit, y := Pick(clone(n), &a, &b), y := Pick(clone(n), &a, &b)) = refl; ())
  def PickBoth (n : Nat) : Unit := (let a = 0; let b = 0; let w = 0; let y = &w; let h : Id(Unit, (y := Pick(clone(n), &a, &b); *y := 5), (y := Pick(clone(n), &a, &b); *y := 5)) = refl; ())
  reject def PickHide0 : Unit := (let n = 0; let a = 0; let b = 0; let w = 0; let y = &w; let h : Id(Unit, y := Pick(clone(n), &a, &b), (y := Pick(clone(n), &a, &b); *y := 5)) = refl; ())
  def PickSame0 : Unit := (let n = 0; let a = 0; let b = 0; let w = 0; let y = &w; let h : Id(Unit, y := Pick(clone(n), &a, &b), y := Pick(clone(n), &a, &b)) = refl; ())
  -- (10) different targets (D84's own row), and the same target (accepted before)
  reject def ApartTargets (x : Nat) (z : Nat) (y : &Nat) : Id(Unit, (y := &x; ()), (y := &z; ())) := refl
  def SameTarget (x : Nat) (y : &Nat) : Id(Unit, (y := &x; ()), (y := &x; ())) := refl
  -- (11) a target moved out through the re-pointed borrow (a type that is not a copy)
  inductive Tr := Lf | Nd(l : Tr)
  def OpenBoth (y : &Tr) (x : Tr) : Id(Unit, (y := &x; let a = *y; ()), (y := &x; let b = *y; ())) := refl
  reject def OpenOne (y : &Tr) (x : Tr) : Id(Unit, (y := &x; let a = *y; ()), (y := &x; ())) := refl
  reject def RefillHide (y : &Tr) (x : Tr) : Id(Unit, (y := &x; let a = *y; *y := Lf), (y := &x; ())) := refl
  def RefillSame (y : &Tr) (x : Tr) : Id(Unit, (y := &x; let a = *y; *y := a), (y := &x; ())) := refl
  def RefillBoth (y : &Tr) (x : Tr) : Id(Unit, (y := &x; let a = *y; *y := Lf), (y := &x; *y := Lf)) := refl
}

#guard (run "ObsRef" ObsRef).rejectedWith [
  ("HideHide", "the ascribed term has type ⊤, expected False"),
  ("ReHide", "the ascribed term has type ⊤, expected False"),
  ("DetourHide", "the ascribed term has type ⊤, expected False"),
  ("FillHide", "the ascribed term has type ⊤, expected Eq(Nat, 0, ⌈let c1 = 0; AddM0(σ0, &c1); c1⌉)"),
  ("FillHide1", "the ascribed term has type ⊤, expected False"),
  ("ParamHide", "the body of ParamHide has type ⊤, but the goal is Eq(Nat, σ1, 5)"),
  ("TwoHide", "the ascribed term has type ⊤, expected False"),
  ("TwoApart", "the ascribed term has type ⊤, expected Eq(Nat, 0, σ1) ∧ Eq(Nat, σ1, 0)"),
  ("FldHide", "the ascribed term has type ⊤, expected False"),
  ("DiffHide", "the ascribed term has type ⊤, expected False"),
  ("PickHide", "the ascribed term has type ⊤, expected Eq(Nat, ⌈let c1 = 0; let c2 = 0; let r = Pick(σ0, &c1, &c2); *r⌉, 5)"),
  ("PickHide0", "the ascribed term has type ⊤, expected False"),
  ("ApartTargets", "the body of ApartTargets has type ⊤, but the goal is Eq(Nat, σ3, σ0) ∧ (Eq(Nat, σ1, σ3) ∧ Eq(Nat, σ0, σ1))"),
  ("OpenOne", "[Id-typestate] the left side of Id leaves moved, through a borrow, *y, the right side does not"),
  ("RefillHide", "the body of RefillHide has type ⊤, but the goal is Eq(Tr, Lf, σ1)")]

/-! ## A side may end a borrow it consumes, on every path (D114)

While a side of `Id` runs, ending a borrow that a binding outside it holds is an error
([Id-typestate], D84), but not one the side consumes: its type-state moves that binding on every
path, so no continuation uses it after either side. Before D114 the check asked who held the
borrow as it ended, and that depends on the path: at the generic call a stuck block takes `x` by
move and its parameter ends it, at `n = 0` it is moved into `Eat`, whose parameter ends it, and
at `n = 1` the arm that does not use it leaves it, the join drops it in place, and the check
fired: `A1` was accepted and its closed instance `A1(1, &c)` rejected (the red team's `I2`; in
the suite's `IdThroughRet` at `C10`). Each theorem below is checked generically and at each
constructor, its closed instances in a call, in another definition's check, and over a local
borrow; every verdict agrees. A borrow the side does not consume is still protected
(`NotConsumed`, `NotConsumedW`). Where an arm reads the lender while another moves the borrow,
the match's entry ends the borrow before the arm that moves it runs, inside `Id` as outside it
(`LenderRead`, `LenderRead1` against `Outside`, `Outside0`, `Outside1`). -/
ochr IdConsumed uses Nats {
  def Eat (r : &Nat) : Unit := ()
  def Keep (r : &Nat) : &Nat := r
  inductive Tri := T0 | T1 | T2
  -- the red team's I2: consumed in one arm only
  def A0 (x : &Nat) : Id(Unit, Eat(x), Eat(x)) := refl
  def A0c : ⊤ := (let c = 0; A0(&c))
  def A1 (n : Nat) (x : &Nat) : Id(Unit, match n { Z => Eat(x), S _ => () }, match n { Z => Eat(x), S _ => () }) := refl
  def A1z : ⊤ := (let c = 0; A1(0, &c))
  def A1s : ⊤ := (let c = 0; A1(1, &c))
  def A1ss : ⊤ := (let c = 0; A1(2, &c))
  def A1in (x : &Nat) : Unit := (let h = A1(1, x); ())
  def A1gen (n : Nat) (x : &Nat) : Unit := (let h = A1(n, x); ())
  def A2 (n : Nat) (x : &Nat) : Id(Unit, match n { Z => (let a = Keep(x); ()), S _ => () }, match n { Z => (let a = Keep(x); ()), S _ => () }) := refl
  def A2z : ⊤ := (let c = 0; A2(0, &c))
  def A2s : ⊤ := (let c = 0; A2(1, &c))
  -- consumed by a `let`, by a write then a call, in the second arm, in a nested match
  def ByLet (n : Nat) (x : &Nat) : Id(Unit, match n { Z => (let a = x; ()), S _ => () }, match n { Z => (let a = x; ()), S _ => () }) := refl
  def ByLet1 : ⊤ := (let c = 0; ByLet(1, &c))
  def WriteEat (n : Nat) (x : &Nat) : Id(Unit, match n { Z => (*x := 3; Eat(x)), S _ => () }, match n { Z => (*x := 3; Eat(x)), S _ => () }) := refl
  def WriteEat1 : ⊤ := (let c = 0; WriteEat(1, &c))
  def Second (n : Nat) (x : &Nat) : Id(Unit, match n { Z => (), S _ => Eat(x) }, match n { Z => (), S _ => Eat(x) }) := refl
  def Second0 : ⊤ := (let c = 0; Second(0, &c))
  def Nested (n : Nat) (m : Nat) (x : &Nat) : Id(Unit, match n { Z => match m { Z => Eat(x), S _ => () }, S _ => () }, match n { Z => match m { Z => Eat(x), S _ => () }, S _ => () }) := refl
  def Nested00 : ⊤ := (let c = 0; Nested(0, 0, &c))
  def Nested01 : ⊤ := (let c = 0; Nested(0, 1, &c))
  def Nested10 : ⊤ := (let c = 0; Nested(1, 0, &c))
  def Three (t : Tri) (x : &Nat) : Id(Unit, match t { T0 => Eat(x), T1 => (), T2 => () }, match t { T0 => Eat(x), T1 => (), T2 => () }) := refl
  def Three0 : ⊤ := (let c = 0; Three(T0, &c))
  def Three1 : ⊤ := (let c = 0; Three(T1, &c))
  def Three2 : ⊤ := (let c = 0; Three(T2, &c))
  -- over a local borrow, generic and at each value
  def Local (n : Nat) : Unit := (let c = 0; let x = &c; let h : Id(Unit, match n { Z => Eat(x), S _ => () }, match n { Z => Eat(x), S _ => () }) = refl; ())
  def Local0 : Unit := (let n = 0; let c = 0; let x = &c; let h : Id(Unit, match n { Z => Eat(x), S _ => () }, match n { Z => Eat(x), S _ => () }) = refl; ())
  def Local1 : Unit := (let n = 1; let c = 0; let x = &c; let h : Id(Unit, match n { Z => Eat(x), S _ => () }, match n { Z => Eat(x), S _ => () }) = refl; ())
  -- the suite's `IdThroughRet`, at each closed instance (the red team's I1)
  def RetSub (x0 : &Nat) : &Nat := match *x0 { Z => &*x0, S p3 => &p3 }
  def ThroughRet (x0 : &Nat) (x1 : &Nat) :
      Id(Prop, (match *x0 { Z => let a6 = RetSub(x1); Id(Unit, *x0 := clone(*a6), ()), S p7 => ⊤ }), (match *x0 { Z => let a6 = RetSub(x1); Id(Unit, *x0 := clone(*a6), ()), S p7 => ⊤ ∧ ⊤ })) := (
    match *x0 { Z => refl, S _ => refl }
  )
  def ThroughRet00 : ⊤ := (let c0 = 0; let c1 = 0; ThroughRet(&c0, &c1))
  def ThroughRet01 : ⊤ := (let c0 = 0; let c1 = 1; ThroughRet(&c0, &c1))
  def ThroughRet10 : ⊤ := (let c0 = 1; let c1 = 0; ThroughRet(&c0, &c1))
  -- a borrow the side does not consume is still protected: reading or writing its lender ends it
  reject def NotConsumed (n : Nat) : Unit := (let c = 0; let x = &c; let h : Id(Unit, match n { Z => (), S _ => (let a = clone(c); ()) }, match n { Z => (), S _ => (let a = clone(c); ()) }) = refl; *x := 1)
  reject def NotConsumedW : Unit := (let c = 0; let x = &c; let h : Id(Unit, (c := 9; ()), (c := 9; ())) = refl; *x := 1)
  -- the lender read in the other arm. The generic call and `n = 0` are rejected and `n = 1` is
  -- accepted, inside `Id` as outside it: the match's entry reads `c` (a capture of the arm that
  -- reads it), which ends `x` before any arm runs, so the arm that moves `x` reads `⊥`, and only an
  -- instance whose arm does not use `x` passes. The paths differ only in that direction (a rejected
  -- theorem with an accepted instance, never the reverse): fail-safe
  reject def LenderRead (n : Nat) : Unit := (let c = 0; let x = &c; let h : Id(Unit, match n { Z => Eat(x), S _ => (let a = clone(c); ()) }, match n { Z => Eat(x), S _ => (let a = clone(c); ()) }) = refl; ())
  reject def LenderRead0 : Unit := (let n = 0; let c = 0; let x = &c; let h : Id(Unit, match n { Z => Eat(x), S _ => (let a = clone(c); ()) }, match n { Z => Eat(x), S _ => (let a = clone(c); ()) }) = refl; ())
  -- D183: rejected (accepted before), as at an unknown `n`: the block's entry reads `c` (arm `S`), ending `x`,
  -- which arm `Z` passes on (D90's gap EK: Rust accepts, a known limit of the block's captures)
  reject def LenderRead1 : Unit := (let n = 1; let c = 0; let x = &c; let h : Id(Unit, match n { Z => Eat(x), S _ => (let a = clone(c); ()) }, match n { Z => Eat(x), S _ => (let a = clone(c); ()) }) = refl; ())
  reject def Outside (n : Nat) : Unit := (let c = 0; let x = &c; match n { Z => Eat(x), S _ => (let a = clone(c); ()) }; ())
  reject def Outside0 : Unit := (let n = 0; let c = 0; let x = &c; match n { Z => Eat(x), S _ => (let a = clone(c); ()) }; ())
  reject def Outside1 : Unit := (let n = 1; let c = 0; let x = &c; match n { Z => Eat(x), S _ => (let a = clone(c); ()) }; ())
}

#guard (run "IdConsumed" IdConsumed).rejectedWith [
  ("NotConsumed", "[Id-typestate] a side of Id ends the borrow x, which a binding outside the Id holds"),
  ("NotConsumedW", "[Id-typestate] a side of Id ends the borrow x, which a binding outside the Id holds"),
  ("LenderRead", "[Read] x was moved out or its borrow ended (reading ⊥)"),
  ("LenderRead0", "[Read] x was moved out or its borrow ended (reading ⊥)"),
  ("Outside", "[Read] x was moved out or its borrow ended (reading ⊥)"),
  ("Outside0", "[Read] x was moved out or its borrow ended (reading ⊥)"),
  ("LenderRead1", "[Read] x was moved out or its borrow ended (reading ⊥)"),
  ("Outside1", "[Read] x was moved out or its borrow ended (reading ⊥)")]

/-! ## `J` at runtime (D85)

The checker computes `J(A, a, b, P, h, t)` to `t` only when `a` and `b` are convertible ([J]),
and is otherwise stuck ([J-stuck]), in all its runs. Functions are convertible when their generic
calls are, so two functions with one graph and different code are not: `IdA` and `IdB` both mean
the identity on `Nat`, but at an unknown `σ` one returns `σ` and the other is stuck,
`⌈IdB(σ)⌉`. `CastFn` is accepted (its generic call closes the `J` off, [T-J-stuck]), and at the
closed call `CastFn(IdA, IdB, ⋆, MkFnBox(0))`, whose equation is true though not provable, the
checker's rule is stuck. The runtime (`Ochr/Runtime.lean`) runs the erased program, where `J` is
`t` unconditionally ([J-run]): its endpoints, motive and proof are statements, which the erased
program does not have. That is sound because the proof parameters' types are true, so the
endpoints mean the same (docs/29, Lean: `Model.Safety.castRT_safe`). The checker never runs in
runtime mode, so its verdicts here are those of [J] and [J-stuck]. -/

ochr RuntimeJ {
  inductive FnBox (k : Π(n : Nat). Nat) := MkFnBox(x : Nat)
  def IdA (n : Nat) : Nat := n
  def IdB (n : Nat) : Nat := match n { Z => Z, S m => S(m) }
  -- the two encodings are not convertible, so `refl` does not prove them equal
  reject def IdAB : Eq(Π(n : Nat). Nat, IdA, IdB) := refl
  -- a cast along an equation between functions
  def CastFn (f : Π(n : Nat). Nat) (g : Π(n : Nat). Nat) (h : Eq(Π(n : Nat). Nat, f, g)) (b : FnBox(f)) : FnBox(g) :=
    J(Π(n : Nat). Nat, f, g, λ(k : Π(n : Nat). Nat) : Type => FnBox(k), h, b)
  -- the checker runs `CastFn`'s body with its own rule: at endpoints that are not convertible
  -- the `J` is stuck and the call closes off, so `refl` does not prove the cast is `t` ...
  reject def CastFnRuns (h : Eq(Π(n : Nat). Nat, IdA, IdB)) :
      Id(FnBox(IdB), CastFn(IdA, IdB, h, MkFnBox[IdA](0)), MkFnBox[IdB](0)) := refl
  -- ... and at convertible endpoints it computes ([J])
  def CastFnSame : Id(FnBox(IdA), CastFn(IdA, IdA, refl, MkFnBox[IdA](0)), MkFnBox[IdA](0)) := refl
}

#guard (run "RuntimeJ" RuntimeJ).rejectedWith [
  ("IdAB", "the body of IdAB has type ⊤, but the goal is Eq(Π(n : Nat). Nat, IdA, IdB)"),
  ("CastFnRuns", "the body of CastFnRuns has type ⊤, but the goal is")]

namespace Ochr.RuntimeJTest
open Ochr Ochr.Surface

/-- `RuntimeJ`'s globals and inductive types, after checking it (its library first). -/
def sig : List GDef × List IndDecl :=
  let p := Ochr.Test.libOf {} 2000000 RuntimeJ ++ RuntimeJ.decls
  globalsAfter {} (p.filterMap fun d => (resolveProgram p d).toOption)

def box (f : String) : Value := .ind "FnBox" 0 ⟨"MkFnBox"⟩ [.gfn f] [.zero]

def result? : Outcome Value → Option Value
  | .ok v _ => some v
  | _ => none

/-- `CastFn(f, g, ⋆, MkFnBox(0))`, the proof erased, by the runtime (`runtime`) or by the
checker's own untyped run. -/
def castFn (runtime : Bool) (f g : String) : Outcome Value :=
  closedCall sig.1 sig.2 "CastFn" [.gfn f, .gfn g, .proof, box f] runtime

-- the runtime's entry point: `J` returns the transported term ([J-run])
#guard result? (runCall sig.1 sig.2 "CastFn" [.gfn "IdA", .gfn "IdB", .proof, box "IdA"]) == some (box "IdA")
-- twin: the same call under the checker's rule is stuck at `J` ([J-stuck]), so it closes off
-- ([Close]): its result is the sealed program of the call
#guard match result? (castFn false "IdA" "IdB") with
  | some (.sealed (.call (.val (.gfn "CastFn")) _ _)) => true
  | _ => false
-- at convertible endpoints the two rules agree ([J])
#guard result? (castFn false "IdA" "IdA") == some (box "IdA")
#guard result? (castFn true "IdA" "IdA") == some (box "IdA")

end Ochr.RuntimeJTest


/-! ## Rewriting

`rewrite h in t`, for `h : Eq A a b`, proves the goal `G` from `t : G'`, where `G'` is `G`
with every occurrence of `b`'s normal form replaced by `a` (the replacement a case split
uses to generalise a sealed program, D34, here local to the goal). `rewrite ← h in t`
replaces `a` by `b`. It is `J(A, a, b, λz. G[z/b], h, t)` with the motive read off the goal,
so it needs a known goal: tail position, a call's argument, or an annotated `let` (D60). -/

ochr Rewriting uses Nats {
  -- Symmetry and transitivity, and congruence without a motive.
  def RwSymm (x : Nat) (y : Nat) (h : Eq(Nat, x, y)) : Eq(Nat, y, x) := rewrite h in refl
  def RwTrans (x : Nat) (y : Nat) (z : Nat) (h1 : Eq(Nat, x, y)) (h2 : Eq(Nat, y, z)) : Eq(Nat, x, z) := rewrite h2 in h1
  def RwCong (x : Nat) (y : Nat) (h : Eq(Nat, x, y)) : Eq(Nat, Add(x, 2), Add(y, 2)) := rewrite h in refl
  def RwBack (x : Nat) (y : Nat) (h : Eq(Nat, x, y)) : Eq(Nat, Add(x, 2), Add(y, 2)) := rewrite ← h in refl

  -- A sealed program is rewritten like any value: `Add(x, 0)` becomes `x`.
  def RwSealed (x : Nat) (h : Eq(Nat, Add(x, 0), x)) : Eq(Nat, Add(Add(x, 0), 1), Add(x, 1)) := rewrite ← h in refl

  -- The goal comes from the context: a parameter's type, or an annotation. In tail
  -- position the rewritten goal is the path's goal, so the rest may split.
  def UseEq (a : Nat) (b : Nat) (p : Eq(Nat, a, b)) : Eq(Nat, a, b) := p
  def RwArg (x : Nat) (y : Nat) (h : Eq(Nat, x, y)) : Eq(Nat, y, x) := UseEq(y, x, rewrite h in refl)

  def RwLet (x : Nat) (y : Nat) (h : Eq(Nat, x, y)) : Eq(Nat, y, x) := (
    let p : Eq(Nat, y, x) = (rewrite h in refl);
    p
  )

  def RwSplit (x : Nat) (y : Nat) (h : Eq(Nat, x, y)) : Id(Nat, Add(clone(y), 0), clone(x)) := (
    rewrite h in match x {
      Z => refl,
      S p => AddMZero(&p),
    }
  )

  -- The direction matters: `h : x = y` rewrites `y` to `x`, and a goal about `x` needs
  -- `rewrite ← h`. A rewrite that finds nothing leaves the goal as it is ([T-Rewrite] has no
  -- premise that `b` occurs; rule-audit C22), so `k` does not prove it in `RwWrongDir`, and
  -- `RwNothing`'s `refl` does.
  def RwRightDir (x : Nat) (y : Nat) (h : Eq(Nat, x, y)) (k : Eq(Nat, y, 3)) : Eq(Nat, x, 3) := rewrite ← h in k
  reject def RwWrongDir (x : Nat) (y : Nat) (h : Eq(Nat, x, y)) (k : Eq(Nat, y, 3)) : Eq(Nat, x, 3) := rewrite h in k
  def RwNothing (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) : ⊤ := rewrite h in refl

  -- Here the wrong direction finds `x` inside `Add(x, 0)` too, and leaves a goal `refl`
  -- does not prove.
  reject def RwSealedWrongDir (x : Nat) (h : Eq(Nat, Add(x, 0), x)) : Eq(Nat, Add(Add(x, 0), 1), Add(x, 1)) := rewrite h in refl

  -- The rewritten goal must be what `t` proves; `h` must be an equation; the goal must be
  -- known and a proposition; and an equation between equal sides rewrites nothing.
  reject def RwMismatch (x : Nat) (y : Nat) (h : Eq(Nat, x, y)) : Eq(Nat, Add(y, 1), 7) := rewrite h in refl
  reject def RwNotEq (P : Prop) (p : P) : P := rewrite p in p

  reject def RwNoGoal (x : Nat) (y : Nat) (h : Eq(Nat, x, y)) : Nat := (
    let p = (rewrite h in refl);
    0
  )

  reject def RwData (x : Nat) (y : Nat) (h : Eq(Nat, x, y)) : Nat := rewrite h in x
  reject def RwFalse (x : Nat) (h : Eq(Nat, x, x)) : Eq(Nat, x, S(x)) := rewrite h in refl
}


/-! ## All the owners of a returned borrow are observed

`Pick(n, &a, &b)` returns a borrow into `a` or `b`, depending on `n`. At an abstract `n`,
the hole for its contents is in both `a` and `b`, so an `Id` about writes through it
observes both: it is a conjunction with one equation per owner (D18). -/

ochr Owners uses Fixtures {
  def Probe (z : &Nat) (e : Id(Unit, *z := 0, *z := 1)) : Unit := ()

  -- `Probe`'s second parameter, at `z = r`, is not proved by `refl`. Since D186 it is
  -- `Eq(Nat, 0, 1)`: the observation at `Probe`'s call is detached from `Use`'s frame and compares
  -- `r`'s final at a cell of its own; before, it was a conjunction over `a` and `b`, through
  -- `Pick`'s two fills. (The guard after this block checks the message.)
  reject def Use (n : Nat) (a : Nat) (b : Nat) : Unit := (
    let r = Pick(n, &a, &b);
    Probe(r, refl)
  )

  -- ## What goes wrong without this rule
  -- The annotated block below forms the type of `e` while the hole is in both `a` and `b`.
  -- In its `S` arm `r` points into `b`, so the equation about `a` holds by `refl`, but the
  -- one about `b` is `0 = 1`, and the arm is rejected. If only the first owner were observed
  --, `BadD18` would be accepted, and `ClosedD18` would be a closed
  -- proof of `0 = 1`.
  def Pick3 (x : &Nat) (y : &Nat) (s : Nat) : &Nat := (
    match s {
      Z => x,
      S _ => y,
    }
  )

  def K (z : &Nat) (e : Id(Unit, *z := 0, *z := 1)) : Eq(Nat, 0, 1) := e

  reject def BadD18 (s : Nat) (hs : Eq(Nat, s, 1)) (a : Nat) (b : Nat) : Eq(Nat, 0, 1) := (
    let r = Pick3(&a, &b, clone(s));
    let e : Id(Unit, *r := 0, *r := 1) = match s {
      Z => hs,
      S _ => refl,
    };
    K(r, e)
  )

  -- twin of BadD18: the two equations agree (`0 = 0`), so both owners hold by `refl` and the statement is true
  def K0 (z : &Nat) (e : Id(Unit, *z := 0, *z := 0)) : Eq(Nat, 0, 0) := e

  def BadD18Ok (s : Nat) (hs : Eq(Nat, s, 1)) (a : Nat) (b : Nat) : Eq(Nat, 0, 0) := (
    let r = Pick3(&a, &b, clone(s));
    let e : Id(Unit, *r := 0, *r := 0) = match s {
      Z => refl,
      S _ => refl,
    };
    K0(r, e)
  )

  reject def ClosedD18 : Eq(Nat, 0, 1) := BadD18(1, refl, 0, 0)
  -- twin of ClosedD18: calls the corrected `BadD18Ok`, proving the true `0 = 0`
  def ClosedD18Ok : Eq(Nat, 0, 0) := BadD18Ok(1, refl, 0, 0)

  -- The same without an annotated block: the hypothesis `h` recomputes, with local copies,
  -- exactly the sealed program that `a1` holds after `Pick`.
  def Neq (y : &Nat) (h : Id(Unit, *y := Z, *y := S(Z))) : Eq(Nat, Z, S(Z)) := h

  reject def GR (a1 : Nat) (a2 : Nat) (b : Nat)
      (h : Eq(Nat, let c1 = a1; let c2 = a2; let r = Pick(b, &c1, &c2); *r := Z; c1, let c1 = a1; let c2 = a2; let r = Pick(b, &c1, &c2); *r := S(Z); c1)) :
      Eq(Nat, Z, S(Z)) := (
    let r = Pick(b, &a1, &a2);
    Neq(r, h)
  )

  -- twin of GR: both sides write the same value (`Z`), so the conjunction is provable and the claim is `Z = Z`
  def Neq0 (y : &Nat) (h : Id(Unit, *y := Z, *y := Z)) : Eq(Nat, Z, Z) := h

  def GROk (a1 : Nat) (a2 : Nat) (b : Nat)
      (h : Eq(Nat, let c1 = a1; let c2 = a2; let r = Pick(b, &c1, &c2); *r := Z; c1, let c1 = a1; let c2 = a2; let r = Pick(b, &c1, &c2); *r := Z; c1)) :
      Eq(Nat, Z, Z) := (
    let r = Pick(b, &a1, &a2);
    Neq0(r, h)
  )

  reject def BadR : Eq(Nat, Z, S(Z)) := GR(0, 0, 1, refl)
  -- twin of BadR: calls the corrected `GROk`, proving `Z = Z`
  def BadROk : Eq(Nat, Z, Z) := GROk(0, 0, 1, refl)

  -- The curried form of the attack cannot even be stated: `G`'s result type is a Π-type
  -- that would capture the borrow `z`, and types capture values, never borrows (RULES §1).
  reject def G (z : &Nat) : (Π(e : Id(Unit, *z := 0, *z := 1)). False) := (
    λ(e : Id(Unit, *z := 0, *z := 1)) : False => e
  )

  reject def BadC2 (n : Nat) (a : Nat) (b : Nat) : Id(Nat, clone(n), 0) := (
    let r = Pick(n, &a, &b);
    let h = G(r);
    match n {
      Z => refl,
      S m => h(refl),
    }
  )

  -- The owners are observed in the order the two sides first reach them, not in Ω's order:
  -- closed off, the match below binds `n0` before `x2`'s content, and the conjunction must
  -- still come out as written (fuzz-port's R6: the order was Ω's, and the true statement
  -- `IdOrder` was rejected at the generic call, where `OrderSwapped` was accepted).
  def IdOrder (n0 : Nat) (x2 : &Nat) :
      Id(Prop, (match n0 { Z => Id(Unit, *x2 := 1, n0 := clone(*x2)), S p2 => ⊤ }), (match n0 { Z => Eq(Nat, 1, *x2) ∧ Eq(Nat, 0, *x2), S p2 => ⊤ })) := (
    match n0 { Z => refl, S _ => refl }
  )
  reject def OrderSwapped (n0 : Nat) (x2 : &Nat) :
      Id(Prop, (match n0 { Z => Id(Unit, *x2 := 1, n0 := clone(*x2)), S p2 => ⊤ }), (match n0 { Z => Eq(Nat, 0, *x2) ∧ Eq(Nat, 1, *x2), S p2 => ⊤ })) := (
    match n0 { Z => refl, S _ => refl }
  )
  def OrderAtZero (x2 : &Nat) :
      Id(Prop, let n0 = 0; Id(Unit, *x2 := 1, n0 := clone(*x2)), Eq(Nat, 1, *x2) ∧ Eq(Nat, 0, *x2)) := refl
  -- Written places come first, then places only read through a borrow: closed off, `n1`
  -- becomes a borrow parameter, and its read in `(1, n1)` must not put it first.
  def IdOrderRead (x0 : &(Nat × Nat)) (n1 : Nat) :
      Id(Prop, (match n1 { Z => ⊤, S p => Id(Unit, *x0 := (1, clone(n1)), n1 := 0) }), (match n1 { Z => ⊤, S p => Eq(Nat × Nat, (1, n1), *x0) ∧ Eq(Nat, n1, 0) })) := (
    match n1 { Z => refl, S _ => refl }
  )

  -- An owner reached through a returned borrow, in a sealed program's re-run, where its cell
  -- is untyped and still lent out: it is typed by what the observation reads from it
  -- (fuzz-port's R1 residual, once rejected with "cannot infer the type of the value loan").
  def RetSub (x0 : &Nat) : &Nat := match *x0 { Z => &*x0, S p3 => &p3 }
  def IdThroughRet (x0 : &Nat) (x1 : &Nat) :
      Id(Prop, (match *x0 { Z => let a6 = RetSub(x1); Id(Unit, *x0 := clone(*a6), ()), S p7 => ⊤ }), (match *x0 { Z => let a6 = RetSub(x1); Id(Unit, *x0 := clone(*a6), ()), S p7 => ⊤ ∧ ⊤ })) := (
    match *x0 { Z => refl, S _ => refl }
  )
}


/-- The message rejecting `Owners.Use`: it states `Probe`'s parameter type. -/
def useMessage : String :=
  match ((run "Owners" Owners).rows.find? (·.name == "Use")).map (·.verdict) with
  | some (Ochr.Verdict.rejected m _) => m
  | _ => ""

-- D186: at `Probe`'s call `r` is observed detached from `Use`'s frame, at a cell of its own, so
-- the parameter type is `Eq(Nat, 0, 1)`, `False` (before, all owners: a conjunction over `a` and `b`
-- through `Pick`'s two fills)
#guard useMessage == "argument 2 (e) has type ⊤, expected False"

#eval IO.println useMessage

/-! ### An observation is detached from everything below its frame (D186)

`Id`'s observation runs on a copy of its own frame alone: every borrow the frame holds that is lent
from below (a borrow parameter's, a borrow argument at a call site, a borrow a stuck call returned)
is observed at a cell of its own, holding its final, as a function's own check observes its borrow
parameters. So an `Id` means the same at a call site and in its function's own check, and no
observation ends, tests or reads a place of the caller. The five sites below were accepted functions
whose calls were rejected, because the callee's observation ended and tested the caller's borrows
(D98, [Repack]) or compared the caller's owners while the caller held them open (docs/18, the
locality faults). -/

ochr Detached uses Nats, Fixtures {
  def G5 (x : &Nat) (e : Id(Unit, *x := 0, *x := 1)) : False := e
  def H (x : &Nat) (e : Id(Unit, *x := 0, *x := 0)) : Unit := ()
  def FJ2 (n : Nat) (x : &Nat) : Unit := match n { Z => (let h : Id(Unit, *x := 0, *x := 0) = refl; ()), S(m) => (), }
  def FJ0 (n : Nat) : Unit := match n { Z => (let h : Id(Unit, (), ()) = refl; ()), S(m) => (), }
  -- site 1: the caller holds a borrow whose content is partly moved out (once [D53] at its end)
  def S1 (n : Nat) : Unit := (let p : Pair(Nat, Nat) = Mk(1, 2); let r = &p; let z = (*r).1; FJ2(n, &(*r).0); (*r).1 := z; ())
  def S1Z : Unit := S1(Z)
  def S1u (n : Nat) : Unit := (let p : Pair(Nat, Nat) = Mk(1, 2); let r = &p; let z = (*r).0; FJ0(n); (*r).0 := z; ())
  def S1uZ : Unit := S1u(Z)
  def AAnc : Unit := (let p : Pair(Nat, Nat) = Mk(1, 2); let r = &p; let z = (*r).1; H(&(*r).0, refl); (*r).1 := z; ())
  -- site 2: the caller holds an owner open (once [Repack] at the owner)
  inductive Bit := B0 | B1
  def Payload (b : Bit) : Type := match b { B0 => Nat, B1 => Unit, }
  inductive TW := MkTW(b : Bit, x : Payload(b), w : Nat)
  def S2 (n : Nat) : Unit := (let t = MkTW(B0, 3, 5); match t { MkTW(b, x, w) => (b := B1; FJ2(n, &w); x := ()), })
  def S2Z : Unit := S2(Z)
  def OpenCall : Unit := (let t = MkTW(B0, 3, 5); match t { MkTW(b, x, w) => (b := B1; H(&w, refl); x := ()), })
  -- site 3: the caller holds a borrow whose content is open (once [Repack] at its end)
  inductive Void : Type
  inductive One := O
  def Fin1 (n : Nat) : Type := match n { Z => Void, S(m) => One, }
  inductive VW2 := MkVW2(n : Nat, x : Fin1(n), w : Nat)
  def S3 (n : Nat) : Unit := (let t = MkVW2(S(Z), O, 5); let r = &t; match *r { MkVW2(k, x, w) => (k := Z; FJ2(n, &w); k := S(Z)), })
  def S3Z : Unit := S3(Z)
  -- site 4: the caller's borrow has a stuck call's fill among its sites (once [D53] at its end)
  def PickP (n : Nat) (x : &Pair(Nat, Nat)) (y : &Pair(Nat, Nat)) : &Pair(Nat, Nat) := match n { Z => x, S(m) => y, }
  def S4 (n : Nat) (m : Nat) : Unit := (let p : Pair(Nat, Nat) = Mk(1, 2); let q : Pair(Nat, Nat) = Mk(3, 4); let r = PickP(m, &p, &q); *r := Mk(7, 8); let z = (*r).1; FJ2(n, &(*r).0); (*r).1 := z; ())
  def S4Z (m : Nat) : Unit := S4(Z, m)
  -- site 5: the side opens the caller's owner through a borrow of an index field (once [Repack])
  inductive VV := MkVV(n : Nat, x : Fin1(n))
  def S5 (n : Nat) : Unit := (let t = MkVV(S(Z), O); match t { MkVV(k, x) => (FJ2(n, &k); k := S(Z)), })
  def S5Z : Unit := S5(Z)
  def AH8 : Unit := (let t = MkVV(S(Z), O); match t { MkVV(n, x) => (H(&n, refl); n := S(Z)), })
  -- the observing frame's own borrow, its content moved out: still rejected, as when it runs
  reject def InFrameMoved : Unit := (let p : Pair(Nat, Nat) = Mk(1, 2); let r = &p; let z = (*r).1; let h : Id(Unit, (), ()) = refl; (*r).1 := z; ())
  -- false at a call site, whatever the argument: each parameter type is `Eq(Nat, 0, 1)`
  reject def C1 : False := (let a = 3; G5(&a, refl))
  reject def C2 : False := (let p : Pair(Nat, Nat) = Mk(1, 2); G5(&p.0, refl))
  reject def C3 (x : &Nat) : False := G5(&*x, refl)
  reject def C4 (n : Nat) (x : &Nat) (y : &Nat) : False := G5(Pick(n, x, y), refl)
  reject def C5 (n : Nat) : False := (let a = 1; let b = 2; G5(Pick(n, &a, &b), refl))
  reject def C6 (x : &Nat) : False := G5(TailM(x), refl)
  reject def C7 (g : Π(x : &Nat). &Nat) (x : &Nat) : False := G5(g(x), refl)
  reject def C8 (g : Π(x : &Nat). &Nat) : False := (let a = 0; G5(g(&a), refl))
  -- twins of C1 to C8, true: accepted
  def T1 : Unit := (let a = 3; H(&a, refl))
  def T2 (n : Nat) : Unit := (let a = 1; let b = 2; H(Pick(n, &a, &b), refl))
  def T3 (x : &Nat) : Unit := H(TailM(x), refl)
  def T4 (g : Π(x : &Nat). &Nat) : Unit := (let a = 0; H(g(&a), refl))
  -- a function's own check: a parameter passed whole to a call returning a borrow; the result is
  -- lent at the parameter's cell, so it is lent from below and observed at a cell of its own
  def OwnRF (x : &Nat) : Unit := (let r = TailM(x); let h : Eq(Prop, Id(Unit, *r := 0, *r := 1), False) = refl; ())
  -- its twin, a reborrow: the result is lent inside `x`'s content, internal to the frame, and its
  -- owner is `x`'s cell, through `TailM`'s fill (a stuck equation, as before)
  reject def OwnRx (x : &Nat) : Unit := (let r = TailM(&*x); let h : Eq(Prop, Id(Unit, *r := 0, *r := 1), False) = refl; ())
  -- a borrow lent both below (the parameter `x`) and in the frame (the local `a`): its cell and `a`
  reject def Both (n : Nat) (x : &Nat) : Unit := (let a = 0; let r = Pick(n, x, &a); let h : Id(Unit, *r := 0, *r := 1) = refl; ())
}

#guard (run "Detached" Detached).rejectedWith [
  ("InFrameMoved", "[D53] a borrow ends while its content is partly moved out"),
  ("C1", "argument 2 (e) has type ⊤, expected False"),
  ("C2", "argument 2 (e) has type ⊤, expected False"),
  ("C3", "argument 2 (e) has type ⊤, expected False"),
  ("C4", "argument 2 (e) has type ⊤, expected False"),
  ("C5", "argument 2 (e) has type ⊤, expected False"),
  ("C6", "argument 2 (e) has type ⊤, expected False"),
  ("C7", "argument 2 (e) has type ⊤, expected False"),
  ("C8", "argument 2 (e) has type ⊤, expected False"),
  ("OwnRx", "the ascribed term has type ⊤, expected Eq(Prop, Eq(Nat, ⌈let c1 = σ0; let r = TailM(&c1); *r := 0; c1⌉"),
  ("Both", "the ascribed term has type ⊤, expected False ∧ Eq(Nat, ⌈")]

/-! ## [Eq-inj] reads the parameters from the equation's type only (D144)

`Eq(A, C(ā; v̄), C(ā; w̄))` between two values of one constructor computes to the equations between
their fields, at the field types instantiated at the parameters of the equation's type `A = D(ā)`
(the paper's [Eq-inj]). Until D144 the checker also took the parameters the values record when `A`
was not `D(…)`; at such a type (an unknown, a sealed type) the equation now stays, as it does at a
dependent constructor whose index fields differ. No program reaches that case: with it made an
error, every verdict of the suite, the case studies and the probes was unchanged, and so was every
row below, each an attempt to bring two values of one constructor to an equation at a type that
is not their inductive (a cast to an unknown type through `J`, an unknown type parameter, a
type-function call stuck at the generic call and refined, a `J` whose endpoints a split makes
convertible, a borrow, an `Id` observation, `cong`'s codomain). Their values only meet at the
instantiated type, or the equation's sides are rejected at the stuck type. The change is pinned
on a state below. -/

ochr EqInjType uses Nats {
  inductive Box (A : Type) := MkBox(x : A)
  inductive Two (A : Type) := L(x : A) | R(y : A)
  def F (n : Nat) : Type := match n { Z => Box(Nat), S(m) => Box(Nat), }
  def mk (n : Nat) : F(n) := match n { Z => MkBox(1), S(m) => MkBox(2), }
  def U1 (T : Type) (h : Eq(Type, Box(Nat), T)) : Prop := Eq(T, J(Type, Box(Nat), T, λ(X : Type) : Type => X, h, MkBox(3)), J(Type, Box(Nat), T, λ(X : Type) : Type => X, h, MkBox(4)))
  def U1C : Eq(Prop, U1(Box(Nat), refl), False) := refl
  def U2 (T : Type) (x : T) (y : T) : Prop := Eq(Box(T), MkBox(x), MkBox(y))
  def U2C : Eq(Prop, U2(Box(Nat), MkBox(1), MkBox(2)), False) := refl
  def S1 (n : Nat) : Prop := Eq(F(n), mk(n), mk(n))
  reject def S2 (n : Nat) : Prop := Eq(F(n), mk(n), mk(S(n)))
  reject def S3 (n : Nat) (m : Nat) : Prop := Eq(F(n), mk(m), mk(m))
  def J1 (n : Nat) (h : Eq(Nat, 0, n)) : Prop := Eq(F(n), J(Nat, 0, n, λ(k : Nat) : Type => F(k), h, MkBox(5)), J(Nat, 0, n, λ(k : Nat) : Type => F(k), h, MkBox(6)))
  def J1C : Eq(Prop, J1(0, refl), False) := refl
  def J2 (n : Nat) (m : Nat) (h : Eq(Nat, 0, n)) : Nat := (let p : Prop = Eq(F(m), J(Nat, 0, n, λ(k : Nat) : Type => F(m), h, mk(m)), J(Nat, 0, n, λ(k : Nat) : Type => F(m), h, mk(m))); match n { Z => 0, S(k) => 1, })
  def B1 (r : &Box(Nat)) : Prop := Eq(Box(Nat), *r, MkBox(3))
  def B1C : Eq(Prop, (let c = MkBox(3); B1(&c)), True) := refl
  def I1 (n : Nat) : Prop := Id(F(n), (let c : F(n) = mk(n); c), (let d : F(n) = mk(n); d))
  reject def I2 (n : Nat) : Prop := Id(Nat, (let c : F(n) = mk(n); 0), (let d : F(n) = mk(S(n)); 0))
  def C1 (n : Nat) (m : Nat) (h : Eq(Nat, n, m)) : Eq(F(n), mk(n), mk(n)) := refl
  reject def C2 (n : Nat) (m : Nat) (h : Eq(Nat, n, m)) : Prop := Eq(F(n), mk(n), mk(m))
  def T1 (T : Type) (h : Eq(Type, Two(Nat), T)) : Prop := Eq(T, J(Type, Two(Nat), T, λ(X : Type) : Type => X, h, L(1)), J(Type, Two(Nat), T, λ(X : Type) : Type => X, h, R(1)))
}

#guard (run "EqInjType" EqInjType).rejectedWith [
  ("S2", "the right side of Eq has type Box(Nat), expected ⌈F(σ0)⌉"),
  ("S3", "the left side of Eq has type ⌈F(σ1)⌉, expected ⌈F(σ0)⌉"),
  ("I2", "the ascribed term has type Box(Nat), expected ⌈F(σ0)⌉"),
  ("C2", "the right side of Eq has type ⌈F(σ1)⌉, expected ⌈F(σ0)⌉")]

namespace Ochr.Examples.EqInjType
open Ochr

/-- `inductive B (A : Type) := MkB(x : A)`. -/
def declB : IndDecl := { name := "B", params := [(⟨"A"⟩, .sort 1)], ctors := [("MkB", [("x", .place (.var 0))])] }

/-- `MkB[Nat](n)`: a value of `B(Nat)` recording its parameter `Nat`. -/
def mkB (n : Value) : Value := .ind "B" 0 ⟨"MkB"⟩ [.tNat] [n]

/-- `Eq(A, MkB[Nat](0), MkB[Nat](1))`, computed (`mkEqM`) from a state with `B` declared and one
unknown type `σ0`. -/
def eqAt (A : Value) : Option Value :=
  match runM (mkEqM 100 A (mkB .zero) (mkB (.succ .zero))) { inds := [declB], nextAbs := 1, absTy := #[.sort 1] } with
  | .ok v => some v
  | .error _ => none

-- at the equation's own type `B(Nat)`: injectivity, then `0 = 1` is `False`
#guard eqAt (.tInd "B" [.tNat]) == some vFalse
-- at an unknown type: the equation stays (before D144 it computed to `False`, by the values'
-- recorded parameters)
#guard eqAt (.abs 0) == some (.tEq (.abs 0) (mkB .zero) (mkB (.succ .zero)))

end Ochr.Examples.EqInjType

/-! ## The proof formers in every position (D169)

`cong`, `symm`, `trans` and `rewrite` build a proof's type from computed values (`cong`, from two
calls' results); D169 runs each arm erased whatever the caller's flag (`Units.lean`). The pre-pass
erases them everywhere but at a call's head, and a call headed by one is erased by its own pre-pass,
so no program runs an arm with the flag down. These are the places the surface lets them stand: a
lemma's body (accepted, and rejected with each former's own message), an argument (of `cong`, of a
lemma, of `J`), a statement inside a function called at runtime next to a live borrow, a fill over a
live hole, a borrowed argument and a closure, and the head of a call (rejected: "not a function type",
or `rewrite` with no goal there). Every verdict, message and derivation is the same on main's checker. -/

ochr ProofFormerSites uses Nats {
  def Succ (k : Nat) : Nat := S(k)
  def UseEq (x : Nat) (y : Nat) (e : Eq(Nat, x, y)) : Eq(Nat, y, x) := symm(e)
  -- a lemma's body
  def LC (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) : Eq(Nat, S(a), S(b)) := cong(Succ, h)
  def LS (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) : Eq(Nat, b, a) := symm(h)
  def LT (a : Nat) (b : Nat) (c : Nat) (h : Eq(Nat, a, b)) (k : Eq(Nat, b, c)) : Eq(Nat, a, c) := trans(h, k)
  def LR (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) (k : Eq(Nat, S(a), 1)) : Eq(Nat, S(b), 1) := rewrite h in k
  def LRR (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) (k : Eq(Nat, S(b), 1)) : Eq(Nat, S(a), 1) := rewrite ← h in k
  def LCB (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) : Eq(Nat, Add(a, 1), Add(b, 1)) := cong(λ(k : Nat) : Nat => (let y = clone(k); AddM(&y, 1); y), h)
  reject def LCBad (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) : Eq(Nat, S(a), S(a)) := cong(Succ, h)
  reject def LSBad (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) : Eq(Nat, a, b) := symm(a)
  reject def LTBad (a : Nat) (b : Nat) (c : Nat) (h : Eq(Nat, a, b)) (k : Eq(Nat, a, c)) : Eq(Nat, a, c) := trans(h, k)
  reject def LRBad (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) (k : Eq(Nat, S(b), 1)) : Eq(Nat, S(b), 1) := rewrite h in k
  -- an argument
  def AC (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) : Eq(Nat, S(S(a)), S(S(b))) := cong(Succ, cong(Succ, h))
  def AS (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) : Eq(Nat, a, b) := UseEq(b, a, symm(h))
  def AT (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) : Eq(Nat, a, a) := trans(h, symm(h))
  def AR (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) (k : Eq(Nat, S(a), 1)) : Eq(Nat, 1, S(b)) := UseEq(S(b), 1, rewrite h in k)
  def AJ (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) (n : Nat) : Nat := J(Nat, b, a, λ(z : Nat) : Type => Nat, symm(h), n)
  def ACo (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) : Eq(Nat, Add(a, 0), Add(b, 0)) := cong(λ(k : Nat) : Nat => Add(k, 0), h)
  -- a statement inside a function called at runtime, next to a live borrow, a fill, a borrowed argument, a closure
  def RC (n : Nat) (m : Nat) (h : Eq(Nat, n, m)) : Nat := (let e : Eq(Nat, S(n), S(m)) = cong(Succ, h); S(n))
  def RCUse (n : Nat) : Nat := RC(clone(n), n, refl)
  def RCUseRuns : Eq(Nat, RCUse(2), 3) := refl
  def RCLent (x : Nat) : Nat := (let r = &x; let e : Eq(Nat, S(x), S(x)) = cong(Succ, refl); *r := 1; x)
  def RCLentRuns : Eq(Nat, RCLent(4), 1) := refl
  def RSLent (x : Nat) : Nat := (let r = &x; let e : Eq(Nat, x, x) = symm(refl); *r := 1; x)
  def RTLent (x : Nat) : Nat := (let r = &x; let e : Eq(Nat, x, x) = trans(refl, refl); *r := 1; x)
  def RRLent (x : Nat) (h : Eq(Nat, x, 0)) : Nat := (let r = &x; let e : Eq(Nat, x, 0) = (rewrite h in refl); *r := 1; clone(x))
  def RCRef (x : &Nat) (h : Eq(Nat, *x, 0)) : Nat := (let e : Eq(Nat, S(*x), 1) = cong(Succ, h); *x := 5; 0)
  def RCFill (n : Nat) : Nat := (let x = S(n); let q = TailM(&x); let e : Eq(Nat, S(x), S(x)) = cong(Succ, refl); *q := 0; x)
  def RCFillRuns : Eq(Nat, RCFill(2), 3) := refl
  def RCClo (x : Nat) : Nat := (let r = &x; let e : Eq(Nat, Add(x, 0), Add(x, 0)) = cong(λ(k : Nat) : Nat => Add(k, 0), refl); *r := 1; x)
  def RCCall (n : Nat) (m : Nat) (h : Eq(Nat, n, m)) : Nat := (let e = LC(n, m, h); clone(n))
  def RCCallRuns : Eq(Nat, RCCall(2, 2, refl), 2) := refl
  -- the head of a call
  reject def HC (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) : Nat := cong(Succ, h)(0)
  reject def HS (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) : Nat := symm(h)(0)
  reject def HT (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) : Nat := trans(h, symm(h))(0)
  reject def HR (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) (k : Eq(Nat, S(b), 1)) : Nat := (rewrite h in k)(0)
  reject def HCLent (x : Nat) (h : Eq(Nat, x, 0)) : Nat := (let r = &x; let v = cong(Succ, h)(0); *r := 1; v)
  reject def HCStmt (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) : Prop := Eq(Nat, cong(Succ, h)(0), 0)
  reject def HLemma (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) : Nat := LC(a, b, h)(0)
}

#guard (run "ProofFormerSites" ProofFormerSites).rejectedWith [
  ("LCBad", "the body of LCBad has type Eq(Nat, σ0, σ1), but the goal is ⊤"),
  ("LSBad", "symm: not an equation"),
  ("LTBad", "trans: Eq(Nat, σ0, σ1) and Eq(Nat, σ0, σ2) do not compose"),
  ("LRBad", "the body of LRBad has type Eq(Nat, σ1, 0), but the goal is Eq(Nat, σ0, 0)"),
  ("HC", "not a function type: Eq(Nat, σ0, σ1)"),
  ("HS", "not a function type: Eq(Nat, σ1, σ0)"),
  ("HT", "not a function type: ⊤"),
  ("HR", "rewrite: the goal is not known here"),
  ("HCLent", "not a function type: Eq(Nat, σ0, 0)"),
  ("HCStmt", "not a function type: Eq(Nat, σ0, σ1)"),
  ("HLemma", "not a function type: Eq(Nat, σ0, σ1)")]

/-! ## `J`'s motive in every position (D170)

`J`'s typed path calls its motive twice, `P(a)` and `P(b)`, and uses both results as types; D170 runs
the two calls erased whatever the caller's flag (`Units.lean`). A motive declared into `Type` or
`Prop` already ran erased by its class; one declared into an alias of a sort (`TU`, as `Universes.lean`'s
`PropF(x)` and `PC`) has class 0 and ran with the caller's flag. These are the places the surface lets a
motive stand: a local function, a global, a global or a `λ` into `TU`, a closure over a lent place
(the capture, in a statement, reads the place on a private copy, so the borrow lives on), a motive
whose argument is a borrow (rejected: `&` is never inside a type, D48), a proposition in a lemma's
body; and the `J` itself in tail position, as an argument, in a statement, under an annotation, at
the head of a call, next to a live borrow, through a borrowed argument and beside a fill over a live
hole. Every verdict, message and derivation is the same on main's checker. -/

ochr JMotiveSites uses Nats {
  def TU : Type₁ := Type
  def PM (z : Nat) : Type := Nat
  def PU (z : Nat) : TU := Nat
  def PF (z : Nat) : Type := match z { Z => Nat, S _ => Nat }
  def PFn (z : Nat) : Type := Π(k : Nat). Nat
  def PB (z : &Nat) : Type := Nat
  def Pr (z : Nat) : Prop := Eq(Nat, z, z)
  -- the motive: a local function, a global, a global into an alias of Type (its calls not erased by their class), a λ into it
  def JLocal (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) (n : Nat) : Nat := (let P = (λ(z : Nat) : Type => Nat); J(Nat, a, b, P, h, n))
  def JLocalU (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) (n : Nat) : Nat := (let P = (λ(z : Nat) : TU => Nat); J(Nat, a, b, P, h, n))
  def JGlobal (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) (n : Nat) : Nat := J(Nat, a, b, PM, h, n)
  def JAlias (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) (n : Nat) : Nat := J(Nat, a, b, PU, h, n)
  def JAliasLam (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) (n : Nat) : Nat := J(Nat, a, b, λ(z : Nat) : TU => Nat, h, n)
  reject def JMatch (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) (n : Nat) : Nat := J(Nat, a, b, PF, h, n)
  def JMatchKnown (n : Nat) : Nat := J(Nat, 0, 0, PF, refl, n)
  -- a closure over a lent place
  def JCloLent (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) (n : Nat) : Nat := (let k = 0; let r = &k; let v = J(Nat, a, b, λ(z : Nat) : Type => PF(k), h, n); *r := 1; v)
  def JCloLentU (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) (n : Nat) : Nat := (let k = 0; let r = &k; let v = J(Nat, a, b, λ(z : Nat) : TU => PF(k), h, n); *r := 1; v)
  def JCloDone (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) (n : Nat) : Nat := (let k = 0; let r = &k; *r := 1; J(Nat, a, b, λ(z : Nat) : TU => PF(k), h, n))
  reject def JCloLocal (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) (n : Nat) : Nat := (let k = 0; let r = &k; let P = (λ(z : Nat) : TU => PF(k)); *r := 1; J(Nat, a, b, P, h, n))
  -- a motive whose argument is a borrow
  reject def JBorrowArg (x : &Nat) (n : Nat) : Nat := J(&Nat, x, x, λ(z : &Nat) : Type => Nat, refl, n)
  reject def JBorrowArgG (x : &Nat) (n : Nat) : Nat := J(&Nat, x, x, PB, refl, n)
  reject def JBorrowLive (n : Nat) : Nat := (let k = 0; let r = &k; J(&Nat, r, r, PB, refl, n))
  reject def JCloBorrow (x : &Nat) (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) (n : Nat) : Nat := J(Nat, a, b, λ(z : Nat) : TU => PF(*x), h, n)
  reject def JCloRead (x : &Nat) (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) (n : Nat) : Nat := (let k = clone(*x); J(Nat, a, b, λ(z : Nat) : TU => PF(k), h, n))
  -- a lemma's body (a proposition as motive)
  def JLemma (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) (p : Pr(a)) : Pr(b) := J(Nat, a, b, Pr, h, p)
  def JLemmaLam (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) (p : Eq(Nat, a, a)) : Eq(Nat, b, b) := J(Nat, a, b, λ(z : Nat) : Prop => Eq(Nat, z, z), h, p)
  -- an argument, a statement, an annotated let, a known J and its runs
  def JArg (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) (n : Nat) : Nat := S(J(Nat, a, b, PM, h, n))
  def JArgCall (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) (n : Nat) : Nat := Add(J(Nat, a, b, PU, h, n), 1)
  def JStmt (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) (n : Nat) : Prop := Eq(Nat, J(Nat, a, b, PU, h, n), n)
  def JLet (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) (n : Nat) : Nat := (let v : Nat = J(Nat, a, b, PU, h, n); v)
  def JConv (n : Nat) : Nat := J(Nat, 0, 0, PU, refl, n)
  def JConvRuns : Eq(Nat, JConv(4), 4) := refl
  def JAliasRuns : Eq(Nat, JAlias(2, 2, refl, 4), 4) := refl
  def JCloLentRuns : Eq(Nat, JCloLentU(2, 2, refl, 4), 4) := refl
  -- the head of a call
  def JHead (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) (f : Π(k : Nat). Nat) : Nat := J(Nat, a, b, PFn, h, f)(0)
  def JHeadKnown (f : Π(k : Nat). Nat) : Nat := J(Nat, 0, 0, PFn, refl, f)(0)
  -- next to a live borrow, a borrowed argument, a fill over a live hole
  def JLive (x : Nat) (h : Eq(Nat, x, 0)) (n : Nat) : Nat := (let r = &x; let v = J(Nat, 0, 0, PU, refl, n); *r := 1; v)
  def JLiveRuns : Eq(Nat, JLive(0, refl, 3), 3) := refl
  def JRef (x : &Nat) (h : Eq(Nat, *x, 0)) (n : Nat) : Nat := (let v = J(Nat, *x, 0, PU, h, n); *x := 5; v)
  def JFill (n : Nat) (h : Eq(Nat, n, n)) : Nat := (let x = S(clone(n)); let q = TailM(&x); let v = J(Nat, n, n, PU, h, 3); *q := 0; Add(v, x))
  def JFillRuns : Eq(Nat, JFill(2, refl), 6) := refl
  -- rejected
  reject def JBadT (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) : Nat := J(Nat, a, b, PU, h, ())
  reject def JBadH (a : Nat) (b : Nat) (h : Eq(Nat, a, a)) (n : Nat) : Nat := J(Nat, a, b, PU, h, n)
  reject def JBadP (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) (n : Nat) : Nat := J(Nat, a, b, 0, h, n)
}

#guard (run "JMotiveSites" JMotiveSites).rejectedWith [
  ("JMatch", "the transported term has type Nat, expected ⌈PF(σ0)⌉"),
  ("JCloLocal", "no such place *r: its path does not exist in ⊥"),
  ("JBorrowArg", "[D48] JBorrowArg: & appears only as the whole declared type"),
  ("JBorrowArgG", "[D48] JBorrowArgG: & appears only as the whole declared type"),
  ("JBorrowLive", "[D48] JBorrowLive: & appears only as the whole declared type"),
  ("JCloBorrow", "a closure or Π-type captures the borrow x (closures capture no borrows, RULES §1)"),
  ("JCloRead", "the transported term has type Nat, expected ⌈PF(σ0)⌉"),
  ("JBadT", "the transported term has type Unit, expected Nat"),
  ("JBadH", "J's equation has type ⊤, expected Eq(Nat, σ0, σ1)"),
  ("JBadP", "not a function type: Nat")]
