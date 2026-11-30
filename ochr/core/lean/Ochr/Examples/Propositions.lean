import Ochr.Examples.Nat
import Ochr.Examples.Bool
import Ochr.Examples.Fixtures

/-! # 11. Propositions: `False`, `True`, `And`, and matching on proofs

The logical connectives are ordinary inductive declarations in `Prop`, in the library:
`False` has no constructors, `True` has one (`I`, written `refl`), and `And(P, Q)` has one
with two proof fields (`⟨h, k⟩`, and `P ∧ Q` for the type). A proof's value is always `⋆`,
so a match on a proof cannot look at it: it is decided by the proof's type (D45). A match
on a proof of `False` has no arms, `match h {}`, and fits any type; a match on `And` takes
it apart. A proof can produce data (or effects) only if its type has no constructor or one
constructor whose fields are all proofs (subsingleton elimination, as in Lean).

Defined in RULES §1 (the library) and §8. -/

open Ochr.Test

ochr Propositions uses Nats {
  -- ## False
  -- `False` has no constructors, so a match on a proof of it has no arms and fits any
  -- result type: data, a proposition, a statement about effects.
  def absurd (h : False) : Nat := match h {}
  def absurdP (P : Prop) (h : False) : P := match h {}
  def absurdId (x : &Nat) (h : False) : Id(Unit, *x := 5, ()) := match h {}

  def absurdLet (h : False) : Nat := (
    let n : Nat = match h {};
    S(n)
  )

  -- Ex falso by transport, without the match: along `0 = 1`, a motive that is `True` at `0`
  -- and `G` elsewhere carries `refl` to a proof of `G`.
  def ExFalso (G : Prop) (h : Eq(Nat, Z, S(Z))) : G := (
    J(Nat, Z, S(Z), λ(n : Nat) : Prop => match n { Z => ⊤, S _ => G }, h, refl)
  )

  -- No closed term has type `False`.
  reject def Bot1 : False := refl
  reject def Bot2 : False := ⟨refl, refl⟩

  reject def Bot3 : False := (
    let h : False = refl;
    h
  )

  reject def Bot4 : False := absurdP(False, refl)

  -- A match with no arms needs a type with no constructors.
  reject def NotEmpty (h : True) : Nat := match h {}
  reject def NotEmptyNat (n : Nat) : Nat := match n {}

  -- ## True and And
  -- The notation is the library: `⟨h, k⟩` is `Intro(h, k)`, `⊤` is `True`, `refl` is `I`.
  def AndPair (P : Prop) (Q : Prop) (h : P) (k : Q) : P ∧ Q := ⟨h, k⟩
  def PairI (P : Prop) (Q : Prop) (h : P) (k : Q) : And(P, Q) := Intro(h, k)
  def ReflI : True := I
  reject def AndWrong (P : Prop) (Q : Prop) (h : P) (k : Q) : Q ∧ P := ⟨h, k⟩

  -- `True` is a unit for `And`, by conversion (D50): a proof of `⊤ ∧ P` keeps its type, so
  -- it can be taken apart, and it also converts to `P`.
  def TopUnit (P : Prop) (h : P) : ⊤ ∧ P := h

  def AndTrue (P : Prop) (h : ⊤ ∧ P) : P := (
    match h {
      Intro(a, b) => b,
    }
  )

  def AndTrueConv (P : Prop) (h : ⊤ ∧ P) : P := h

  -- ## Matching on proofs
  -- The arm binds the fields as places holding `⋆`, with the field types.
  def Swap (P : Prop) (Q : Prop) (h : P ∧ Q) : Q ∧ P := (
    match h {
      Intro(a, b) => ⟨b, a⟩,
    }
  )

  def Fst (P : Prop) (Q : Prop) (h : P ∧ Q) : P := (
    match h {
      Intro(a, b) => a,
    }
  )

  reject def FstWrong (P : Prop) (Q : Prop) (h : P ∧ Q) : Q := (
    match h {
      Intro(a, b) => a,
    }
  )

  def FstSwap (P : Prop) (Q : Prop) (h : P ∧ Q) : Q := Fst(Q, P, Swap(P, Q, h))

  def AndL2 (a : Nat) (b : Nat) (h : Eq(Nat, a, 0) ∧ Eq(Nat, b, 0)) : Eq(Nat, a, 0) := (
    match h {
      Intro(l, r) => l,
    }
  )

  -- A projection of a proof is the match on its type (D81): `h.0` is `let Intro(l, r) = h; l`.
  def Proj (P : Prop) (Q : Prop) (h : P ∧ Q) : P := h.0
  def ProjR (P : Prop) (Q : Prop) (h : P ∧ Q) : Q := h.1
  reject def ProjWrong (P : Prop) (Q : Prop) (h : P ∧ Q) : Q := h.0
  reject def ProjOut (P : Prop) (Q : Prop) (h : P ∧ Q) : Q := h.2
  def SndProj (x : &Nat) (h : Eq(Nat, *x, 0) ∧ Id(Unit, AddM(&*x, 0), ())) : Id(Unit, AddM(&*x, 0), ()) := h.1

  -- A match on a proof outside tail position, then used.
  def Snd (x : &Nat) (h : Eq(Nat, *x, 0) ∧ Id(Unit, AddM(&*x, 0), ())) : Id(Unit, AddM(&*x, 0), ()) := (
    let k = match h {
      Intro(a, b) => b,
    };
    k
  )

  -- Matching on a proof does not move or inspect it: it is still usable afterwards.
  def Twice (P : Prop) (Q : Prop) (h : P ∧ Q) : P ∧ P := (
    let a = Fst(P, Q, h);
    match h {
      Intro(u, v) => ⟨a, u⟩,
    }
  )

  -- An `Id` over several places computes to a conjunction, which a match takes apart.
  def SplitId (x : &Nat) (y : &Nat) (h : Id(Unit, *x := 1; *y := 2, *x := 3; *y := 4)) : Eq(Nat, 1, 3) := (
    match h {
      Intro(a, b) => a,
    }
  )

  def TwoOwners (x : &Nat) (y : &Nat) (h : Id(Unit, *x := 0; *y := 0, ())) : Eq(Nat, 0, *x) := (
    match h {
      Intro(l, r) => l,
    }
  )

  def TwoOwnersR (x : &Nat) (y : &Nat) (h : Id(Unit, *x := 0; *y := 0, ())) : Eq(Nat, 0, *y) := (
    match h {
      Intro(l, r) => r,
    }
  )

  reject def TwoOwnersWrong (x : &Nat) (y : &Nat) (h : Id(Unit, *x := 0; *y := 0, ())) : Eq(Nat, 0, *y) := (
    match h {
      Intro(l, r) => l,
    }
  )

  def ThreeOwners (x : &Nat) (y : &Nat) (z : &Nat) (h : Id(Unit, *x := 0; *y := 0; *z := 0, ())) : Eq(Nat, 0, *z) := (
    match h {
      Intro(l, r) => match r {
        Intro(m, n) => n,
      },
    }
  )

  -- ## Data and effects from a proof
  -- `True` and `And` are subsingletons (one constructor, only proof fields), so a match on
  -- them may return data ...
  def FromTrue (h : True) : Nat := (
    match h {
      I => 5,
    }
  )

  def FromTrueIs : Eq(Nat, FromTrue(refl), 5) := refl

  def Two (P : Prop) (Q : Prop) (h : P ∧ Q) : Nat := (
    match h {
      Intro(a, b) => 2,
    }
  )

  def TwoIs (P : Prop) (Q : Prop) (h : P ∧ Q) : Eq(Nat, Two(P, Q, h), 2) := refl

  -- ... or have an effect.
  def WriteIf (x : &Nat) (P : Prop) (Q : Prop) (h : P ∧ Q) : Unit := (
    match h {
      Intro(a, b) => *x := 7,
    }
  )

  def WriteIfId (x : &Nat) (P : Prop) (Q : Prop) (h : P ∧ Q) : Id(Unit, WriteIf(&*x, P, Q, h), *x := 7) := refl

  reject def WriteIfLie (x : &Nat) (P : Prop) (Q : Prop) (h : P ∧ Q) :
      Id(Unit, WriteIf(&*x, P, Q, h), ()) := refl

  -- The lemmas above were checked at `h = ⋆`, their generic call. Here they are used at
  -- propositions about a mutated place, where the statements are computed by running
  -- `WriteIf` and `Two` directly: the two ways of computing them agree.
  def WriteIfAt (x : &Nat) (y : &Nat) (e : Id(Unit, AddM(&*y, 0), ())) :
      Id(Unit, WriteIf(&*x, Id(Unit, AddM(&*y, 0), ()), Eq(Nat, *y, *y), ⟨e, refl⟩), *x := 7) := (
    WriteIfId(x, Id(Unit, AddM(&*y, 0), ()), Eq(Nat, *y, *y), ⟨e, refl⟩)
  )

  reject def WriteIfAtLie (x : &Nat) (y : &Nat) (e : Id(Unit, AddM(&*y, 0), ())) :
      Id(Unit, WriteIf(&*x, Id(Unit, AddM(&*y, 0), ()), Eq(Nat, *y, *y), ⟨e, refl⟩), *x := 8) := (
    WriteIfId(x, Id(Unit, AddM(&*y, 0), ()), Eq(Nat, *y, *y), ⟨e, refl⟩)
  )

  def TwoAt (y : &Nat) : Eq(Nat, Two(Id(Unit, AddM(&*y, 0), ()), ⊤, ⟨AddMZero(y), refl⟩), 2) := (
    TwoIs(Id(Unit, AddM(&*y, 0), ()), ⊤, ⟨AddMZero(y), refl⟩)
  )

  reject def TwoAtLie (y : &Nat) : Eq(Nat, Two(Id(Unit, AddM(&*y, 0), ()), ⊤, ⟨AddMZero(y), refl⟩), 3) := (
    TwoIs(Id(Unit, AddM(&*y, 0), ()), ⊤, ⟨AddMZero(y), refl⟩)
  )

  -- A match with no arms is unreachable in a closed run, but an open one reaches it when a
  -- refinement makes a hypothesis false: `GetZIs` splits `*x`, and in its `S` arm the sealed
  -- `GetZ(&*x, h)` is re-run with `*x` a successor. Outside a proof position such a match is
  -- stuck, not `⋆` (D58), so `*q` stays a sealed program and the arm, `match h {}`, checks.
  -- As `⋆`, `*q` would read through a `⋆`, a type error.
  def IsZ (n : Nat) : Prop := (
    match n {
      Z => ⊤,
      S _ => False,
    }
  )

  def GetZ (x : &Nat) (h : IsZ(*x)) : &Nat := (
    match *x {
      Z => x,
      S _ => match h {},
    }
  )

  def GetZIs (x : &Nat) (h : IsZ(*x)) : Id(Nat, let q = GetZ(&*x, h); clone(*q), 0) := (
    match *x {
      Z => refl,
      S _ => match h {},
    }
  )
}


/-! ## Destructuring `let`

`let ⟨x, y⟩ = p; u` is `match p { Intro(x, y) => u }`, and `let (x, y) = p; u` is
`match p { Mk(x, y) => u }`: surface sugar for a one-arm match (D60). `⟨a, b, c⟩` is
`⟨a, ⟨b, c⟩⟩`, patterns nest, and `_` ignores a field. On a place the names are its
sub-places, as in any match; any other term is bound to a temporary first. -/

ochr Destructuring uses Nats {
  def AndPair (P : Prop) (Q : Prop) (h : P) (k : Q) : P ∧ Q := ⟨h, k⟩

  def DAnd (P : Prop) (Q : Prop) (h : P ∧ Q) : Q ∧ P := (
    let ⟨a, b⟩ = h;
    ⟨b, a⟩
  )

  def DAnd3 (P : Prop) (Q : Prop) (R : Prop) (h : P ∧ (Q ∧ R)) : R := (
    let ⟨a, b, c⟩ = h;
    c
  )

  def DNested (P : Prop) (Q : Prop) (R : Prop) (h : (P ∧ Q) ∧ R) : Q := (
    let ⟨⟨a, b⟩, c⟩ = h;
    b
  )

  def DWild (P : Prop) (Q : Prop) (h : P ∧ Q) : Q := (
    let ⟨_, b⟩ = h;
    b
  )

  -- A field that is a function into proofs is called like any function, and the call is a
  -- proof (hashmap-port: the pre-pass once read it as data).
  def DCallField (P : Prop) (h : P ∧ (Π(k : Nat). Eq(Nat, k, k))) : Eq(Nat, 0, 0) := (
    let ⟨_, f⟩ = h;
    f(0)
  )

  -- On a term: a temporary holds it.
  def DTerm (P : Prop) (Q : Prop) (h : P) (k : Q) : Q := (
    let ⟨a, b⟩ = AndPair(P, Q, h, k);
    b
  )

  -- Pairs; on `*p` the names are places inside `*p`, so writing them writes `*p`.
  def DPair (p : Nat × Nat) : Nat := (
    let (a, b) = p;
    Add(a, b)
  )

  def DPairSwap (p : &(Nat × Nat)) : Unit := (
    let (a, b) = *p;
    let t = a;
    a := b;
    b := t
  )

  def DPairSwapIs : Id(Nat × Nat, let p = (1, 2); DPairSwap(&p); p, (2, 1)) := refl

  -- The fields have their own types, and the pattern must fit the scrutinee's type.
  reject def DWrongField (P : Prop) (Q : Prop) (h : P ∧ Q) : P := (
    let ⟨a, b⟩ = h;
    b
  )

  reject def DNotPair (n : Nat) : Nat := (
    let (a, b) = n;
    a
  )
}


/-! ## Subsingleton elimination

`Or` has two constructors, so it is not a subsingleton: a match on a proof of `Or` may only
produce a proof, and is itself a proof, erased wherever it runs. The same holds for a
single constructor with a data field (`Sq`). -/

ochr Subsingletons uses Bools, Fixtures {
  inductive Or (P : Prop) (Q : Prop) : Prop := Inl(p : P) | Inr(q : Q)

  -- Elimination into propositions: every arm is a proof, so the match is one.
  def OrComm (P : Prop) (Q : Prop) (h : Or(P, Q)) : Or(Q, P) := (
    match h {
      Inl(p) => Inr(p),
      Inr(q) => Inl(q),
    }
  )

  def OrElim (P : Prop) (Q : Prop) (R : Prop) (h : Or(P, Q)) (f : Π(p : P). R) (g : Π(q : Q). R) : R := (
    match h {
      Inl(p) => f(p),
      Inr(q) => g(q),
    }
  )

  def OrLet (P : Prop) (h : Or(P, P)) : P := (
    let k : P = match h {
      Inl(p) => p,
      Inr(q) => q,
    };
    k
  )

  -- `Sq` has one constructor with a data field. Elimination into propositions is fine, and
  -- the data field is bound to a fresh abstract value, which can be split on (D49) ...
  inductive Sq : Prop := MkSq(n : Nat)

  -- a projection takes a field of its parent's class, so not the data field of a proof (D81, D45)
  reject def SqProj (h : Sq) : Nat := h.0

  def SqTrue (h : Sq) : True := (
    match h {
      MkSq(n) => refl,
    }
  )

  def SqSplit (h : Sq) : True := (
    match h {
      MkSq(n) => match n {
        Z => refl,
        S m => refl,
      },
    }
  )

  -- The data field is a local of the arm, not a value written at the scrutinee, which stays `⋆`
  -- (D138). A nested match on the same proof names the same field places, so its pattern
  -- variables are the outer arm's locals and see what the arm wrote: `Nest` is accepted (written at
  -- the scrutinee, the inner match would get a fresh unknown for `w2`, and `Nest` would be rejected),
  -- and its control, which claims the other value, is rejected.
  inductive Ex : Prop := Wit(w : Nat, h : Eq(Nat, w, w))

  def Nest (e : Ex) : True := (
    match e {
      Wit(w, h) => (
        w := 5;
        match e {
          Wit(w2, h2) => (
            let q : Eq(Nat, w2, 5) = refl;
            refl
          ),
        }
      ),
    }
  )

  -- twin of Nest: the same arms, claiming `w2` holds 6
  reject def NestNo (e : Ex) : True := (
    match e {
      Wit(w, h) => (
        w := 5;
        match e {
          Wit(w2, h2) => (
            let q : Eq(Nat, w2, 6) = refl;
            refl
          ),
        }
      ),
    }
  )

  -- ... but nothing is known about it.
  reject def SqZero (h : Sq) : Id(Nat, 0, 0) := (
    match h {
      MkSq(n) => (refl : Id(Nat, clone(n), 0)),
    }
  )

  -- A match that cannot pick an arm is a proof, erased wherever it runs (RULES P2). `EffL`'s
  -- body is such a match, so its calls write nothing. (Its own check runs each arm's write
  -- in tail position, where confinement does not apply: see `Erasure`.)
  -- Rejected since D55: `V(Z)` is a type only by computation (its declared type `U(Z)` is not a sort).
  reject def EffL (x : &Nat) (h : Or(⊤, ⊤)) : V(Z) := (
    match h {
      Inl(p) => (
        *x := 1;
        refl
      ),
      Inr(q) => (
        *x := 2;
        refl
      ),
    }
  )

  -- twin of EffL: the result type is `True`, a proper proposition, instead of the computed type `V(Z)`
  def EffLOk (x : &Nat) (h : Or(⊤, ⊤)) : True := (
    match h {
      Inl(p) => (
        *x := 1;
        refl
      ),
      Inr(q) => (
        *x := 2;
        refl
      ),
    }
  )

  -- Rejected since D55, with `EffL`.
  reject def EffLNoop (x : &Nat) (h : Or(⊤, ⊤)) : Id(Unit, let t = EffL(&*x, h); (), ()) := refl
  -- twin of EffLNoop: calls `EffLOk` (result type `True`) instead of `EffL`
  def EffLNoopOk (x : &Nat) (h : Or(⊤, ⊤)) : Id(Unit, let t = EffLOk(&*x, h); (), ()) := refl

  reject def EffLOne (x : &Nat) (h : Or(⊤, ⊤)) : Id(Unit, let t = EffL(&*x, h); (), *x := 1) := refl

  -- Inline, outside tail position, the arms are erased terms, each on its own copy (D68).
  -- Rejected since D55: `V(Z)` is a type only by computation (its declared type `U(Z)` is not a sort).
  reject def EffInline (x : &Nat) (h : Or(⊤, ⊤)) : Nat := (
    let t : V(Z) = match h {
      Inl(p) => (
        *x := 1;
        refl
      ),
      Inr(q) => (
        *x := 2;
        refl
      ),
    };
    0
  )

  -- twin of EffInline: the binding's type is `True` instead of the computed type `V(Z)`
  def EffInlineOk (x : &Nat) (h : Or(⊤, ⊤)) : Nat := (
    let t : True = match h {
      Inl(p) => (
        *x := 1;
        refl
      ),
      Inr(q) => (
        *x := 2;
        refl
      ),
    };
    0
  )

  -- ## What goes wrong without subsingleton elimination
  -- Data from `Or` would tell `Inl` from `Inr`, which proof irrelevance identifies. `Irr`
  -- holds at its generic call (`h` and `k` are both `⋆`), so `Irr(Inl(refl), Inr(refl))`
  -- would say `true = false`, which is `False` (D45). In this checker a proof is always `⋆`,
  -- so the closed `Boom` needs both D45 and D42 removed; with D45 alone removed, `OrLie` is accepted, whose meaning in the model is
  -- `true = false`: `IsL` has no set-theoretic meaning.
  reject def IsL (h : Or(True, True)) : Bool := (
    match h {
      Inl(p) => true,
      Inr(q) => false,
    }
  )

  -- twin of IsL: returns a proof (`True`) instead of data (`Bool`), so eliminating `Or` is allowed
  def IsLOk (h : Or(True, True)) : True := (
    match h {
      Inl(p) => refl,
      Inr(q) => refl,
    }
  )

  reject def Irr (h : Or(True, True)) (k : Or(True, True)) : Eq(Bool, IsL(h), IsL(k)) := refl
  -- twin of Irr: compares the proofs `IsLOk(h)`, `IsLOk(k)` at `True` instead of data at `Bool`
  def IrrOk (h : Or(True, True)) (k : Or(True, True)) : Eq(True, IsLOk(h), IsLOk(k)) := refl
  reject def Boom : False := Irr(Inl(refl), Inr(refl))
  -- twin of Boom: proves the true `Eq(True, ..)` from `IrrOk` instead of the false `False` from `Irr`
  def BoomOk : Eq(True, IsLOk(Inl(refl)), IsLOk(Inr(refl))) := IrrOk(Inl(refl), Inr(refl))
  reject def OrLie : Eq(Bool, IsL(Inl(refl)), IsL(Inr(refl))) := refl
  -- twin of OrLie: the sides are proofs `IsLOk(..)` at `True` instead of data at `Bool`
  def OrLieOk : Eq(True, IsLOk(Inl(refl)), IsLOk(Inr(refl))) := refl

  -- One constructor with a data field is not a subsingleton either: the field is not known.
  reject def Get (h : Sq) : Nat := (
    match h {
      MkSq(n) => n,
    }
  )

  -- twin of Get: the result is a proof that does not mention the field, instead of the field itself
  def GetOk (h : Sq) : Eq(Nat, 0, 0) := (
    match h {
      MkSq(n) => refl,
    }
  )

  reject def SqIrr (h : Sq) (k : Sq) : Eq(Nat, Get(h), Get(k)) := refl
  -- twin of SqIrr: compares the proofs `SqTrue(h)`, `SqTrue(k)` at `True` instead of the field extracted by `Get`
  def SqIrrOk (h : Sq) (k : Sq) : Eq(True, SqTrue(h), SqTrue(k)) := refl
  reject def SqBoom : False := SqIrr(MkSq(0), MkSq(1))
  -- twin of SqBoom: proves the true `Eq(True, ..)` from `SqIrrOk` instead of `False` from `SqIrr`
  def SqBoomOk : Eq(True, SqTrue(MkSq(0)), SqTrue(MkSq(1))) := SqIrrOk(MkSq(0), MkSq(1))
}

-- D138: `NestNo`'s inner pattern variable is the outer arm's local, holding 5
#guard (run "Subsingletons" Subsingletons).rejectedWith [
  ("NestNo", "the ascribed term has type ⊤, expected False")]



/-! ## A match on a proof, attacked: 35 definitions of `False`, all rejected

The consistency proof's lane attacked the match on a proof on the real checker (docs/31 D323,
`Meaning/Steps/ProofMatchAttack.lean`, block `PMAtk`, on the proof line): every attempt is a
definition of type `False` (or builds a function into a type and applies it inside one), so an
accepted one would be a closed proof of `False`. Copied here (D155) so that the battery guards the
checker itself; every rejection's message is pinned. The routes:
* **Large elimination** (data or a type out of a proof of a non-subsingleton, then proof
  irrelevance: `f(inl(I))` and `f(inr(I))` are both `f(⋆)`): returning data (`LE1`), a function
  into data (`LE2`), under a `let` (`LE3`), through a stuck block (`LE4`), a call's argument
  (`LE5`), `Eq`'s sides (`LE6`) and `Id`'s (`LE7`), into a proposition cast by `J` (`LE8`), a
  value of a type variable (`LE9`), of a type whose sort is computed (`LE10`, D55), the data field
  of a one-constructor proposition (`LE11`).
* **The scrutinee's type against the arms' declaration**: a proof of `True` matched with `FB`'s
  constructor (`MM1`), `Or2(⊤, ⊤)` with `OB2`'s (`MM2`), an unknown proposition (`MM3`), a stuck
  call returning a proposition (`MM4`).
* **The other constructor's field**: by name (`OF1`), a one-arm nested match (`OF2`), positionally
  in the other arm (`OF4`, `OF5`), through an alias (`OF6`), through a closure's capture (`OF7`);
  `OF3` reads `h.0` in its own arm (the arms' types then differ).
* **A dependent field after a write to the data field it mentions** (`BM1` to `BM5`; `RF3` reads
  `h.1` outside any match, at a fresh unknown for the data field).
* **Two matches assumed equal**: sequential matches (`EQ1`, `SQ`), nested matches on two proofs
  of one proposition (`EQ2`) or on an alias (`EQ3`).
* **An arm's refinement kept by the next arm** (`FL1` to `FL3`). -/

#guard_msgs (drop warning) in
ochr ProofMatchAttacks {
  inductive Or2 (P : Prop) (Q : Prop) : Prop := inl(p : P) | inr(q : Q)
  inductive FB : Prop := MkFB(f : False)
  inductive OB2 : Prop := c1(x : False) | c2(y : False)
  inductive ExZ : Prop := WZ(n : Nat, e : Eq(Nat, n, Z))
  inductive ExA : Prop := W(n : Nat)
  inductive Any : Prop := MkAny(n : Nat)
  def K1 (m : Nat) : Nat := m
  def PF (n : Nat) : Prop := match n { Z => FB, S(k) => True, }
  def SortOf (s : Nat) : Type₁ := match s { Z => Prop, S(k) => Type, }
  def IsZero (n : Nat) : Nat := match n { Z => Z, S(k) => S(Z), }
  def Set1 (x : &Nat) : Unit := *x := S(Z)
  def Q (h : ExZ) : Nat := (let q = match h { WZ(n, e) => e, }; Z)
  reject def LE1 : False := (let f = (λ(h : Or2(True, True)) : Nat => match h { inl(p) => Z, inr(q) => S(Z), }); let a : Eq(Nat, f(inl(refl)), Z) = refl; let b : Eq(Nat, f(inr(refl)), S(Z)) = refl; let c : Eq(Nat, f(inl(refl)), f(inr(refl))) = refl; let d : Eq(Nat, Z, S(Z)) = trans(symm(a), trans(c, b)); match d {})
  reject def LE2 : False := (let f = (λ(h : Or2(True, True)) : (Π(x : Nat). Nat) => match h { inl(p) => (λ(x : Nat) : Nat => Z), inr(q) => (λ(x : Nat) : Nat => S(Z)), }); let gl = f(inl(refl)); let gr = f(inr(refl)); let a : Eq(Nat, gl(Z), Z) = refl; let b : Eq(Nat, gr(Z), S(Z)) = refl; let c : Eq(Nat, gl(Z), gr(Z)) = refl; let d : Eq(Nat, Z, S(Z)) = trans(symm(a), trans(c, b)); match d {})
  reject def LE3 : False := (let f = (λ(h : Or2(True, True)) : Nat => (let n = match h { inl(p) => Z, inr(q) => S(Z), }; n)); let a : Eq(Nat, f(inl(refl)), Z) = refl; let b : Eq(Nat, f(inr(refl)), S(Z)) = refl; let c : Eq(Nat, f(inl(refl)), f(inr(refl))) = refl; let d : Eq(Nat, Z, S(Z)) = trans(symm(a), trans(c, b)); match d {})
  reject def LE4 : False := (let f = (λ(h : Or2(True, True)) (k : Nat) : Nat => (let r = match k { Z => match h { inl(p) => Z, inr(q) => S(Z), }, S(j) => Z, }; r)); let a : Eq(Nat, f(inl(refl), Z), Z) = refl; let b : Eq(Nat, f(inr(refl), Z), S(Z)) = refl; let c : Eq(Nat, f(inl(refl), Z), f(inr(refl), Z)) = refl; let d : Eq(Nat, Z, S(Z)) = trans(symm(a), trans(c, b)); match d {})
  reject def LE5 : False := (let f = (λ(h : Or2(True, True)) : Nat => K1(match h { inl(p) => Z, inr(q) => S(Z), })); let a : Eq(Nat, f(inl(refl)), Z) = refl; let b : Eq(Nat, f(inr(refl)), S(Z)) = refl; let c : Eq(Nat, f(inl(refl)), f(inr(refl))) = refl; let d : Eq(Nat, Z, S(Z)) = trans(symm(a), trans(c, b)); match d {})
  reject def LE6 : False := (let a : Eq(Nat, (let w : Or2(True, True) = inr(refl); match w { inl(p) => Z, inr(q) => S(Z), }), S(Z)) = refl; let c : Eq(Nat, (let w : Or2(True, True) = inl(refl); match w { inl(p) => Z, inr(q) => S(Z), }), (let w : Or2(True, True) = inr(refl); match w { inl(p) => Z, inr(q) => S(Z), })) = refl; let b : Eq(Nat, (let w : Or2(True, True) = inl(refl); match w { inl(p) => Z, inr(q) => S(Z), }), Z) = refl; let d : Eq(Nat, Z, S(Z)) = trans(symm(b), trans(c, a)); match d {})
  reject def LE7 : False := (let t : Id(Nat, (let w : Or2(True, True) = inl(refl); match w { inl(p) => Z, inr(q) => S(Z), }), Z) = refl; let u : Id(Nat, (let w : Or2(True, True) = inl(refl); match w { inl(p) => Z, inr(q) => S(Z), }), (let w : Or2(True, True) = inr(refl); match w { inl(p) => Z, inr(q) => S(Z), })) = refl; refl)
  reject def LE8 : False := (let f = (λ(h : Or2(True, True)) : Prop => match h { inl(p) => True, inr(q) => False, }); let t : f(inl(refl)) = refl; let e : Eq(Prop, f(inl(refl)), f(inr(refl))) = refl; J(Prop, f(inl(refl)), f(inr(refl)), λ(X : Prop) : Prop => X, e, t))
  reject def LE9 : False := (let f = (λ(A : Type) (a : A) (b : A) (h : Or2(True, True)) : A => match h { inl(p) => a, inr(q) => b, }); let x : Eq(Nat, f(Nat, Z, S(Z), inl(refl)), Z) = refl; let y : Eq(Nat, f(Nat, Z, S(Z), inr(refl)), S(Z)) = refl; let c : Eq(Nat, f(Nat, Z, S(Z), inl(refl)), f(Nat, Z, S(Z), inr(refl))) = refl; let d : Eq(Nat, Z, S(Z)) = trans(symm(x), trans(c, y)); match d {})
  reject def LE10 : False := (let f = (λ(s : Nat) (A : SortOf(s)) (a : A) (b : A) (h : Or2(True, True)) : A => match h { inl(p) => a, inr(q) => b, }); let x : Eq(Nat, f(S(Z), Nat, Z, S(Z), inl(refl)), Z) = refl; let y : Eq(Nat, f(S(Z), Nat, Z, S(Z), inr(refl)), S(Z)) = refl; let c : Eq(Nat, f(S(Z), Nat, Z, S(Z), inl(refl)), f(S(Z), Nat, Z, S(Z), inr(refl))) = refl; let d : Eq(Nat, Z, S(Z)) = trans(symm(x), trans(c, y)); match d {})
  reject def LE11 : False := (let f = (λ(h : ExZ) : Nat => match h { WZ(n, e) => clone(n), }); let a : Eq(Nat, f(WZ(Z, refl)), Z) = refl; refl)
  reject def MM1 : False := (let h : True = refl; match h { MkFB(f) => f, })
  reject def MM2 : False := (let h : Or2(True, True) = inl(refl); match h { c1(x) => x, c2(y) => y, })
  reject def MM3 : False := (let g = (λ(P : Prop) (h : P) : False => match h { MkFB(f) => f, }); g(True, refl))
  reject def MM4 : False := (let g = (λ(n : Nat) (h : PF(n)) : False => match h { MkFB(f) => f, }); g(S(Z), refl))
  reject def OF1 : False := (let h : Or2(True, False) = inl(refl); match h { inl(p) => h.q, inr(q) => q, })
  reject def OF2 : False := (let h : Or2(True, False) = inl(refl); match h { inl(p) => match h { inr(q) => q, }, inr(q) => q, })
  reject def OF3 : False := (let h : Or2(True, False) = inl(refl); match h { inl(p) => h.0, inr(q) => q, })
  reject def OF4 : False := (let h : Or2(True, False) = inl(refl); match h { inl(p) => h.1, inr(q) => q, })
  reject def OF5 : False := (let h : Or2(False, True) = inr(refl); match h { inl(p) => p, inr(q) => h.0, })
  reject def OF6 : False := (let h : Or2(False, True) = inr(refl); let h2 = h; match h { inl(p) => p, inr(q) => h2.0, })
  reject def OF7 : False := (let h : Or2(False, True) = inr(refl); match h { inl(p) => p, inr(q) => (let g = (λ(u : Unit) : False => h.0); g(())), })
  reject def BM1 : False := (let h : ExZ = WZ(Z, refl); match h { WZ(n, e) => (n := S(Z); match h { WZ(n2, e2) => match e2 {}, }), })
  reject def BM2 : False := (let h : ExZ = WZ(Z, refl); match h { WZ(n, e) => (let r = &n; *r := S(Z); match h { WZ(n2, e2) => match e2 {}, }), })
  reject def BM3 : False := (let h : ExZ = WZ(Z, refl); match h { WZ(n, e) => (Set1(&n); match h { WZ(n2, e2) => match e2 {}, }), })
  reject def BM4 : False := (let h : ExZ = WZ(Z, refl); match h { WZ(n, e) => (n := S(Z); let k = h.1; match k {}), })
  reject def BM5 : False := (let h : ExZ = WZ(Z, refl); match h { WZ(n, e) => (n := S(Z); let k : Eq(Nat, h.0, Z) = e; match k {}), })
  reject def RF3 : False := (let h : ExZ = WZ(Z, refl); let k = h.1; match k {})
  reject def EQ1 : False := (let h : ExZ = WZ(Z, refl); let q = match h { WZ(n, e) => e, }; let r = match h { WZ(m, f) => f, }; let z = trans(symm(q), r); refl)
  reject def EQ2 : False := (let h1 : Any = MkAny(Z); let h2 : Any = MkAny(S(Z)); match h1 { MkAny(a) => match h2 { MkAny(b) => (let q : Eq(Nat, a, b) = refl; refl), }, })
  reject def EQ3 : False := (let h1 : Any = MkAny(Z); let h2 = h1; match h1 { MkAny(a) => match h2 { MkAny(b) => (let q : Eq(Nat, a, b) = refl; refl), }, })
  reject def SQ : False := (let h : ExZ = WZ(Z, refl); let a = match h { WZ(n, e) => (n := S(Z); refl), }; match h { WZ(m, e) => (let q : Eq(Nat, m, S(Z)) = refl; let z : Eq(Nat, S(Z), Z) = trans(symm(q), e); match z {}), })
  reject def FL1 : False := (let f = (λ(n : Nat) (h : Or2(False, True)) : Eq(Nat, IsZero(n), S(Z)) => match h { inl(p) => match n { Z => match p {}, S(k) => refl, }, inr(q) => refl, }); f(Z, inr(refl)))
  reject def FL2 : False := (let f = (λ(n : Nat) (h : Or2(True, False)) : Eq(Nat, IsZero(n), S(Z)) => match h { inl(p) => refl, inr(q) => match n { Z => match q {}, S(k) => refl, }, }); f(Z, inl(refl)))
  reject def FL3 : False := (let f = (λ(n : Nat) (h : ExA) : Eq(Nat, IsZero(n), S(Z)) => match h { W(m) => match m { Z => refl, S(k) => refl, }, }); f(Z, W(Z)))
}


/-- D45's message at a large elimination from `n`. -/
def pmaD45 (n : String) : String :=
  s!"[D45] a match on a proof of {n} returns a non-proof, but {n} is not a subsingleton (it has 2 constructors): large elimination would tell apart proofs that proof irrelevance identifies"

-- every rejection's reason, pinned
#guard (run "ProofMatchAttacks" ProofMatchAttacks).rejectedWith [
  ("LE1", pmaD45 "Or2"), ("LE2", pmaD45 "Or2"), ("LE3", pmaD45 "Or2"), ("LE4", pmaD45 "Or2"), ("LE5", pmaD45 "Or2"),
  ("LE6", pmaD45 "Or2"), ("LE7", pmaD45 "Or2"), ("LE8", pmaD45 "Or2"), ("LE9", pmaD45 "Or2"),
  ("LE10", "[D55] A is written where a type is expected, but its declared type is not a sort (it is a type only by computation)"),
  ("LE11", "[D45] a match on a proof of ExZ returns a non-proof, but ExZ is not a subsingleton (its constructor has a field that is not a proposition): large elimination would tell apart proofs that proof irrelevance identifies"),
  ("MM1", "[Match] on h : ⊤, with the constructors of FB"),
  ("MM2", "[Match] on h : Or2(⊤, ⊤), with the constructors of OB2"),
  ("MM3", "[Match] on h, whose type σ0 is not an inductive type"),
  ("MM4", "[Match] on h, whose type ⌈PF(σ0)⌉ is not an inductive type"),
  ("OF1", "unknown constant h.q"),
  ("OF2", "(surface) match on Or2: no arm for inl"),
  ("OF3", "the arms of a match on a proof have different types (⊤ and False); annotate it"),
  ("OF4", "h.1: Or2 has 2 constructors, and `.1` names a field of a type with exactly one (use match)"),
  ("OF5", "h.0: Or2 has 2 constructors, and `.0` names a field of a type with exactly one (use match)"),
  ("OF6", "h2.0: Or2 has 2 constructors, and `.0` names a field of a type with exactly one (use match)"),
  ("OF7", "κ.0: Or2 has 2 constructors, and `.0` names a field of a type with exactly one (use match)"),
  ("BM1", "[Match] on e, whose type Eq(Nat, σ0, 0) is not an inductive type"),
  ("BM2", "[Match] on e, whose type Eq(Nat, σ0, 0) is not an inductive type"),
  ("BM3", "[Match] on e, whose type Eq(Nat, σ0, 0) is not an inductive type"),
  ("BM4", "[Match] on k, whose type Eq(Nat, σ0, 0) is not an inductive type"),
  ("BM5", "the ascribed term has type Eq(Nat, σ0, 0), expected False"),
  ("RF3", "[Match] on k, whose type Eq(Nat, σ0, 0) is not an inductive type"),
  ("EQ1", "trans: Eq(Nat, 0, σ0) and Eq(Nat, σ1, 0) do not compose"),
  ("EQ2", "the ascribed term has type ⊤, expected Eq(Nat, σ0, σ1)"),
  ("EQ3", "the ascribed term has type ⊤, expected Eq(Nat, σ0, σ1)"),
  ("SQ", "the ascribed term has type ⊤, expected Eq(Nat, σ1, 1)"),
  ("FL1", "the body of _ has type ⊤, but the goal is Eq(Nat, ⌈IsZero(σ0)⌉, 1)"),
  ("FL2", "the body of _ has type ⊤, but the goal is Eq(Nat, ⌈IsZero(σ0)⌉, 1)"),
  ("FL3", "the body of _ has type ⊤, but the goal is Eq(Nat, ⌈IsZero(σ0)⌉, 1)")]
