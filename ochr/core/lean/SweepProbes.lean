import Ochr.Examples.Registry

/-!
# Probes for `lake exe sweep --probes` (DEV TOOLING)

Not part of the checker, of the suite's verdict count or of the artefact: programs written to
make the premise of a `Good` clause arise, so that the sweep (`Sweep.lean`) tests the clause on
states where it says something. `lake exe sweep --probes` checks these blocks with the states
recorded and prints the clauses' premise counts and violations. The `ochr` command asserts each
verdict when this module is built, like the suite's.

## (WF12): a live borrow's site strictly under another live borrow's fill

Across the whole suite, the premise of (WF12) never arises: a live fill exists in 1,786 states,
but no state has a live site strictly under another live borrow's fill. These programs try to
make it arise. Each is written with the code in the declaration's own body, since the sweep only
records states at call depth 0. That means a closed body for the runs at known values, and a body
with parameters for the generic call. The programs take returned borrows of parts, reborrow parts
through a returned borrow, end the two in each order, nest calls that return borrows of a
borrow's content, return a borrow from a stuck block, a stuck call and a `J` whose places are
already lent, and assign through a returned borrow while a part of it is reborrowed.

What the runs show (`lake exe sweep --probes`, after D93). In 224 of their 538 states a live fill
exists. In 18 of them another live borrow has a site at the position of a live fill (`TwoParts`,
accepted since D93: two disjoint parts of a returned borrow's place lent onward), in 3 at the same
path, never strictly below it; in the suite's 1,825 states with a live fill, none. The premise
of (WF12) does not arise. A fill has nothing of another borrow below it for two reasons. First, a returned borrow's mark wraps the whole place it is lent, with the reborrow's
loan inside it: after `let a = (let r = Whole(&c); &(*r).0)` the state is
`c = lent_3 (loan_3, 2), a = borrow_3 1`. Second, when the returned borrow ends, its mark passes to
the borrow its content was lent onward to, at the same place. Putting another borrow's site below
a live mark needs an access through the mark, and that access ends the mark's borrow first (D90).
Lending a place whole that already has a borrowed part needs an access of the place, and that
access ends the part's borrow. A sealed fill has no path below it.
-/

open Ochr

ochr LentUnder uses Nats, Fixtures {
  def Whole (x : &(Nat × Nat)) : &(Nat × Nat) := x
  def Fst (x : &(Nat × Nat)) : &Nat := &(*x).0
  def IdN (x : &Nat) : &Nat := x
  def PickP (n : Nat) (x : &(Nat × Nat)) (y : &(Nat × Nat)) : &(Nat × Nat) := (match n { Z => x, S _ => y })
  def MN (z : Nat) : Type := Nat
  -- a reborrow of a part through a returned borrow; the returned borrow ends first (dropped at
  -- its block's end, the reborrow escaping), then the reborrow
  def OuterFirst : Nat × Nat := (
    let c = (1, 2);
    let a = (let r = Whole(&c); &(*r).0);
    *a := 3;
    let d = c; d)
  def OuterFirstG (c : Nat × Nat) : Nat × Nat := (
    let a = (let r = Whole(&c); &(*r).0);
    *a := 3;
    let d = c; d)
  -- ... the reborrow ends first (an access of the returned borrow's content)
  def InnerFirst : Nat × Nat := (
    let c = (1, 2);
    let r = Whole(&c);
    let a = &(*r).0;
    *a := 3;
    let z = clone(*r);
    let d = c; d)
  -- nested calls: a returned borrow of a part of a returned borrow's content
  def Nested : Nat × Nat := (
    let c = (1, 2);
    let a = (let r = Whole(&c); Fst(&*r));
    *a := 3;
    let d = c; d)
  def NestedG (c : Nat × Nat) : Nat × Nat := (
    let a = (let r = Whole(&c); Fst(&*r));
    *a := 3;
    let d = c; d)
  def NestedPart : Nat × Nat := (
    let c = (1, 2);
    let a = (let r = Whole(&c); IdN(&(*r).1));
    *a := 3;
    let d = c; d)
  -- two borrows of disjoint parts through one returned borrow, live together (Rust accepts;
  -- rejected before D93, when a borrow of a part ended the borrows of its siblings)
  def TwoParts : Nat × Nat := (
    let c = (1, 2);
    let e = (0, 0);
    let r = Whole(&c);
    let a = IdN(&(*r).0);
    let b = &(*r).1;
    *a := 3;
    *b := 4;
    r := &e;
    let d = c; d)
  -- the returned borrow overwritten while a reborrow of its part is live
  def Overwritten : Nat × Nat := (
    let c = (1, 2);
    let e = (0, 0);
    let r = Whole(&c);
    let a = IdN(&(*r).0);
    r := &e;
    let d = c; d)
  -- a stuck call over a returned borrow's part
  def StuckCall (n : Nat) (c : Nat × Nat) (y : Nat) : Nat × Nat := (
    let a = (let r = Whole(&c); Pick(n, &(*r).0, &y));
    *a := 3;
    let d = c; d)
  -- a stuck block returning a borrow of a captured place that is itself lent
  def StuckBlock (k : Nat) (c : Nat) (e : Nat) : Nat := (
    let s = (let r = IdN(&c); match k { Z => &*r, S _ => &e });
    *s := 7;
    let d = c; d)
  def StuckBlockRun : Nat := (
    let c = 1; let e = 2; let k = 1;
    let s = (let r = IdN(&c); match k { Z => &*r, S _ => &e });
    *s := 7;
    let d = c; d)
  -- the same through `J`
  def StuckJ (m : Nat) (h : Eq(Nat, m, Z)) (c : Nat) : Nat := (
    let r = IdN(&c);
    let v = J(Nat, m, Z, MN, h, (let t = IdN(&*r); *t := 1; Z));
    let d = c; d)
  -- assignment through a returned borrow while a part of it is reborrowed
  def AssignThrough : Nat × Nat := (
    let c = (1, 2);
    let r = Whole(&c);
    let a = IdN(&(*r).0);
    *r := (5, 6);
    let d = c; d)
  -- two stuck picks over the same places, a part of each reborrowed
  def PickParts (n : Nat) (n2 : Nat) (c : Nat × Nat) (e : Nat × Nat) : Nat := (
    let s = (let q = PickP(n, &c, &e); IdN(&(*q).1));
    *s := 1;
    let r = PickP(n2, &c, &e);
    let a = IdN(&(*r).0);
    0)
}

/-
Not in the block: two programs of the same family that the checker rejects with "internal: stuck
escaped to the top" (on main as of 207eed2f, reported to the lead). A stuck block or `J` whose
code borrows a FIELD of a captured place. Once fixed, they belong in the block above:

  def StuckBlockField (k : Nat) (c : Nat × Nat) : Nat := (match k { Z => (let t = &c.0; ()), S _ => () }; 0)
  def StuckJField (m : Nat) (h : Eq(Nat, m, Z)) (c : Nat × Nat) : Nat × Nat := (
    let r = Whole(&c);
    let v = J(Nat, m, Z, MN, h, (let t = IdN(&(*r).0); *t := 1; Z));
    let d = c; d)
-/

/-! ## The join drops a field under an open value (the slice, 2026-11-20)

Written to make the join drop a field of a value that is open (D64: a field of a type its earlier
fields no longer give): rewrite or lend the index of a dependent constructor, then let one arm of a
non-tail match move a non-copy field, so that the join drops it in the other arm. Accepted: `O1`
(the capacity rewritten, the buffer moved), `O2` (the same through a borrow, repaired after the
join), `O3` (the capacity lent instead), `O4b` (one level down, the match in tail position), `O5`
(another non-copy field of the same open value). Rejected: `O4` (one level down, a non-tail match:
the stuck block captures the open value whole, [Repack]). A rewritten index invalidates the proof
field that mentions it (`⊥`), so the open value is partly moved too. -/
ochr OpenJoin uses ArrayLemmas, Options, DepVec {
  def O1 (k : Word) (v0 : Vec(Word)) : Unit := (
    let v = v0;
    match v { MkVec(len, cap, buf, hl) => cap := Succ(cap), };
    match k { Zero => (let b = v.2; ()), Succ(m) => () };
    ()
  )
  def O2 (k : Word) (v : &Vec(Word)) : Unit := (
    match *v {
      MkVec(len, cap, buf, hl) => (
        cap := Succ(cap);
        match k { Zero => (let b = buf; ()), Succ(m) => () };
        cap := Zero;
        buf := ([] : Array(Opt(Word), Zero));
        len := Zero;
        hl := refl
      ),
    }
  )
  def O3 (k : Word) (v0 : Vec(Word)) : Unit := (
    let v = v0;
    let r = &v.1;
    match k { Zero => (let b = v.2; ()), Succ(m) => () };
    ()
  )
  reject def O4 (k : Word) (v0 : Vec(Word)) : Unit := (
    let p = Mk(v0, Zero);
    match p.0 { MkVec(len, cap, buf, hl) => cap := Succ(cap), };
    match k { Zero => (let b = (p.0).2; ()), Succ(m) => () };
    ()
  )
  def O4b (k : Word) (v0 : Vec(Word)) : Unit := (
    let p = Mk(v0, Zero);
    match p.0 { MkVec(len, cap, buf, hl) => cap := Succ(cap), };
    match k { Zero => (let b = (p.0).2; ()), Succ(m) => () }
  )
  inductive L := LNil | LCons(h : Word, t : L)
  inductive V2 := MkV2(cap : Word, buf : Array(Opt(Word), cap), other : L)
  def O5 (k : Word) (v0 : V2) : Unit := (
    let v = v0;
    match v { MkV2(cap, buf, other) => cap := Succ(cap), };
    match k { Zero => (let b = v.2; ()), Succ(m) => () };
    ()
  )
}

/-! ## (K): a binding's stored type has its value's kind (lead28, docs/31 D188)

The invariant clause `Form.KindTyped`: a binding holding a borrow stores a borrow type, and one holding a function value
a function type written as one (or a deferred type). The three programs the lead named (a borrow parameter, a closure
in a binding, a lazily typed binding) and the attacks on it: a borrow of a place whose type is an unknown refined later,
a borrow moved through an ascription, a returned borrow rebound (typed and in an untyped body), a function bound at a
type-function call returning a function type (typed, at an instance, at a generic call), a borrow-returning function
behind a type function, a recursive type function. Run with `lake exe sweep --deep KindAttacks` (and `--deep-private`)
for the states inside called bodies. -/

ochr KindAttacks uses Nats {
  def Idn (n : Nat) : Nat := n
  def Kb (r : &Nat) : &Nat := r
  def BP (r : &Nat) : Nat := clone(*r)
  def UseBP : Nat := (let x = S(Z); BP(&x))
  def CL (n : Nat) : Nat := (let f = (λ(m : Nat) : Nat => S(m)); f(n))
  def HO (f : Π(m : Nat). Nat) (x : Nat) : Nat := (let y = f(x); y)
  def UseHO : Nat := HO(Idn, Z)
  def UseHOClo : Nat := HO((λ(m : Nat) : Nat => S(m)), Z)
  def TN (n : Nat) : Type := match n { Z => Nat, S _ => Nat }
  def BU (n : Nat) (x : TN(n)) : Unit := (let r = &x; match n { Z => (), S _ => () })
  def UseBU : Unit := BU(Z, Z)
  def BA (x : Nat) : Nat := (let r = (&x : &Nat); clone(*r))
  def UseBA : Nat := BA(S(Z))
  def RB : Nat := (let x = S(Z); let y = Kb(&x); let z = y; clone(*z))
  def RB2 (n : Nat) : Nat := (let x = n; let y = Kb(&x); let z = y; clone(*z))
  def UseRB2 : Nat := RB2(Z)
  def FT (n : Nat) : Type := Π(m : Nat). Nat
  def UseFT (f : FT(Z)) (x : Nat) : Nat := (let y = f(x); y)
  def CallFT : Nat := UseFT(Idn, Z)
  def BindFT (x : Nat) : Nat := (let f = (Idn : FT(Z)); let y = f(x); y)
  def UseBindFT : Nat := BindFT(Z)
  def FT2 (n : Nat) : Type := match n { Z => Π(m : Nat). Nat, S _ => Π(m : Nat). Nat }
  def UseFT2 (n : Nat) (f : FT2(n)) (x : Nat) : Nat := match n { Z => (let y = f(x); y), S _ => (let y = f(x); y) }
  def CallFT2 : Nat := UseFT2(Z, Idn, Z)
  def GenFT2 (k : Nat) (g : FT2(k)) : Nat := UseFT2(k, g, Z)
  def KT (n : Nat) : Type := Π(r : &Nat). &Nat
  def UseKT (f : KT(Z)) (x : Nat) : Nat := (let y = f(&x); clone(*y))
  def CallKT : Nat := UseKT(Kb, S(Z))
  def RT (n : Nat) : Type by n := match n { Z => Π(m : Nat). Nat, S k => RT(k) }
  def UseRT (f : RT(S(Z))) (x : Nat) : Nat := (let y = f(x); y)
  def CallRT : Nat := UseRT(Idn, Z)
  def MkF (n : Nat) : (Π(m : Nat). Nat) := Idn
  def UseMkF (n : Nat) : Nat := (let f = MkF(clone(n)); let y = f(n); y)
  def CallMkF : Nat := UseMkF(Z)
}

/-! ## (K), attacked again (machine12, step 1 of the lead's brief): a function value at a stuck type-function call
(an ascription, an argument), a polymorphic identity at a borrow type and at a function type, a type function returning
a borrow type, a match through a borrow, a closure capturing a function at a deferred type, an assignment of a function
value, a borrow returned through a generic codomain under a match on an unknown. -/

ochr KindAttacks2 uses Nats {
  def Idn (n : Nat) : Nat := n
  def Kb (r : &Nat) : &Nat := r
  def FT2 (n : Nat) : Type := match n { Z => Π(m : Nat). Nat, S _ => Π(m : Nat). Nat }
  -- rejected: a function is not converted to a stuck type-function call (so no binding holds one at such a type)
  reject def BindStuck (n : Nat) : Nat := (let f = (Idn : FT2(n)); Z)
  def UseFT2 (n : Nat) (f : FT2(n)) (x : Nat) : Nat := match n { Z => (let y = f(x); y), S _ => (let y = f(x); y) }
  reject def GenIdn (k : Nat) : Nat := UseFT2(k, Idn, Z)
  def IdP (A : Type) (x : A) : A := x
  def UseIdF : Nat := (let f = IdP(Π(m : Nat). Nat, Idn); f(Z))
  inductive P2 := MkP2(a : Nat, b : Nat)
  def MB (r : &P2) : Nat := match *r { MkP2(a, b) => (let q = &a; clone(*q)) }
  def UseMB : Nat := (let p = MkP2(Z, S(Z)); MB(&p))
  def CapFT (f : FT2(Z)) (x : Nat) : Nat := (let g = (λ(m : Nat) : Nat => f(m)); g(x))
  def UseCapFT : Nat := CapFT(Idn, Z)
  def AsgF : Nat := (let f = Idn; f := (λ(m : Nat) : Nat => S(m)); f(Z))
  def ClosB (n : Nat) : Nat := (let z = S(Z); let r = Kb(&z); match n { Z => clone(*r), S _ => clone(*r) })
  def UseClosB : Nat := ClosB(Z)
  def ClosF (n : Nat) : Nat := (let f = IdP(Π(m : Nat). Nat, Idn); match n { Z => f(Z), S _ => f(n) })
  def UseClosF : Nat := ClosF(S(Z))
}

/-! ## A proof read as data, where main's D131 does not look (machine12): the `J` of a motive whose codomain hides
`Prop` behind a call (`FitProofCE`'s `V1`, rejected at a typed `let` since D131) placed where no typed `let` binds it: in
a codomain, a parameter type, a λ's parameter type, an ascribed `let`'s type (each run by `evalType`), a dropped `;`,
an ascribed `let` (read by its annotation), a match on it (a desugared `let`), a call's argument. The type positions
are typed too, so D131 rejects `V8`–`V11` and the match `V14`; `V12`, `V13`, `V15` bind no proof as data. -/

ochr ProofReadAttacks uses Nats {
  def PropF (n : Nat) : Type₁ := Prop
  reject def V8 (k : Nat) : (let y = J(Nat, Z, Z, λ(x : Nat) : PropF(x) => ⊤, refl, refl); Nat) := 0
  reject def V9 (k : Nat) (m : (let y = J(Nat, Z, Z, λ(x : Nat) : PropF(x) => ⊤, refl, refl); Nat)) : Nat := m
  reject def V10 (k : Nat) : Unit := (let f = (λ(m : (let y = J(Nat, Z, Z, λ(x : Nat) : PropF(x) => ⊤, refl, refl); Nat)) : Nat => m); ())
  reject def V11 (k : Nat) : Unit := (let z : (let y = J(Nat, Z, Z, λ(x : Nat) : PropF(x) => ⊤, refl, refl); Nat) = 0; ())
  def V12 (k : Nat) : Unit := (J(Nat, Z, Z, λ(x : Nat) : PropF(x) => ⊤, refl, refl); ())
  def V13 (k : Nat) : ⊤ := (let y : ⊤ = J(Nat, Z, Z, λ(x : Nat) : PropF(x) => ⊤, refl, refl); y)
  reject def V14 (k : Nat) : Unit := match J(Nat, Z, Z, λ(x : Nat) : PropF(x) => ⊤, refl, refl) { I => () }
  def TakeT (h : ⊤) : Unit := ()
  def V15 (k : Nat) : Unit := TakeT(J(Nat, Z, Z, λ(x : Nat) : PropF(x) => ⊤, refl, refl))
  def UseV15 : Unit := V15(Z)
  -- a stuck hidden-Prop type has no accepted inhabitant here: the transported term is typed `⊤`, not the stuck `P(k)`
  reject def V16 (k : Nat) : Unit := (let y = J(Nat, k, k, λ(x : Nat) : PropF(x) => match x { Z => ⊤, S _ => ⊤ }, refl, match k { Z => refl, S _ => refl }); match k { Z => (let z = y; ()), S _ => () }; let w = y; ())
}

/-! ## The reading and the run at an unchecked binding (lead66, docs/31): a type whose sort or inductive is
settled only at an instance, bound by a body run in place (a parameter, an untyped `let`). Every program accepted. -/

ochr ReadRunAttacks uses Nats {
  inductive A1 := a1 | a2
  inductive B1 := b1 | b2
  def PropF (n : Nat) : Type₁ := Prop
  def GMix (n : Nat) : match n { Z => Type, S(m) => Prop } := match n { Z => Nat, S(m) => True }
  def Sel (k : Nat) : Type := match k { Z => A1, S _ => B1 }
  def U (k : Nat) (x : Sel(k)) : Unit := (let y = x; ())
  def Ua : Unit := U(Z, a1)
  def Ub : Unit := U(S(Z), b1)
  def Sel2 (k : Nat) : Type := match k { Z => A1, S _ => Nat }
  def U2 (k : Nat) (x : Sel2(k)) : Unit := (let y = x; ())
  def U2a : Unit := U2(Z, a1)
  def U2b : Unit := U2(S(Z), 3)
  def U3 (k : Nat) (x : Sel(k)) (j : Nat) : Unit := (match j { Z => (let y = x; ()), S _ => () }; ())
  def U3a : Unit := U3(S(Z), b1, Z)
  def MkS (k : Nat) : Sel(k) := match k { Z => a1, S _ => b2 }
  def U4 (k : Nat) : Unit := (let y = MkS(k); ())
  def U4a : Unit := U4(Z)
  def U4b : Unit := U4(S(Z))
  def U5 (A : Type) (x : A) : Unit := (let y = x; ())
  def U5a : Unit := U5(B1, b1)
  def H4 (T : ((); Prop)) (x : T) : Unit := (let y = x; ())
  def H4a : Unit := H4(True, I)
  def H5 (T : (let z = 0; Prop)) (x : T) : Unit := (let y = x; ())
  def H5a : Unit := H5(True, I)
  def H5b (T : (let z = 0; Type)) (x : T) : Unit := (let y = x; ())
  def H5c : Unit := H5b(B1, b1)
  def H8 (n : Nat) : Unit := (let T = GMix(n); ())
  def H8a : Unit := H8(S(Z))
  def H8b : Unit := H8(Z)
  def H9 (n : Nat) : Unit := (let T = PropF(n); ())
  def H9a : Unit := H9(Z)
  def H11 (P : Prop) (h : P) : Unit := (let y = h; ())
  def H11a (n : Nat) : Unit := H11(GMix(S(n)), I)
  def H11b : Unit := H11a(Z)
  def T1 (A : Type₁) (x : A) : Unit := (let y = x; ())
  def T1a : Unit := T1(Prop, True)
  -- a sort hidden from the reading in a parameter's type: D55 (a type position's declared type is a written sort)
  def SortOf (s : Nat) : Type₁ := match s { Z => Prop, S(k) => Type }
  def PC : Type₁ := Prop
  reject def R1 (n : Nat) (T : SortOf(n)) (x : T) : Unit := (let y = x; ())
  reject def R2 (T : (Prop : Type₁)) (x : T) : Unit := (let y = x; ())
  reject def R3 (T : PC) (x : T) : Unit := (let y = x; ())
  reject def R4 (n : Nat) (T : PropF(n)) (x : T) : Unit := (let y = x; ())
  reject def R5 (n : Nat) (x : GMix(n)) : Unit := (let y = x; ())
  -- no cumulativity: a proposition is not a member of `Type` or `Type₁`
  def IdT (A : Type₁) (x : A) : A := x
  reject def R6 : True := IdT(True, I)
  reject def R7 (n : Nat) : Type₁ := match n { Z => True, S _ => Nat }
  -- a value at a type of stuck sort, made by a transport: its value at the generic check is the endpoint's
  def M (k : Nat) : SortOf(k) := match k { Z => True, S _ => Nat }
  reject def JA (k : Nat) (e : Eq(Nat, Z, k)) (j : Nat) : Unit := (let y = J(Nat, Z, k, λ(x : Nat) : SortOf(x) => M(x), e, I); match j { Z => (let z = y; ()), S _ => () }; let w = y; ())
  reject def JD (k : Nat) (e : Eq(Nat, Z, k)) (t : M(Z)) : Unit := (let y = J(Nat, Z, k, λ(x : Nat) : SortOf(x) => M(x), e, t); ())
  def JC (k : Nat) (e : Eq(Nat, Z, k)) : Unit := (let y = J(Nat, Z, k, λ(x : Nat) : Type₁ => SortOf(x), e, True); ())
  def JCa : Unit := JC(Z, refl)
  -- a codomain hiding the sort, the call bound by a typed `let`: D131
  reject def H10 (f : Π(m : Nat). PropF(m)) (k : Nat) : Unit := (let y = f(k); ())
  -- a type function choosing between an inductive and a type parameter: its reading names one inductive
  inductive Tr := t1 | t2
  inductive A2 := MkA2(t : Tr)
  inductive B2 := MkB2(n : Nat)
  def SelX (X : Type) (k : Nat) : Type := match k { Z => A2, S _ => X }
  def W (X : Type) (k : Nat) (x : SelX(X, k)) : Unit := (let y = x; ())
  def Wa : Unit := W(B2, S(Z), MkB2(5))
  def Wb : Unit := W(B2, Z, MkA2(t1))
}

/-! ## `FieldReadAttacks` (lead71, L4; RULING-71-FAULT): a reading against the type it describes

Accepted programs in which the reading the checker gives a binding or a place (from syntax:
`typeDecl`, `fieldAt`) and the type of the value there could differ. Swept by `lake exe sweep
--fields`, `--door`, `--readings-places`. The fault (docs/31 D379): `Decide.typeFnDecl` reads a
recursive call of the type function being unfolded as agreeing with every arm, but the call may
be at other type arguments, so `F(Tr, 1)` reads `alt[ind Tr]` and is `Tr2`, and `G(Unit, 1)`
reads `unit` and is `Tr2` (every argument at it is then replaced by `()`, D80 R2). On main's
D159 alone (685be1955) the runs in place that bind a misread value at a parameter were rejected
with `INTERNAL [D159]`: `UseFR`, `KeepFR`, `KR`, `DupFR`, `P1dR0`, `P1dR1`, `P1eR`, `P3R`, `P4R`.
REPAIRED by main's D160 (merged into the proof line by lead72, docs/31 D382): the verdicts below
are the merged checker's (a recursive call at other type arguments reads `other`): the nine rows
accepted again (`DupFR`, `P3R` over `clone` twins), the false equations rejected, the η'd `()` gone
(`E1`, `E4`, `E5`, `E10R`, `E12` accepted), `x.0` read as data (`P1`, `P1b`, `P1g` accepted); the
verdicts before the repair are listed beside the guard. -/
ochr FieldReadAttacks uses Nats, Logic {
  inductive Tr := t1 | t2
  inductive Tr2 := u1 | u2
  -- 1. the fault: a recursive call that changes the type argument
  def F (X : Type) (k : Nat) : Type by k := match k { Z => X, S j => F(Tr2, j) }
  def UseF (x : F(Tr, 1)) : Nat := match x { u1 => 0, u2 => 1 }
  def UseFR : Eq(Nat, UseF(u2), 1) := refl
  def KeepF (x : F(Tr, 1)) (k : Nat) : Nat := (let y = match k { Z => x, S _ => x }; match y { u1 => 0, u2 => 1 })
  def KeepFR : Eq(Nat, KeepF(u2, 1), 1) := refl
  def K (x : F(Tr, 1)) : Nat := 0
  def KR : Nat := K(u2)
  -- 2. η at a wrong `Unit`: a parameter is replaced by `()`, a field is not
  def G (X : Type) (k : Nat) : Type by k := match k { Z => X, S j => G(Tr2, j) }
  def UseG (x : G(Unit, 1)) : G(Unit, 1) := x
  reject def Same : Eq(Tr2, UseG(u1), UseG(u2)) := refl
  def NoConf (t : Tr2) : Prop := match t { u1 => True, u2 => False }
  inductive Wrap := MkW(v : G(Unit, 1))
  def GetW (w : Wrap) : Tr2 := w.0
  def GetWR : Eq(Tr2, GetW(MkW(u2)), u2) := refl
  reject def LG (x : G(Unit, 1)) : Eq(G(Unit, 1), x, UseG(u1)) := refl
  reject def LW (w : Wrap) : Eq(Tr2, UseG(w.0), UseG(u1)) := refl
  reject def E9 : Eq(Wrap, MkW(UseG(u1)), MkW(UseG(u2))) := refl
  def E10 (w : Wrap) : Nat := match w { MkW(v) => match v { u1 => 0, u2 => 1 } }
  def E11 (t : Tr2) : Eq(Tr2, GetW(MkW(t)), t) := refl
  def E13 (x : G(Unit, 1)) : Eq(Tr2, GetW(MkW(x)), x) := E11(x)
  def E14 : Eq(Tr2, GetW(MkW(u2)), u2) := E13(u2)
  def E1 : Eq(Tr2, UseG(u1), GetW(MkW(u1))) := refl
  reject def E2 : Eq(G(Unit, 1), MkW(u2).0, UseG(u1)) := LG(MkW(u2).0)
  reject def E2b : Eq(G(Unit, 1), GetW(MkW(u2)), UseG(u1)) := LG(GetW(MkW(u2)))
  def E4 (x : G(Unit, 1)) : Nat := match x { u1 => 0, u2 => 1 }
  def E5 (x : G(Unit, 1)) : Prop := NoConf(x)
  reject def E7 : False := J(Tr2, UseG(u1), UseG(u2), λ(t : Tr2) : Prop => NoConf(t), Same, I)
  def E10R : Eq(Nat, E10(MkW(UseG(u2))), 1) := refl
  def E12 : Eq(Tr2, GetW(MkW(UseG(u2))), u2) := E11(UseG(u2))
  -- 3. copy against move: a borrow type is never a type argument nor a type function's value
  -- (surface: `&A` only where a type is written; D48); a function and a non-copy datum are copied
  reject def TB (k : Nat) : Type := match k { Z => &Tr2, S _ => &Tr2 }
  reject def Dup (x : F(&Tr, 1)) : Unit := (let a = x; let b = x; ())
  def FP (X : Type) (k : Nat) : Type by k := match k { Z => X, S j => FP(Π(n : Nat). Nat, j) }
  reject def DupF (x : FP(Tr, 1)) : Nat := (let a = x; let b = x; a(1))
  def DupFc (x : FP(Tr, 1)) : Nat := (let a = clone(x); let b = x; a(1))
  def DupFR : Eq(Nat, DupFc(λ(n : Nat) : Nat => n), 1) := refl
  inductive B3 := MkB3(m : Nat)
  inductive C1 := c1 | c2
  def FC (X : Type) (k : Nat) : Type by k := match k { Z => X, S j => FC(B3, j) }
  reject def P3 (x : FC(C1, 1)) : Nat := (let a = x; let b = x; match b { MkB3(m) => m })
  def P3c (x : FC(C1, 1)) : Nat := (let a = clone(x); let b = x; match b { MkB3(m) => m })
  def P3R : Eq(Nat, P3c(MkB3(7)), 7) := refl
  def P4 (x : FC(C1, 1)) (k : Nat) : Nat := (let r = match k { Z => x, S _ => x }; match r { MkB3(m) => m })
  def P4R : Eq(Nat, P4(MkB3(7), 1), 7) := refl
  -- 4. a misnamed one-constructor inductive whose field is a proof where the real one's is data,
  -- and the reverse
  inductive A1 := MkA1(h : True)
  inductive B1 := MkB1(n : Nat)
  def FA (X : Type) (k : Nat) : Type by k := match k { Z => X, S j => FA(B1, j) }
  def P1 (x : FA(A1, 1)) : Nat := x.0
  def P1b (x : FA(A1, 1)) : Nat := (let y = x.0; y)
  def P1d (x : FA(A1, 1)) : Nat := match x.0 { Z => 0, S _ => 1 }
  def P1dR0 : Eq(Nat, P1d(MkB1(0)), 0) := refl
  def P1dR1 : Eq(Nat, P1d(MkB1(5)), 1) := refl
  reject def P1dW0 : Eq(Nat, P1d(MkB1(5)), 0) := refl
  def P1e (x : FA(A1, 1)) : Nat := match x { MkB1(n) => n }
  def P1eR : Eq(Nat, P1e(MkB1(5)), 5) := refl
  def P1g (x : FA(A1, 1)) : Nat := (let r = match x.0 { Z => 0, S m => m }; r)
  inductive A2 := MkA2(n : Nat)
  inductive B2 := MkB2(h : True)
  def FB (X : Type) (k : Nat) : Type by k := match k { Z => X, S j => FB(B2, j) }
  reject def P2 (x : FB(A2, 1)) : True := x.0
  def P2d (x : FB(A2, 1)) : True := match x { MkB2(h) => h }
  reject def P2e (x : FB(A2, 1)) : Unit := (let a = x; let b = x; ())
}

-- which check rejects each. Until main's D160 (before lead72's merge) the false equations `Same`, `LG`, `LW`, `E9`
-- were ACCEPTED and `E1`, `E2`, `E2b`, `E4`, `E5`, `E7`, `E10R`, `E12` rejected by the two checks that refused the
-- η'd `()` ("the body of E1 has type ⊤, but the goal is Eq(Tr2, (), u1)"; "[Match] on (), which is not a value of
-- Tr2"); `P1`, `P1b` by the pre-pass's internal assertion and `P1g` by D63 (`x.0` misread as a proof); `DupF`, `P3`
-- accepted (a non-copy value read as a copy type, copied).
#guard (Ochr.Test.run "FieldReadAttacks" FieldReadAttacks).rejectedWith [
  ("Same", "the body of Same has type ⊤, but the goal is False"),
  ("LG", "the body of LG has type ⊤, but the goal is Eq(Tr2, σ0, u1)"),
  ("LW", "the body of LW has type ⊤, but the goal is Eq(Tr2, σ1, u1)"),
  ("E9", "the body of E9 has type ⊤, but the goal is False"),
  ("E2", "unknown constant LG"),
  ("E2b", "unknown constant LG"),
  ("E7", "unknown constant Same"),
  ("TB", "(surface) Tr2 is not a place"),
  ("Dup", "(surface) Tr is not a place"),
  ("DupF", "[Read] x was moved out"),
  ("P3", "[Read] x was moved out"),
  ("P1dW0", "the body of P1dW0 has type ⊤, but the goal is False"),
  ("P2", "[D81] x.0: field h of B2 is a proof and x is data"),
  ("P2e", "[Read] x was moved out")]

/-! ## `BorrowUnderAttacks` (lead72, task 1): a borrow put under a constructor, by each route other than the constructor's own run

The four routes handoff 71 left open (docs/31 D381): an assignment into a field (`A*`), a write through a borrow of a
field (`W*`, with a generic write `Wr` at a type variable), a constructor value captured by a closure after one of its
fields was lent (`C*`), and a sealed program under a constructor (a borrow-returning call stuck at an unknown fills the
lenders' fields, then the lender is matched, moved into another constructor or captured: `S*`). Every typed attempt is
rejected by typing; every accepted program keeps (WF1) at every recorded state (`lake exe sweep --deep-private
BorrowUnderAttacks`, docs/31 D383). Verdicts are the merged checker's (spine-lead72). -/
ochr BorrowUnderAttacks uses Nats, Logic, Boxes {
  inductive B := MkB(n : Nat)
  inductive BB := MkBB(b : B)
  -- 1. an assignment into a field
  reject def A1 (x : Nat) : Unit := (let p = MkB(0); p.0 := &x; ())
  reject def A2 (x : Nat) : Unit := (let p = MkB(0); match p { MkB(n) => n := &x })
  reject def A3 (x : Nat) : Unit := (let b = MkBox(0); b.0 := &x; ())
  def A0 (x : Nat) : Nat := (let p = MkB(0); p.0 := clone(x); match p { MkB(n) => n })
  def A0R : Eq(Nat, A0(3), 3) := refl
  -- 2. a write through a borrow of a field
  reject def W1 (x : Nat) : Unit := (let p = MkB(0); let r = &p.0; *r := &x)
  reject def W2 (x : Nat) : Unit := (let q = MkBB(MkB(0)); let r = &q.0; *r := MkB(&x))
  def W0 (x : Nat) : Nat := (let p = MkB(0); let r = &p.0; *r := clone(x); match p { MkB(n) => n })
  def W0R : Eq(Nat, W0(4), 4) := refl
  def Wr (V : Type) (r : &V) (v : V) : Unit := *r := v
  def W3 (x : Nat) : Nat := (let p = MkB(0); Wr(Nat, &p.0, clone(x)); match p { MkB(n) => n })
  def W3R : Eq(Nat, W3(5), 5) := refl
  reject def W4 (y : Nat) : Unit := (let p = MkB(0); Wr(Nat, &p.0, &y))
  reject def W5 (y : Nat) : Unit := (let p = MkBox(0); Wr(Box(Nat), &p, MkBox(&y)))
  -- 3. a constructor captured by a closure after one of its fields was lent
  def C1 (n : Nat) : Nat := (let p = MkB(clone(n)); let r = &p.0; let f = (λ(u : Unit) : Nat => match p { MkB(m) => clone(m) }); f(()))
  def C1R : Eq(Nat, C1(6), 6) := refl
  reject def C2 (n : Nat) : Nat := (let p = MkB(clone(n)); let r = &p.0; let f = (λ(u : Unit) : Nat => match p { MkB(m) => clone(m) }); *r := 7; f(()))
  reject def C3 (n : Nat) : Nat := (let p = MkB(clone(n)); let r = &p.0; let f = (λ(u : Unit) : Nat => (*r := 7; 0)); f(()))
  def C4 (n : Nat) : Nat := (let p = MkB(clone(n)); let r = &p.0; *r := 7; let f = (λ(u : Unit) : Nat => match p { MkB(m) => clone(m) }); f(()))
  def C4R : Eq(Nat, C4(6), 7) := refl
  -- 4. a sealed program under a constructor: a borrow-returning call stuck at an unknown, its fills in the lenders' fields
  def Pick (n : Nat) (a : &Nat) (b : &Nat) : &Nat := match n { Z => a, S _ => b }
  def S1 (n : Nat) : Nat := (let p = MkB(1); let q = MkB(2); let r = Pick(clone(n), &p.0, &q.0); *r := 5; match p { MkB(m) => m })
  def S1R0 : Eq(Nat, S1(0), 5) := refl
  def S1R1 : Eq(Nat, S1(1), 1) := refl
  def S1C (n : Nat) : Nat := (let p = MkB(1); let q = MkB(2); let r = Pick(clone(n), &p.0, &q.0); *r := 5; let f = (λ(u : Unit) : Nat => match p { MkB(m) => clone(m) }); f(()))
  def S1CR0 : Eq(Nat, S1C(0), 5) := refl
  def S1CR1 : Eq(Nat, S1C(1), 1) := refl
  def S1D (n : Nat) : Nat := (let p = MkB(1); let q = MkB(2); let r = Pick(clone(n), &p.0, &q.0); let f = (λ(u : Unit) : Nat => match p { MkB(m) => clone(m) }); f(()))
  reject def S1E (n : Nat) : Nat := (let p = MkB(1); let q = MkB(2); let r = Pick(clone(n), &p.0, &q.0); let f = (λ(u : Unit) : Nat => match p { MkB(m) => clone(m) }); *r := 5; f(()))
  def S1M (n : Nat) : B := (let p = MkB(1); let q = MkB(2); let r = Pick(clone(n), &p.0, &q.0); *r := 5; p)
  def S1MR : Eq(B, S1M(0), MkB(5)) := refl
  def S1B (n : Nat) : BB := (let p = MkB(1); let q = MkB(2); let r = Pick(clone(n), &p.0, &q.0); *r := 5; MkBB(p))
  def S1BR : Eq(BB, S1B(1), MkBB(MkB(1))) := refl
  -- a stuck block that reads a lent field, not in tail position, then a capture of the lender
  def S2 (n : Nat) : Nat := (let p = MkB(1); let r = &p.0; let k = match n { Z => clone(*r), S _ => 0 }; let f = (λ(u : Unit) : Nat => match p { MkB(m) => clone(m) }); Add(k, f(())))
  def S2R : Eq(Nat, S2(0), 2) := refl
  -- a borrow of a whole constructor, a field written through it, the constructor then captured
  def S3 (n : Nat) : Nat := (let p = MkB(1); let r = &p; match *r { MkB(m) => m := clone(n) }; let f = (λ(u : Unit) : Nat => match p { MkB(m) => clone(m) }); f(()))
  def S3R : Eq(Nat, S3(9), 9) := refl
}

#guard (Ochr.Test.run "BorrowUnderAttacks" BorrowUnderAttacks).rejectedWith [
  ("A1", "the assigned value has type &Nat, expected Nat"),
  ("A2", "the assigned value has type &Nat, expected Nat"),
  ("A3", "the assigned value has type &Nat, expected Nat"),
  ("W1", "the assigned value has type &Nat, expected Nat"),
  ("W2", "field n of MkB has type &Nat, expected Nat"),
  ("W4", "argument 3 (v) has type &Nat, expected Nat"),
  ("W5", "field x of MkBox has type &Nat, expected Nat"),
  ("C2", "no such place *r"),
  ("C3", "a closure or Π-type captures the borrow r"),
  ("S1E", "no such place *r")]

/-! ## `EmbeddedAttacks` (lead73, task 1 (c)): a value embedded in a term, against each per-value clause of `Inv`

Programs aimed at the per-value clauses no entry condition gave for an embedded value (handoff 72 item 1's table): a
closure formed while a field of a captured value is lent (`C*`); a stuck match closed off while a place it takes is
partly moved (`M*`); a borrow-returning call stuck at an unknown whose borrow is passed to another (a fill inside a
fill: `F*`, marks and holes in sealed text); a constructor of a parameterised type at a type variable, held in a
closure's capture and in a sealed program, then instantiated (`P*`); a stuck `J` (its block embeds the endpoints, the
motive and the equation: `J*`); a proof field matched (the arm's `(⋆ : T)`: `Q*`). `lake exe sweep --deep-private
EmbeddedAttacks`: the report (EV) lists every embedded value in every term the states hold that breaks a per-value
clause (docs/31 D385). -/
ochr EmbeddedAttacks uses Nats, Logic, Boxes {
  inductive B := MkB(n : Nat)
  inductive P2 := MkP2(a : B, b : B)
  inductive Opt (A : Type) := None | Some(v : A)
  inductive ExW (n : Nat) : Prop := Wit(h : Eq(Nat, n, n))
  def Pick (n : Nat) (a : &Nat) (b : &Nat) : &Nat := match n { Z => a, S _ => b }
  -- C: closures formed while a field of a captured value is lent
  def C1 (n : Nat) : Nat := (let p = MkB(clone(n)); let r = &p.0; let f = (λ(u : Unit) : Nat => match p { MkB(m) => clone(m) }); f(()))
  def C1R : Eq(Nat, C1(6), 6) := refl
  def C2 (n : Nat) : Nat := (let p = MkB(1); let q = MkB(2); let r = Pick(clone(n), &p.0, &q.0); *r := 5; let f = (λ(u : Unit) : Nat => match p { MkB(m) => clone(m) }); let g = (λ(u : Unit) : Nat => f(())); g(()))
  def C2R0 : Eq(Nat, C2(0), 5) := refl
  def C2R1 : Eq(Nat, C2(1), 1) := refl
  -- M: a stuck match closed off while a place it takes is partly moved
  def M1 (n : Nat) : B := (let p = MkP2(MkB(1), MkB(2)); let x = p.0; match n { Z => p.1, S _ => x })
  def M1R : Eq(B, M1(0), MkB(2)) := refl
  def M2 (n : Nat) : Nat := (let p = MkP2(MkB(1), MkB(2)); let x = p.0; let k = match n { Z => match p.1 { MkB(m) => clone(m) }, S _ => 0 }; k)
  def M2R : Eq(Nat, M2(0), 2) := refl
  -- F: a fill inside a fill (a borrow from a stuck call passed to another stuck call), then refined
  def F1 (n : Nat) (m : Nat) : Nat := (let p = MkB(1); let q = MkB(2); let z = MkB(3); let r = Pick(clone(n), &p.0, &q.0); let r2 = Pick(clone(m), r, &z.0); *r2 := 5; match p { MkB(k) => k })
  def F1R00 : Eq(Nat, F1(0, 0), 5) := refl
  def F1R01 : Eq(Nat, F1(0, 1), 1) := refl
  def F1R10 : Eq(Nat, F1(1, 0), 1) := refl
  def F2 (n : Nat) (m : Nat) : B := (let p = MkB(1); let q = MkB(2); let z = MkB(3); let r = Pick(clone(n), &p.0, &q.0); let r2 = Pick(clone(m), r, &z.0); *r2 := 5; let f = (λ(u : Unit) : Nat => match z { MkB(k) => clone(k) }); MkB(f(())))
  def F2R : Eq(B, F2(1, 1), MkB(5)) := refl
  def F3 (n : Nat) : Nat := (let p = MkB(1); let q = MkB(2); let r = Pick(clone(n), &p.0, &q.0); let k = match n { Z => clone(*r), S _ => 7 }; Add(k, match q { MkB(j) => j }))
  def F3R0 : Eq(Nat, F3(0), 3) := refl
  def F3R1 : Eq(Nat, F3(1), 9) := refl
  -- P: a constructor of a parameterised type at a type variable, captured and sealed, then instantiated
  def P1 (V : Type) (v : V) : Nat := (let o = Some(v); let f = (λ(u : Unit) : Nat => match o { None => 0, Some(x) => 1 }); f(()))
  def P1R : Eq(Nat, P1(Nat, 3), 1) := refl
  def P2f (V : Type) (n : Nat) (v : V) (w : V) : Opt(V) := match n { Z => Some(v), S _ => None }
  def P2g (n : Nat) : Nat := (let o = P2f(Nat, clone(n), 1, 2); let f = (λ(u : Unit) : Nat => match o { None => 0, Some(x) => clone(x) }); f(()))
  def P2R0 : Eq(Nat, P2g(0), 1) := refl
  def P2R1 : Eq(Nat, P2g(1), 0) := refl
  def P3 (V : Type) (n : Nat) (x : &V) (v : V) : Unit := match n { Z => *x := v, S _ => () }
  def P3g (n : Nat) : Opt(Nat) := (let o = Some(1); let r = &o; P3(Opt(Nat), clone(n), r, (None : Opt(Nat))); o)
  def P3R : Eq(Opt(Nat), P3g(0), (None : Opt(Nat))) := refl
  -- J: a stuck J (the block embeds the endpoints, the motive and the equation)
  def J1 (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) (x : &Nat) : Nat := J(Nat, a, b, λ(z : Nat) : Type => Nat, h, (*x := 5; 0))
  def J2 (a : Nat) (h : Eq(Nat, a, 3)) : Nat := (let y = 1; let k = J1(a, 3, h, &y); Add(k, y))
  def J2R : Eq(Nat, J2(3, refl), 5) := refl
  -- Q: a proof field matched (the arm's `(⋆ : T)`)
  def Q1 (n : Nat) (w : ExW(n)) : Eq(Nat, n, n) := match w { Wit(h) => h }
  def Q2 (n : Nat) (w : ExW(n)) : Nat := (let f = (λ(u : Unit) : Eq(Nat, n, n) => Q1(clone(n), w)); 0)
}

/-! ## `MarkProbe` (lead73, RULING-73-D item 2): where a mark of an ended borrow arises (JoinPrefix.NK1's state) -/
ochr MarkProbe uses Nats {
  inductive L := LNil | LCons(h : Nat, t : L)
  inductive P := MkP(a : L, b : L)
  def V1 (x : P) (y : P) : L := (let r0 = &x; let ry = &y; let k = Z; let r = match k { Z => ry, S m => (let a = x.1; ry) }; clone((*r).1))
  reject def V2 (x : P) (y : P) : L := (let r0 = &x; let ry = &y; let k = Z; let r = match k { Z => ry, S m => (let a = y.1; r0) }; clone((*r).1))
  -- MERGE(D183): REJECTED now: the non-tail match on a known constructor is its block's call, every arm checked
  reject def V3 (x : P) (y : P) : L := (let r0 = &x; let ry = &y; let k = S(Z); let r = match k { Z => r0, S m => (let a = x.1; ry) }; clone((*r).1))
  def V4 (n : Nat) (x : P) (y : P) : L := (let ry = &y; let r = match n { Z => ry, S m => (let a = x.1; ry) }; clone((*r).1))
  def V5 (x : P) (y : P) : L := (let r0 = &x; let ry = &y; let k = Z; let r = match k { Z => (let z = LNil; ry), S m => (let a = x.1; ry) }; clone((*r).1))
}

/-! ## `HintTailAttacks` (lead78, RULING-78-VAL): try to leave in Ω a sealed program whose text ENDS in a hint-typed
embedded value (`⋆`, a type value, a sealed program), which the strengthened (WF16) forbids -/
ochr HintTailAttacks uses Nats {
  def G (n : Nat) : Type := match n { Z => Nat, S(m) => Unit, }
  def A1 (n : Nat) : Nat := (let T : Type = Nat; let t : Type = match n { Z => T, S(m) => T, }; 0)
  def A2 (T : Type) (n : Nat) : Type := match n { Z => T, S(m) => T, }
  def A3 (n : Nat) : Nat := (let t : Type = A2(Nat, n); 0)
  def A4 (n : Nat) : Nat := (let h : Eq(Nat, 0, 0) = refl; let p : Eq(Nat, 0, 0) = match n { Z => h, S(m) => h, }; 0)
  def B1 (n : Nat) : Nat := (let T : Type = Nat; let t : Type = match n { Z => T, S(m) => match m { Z => T, S(k) => T, }, }; match n { Z => 0, S(m) => (let u : Type = t; 0), })
  def B2 (n : Nat) (k : Nat) : Nat := (let s : Nat = Add(clone(k), clone(n)); let t : Nat = match n { Z => s, S(m) => s, }; match n { Z => 0, S(m) => (let u = t; 0), })
  def C1 (a : Nat) (b : Nat) (h : Eq(Nat, a, b)) : Nat := (let x : Nat = 5; let t : Nat = J(Nat, a, b, λ(z : Nat) : Type => Nat, h, x); 0)
  def D1 (n : Nat) : Nat := (let t : Type = G(n); match n { Z => (let u : Type = t; 0), S(m) => 0, })
  def E1 (n : Nat) (h : Eq(Nat, n, n)) : Eq(Nat, n, n) := match n { Z => h, S(m) => h, }
  def E2 (n : Nat) : Nat := (let p : Eq(Nat, n, n) = E1(n, refl); 0)
}

/-! ## `AnyProofAttacks` (lead78, task 2): a binding read `any` (a type variable's value) holding `⋆`, pushed by an
unchecked `let` or a body's parameter: (C⋆) at the root asks a copy reading, and `declCopy any` is `false` -/
ochr AnyProofAttacks uses Nats {
  def F (T : Type) (h : T) : Nat := (let x = h; 0)
  reject def G : Nat := F(Eq(Nat, 0, 0), refl)
  def F2 (T : Type) (h : T) : T := (let x = h; x)
  def P1 (T : Prop) (h : T) : Nat := (let x = h; 0)
  def P2 : Nat := P1(Eq(Nat, 0, 0), refl)
  def P3 (n : Nat) (h : Eq(Nat, n, n)) : Nat := P1(Eq(Nat, n, n), h)
  def P4 (T : Prop) (h : T) : T := (let x = h; x)
  def P5 (n : Nat) : Nat := (let p : Eq(Nat, n, n) = P4(Eq(Nat, n, n), refl); 0)
  def Q1 (n : Nat) : Prop by n := match n { Z => Eq(Nat, 0, 0), S m => Q1(m) }
  def Q2 (n : Nat) (h : Q1(n)) : Nat := (let x = h; 0)
  def Q3 (n : Nat) (h : Q1(n)) : Nat := Q2(n, h)
  def Q4 : Nat := Q2(0, refl)
}

/-! ## `ProofBindAttacks` (lead79): bindings the table reads as a proof (`DeclInfo.isProof`) that hold no `⋆`: the
own-name slot of a recursive lemma, a lemma-typed parameter, and plain reads of each -/
ochr ProofBindAttacks uses Nats {
  def L (n : Nat) : Eq(Nat, n, n) by n := match n { Z => refl, S m => L(m) }
  reject def L2 (n : Nat) : Eq(Nat, n, n) by n := match n { Z => refl, S m => (let f = L2; f(m)) }
  def U (f : Π(n : Nat). Eq(Nat, n, n)) (k : Nat) : Eq(Nat, k, k) := f(k)
  def U2 (f : Π(n : Nat). Eq(Nat, n, n)) (k : Nat) : Eq(Nat, k, k) := (let g = f; g(k))
  def U3 : Eq(Nat, 0, 0) := U2(L, 0)
  def U4 (k : Nat) : Eq(Nat, k, k) := U(L, k)
}

/-! ## `JoinOrder` (lead79): a borrow-returning match whose arm moves a place: the static join's list before and
after the arm (`StaticJoinStableG`) -/
ochr JoinOrder {
  def Pick (n : Nat) (a : &Nat) (b : &Nat) : &Nat := match n { Z => a, S _ => b }
  def C1 (x : Nat) : Nat := (let p = 1; let q = 2; let r = Pick(1, &p, &q); clone(*r))
  def F (n : Nat) (a : &Nat) (b : &Nat) : Nat := (let r = match n { Z => a, S _ => b }; clone(*r))
  def C2 : Nat := (let p = 1; let q = 2; F(1, &p, &q))
}

/-! ## `TempsAttacks` (lead82): a constructor field's run that rewrites an earlier field's temporary in place (row Q11,
`EvalKeepsTempsG`): a [Split] on a place whose content is a neutral (a stuck call's sealed program) GENERALISES it through Ω
(`generalizeNeutral`: the record goes in `neutrals`, not `refs`), the earlier field's copy of it included; and a [Split] on
an unknown refines it (`refine`: a `refs` record) -/
ochr TempsAttacks uses Nats {
  inductive Q2 := MkQ2(a : Nat, b : Nat)
  def Fz (n : Nat) : Nat by n := match n { Z => Z, S m => Fz(m) }
  def G1 (x : Nat) : Q2 := (let y = Fz(x); MkQ2(clone(y), match y { Z => Z, S _ => S(Z) }))
  def G2 (x : Nat) : Q2 := MkQ2(clone(x), match x { Z => Z, S _ => S(Z) })
  def G3 (x : Nat) : Nat := (let y = Fz(x); let q = MkQ2(clone(y), match y { Z => Z, S _ => S(Z) }); Z)
  -- RULING-82-F9 condition (2): a BORROW in an earlier field, the later field reading, writing, matching on or ending
  -- through the lender. A field declared a borrow type is rejected at the declaration (no `&` inside data); a borrow
  -- held by a field declared `Nat` is rejected at the tail, AFTER the later fields ran
  reject inductive RB := MkRB(r : &Nat, n : Nat)
  reject def B1 : Nat := (let x = S(Z); let p = MkQ2(&x, clone(x)); Z)
  reject def B2 : Nat := (let x = S(Z); let p = MkQ2(&x, (x := Z; Z)); Z)
  reject def B3 : Nat := (let x = S(Z); let r = &x; let p = MkQ2(r, clone(x)); Z)
  reject def B4 : Nat := (let x = S(Z); let p = MkQ2(&x, match x { Z => Z, S _ => Z }); Z)
}

-- ## `OpenAttacks83` (lead83, RULING-83-3): D112's invalidation where the bundle's rows did not reach. (1) `LentOkG` at a
-- TREE sibling (the dependent sibling a constructor value, not invalidated: typed by its content); (2) `OpenStepG` at an
-- invalidated field reached through `*` of a declaration with SEVERAL constructors (row BO04): the index borrowed, the index
-- written, the sibling a lent leaf, a proof sibling
ochr OpenAttacks83 uses Nats {
  inductive Void : Type
  inductive Bit := B0 | B1
  def NV (b : Bit) : Type := match b { B0 => Nat, B1 => Void, }
  inductive Opt := None | Some(n : Nat)
  def W (b : Bit) : Type := match b { B0 => Opt, B1 => Void, }
  inductive DW := MkDW(b : Bit, x : W(b))
  def TreeSib : Nat := (let c = MkDW(B0, Some(3)); match c { MkDW(b, x) => ((let r = &b; *r := B0; ()); match x { None => 0, Some(n) => clone(n), }), })
  def TreeSibW : Nat := (let c = MkDW(B0, Some(3)); match c { MkDW(b, x) => (b := B0; match x { None => 0, Some(n) => clone(n), }), })
  inductive T2 := MkA(b : Bit, x : NV(b)) | MkB(u : Nat)
  def M1 (p : &T2) : Unit := match *p { MkA(b, x) => ((let r = &b; *r := B0; ()); x := 4; ()), MkB(u) => (), }
  def M2 (p : &T2) : Unit := match *p { MkA(b, x) => (b := B0; x := 4; ()), MkB(u) => (), }
  def M3 (p : &T2) : Unit := match *p { MkA(b, x) => (let q = &x; (let r = &b; *r := B0; ()); x := 4; ()), MkB(u) => (), }
  inductive T3 := MkP(b : Bit, h : Eq(Bit, b, B0)) | MkQ(u : Nat)
  def M4 (p : &T3) : Unit := match *p { MkP(b, h) => ((let r = &b; *r := B0; ()); h := refl; ()), MkQ(u) => (), }
  def RunM1 : Unit := (let t = MkA(B0, 3); M1(&t))
  def RunM4 : Unit := (let t = MkP(B0, refl); M4(&t))
}

-- ## `AssignAttacks84` (lead84, RULING-84-2): the write's likeliest-false members. (1) `AssignHintG` at a hinted bare
-- constructor written into an OPEN tree field (after a strong update to the same declaration at other parameters: the
-- checker's hint is the content's type, the reference's the read's type at the old content, its own record); (2)
-- `AssignMemG` at a strong update changing the parameters, then the index written to match (the open field repacked)
ochr AssignAttacks84 uses Nats {
  inductive Bit := B0 | B1
  inductive Box (A : Type) := MkBox(a : A)
  def BT (b : Bit) : Type := match b { B0 => Box(Nat), B1 => Box(Unit), }
  inductive DB := MkDB(b : Bit, x : BT(b))
  def OpenHint : Nat := (let c = MkDB(B0, MkBox(3)); let y : Box(Unit) = MkBox(()); match c { MkDB(b, x) => (x := y; x := MkBox(()); b := B1; 0), })
  def OpenRepack : DB := (let c = MkDB(B0, MkBox(3)); let y : Box(Unit) = MkBox(()); match c { MkDB(b, x) => (x := y; b := B1; ()), }; c)
}

-- ## `MatchOneAttacks86` (lead86, RULING-86-1): the one-constructor match NOT at tail on a constructor value, where the
-- reused facts' likeliest-false members are met: (1) `MatchIndTagG` where the access ends a live borrow of a field of
-- the scrutinee (`EndsField`, checked; `RunEnds`, the body run unchecked by a call); (2) through `*` (`DerefOne`); (3)
-- the arm a hinted constructor (`HintArm`); (4) the arm's value a borrow of the scrutinee's field (`BorArm`)
ochr MatchOneAttacks86 uses Nats {
  inductive PQ := MkPQ(a : Nat, b : Nat)
  inductive Box (A : Type) := MkBox(v : A)
  def EndsField (x : PQ) : Nat := (let r = &x.0; let y = match x { MkPQ(a, b) => clone(b), }; y)
  def RunEnds : Nat := EndsField(MkPQ(1, 2))
  def DerefOne (p : &PQ) : Nat := (let y = match *p { MkPQ(a, b) => clone(a), }; y)
  def RunDeref : Nat := (let t = MkPQ(3, 4); DerefOne(&t))
  def HintArm (x : Box(Nat)) : Box(Nat) := (let y : Box(Nat) = match x { MkBox(v) => MkBox(v), }; y)
  def RunHint : Box(Nat) := HintArm(MkBox(5))
  def BorArm (p : &PQ) : Nat := (let y = match *p { MkPQ(a, b) => &b, }; clone(*y))
  def RunBor : Nat := (let t = MkPQ(6, 7); BorArm(&t))
}

-- ## `MatchSevAttacks86` (lead86, part 2): the match on several constructors on a constructor value, not at tail, where
-- the entry and the join do something: (1) the entry ends a live borrow of a place an arm reads (`EntryEnds`); (2) an arm
-- borrows (`EntryBorrow`) or writes (`EntryWrite`) a field of the scrutinee; (3) an arm moves part of the scrutinee and the
-- join drops the rest (`JoinMoves`); (4) the arm's value a field moved out, the join dropping a sibling (`JoinBox`); each
-- run checked and by a call (unchecked)
ochr MatchSevAttacks86 uses Nats {
  inductive OB := OB0 | OB1(x : Nat, y : Nat)
  inductive BoxN := MkBoxN(v : Nat)
  inductive OP := OP0 | OP1(b : BoxN, y : Nat)
  def EntryEnds (o : OB) (z : Nat) : Nat := (let w = &z; let r = match o { OB0 => 0, OB1(x, y) => clone(z), }; r)
  def RunEntryEnds : Nat := EntryEnds(OB1(1, 2), 3)
  def EntryBorrow (o : OB) : Nat := (let r = match o { OB0 => 0, OB1(x, y) => (let q = &x; clone(*q)), }; r)
  def RunEntryBorrow : Nat := EntryBorrow(OB1(1, 2))
  def EntryWrite (o : OB) : Nat := (let r = match o { OB0 => 0, OB1(x, y) => (x := 5; clone(x)), }; r)
  def RunEntryWrite : Nat := EntryWrite(OB1(1, 2))
  def JoinMoves (o : OB) : Nat := (let r = match o { OB0 => 0, OB1(x, y) => x, }; r)
  def RunJoinMoves : Nat := JoinMoves(OB1(1, 2))
  def JoinBox (o : OP) : BoxN := (let r = match o { OP0 => MkBoxN(0), OP1(b, y) => b, }; r)
  def RunJoinBox : BoxN := JoinBox(OP1(MkBoxN(4), 5))
}

-- ## `JoinDropAttacks87` (lead87, job 1): the restated `JoinDropG` (RULING-86-5) attacked where a join's drop might REWRITE
-- the arm's value waiting as a temporary (row B03d: popped ≠ pushed). Each match NOT at tail, on a constructor value
-- (`k` holds `Lo`), several constructors; the arm `Hi` (never taken, never checked) names what the join drops. The shapes:
-- the `MatchRd.J4` shape not at tail (`J4n`); the waiting value a copy of an unknown of a one-constructor type or of a
-- sealed program whose place the join drops a field of (`EtaJ`, `EtaJ2`, `EtaJ3`, `SealJ`, `SealJ2`, `SealJ3`), its TYPE
-- mentioning the unknown (`EtaT`), a stuck call over it (`EtaG`); the arm WRITING the prefix of a dropped place whole
-- (assignment `EtaW`, `SealW`; through a borrow taken in the arm `EtaW2`, `SealW2`; through a call `EtaW3`; before the
-- match `EtaR`, REJECTED; a place moved before the match and refilled `EtaE`, `SealE`; borrowed partly moved `EtaE2`,
-- REJECTED); a waiting borrow of the dropped place (`LentJ`, REJECTED by [Join]) or of a sibling (`SibJ`), a reborrow
-- through a dropped borrow (`ReJ`), a sealed program over a reborrow (`SealEndJ`), a copy or move of a lent place
-- (`LoanJ`, `LoanJ2`). RESULT (lead87): B03d 0 in 79 joins here (0 in 127,040 on the whole suite, lead86's landing):
-- the match's entry runs `movedPlace` on every place of the join (`blockEntry` → `blockCaptures`, K1(a)), and an arm
-- that makes a prefix of one stop existing uses it whole, so `jdMatch` (K1(g)) drops that prefix whole instead.
ochr JoinDropAttacks87 uses Nats {
  inductive Box := MkBox(v : Nat)
  inductive PQ := MkPQ(a : Nat, b : Nat)
  inductive Two := Lo | Hi
  def G (n : Nat) : Box := match n { Z => MkBox(Z), S(m) => MkBox(Z), }
  def J4n (n : Nat) : Box := (let b = G(clone(n)); let k = Lo; let r = match k { Lo => G(n), Hi => match b { MkBox(w) => (let z = w; MkBox(z)), }, }; r)
  def RunJ4n : Box := J4n(3)
  def EtaJ (p : PQ) : PQ := (let k = Lo; let r = match k { Lo => clone(p), Hi => (let a = p.0; MkPQ(a, 0)), }; r)
  def RunEtaJ : PQ := EtaJ(MkPQ(1, 2))
  def EtaT (p : PQ) : Nat := (let k = Lo; let r : Eq(PQ, p, p) = match k { Lo => refl, Hi => (let a = p.0; refl), }; 0)
  def RunEtaT : Nat := EtaT(MkPQ(1, 2))
  -- REJECTED ([Join]: a place moved by another arm dropped while the arm's result borrows it)
  reject def LentJ (p : PQ) : PQ := (let k = Lo; let r = match k { Lo => &p, Hi => (let a = p.1; &p), }; clone(*r))
  def SibJ (p : PQ) : Nat := (let k = Lo; let r = match k { Lo => &p.0, Hi => (let a = p.1; &p.0), }; clone(*r))
  def RunSibJ : Nat := SibJ(MkPQ(1, 2))
  def H (q : &Nat) : Nat := match *q { Z => 0, S(m) => 1, }
  def SealEndJ (n : Nat) : Nat := (let x = clone(n); let q = &x; let k = Lo; let r = match k { Lo => H(&*q), Hi => (let w = q; 0), }; r)
  def RunSealEndJ : Nat := SealEndJ(4)
  def F (p : PQ) (n : Nat) : Nat := match n { Z => 0, S(m) => 1, }
  def EtaG (p : PQ) (n : Nat) : Nat := (let k = Lo; let r = match k { Lo => F(clone(p), clone(n)), Hi => (let a = p.0; 0), }; r)
  def RunEtaG : Nat := EtaG(MkPQ(1, 2), 3)
  def EtaJ2 (p : PQ) : PQ := (let k = Lo; let r = match k { Lo => clone(p), Hi => match p { MkPQ(a, b) => (let z = a; MkPQ(z, 0)), }, }; r)
  def RunEtaJ2 : PQ := EtaJ2(MkPQ(1, 2))
  def SealJ (n : Nat) : Box := (let b = match n { Z => MkBox(Z), S(m) => MkBox(S(Z)), }; let k = Lo; let r = match k { Lo => clone(b), Hi => match b { MkBox(w) => (let z = w; MkBox(z)), }, }; r)
  def RunSealJ : Box := SealJ(3)
  def SealJ2 (n : Nat) : Box := (let b = match n { Z => MkBox(Z), S(m) => MkBox(S(Z)), }; let k = Lo; let r = match k { Lo => clone(b), Hi => (let z = b.0; MkBox(z)), }; r)
  def RunSealJ2 : Box := SealJ2(3)
  def EtaJ3 (p : PQ) : PQ := (let p2 = clone(p); let k = Lo; let r = match k { Lo => clone(p2), Hi => match p { MkPQ(a, b) => (let z = a; MkPQ(z, 0)), }, }; r)
  def RunEtaJ3 : PQ := EtaJ3(MkPQ(1, 2))
  def SealJ3 (n : Nat) : Box := (let b = match n { Z => MkBox(Z), S(m) => MkBox(S(Z)), }; let b2 = clone(b); let k = Lo; let r = match k { Lo => clone(b2), Hi => match b { MkBox(w) => (let z = w; MkBox(z)), }, }; r)
  def RunSealJ3 : Box := SealJ3(3)
  def EtaW (p : PQ) (q : PQ) : PQ := (let k = Lo; let r = match k { Lo => (p := clone(q); clone(q)), Hi => match p { MkPQ(a, b) => (let z = a; MkPQ(z, 0)), }, }; r)
  def RunEtaW : PQ := EtaW(MkPQ(1, 2), MkPQ(3, 4))
  def SealW (n : Nat) : Box := (let b = MkBox(0); let k = Lo; let r = match k { Lo => (b := match n { Z => MkBox(Z), S(m) => MkBox(S(Z)), }; match n { Z => MkBox(Z), S(m) => MkBox(S(Z)), }), Hi => match b { MkBox(w) => (let z = w; MkBox(z)), }, }; r)
  def RunSealW : Box := SealW(3)
  inductive PP := MkPP(x : PQ, y : Nat)
  def ReJ (x : Nat) : Nat := (let q = &x; let k = Lo; let r = match k { Lo => &*q, Hi => (let w = q; &*w), }; clone(*r))
  def RunReJ : Nat := ReJ(5)
  -- REJECTED (the entry's access of the by-move capture `p` ends `r`'s borrow of `p.0`: "no such place *r")
  reject def EtaR (p : PP) (q : PQ) : PQ := (let r = &p.0; let k = Lo; let z = match k { Lo => (*r := clone(q); clone(q)), Hi => match p { MkPP(x, y) => match x { MkPQ(a, b) => (let z = a; MkPQ(z, 0)), }, }, }; z)
  def EtaR2 (p : PP) (q : PQ) : PQ := (let r = &p; let k = Lo; let z = match k { Lo => (*r := MkPP(clone(q), 0); clone(q)), Hi => (let w = r; clone(q)), }; z)
  def RunEtaR2 : PQ := EtaR2(MkPP(MkPQ(1, 2), 3), MkPQ(4, 5))
  def EtaW2 (p : PQ) (q : PQ) : PQ := (let k = Lo; let r = match k { Lo => (let w = &p; *w := clone(q); clone(q)), Hi => match p { MkPQ(a, b) => (let z = a; MkPQ(z, 0)), }, }; r)
  def RunEtaW2 : PQ := EtaW2(MkPQ(1, 2), MkPQ(3, 4))
  def Wr (r : &PQ) (q : PQ) : Unit := (*r := q; ())
  def EtaW3 (p : PQ) (q : PQ) : PQ := (let k = Lo; let r = match k { Lo => (let u = Wr(&p, clone(q)); clone(q)), Hi => match p { MkPQ(a, b) => (let z = a; MkPQ(z, 0)), }, }; r)
  def RunEtaW3 : PQ := EtaW3(MkPQ(1, 2), MkPQ(3, 4))
  def SealW2 (n : Nat) : Box := (let b = MkBox(0); let k = Lo; let r = match k { Lo => (let w = &b; *w := match n { Z => MkBox(Z), S(m) => MkBox(S(Z)), }; match n { Z => MkBox(Z), S(m) => MkBox(S(Z)), }), Hi => match b { MkBox(v) => (let z = v; MkBox(z)), }, }; r)
  def RunSealW2 : Box := SealW2(3)
  -- MERGE(D183): REJECTED now: the non-tail match on a known constructor is its block's call, every arm checked
  reject def LoanJ (x : Nat) : Nat := (let q = &x; let k = Lo; let r = match k { Lo => clone(x), Hi => (let w = q; 0), }; r)
  -- MERGE(D183): `RunLoanJ` (a closed call of the definition above, now rejected) deleted
  -- MERGE(D183): REJECTED now: the non-tail match on a known constructor is its block's call, every arm checked
  reject def LoanJ2 (x : Nat) : Box := (let q = &x; let k = Lo; let r = match k { Lo => MkBox(x), Hi => (let w = q; MkBox(0)), }; r)
  -- MERGE(D183): `RunLoanJ2` (a closed call of the definition above, now rejected) deleted
  -- MERGE(D183): REJECTED now: the non-tail match on a known constructor is its block's call, every arm checked
  reject def EtaE (p : PQ) (q : PQ) : PQ := (let a = p.0; let k = Lo; let r = match k { Lo => (p := clone(q); clone(q)), Hi => MkPQ(0, 0), }; r)
  -- MERGE(D183): `RunEtaE` (a closed call of the definition above, now rejected) deleted
  -- REJECTED ([Borrow] of a partly moved place, D53)
  reject def EtaE2 (p : PQ) (q : PQ) : PQ := (let a = p.0; let k = Lo; let r = match k { Lo => (let u = Wr(&p, clone(q)); clone(q)), Hi => MkPQ(0, 0), }; r)
  -- MERGE(D183): REJECTED now: the non-tail match on a known constructor is its block's call, every arm checked
  reject def SealE (n : Nat) : Box := (let b = MkBox(0); let a = b.0; let k = Lo; let r = match k { Lo => (b := match n { Z => MkBox(Z), S(m) => MkBox(S(Z)), }; match n { Z => MkBox(Z), S(m) => MkBox(S(Z)), }), Hi => MkBox(0), }; r)
  -- MERGE(D183): `RunSealE` (a closed call of the definition above, now rejected) deleted
}

-- ## `TMAttacks87` (lead87, RULING-87-6, 3): the twelfth change's likeliest-false members, at accepted programs where
-- something HAPPENS to a waiting label-free value: (1) a neutral an earlier field mentions generalised by a later field's
-- split (`GenField`); (2) an η in place under a waiting value (`EtaField`); (3) a borrow ending while a waiting value
-- depends on it (`EndField`: the earlier field reads through the borrow, the later field ends it); (4) a call inside an
-- argument (`CallArg`). Each checked, and run by a call.
ochr TMAttacks87 uses Nats {
  inductive P2 := MkP2(a : Nat, b : Nat)
  inductive PQ := MkPQ(a : Nat, b : Nat)
  def F (n : Nat) : Nat := match n { Z => 0, S(m) => 1, }
  def GenField (n : Nat) : P2 := MkP2(F(clone(n)), match F(clone(n)) { Z => 0, S(m) => 1, })
  def RunGenField : P2 := GenField(3)
  def EtaField (p : PQ) : P2 := MkP2(clone(p.0), match p { MkPQ(a, b) => clone(b), })
  def RunEtaField : P2 := EtaField(MkPQ(1, 2))
  def EndField (x : Nat) : P2 := (let q = &x; MkP2(clone(*q), (let w = q; 0)))
  def RunEndField : P2 := EndField(4)
  def G2 (a : Nat) (b : Nat) : Nat := match a { Z => clone(b), S(m) => 0, }
  def CallArg (n : Nat) : Nat := G2(clone(n), G2(F(clone(n)), clone(n)))
  def RunCallArg : Nat := CallArg(5)
}

-- ## `TLAttacks88` (lead88, RULING-88-1, 2): the uniform clause at a waiting temporary that HOLDS a label: a later
-- sub-term whose access would end the waiting borrow. Each checked, and run by a call where accepted.
ochr TLAttacks88 uses Nats {
  inductive P2 := MkP2(a : Nat, b : Nat)
  def U (p : &Nat) (n : Nat) : Nat := clone(*p)
  def W (p : &Nat) (n : Nat) : Nat := clone(n)
  def V (p : &Nat) (q : &Nat) : Nat := clone(*q)
  reject def A1 (x : Nat) : Nat := U(&x, clone(x))
  reject def A1m (x : Nat) : Nat := U(&x, x)
  reject def A2 (p : P2) : Nat := U(&p.0, clone(p.0))
  def A2b (p : P2) : Nat := U(&p.0, clone(p.1))
  def RunA2b : Nat := A2b(MkP2(1, 2))
  reject def A3 (x : Nat) : Nat := (let q = &x; U(&*q, clone(*q)))
  reject def A3b (x : Nat) : Nat := (let q = &x; U(q, clone(x)))
  reject def A4 (x : Nat) : Nat := (let q = &x; U(&*q, (let w = q; 0)))
  reject def A4w (x : Nat) : Nat := (let q = &x; U(&*q, (*q := 3; 0)))
  reject def A5 (x : Nat) : Nat := V(&x, &x)
  def A5b (p : P2) : Nat := V(&p.0, &p.1)
  def RunA5b : Nat := A5b(MkP2(1, 2))
  reject def A8 (y : Nat) : Prop := Eq(Nat, W(&y, clone(y)), 0)
  reject def A9 (y : Nat) : Prop := Eq(Nat, U(&y, clone(y)), 0)
  reject def A10 (y : Nat) : Prop := Eq(&Nat, &y, (let z = clone(y); &y))
  reject def A11 (y : Nat) : Prop := Id(&Nat, &y, (let z = clone(y); &y))
}

-- ## `TLAttacks88b` (lead88, RULING-88-2, 2): case (b) of the two-case clause, at every parent that holds a value across
-- a sub-run: a later sub-term's access ends the waiting borrow INSIDE a statement (an `Eq` side), where D106's refusal is
-- off; each with its depth-0 twin.
ochr TLAttacks88b uses Nats {
  inductive P2 := MkP2(a : Nat, b : Nat)
  inductive Bx (A : Type) := MkBx(a : A, b : Nat)
  inductive Two := Lo | Hi
  def W (p : &Nat) (n : Nat) : Nat := clone(n)
  reject def C0 (y : Nat) : Nat := (let z = MkBx(&y, clone(y)); 0)
  reject def C1 (y : Nat) : Prop := Eq(Nat, (let z = MkBx(&y, clone(y)); 0), 0)
  reject def C2 (y : Nat) : Prop := Eq(Nat, (let z = MkP2(&y, clone(y)); 0), 0)
  reject def H0 (f : &(Π(x : Nat). Nat)) (y : Nat) : Nat := f(clone(y))
  reject def L0 (y : Nat) : Nat := (let r = (let t = clone(y); &t); clone(*r))
  reject def L1 (y : Nat) : Prop := Eq(Nat, (let r = (let t = clone(y); &t); clone(*r)), 0)
  reject def J2 (p : P2) : Prop := Eq(Nat, (let k = Lo; let r = match k { Lo => &p, Hi => (let a = p.1; &p), }; clone((*r).0)), 0)
  reject def J3z (r : &P2) (t : &P2) : Nat := (let k = Lo; let s = match k { Lo => &*r, Hi => (let a = (*r).1; &*t), }; clone((*s).0))
  reject def J3 (r : &P2) (t : &P2) : Prop := Eq(Nat, (let k = Lo; let s = match k { Lo => &*r, Hi => (let a = (*r).1; &*t), }; clone((*s).0)), 0)
  def J4z (r : &P2) (t : &P2) : Nat := (let k = Lo; let s = match k { Lo => &*r, Hi => (let a = r; &*t), }; clone((*s).0))
  def RunJ4z : Nat := (let u = MkP2(1, 2); let v = MkP2(3, 4); J4z(&u, &v))
  def J4 (r : &P2) (t : &P2) : Prop := Eq(Nat, (let k = Lo; let s = match k { Lo => &*r, Hi => (let a = r; &*t), }; clone((*s).0)), 0)
  def S0 (r : &Nat) : Nat := (r := &*r; clone(*r))
  def RunS0 : Nat := (let u = 5; S0(&u))
  def S1 (r : &Nat) : Prop := Eq(Nat, (r := &*r; clone(*r)), 0)
}

-- ## `CallAttacks90` (lead90, job 1): the call family's two closed-off facts attacked: a value WAITING below a call that
-- closes off, where the closing-off substitutes a fill for an argument's loan, ends the argument's marks, reserves and
-- renames into a borrow result's label. (C) a stuck body (an accepted global's, `CallClosedG`); (R) the global under
-- check (`CallUnderCheckG`). Waiting: a copy of another place, a copy of the lent place, a borrow (a label-holder), an
-- earlier closed-off call's sealed result, a waiting value inside a statement's copy.
ochr CallAttacks90 uses Nats {
  inductive P2 := MkP2(a : Nat, b : Nat)
  inductive P3 := MkP3(a : Nat, b : Nat, c : Nat)
  def F (n : Nat) : Nat := match n { Z => 0, S(m) => 1, }
  def Inc (p : &Nat) : Nat := match *p { Z => (*p := 1; 0), S(m) => 1, }
  def Get (p : &Nat) : &Nat := match *p { Z => p, S(m) => p, }
  def U (p : &Nat) (n : Nat) : Nat := clone(*p)
  def W (n : Nat) (p : &Nat) : Nat := clone(n)
  def G2 (a : Nat) (b : Nat) : Nat := match a { Z => clone(b), S(m) => 0, }
  def C1 (n : Nat) (y : Nat) : P2 := MkP2(clone(y), F(clone(n)))
  def C2 (x : Nat) (y : Nat) : P3 := MkP3(clone(y), clone(x), Inc(&x))
  def C3 (x : Nat) (y : Nat) : Nat := U(&y, Inc(&x))
  def C4 (x : Nat) : P2 := MkP2(Inc(&x), Inc(&x))
  def C5 (x : Nat) (y : Nat) : Nat := W(clone(y), Get(&x))
  def C6 (x : Nat) (y : Nat) : Prop := Eq(Nat, U(&y, Inc(&x)), 0)
  def C7 (x : Nat) (y : Nat) : Nat := G2(F(clone(x)), Inc(&y))
  def R1 (n : Nat) : Nat by n := match n { Z => 0, S(m) => G2(clone(m), R1(clone(m))), }
  def R2 (x : &Nat) (n : Nat) : Nat by n := match n { Z => 0, S(m) => G2(clone(*x), R2(&*x, clone(m))), }
  def R3 (x : &Nat) (n : Nat) : Nat by n := match n { Z => 0, S(m) => (let z = 0; U(&z, R3(&*x, clone(m)))), }
  def Pick (k : Nat) (p : &Nat) : &Nat := p
  def R4 (x : &Nat) (n : Nat) : &Nat by n := match n { Z => x, S(m) => Pick(clone(m), R4(x, clone(m))), }
  def R5 (x : &Nat) (n : Nat) : Nat by n := match n { Z => 0, S(m) => G2(R5(&*x, clone(m)), R5(&*x, clone(m))), }
  def RunC2 : P3 := C2(0, 4)
  def RunR3 : Nat := (let u = 2; R3(&u, 3))
}

-- ## `LendAttacks90` (lead90, job 3): the lending path of a match whose declared type is a borrow, attacked: the arm's
-- borrow crossing a join that drops; arms returning moved borrow variables (the reservation handed to a label made
-- before the match); two arms borrowing different lenders; the entry lending and the join lending again (a nested
-- borrow-typed match); a reborrow through a borrow; inside a statement's copy; a borrow scrutinee. Each with a value
-- waiting below the match (an earlier argument).
ochr LendAttacks90 uses Nats {
  inductive P2 := MkP2(a : Nat, b : Nat)
  inductive Two := Lo | Hi
  inductive Opt := Non | Som(v : Nat)
  def W (n : Nat) (p : &Nat) : Nat := clone(*p)
  def U (p : &Nat) (q : &Nat) : Nat := clone(*q)
  def L1 (p : P2) (q : P2) (n : Nat) : Nat := (let k = Lo; W(clone(n), match k { Lo => &q.1, Hi => (let a = p.0; &q.0), }))
  def RunL1 : Nat := L1(MkP2(1, 2), MkP2(3, 4), 5)
  def L2 (r : &Nat) (t : &Nat) (y : Nat) : Nat := (let k = Hi; U(&y, match k { Lo => r, Hi => t, }))
  def L3 (x : Nat) (y : Nat) (n : Nat) : Nat := (let k = Lo; W(clone(n), match k { Lo => &x, Hi => &y, }))
  def L4 (r : &Nat) (t : &Nat) (n : Nat) : Nat := (let k = Lo; let j = Hi; W(clone(n), match k { Lo => match j { Lo => &*r, Hi => &*t, }, Hi => &*t, }))
  def L5 (o : &P2) (n : Nat) : Nat := (let k = Lo; W(clone(n), match k { Lo => &(*o).0, Hi => &(*o).1, }))
  def L6 (x : Nat) (y : Nat) : Prop := Eq(Nat, (let k = Lo; U(&y, match k { Lo => &x, Hi => &x, })), 0)
  def L7 (o : &Opt) (x : Nat) (n : Nat) : Nat := W(clone(n), match *o { Non => &x, Som(v) => &x, })
  def RunL3 : Nat := L3(1, 2, 3)
}

-- ## `UnkAttacks91` (lead91, job 2): the match not at tail on an unknown or a neutral scrutinee, attacked, each with a
-- value waiting below the match (an earlier argument): an η in place under a lent place reached through `*`; an η whose
-- refined unknown a waiting value mentions (a field of the scrutinee read before, a sealed program over it); a neutral of
-- a one-constructor type generalised (no covered run before) while a waiting value holds the SAME sealed program (the
-- generalisation substitutes through Ω); the same at several constructors (split, closed off); a split closed off at a
-- match whose arms disagree on what they move.
ochr UnkAttacks91 uses Nats {
  inductive Box := MkB(v : Nat)
  inductive Opt := Non | Som(v : Nat)
  inductive Pr := MkPr(a : Nat, b : Nat)
  def W (n : Nat) (m : Nat) : Nat := clone(m)
  def Wr (p : &Nat) (m : Nat) : Nat := clone(m)
  def Wb (b : Box) (m : Nat) : Nat := clone(m)
  def Wo (o : Opt) (m : Nat) : Nat := clone(m)
  def Fb (n : Nat) : Box by n := match n { Z => MkB(Z), S m => Fb(m), }
  def Fo (n : Nat) : Opt by n := match n { Z => Non, S m => Fo(m), }
  def Gb (n : Nat) : Nat by n := match n { Z => Z, S m => Gb(m), }
  def U1 (r : &Box) (n : Nat) : Nat := W(clone(n), match *r { MkB(v) => clone(v), })
  def U2 (p : Pr) (n : Nat) : Nat := Wr(&p.0, match p { MkPr(a, b) => clone(b), })
  def U3 (p : Pr) (n : Nat) : Nat := W(clone(p.1), match p { MkPr(a, b) => clone(a), })
  def U4 (b : Box) (n : Nat) : Nat := W(Gb(clone(b.0)), match b { MkB(v) => clone(v), })
  def U5 (r : &Pr) (n : Nat) : Nat := Wr(&(*r).1, match *r { MkPr(a, b) => clone(a), })
  def N1 (x : Nat) : Nat := (let y = Fb(clone(x)); Wb(Fb(clone(x)), match y { MkB(v) => clone(v), }))
  def N2 (x : Nat) : Nat := (let y = Fo(clone(x)); Wo(Fo(clone(x)), match y { Non => 0, Som(v) => clone(v), }))
  def N3 (x : Nat) (n : Nat) : Nat := (let y = Fb(x); W(clone(n), match y { MkB(v) => clone(v), }))
  def S1 (o : Opt) (p : Pr) (n : Nat) : Nat := W(clone(n), match o { Non => (let a = p.0; 0), Som(v) => clone(v), })
  def S2 (o : Opt) (p : Pr) (n : Nat) : Nat := Wr(&p.1, match o { Non => (let a = p.0; 0), Som(v) => clone(v), })
  def RunU2 : Nat := U2(MkPr(1, 2), 3)
  def RunN1 : Nat := N1(2)
  def RunS1 : Nat := S1(Som(1), MkPr(2, 3), 4)
}

-- ## `ValAttacks92` (lead92, RULING-92-1 (2)): `ValAgreeG` and `ValRefG` attacked: embedded values of every kind the
-- checker embeds (a number, a constructor value with written and with solved parameters, a type, a closure, a sealed
-- program inside a sealed program, a proof at a proposition, `⊥` in a field, a global) in checked and unchecked
-- positions, wanted (a `let`'s right-hand side) and unwanted (under an ascription, a call's argument), each through a
-- stuck call or match closed off (its block embeds the captures) and the refined re-run.
ochr ValAttacks92 uses Nats, Logic {
  inductive Opt (A : Type) := None | Some(v : A)
  inductive Box := MkB(n : Nat)
  inductive P2 := MkP2(a : Box, b : Box)
  inductive IsZ (n : Nat) : Prop := MkIsZ(h : Eq(Nat, n, 0))
  def Pick (n : Nat) (a : Nat) (b : Nat) : Nat := match n { Z => a, S _ => b }
  def PickO (n : Nat) (a : Opt(Nat)) (b : Opt(Nat)) : Opt(Nat) := match n { Z => a, S _ => b }
  def PickB (n : Nat) (a : Box) (b : Box) : Box := match n { Z => a, S _ => b }
  def PickT (n : Nat) (a : Type) (b : Type) : Type := match n { Z => a, S _ => b }
  def C1 (n : Nat) : Opt(Nat) := PickO(clone(n), Some[Nat](1), None[Nat])
  def C1R : Eq(Opt(Nat), C1(0), Some[Nat](1)) := refl
  def C2 (n : Nat) : Opt(Nat) := PickO(clone(n), Some(1), None[Nat])
  def C2R : Eq(Opt(Nat), C2(1), None[Nat]) := refl
  def C3 (n : Nat) : Nat := (let o = (PickO(clone(n), Some[Nat](2), None[Nat]) : Opt(Nat)); 0)
  def C4 (n : Nat) : Nat := (let o = PickO(clone(n), Some[Nat](2), None[Nat]); match o { None => 0, Some(v) => clone(v) })
  def C4R : Eq(Nat, C4(0), 2) := refl
  def C5 (n : Nat) (m : Nat) : Box := PickB(clone(n), PickB(clone(m), MkB(1), MkB(2)), MkB(3))
  def C5R : Eq(Box, C5(0, 1), MkB(2)) := refl
  def T1 (n : Nat) : Type := PickT(clone(n), Nat, Opt(Nat))
  def T2 (n : Nat) : Nat := (let T : Type = PickT(clone(n), Nat, Unit); 0)
  def K1 (n : Nat) : Nat := (let f = (λ(u : Unit) : Nat => 3); let k = match n { Z => f(()), S _ => 0 }; k)
  def K1R : Eq(Nat, K1(0), 3) := refl
  def K2 (n : Nat) : Nat := (let o = Some[Nat](4); let f = (λ(u : Unit) : Nat => match o { None => 0, Some(x) => clone(x) }); Pick(clone(n), f(()), 5))
  def K2R : Eq(Nat, K2(0), 4) := refl
  def S1 (n : Nat) (m : Nat) : Nat := Pick(clone(n), Pick(clone(m), 1, 2), 3)
  def S1R : Eq(Nat, S1(0, 1), 2) := refl
  def S2 (n : Nat) (m : Nat) : Nat := (let k = (Pick(clone(n), Pick(clone(m), 1, 2), 3) : Nat); k)
  def Q1 (n : Nat) (w : IsZ(n)) : Eq(Nat, n, 0) := match w { MkIsZ(h) => h }
  def Q2 (n : Nat) (w : IsZ(n)) : Nat := (let e = Q1(clone(n), w); Pick(clone(n), 1, 2))
  def B1 (n : Nat) : Nat := (let p = MkP2(MkB(1), MkB(2)); let x = p.0; match n { Z => match p.1 { MkB(m) => clone(m) }, S _ => match x { MkB(m) => clone(m) } })
  def B1R : Eq(Nat, B1(0), 2) := refl
  def B2 (n : Nat) : Box := (let p = MkP2(MkB(1), MkB(2)); let x = p.0; PickB(clone(n), p.1, x))
  def B2R : Eq(Box, B2(1), MkB(1)) := refl
}

-- ## `ReadAttacks92` (lead92, job 1, item 2): the direct read's mixed facts attacked: a COPY read of a proposition whose
-- stuck equation mentions a moved place (D68: the checker reads a copy-type value whole whatever it holds; the reference
-- reads only whole, good values), checked and unchecked; a read of a dependent record refilled through a borrow; a read
-- of a field whose type an earlier field gives, under a borrow.
ochr ReadAttacks92 uses Nats, Logic {
  inductive B := MkB(n : Nat)
  def GetR (k : Nat) (r : &B) : Nat := match k { Z => 0, S(m) => match *r { MkB(j) => clone(j) } }
  def D1 (k : Nat) : Nat := (let b = MkB(1); let P : Prop = Eq(Nat, GetR(clone(k), &b), 0); let c = b; let Q : Prop = P; 0)
  def D1R : Nat := D1(1)
  def D3 (k : Nat) : Nat := (let b = MkB(1); let n = GetR(clone(k), &b); let c = b; let m = clone(n); 0)
  def D3R : Nat := D3(2)
  def D4 (k : Nat) (h : Eq(Nat, k, k)) : Nat := (let b = MkB(1); let P : Prop = Eq(Nat, GetR(clone(k), &b), GetR(clone(k), &b)); let c = b; let Q : Prop = P; 0)
}

-- ## `SuccAttacks92` (lead92, job 1, item 3): `SuccStrictG` attacked: a typed `S` whose argument's type is Nat only
-- through a computation (a type function at a numeral, a function's declared return type, a sealed program of type
-- Nat, an unknown at Nat refined), so the checker's conversion, not the form, would carry the strict test.
ochr SuccAttacks92 uses Nats {
  def G (n : Nat) : Type := match n { Z => Nat, S _ => Unit }
  def F (n : Nat) : G(0) := n
  def A1 (x : G(0)) : Nat := S(x)
  def A2 (n : Nat) : Nat := S(F(clone(n)))
  def Pick (n : Nat) (a : Nat) (b : Nat) : Nat := match n { Z => a, S _ => b }
  def A3 (n : Nat) : Nat := S(Pick(clone(n), 1, 2))
  def A4 (n : Nat) : Nat := (let k : G(0) = clone(n); S(k))
  def A5 (n : Nat) : Nat := match n { Z => S(Z), S m => S(S(m)) }
  def A1R : Nat := A1(3)
}

namespace Sweep

/-- The probe blocks (`lake exe sweep --probes`). -/

def probes : List (String × Ochr.Surface.Block) := [("LentUnder", LentUnder), ("OpenJoin", OpenJoin), ("KindAttacks", KindAttacks), ("KindAttacks2", KindAttacks2), ("ProofReadAttacks", ProofReadAttacks), ("ReadRunAttacks", ReadRunAttacks), ("FieldReadAttacks", FieldReadAttacks), ("BorrowUnderAttacks", BorrowUnderAttacks), ("EmbeddedAttacks", EmbeddedAttacks), ("MarkProbe", MarkProbe), ("HintTailAttacks", HintTailAttacks), ("AnyProofAttacks", AnyProofAttacks), ("ProofBindAttacks", ProofBindAttacks), ("JoinOrder", JoinOrder), ("TempsAttacks", TempsAttacks), ("OpenAttacks83", OpenAttacks83), ("AssignAttacks84", AssignAttacks84), ("MatchOneAttacks86", MatchOneAttacks86), ("MatchSevAttacks86", MatchSevAttacks86), ("JoinDropAttacks87", JoinDropAttacks87), ("TMAttacks87", TMAttacks87), ("TLAttacks88", TLAttacks88), ("TLAttacks88b", TLAttacks88b), ("CallAttacks90", CallAttacks90), ("LendAttacks90", LendAttacks90), ("UnkAttacks91", UnkAttacks91), ("ValAttacks92", ValAttacks92), ("ReadAttacks92", ReadAttacks92), ("SuccAttacks92", SuccAttacks92)]

end Sweep
