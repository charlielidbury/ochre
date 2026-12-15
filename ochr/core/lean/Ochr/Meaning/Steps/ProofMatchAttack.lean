import Ochr.Test

/-!
# A match on a PROOF, attacked on the real checker (lead58, 2026-11-30; docs/31 D323)

D320's most doubtful row: a match on a proof of a proposition with several constructors, or with a data field (the
reference does not run it, D229; the checker checks each arm with the fields as locals, D153, D154). Every attempt
below is a definition of type `False` (or builds a function into a type and applies it inside one), so "accepted" would
be unambiguous: a closed proof of `False`. ALL ARE REJECTED, each with its message pinned, so the battery stays a
regression whatever the checker does next. The supporting declarations (and `Q`, the brief's program whose match's
type names the arm's unknown) are accepted.

The attempts, by the route they try:
* **Large elimination** (data or a type out of a proof of a non-subsingleton, then proof irrelevance: `f(inl(I))` and
  `f(inr(I))` are both `f(⋆)`, so a naive checker proves `0 = 1`): returning data (`LE1`), a function into data
  (`LE2`), under a `let` whose result is data (`LE3`), through a stuck block (`LE4`, the proof match inside a data match
  closed off), through a call's argument (`LE5`), through `Eq`'s sides (`LE6`) and `Id`'s (`LE7`), into a proposition
  then cast by `J` (`LE8`), returning a value of a type variable (`LE9`), of a type whose sort is computed (`LE10`),
  the data field of a one-constructor proposition (`LE11`). All but `LE10` stop at D45 (a match on a proof of a
  non-subsingleton returns a non-proof); `LE10` at D55 (a type position whose declared type is not a sort).
* **The scrutinee's type against the arms' declaration** (fields bound by the arms' inductive): a proof of `True`
  matched with `FB`'s constructor, whose field is `False` (`MM1`); `Or2(⊤, ⊤)` with `OB2`'s (`MM2`); an unknown
  proposition (`MM3`); a stuck call returning a proposition (`MM4`).
* **The other constructor's field**: by name (`OF1`, the surface does not resolve it), a one-arm nested match naming
  the other constructor (`OF2`, the surface asks every arm), positionally in the arm whose constructor it is not
  (`OF4`, `OF5`), through an alias (`OF6`), through a closure's capture (`OF7`); `OF3` reads `h.0` in the arm whose
  field it is (accepted as that local; the arms' types then differ).
* **A dependent field after a write to the data field it mentions**: the nested match on the same proof sees the
  written local but the proof field's local keeps the type it was bound at, which names the witness's unknown, not the
  place (`BM1`, `BM2` through a borrow, `BM3` through a call, `BM4` the field read as a place `h.1`, `BM5` ascribed at
  the written local). The read `h.1` outside any match (`RF3`) types the field at a FRESH unknown for the data field.
* **Two matches assumed equal**: sequential matches give different unknowns (`EQ1`, `trans` does not compose; `SQ`);
  nested matches on two proofs of one proposition (`EQ2`), or on an alias of the proof (`EQ3`), do not share locals
  (only a nested match on the SAME place does, D138, which `ProofFieldAttack.TwoW` pins accepted, soundly).
* **An arm's refinement kept by the next arm** (a split inside one arm of a match on a proof, the other arm checked
  after it): `FL1`, `FL2`, `FL3` (each arm is checked against the goal unrefined).
-/

open Ochr.Test

#guard_msgs (drop warning) in
ochr PMAtk {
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
  -- D157 (main, merged by lead60): a match on a proof of a non-subsingleton outside tail position needs a GIVEN type;
  -- `Q` infers none and is rejected ("annotate …"), the escaping witness's program gone
  reject def Q (h : ExZ) : Nat := (let q = match h { WZ(n, e) => e, }; Z)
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

namespace Ochr.Meaning.Steps.ProofMatchAtk

open Ochr

/-- The verdicts of the block, each rejection's message. -/
def verdicts : List (String × String) :=
  (Ochr.Test.runWith (some Prelude) "PMAtk" PMAtk {} (located := false)).rows.map fun r =>
    (r.name, match r.verdict with | .accepted => "accepted" | .rejected m _ => m | .undecided m => s!"undecided: {m}")

-- every verdict as expected: the declarations accepted, every attempt rejected, and `Q` rejected since D157
#guard (Ochr.Test.runWith (some Prelude) "PMAtk" PMAtk {} (located := false)).allAsExpected

/-- D45's message at a large elimination from `n`. -/
def d45 (n : String) : String :=
  s!"[D45] a match on a proof of {n} returns a non-proof, but {n} is not a subsingleton (it has 2 constructors): large elimination would tell apart proofs that proof irrelevance identifies"

/-- D157's message: a match on a proof of a non-subsingleton outside tail position with no given type. -/
def ann : String := "annotate a match on a proof outside tail position (let x : T = match p {…})"

-- each rejection's reason, pinned. Since D157 (main, merged by lead60) `Q`, `LE3` to `LE7`, `RF3`, `EQ1` and `SQ` stop at
-- "annotate" (their unannotated match outside tail position), and `OF3` at the comparison inside the match; main's battery
-- (`Examples/Propositions.lean`, `ProofMatchAttacks`) carries each annotated as its author would write it, rejected for
-- its own reason. No row became accepted. merge2 (D188): `LE4`'s proof match is at the tail of the outer block's arm,
-- in tail position of the block's body, so it is refused by D45 (large elimination) where D157 asked for an annotation.
#guard verdicts.filter (fun r => r.2 != "accepted") == [
  ("Q", ann),
  ("LE1", d45 "Or2"), ("LE2", d45 "Or2"), ("LE3", ann), ("LE4", d45 "Or2"), ("LE5", ann),
  ("LE6", ann), ("LE7", ann), ("LE8", d45 "Or2"), ("LE9", d45 "Or2"),
  ("LE10", "[D55] A is written where a type is expected, but its declared type is not a sort (it is a type only by computation)"),
  ("LE11", "[D45] a match on a proof of ExZ returns a non-proof, but ExZ is not a subsingleton (its constructor has a field that is not a proposition): large elimination would tell apart proofs that proof irrelevance identifies"),
  ("MM1", "[Match] on h : ⊤, with the constructors of FB"),
  ("MM2", "[Match] on h : Or2(⊤, ⊤), with the constructors of OB2"),
  ("MM3", "[Match] on h, whose type σ0 is not an inductive type"),
  ("MM4", "[Match] on h, whose type ⌈PF(σ0)⌉ is not an inductive type"),
  ("OF1", "unknown constant h.q"),
  ("OF2", "(surface) match on Or2: no arm for inl"),
  ("OF3", "an arm of the annotated match has type ⊤, but the annotation is False"),
  ("OF4", "h.1: Or2 has 2 constructors, and `.1` names a field of a type with exactly one (use match)"),
  ("OF5", "h.0: Or2 has 2 constructors, and `.0` names a field of a type with exactly one (use match)"),
  ("OF6", "h2.0: Or2 has 2 constructors, and `.0` names a field of a type with exactly one (use match)"),
  ("OF7", "κ.0: Or2 has 2 constructors, and `.0` names a field of a type with exactly one (use match)"),
  ("BM1", "[Match] on e, whose type Eq(Nat, σ0, 0) is not an inductive type"),
  ("BM2", "[Match] on e, whose type Eq(Nat, σ0, 0) is not an inductive type"),
  ("BM3", "[Match] on e, whose type Eq(Nat, σ0, 0) is not an inductive type"),
  ("BM4", "[Match] on k, whose type Eq(Nat, σ0, 0) is not an inductive type"),
  ("BM5", "the ascribed term has type Eq(Nat, σ0, 0), expected False"),
  ("RF3", ann),
  ("EQ1", ann),
  ("EQ2", "the ascribed term has type ⊤, expected Eq(Nat, σ0, σ1)"),
  ("EQ3", "the ascribed term has type ⊤, expected Eq(Nat, σ0, σ1)"),
  ("SQ", ann),
  ("FL1", "the body of _ has type ⊤, but the goal is Eq(Nat, ⌈IsZero(σ0)⌉, 1)"),
  ("FL2", "the body of _ has type ⊤, but the goal is Eq(Nat, ⌈IsZero(σ0)⌉, 1)"),
  ("FL3", "the body of _ has type ⊤, but the goal is Eq(Nat, ⌈IsZero(σ0)⌉, 1)")]

end Ochr.Meaning.Steps.ProofMatchAtk

/-! ## D229's residual has an instance: a DEPENDENT SUBSINGLETON (`DS3`)

D229 named as a residual "a match on a proof of a subsingleton whose constructor is dependent (all fields proofs, a later
field's type mentioning an earlier one)", with no known declaration. `DS3` is one, accepted: `q : Eq(True, p, p)` mentions
the proof field `p`. A match on it may return data (a subsingleton: large elimination is allowed), so the REFERENCE RUNS
the arm, as written (`Run.lean`'s `.matchInd`: `c? = some 0`), its fields read as places of `•`; the checker's typed run
binds BOTH fields as locals (`bindDataFields`: any field of a dependent constructor, D154's second disjunct). The two
runs hold different positions inside the arm (D302 (b)'s shape gap, back at dependent subsingletons). Not a fault of the
checker: `q`'s type is the same whatever proof `p` is, both runs read every field in an erased position (`•` at
`prop True`), and nothing false follows; but the step's induction hypothesis at the rewritten arm is not about the
reference's run of the written one.

CLOSED by main's D155 (merged into the proof line by mc2, 2026-11-30): at a dependent constructor all of whose fields are
proofs the arm binds nothing (`bindDataFields`' `depData`), so the typed check runs the arm as written; a field place
`d.q` is typed by `depFieldType` from the earlier fields read as `⋆` (`Eq(True, ⋆, ⋆)`). The guards below are flipped. -/

open Ochr.Test in
#guard_msgs (drop warning) in
ochr PMRes {
  inductive DS3 : Prop := MkDS3(p : True, q : Eq(True, p, p))
  def UseDS3 (d : DS3) : Nat := match d { MkDS3(p, q) => (let k : Eq(True, p, p) = q; S(Z)), }
  def UseDS4 (d : DS3) : True := match d { MkDS3(p, q) => q, }
}

namespace Ochr.Meaning.Steps.ProofMatchAtk

open Ochr

#guard (Ochr.Test.runWith (some Prelude) "PMRes" PMRes {} (located := false)).allAsExpected

/-- The checker's state at the entry of a body with one parameter (the frame: `self`'s slot, then the parameter). -/
def entryRes (nm : String) : Option MState :=
  let r := Ochr.Test.runWith (some Prelude) "PMRes" PMRes { recordStates := true } (located := true)
  match r.rows.find? (·.name == nm) with
  | some row => (row.trace.toList.filterMap fun e => match e with
      | .state _ _ _ st => if st.env.size == 2 && st.env[1]!.binds.size == 2 then some st else none
      | _ => none).head?
  | none => none

/-- The one arm of a body that is a match, as the surface resolves it. -/
def armRes (nm : String) : Term :=
  let p := Ochr.Test.libOf {} 2000000 PMRes ++ PMRes.decls
  match PMRes.decls.find? (·.name == nm) with
  | some d => match Ochr.Surface.resolveProgram p d with
    | .ok (.defn df) => match df.body with
      | .matchInd _ _ [(_, a)] => a
      | _ => .zero
    | _ => .zero
  | none => .zero

/-- What the typed check runs for the arm (`bindDataFields` at `DS3`'s constructor). -/
def boundRes (nm : String) : Option Term :=
  (entryRes nm).bind fun st => match st.inds.find? (·.name == "DS3") with
    | some d => match runMachine (Ochr.bindDataFields 1000 (.var 0) d [] 0 (armRes nm)) st 100000 with
      | (.ok t _, _, _) => some t
      | _ => none
    | none => none

-- `DS3`'s constructor is dependent; the binding `d` holds `⋆`
#guard (entryRes "UseDS4").any fun st => (st.inds.find? (·.name == "DS3")).any (·.dependent 0)
#guard (entryRes "UseDS4").any fun st => st.env[1]!.binds[1]!.val == .proof
-- the written arm reads the field place `d.q`
#guard match armRes "UseDS4" with | .place (.field g (.var 0)) => g.ty == "DS3" && g.name == "q" | _ => false
-- FLIPPED by main's D155 (a dependent constructor's fields are locals of the arm only when it has a data field): the
-- typed check's arm IS the arm as written at `DS3` (all fields proofs), no field bound; before D155 it was
-- `let p = ⋆; let q = ⋆; …`
#guard boundRes "UseDS4" == some (armRes "UseDS4")
#guard boundRes "UseDS3" == some (armRes "UseDS3")

end Ochr.Meaning.Steps.ProofMatchAtk
