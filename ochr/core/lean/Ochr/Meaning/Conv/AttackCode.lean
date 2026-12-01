import Ochr.Meaning.Conv.Probe

/-!
# Attacks at values that hold code, before N3 for code is stated (conv3, 2026-12-01; the brief's task 3)

Verdicts and reasons asserted by the build. Each pair is one the checker might identify while their meanings
differ; each is written as a FALSE equation (`reject def`, must be rejected) or as a TRUE one (accepted, or rejected
and marked as an incompleteness). Result: NO false equation is accepted, and so no definition of an empty type
follows. Every acceptance is true in the model.

- (A) READINGS: closures with the same code whose captures are recorded at `Nat` and at `TN(Z)` (= `Nat`): accepted,
  true (`RB`). The same at `Unit` against `TF(Z)` (= `Unit`) is rejected: the `Unit` capture is the value `()` and
  the `TF(Z)` one an unknown, which conversion does not identify (`RA`; incompleteness). The copy-against-move
  difference (`TwiceH`) is docs/18's and is caught at typing.
- (B) SEALED PROGRAMS whose embedded values convert only after a refinement: a stuck call kept from before a match
  converts with the same call written in the arm where the scrutinee is refined (`SB`, true). In the other arm it
  does not (`SBf`, false, rejected).
- (C) A STUCK MATCH before and after its scrutinee is refined in place: re-read in each arm (`MC`, true; `MCf`,
  false, rejected). A closure capturing it is refined with it (`MCc`, false, rejected; the message shows the capture
  refined to `0`).
- (D) FUNCTION TYPES whose later parameter types read a borrow parameter: a write in one parameter's type does not
  reach the next (`DT`, a type identified only if it did: rejected). `DT2` (true) is accepted. `DT3` (false) is
  rejected. `DT4` (two symmetric equations; true, since equal propositions) is rejected: an incompleteness.
- (E) η and globals: a closure against the global with the same body (`EG`), and a global against its η-expansion
  (`EE`): accepted, true. Two different bodies (`EF`): rejected. A closure against its OWN η-expansion (`EtaL`):
  rejected, because captures of different length are never identified (an incompleteness).
- (F) A CAPTURED PLACE WRITTEN after the closure was formed: closures capture no borrows (`WF`, rejected at typing).
  A local captured by copy and then written keeps the value it had (`WF2`, false, rejected). The true equation
  (`WF3`) is rejected because the captures differ: an incompleteness.
- (G) ARGUMENTS THE GENERIC CALL CANNOT REACH:
  - functions on an EMPTY domain that differ in their result: a false proposition `GP`, an empty type `GV`. Both
    are true and rejected (incompleteness: the generic argument is `⋆` or an unknown, not "no argument").
  - a FUNCTION argument called once more for its result only: `GG`, accepted, true (a function with no borrow
    parameter has no effect).
  - a function argument called once more through a BORROW: `FHE`, false, rejected.
- (H) BODIES THAT BORROW FROM THEIR PARAMETER: `x` against `&*x` (`BXR`, true, accepted); the first against the
  second borrow parameter (`BXY`) and the first against the second field (`BAB`): false, rejected.
- (I) THE FIRST SIDE'S RUN REFINING A CAPTURE IN PLACE (the orchestrator's addition). Two closures over the same
  unknown of a one-constructor type, the first reading its field. Its generic run η-refines the unknown, and the
  second side's run follows. True equations are rejected (`EtaC`, `EtaD`: incompletenesses; the refinement only
  makes the first observation more defined). False ones are rejected (`EtaF`, `EtaG`). An η record is a path
  condition true at every assignment (every member of a one-constructor type is its constructor's tree), and a
  generalisation record is pinned by exact equality of text. So neither can make the second side's captures MEAN
  anything else; they can only make the comparison fail.
-/

open Ochr Ochr.Test Ochr.Meaning.Conv

ochr ConvAtkCode3 uses Nats, Fixtures {
  inductive Box := MkBox(x : Nat)
  inductive Void : Type
  inductive P2 := MkP(a : Nat, b : Nat)
  def TF (n : Nat) : Type := match n { Z => Unit, S(m) => Nat, }
  def TN (n : Nat) : Type := match n { Z => Nat, S(m) => Unit }
  def G (k : Nat) : Nat := S(k)
  -- (A)
  reject def RA (u : Unit) (v : TF(Z)) : Eq(Π(k : Nat). Unit, λ(k : Nat) : Unit => (let a = u; ()), λ(k : Nat) : Unit => (let a = v; ())) := refl
  def RB (x : Nat) : Unit := (let x2 = clone(x); let y : TN(Z) = clone(x); let e : Eq(Π(k : Nat). Nat, λ(k : Nat) : Nat => clone(x2), λ(k : Nat) : Nat => clone(y)) = refl; ())
  -- (B)
  def SB (n : Nat) (g : Π(m : Nat). Nat) : Nat := (let a = g(clone(n)); match n { Z => (let e : Eq(Nat, a, g(Z)) = refl; Z), S(k) => Z })
  reject def SBf (n : Nat) (g : Π(m : Nat). Nat) : Nat := (let a = g(clone(n)); match n { Z => Z, S(k) => (let e : Eq(Nat, a, g(Z)) = refl; Z) })
  -- (C)
  def MC (n : Nat) : Nat := (let a = match n { Z => Z, S(k) => S(Z) }; match n { Z => (let e : Eq(Nat, a, Z) = refl; Z), S(k) => (let e : Eq(Nat, a, S(Z)) = refl; Z) })
  reject def MCf (n : Nat) : Nat := (let a = match n { Z => Z, S(k) => S(Z) }; match n { Z => (let e : Eq(Nat, a, S(Z)) = refl; Z), S(k) => Z })
  reject def MCc (n : Nat) : Nat := (let a = match n { Z => Z, S(k) => S(Z) }; let c = (λ(k : Nat) : Nat => clone(a)); match n { Z => (let e : Eq(Π(k : Nat). Nat, c, λ(k : Nat) : Nat => S(Z)) = refl; Z), S(k) => Z })
  -- (D)
  reject def DT : Eq(Type, Π(x : &Nat) (e : Eq(Nat, (*x := Z; clone(*x)), Z)) (f : Eq(Nat, clone(*x), Z)). Unit, Π(x : &Nat) (e : True) (f : True). Unit) := refl
  def DT2 : Eq(Type, Π(x : &Nat) (e : Eq(Nat, clone(*x), clone(*x))). Unit, Π(x : &Nat) (e : True). Unit) := refl
  reject def DT3 : Eq(Type, Π(x : &Nat) (f : Eq(Nat, clone(*x), Z)). Unit, Π(x : &Nat) (f : True). Unit) := refl
  reject def DT4 : Eq(Type, Π(x : &Nat) (y : Nat) (f : Eq(Nat, clone(*x), clone(y))). Unit, Π(x : &Nat) (y : Nat) (f : Eq(Nat, clone(y), clone(*x))). Unit) := refl
  -- (E)
  def EG : Eq(Π(k : Nat). Nat, λ(k : Nat) : Nat => S(k), G) := refl
  def EE : Eq(Π(k : Nat). Nat, G, λ(j : Nat) : Nat => G(j)) := refl
  reject def EF : Eq(Π(k : Nat). Nat, λ(k : Nat) : Nat => S(k), λ(k : Nat) : Nat => k) := refl
  reject def EtaL : Unit := (let c = (λ(k : Nat) : Nat => S(k)); let e : Eq(Π(k : Nat). Nat, c, λ(j : Nat) : Nat => c(j)) = refl; ())
  -- (F)
  reject def WF (x : &Nat) : Unit := (*x := Z; let c = (λ(k : Nat) : Nat => clone(*x)); *x := S(Z); let e : Eq(Π(k : Nat). Nat, c, λ(k : Nat) : Nat => Z) = refl; ())
  reject def WF2 (n : Nat) : Unit := (let m = Z; let c = (λ(k : Nat) : Nat => clone(m)); m := S(Z); let e : Eq(Π(k : Nat). Nat, c, λ(k : Nat) : Nat => clone(m)) = refl; ())
  reject def WF3 (n : Nat) : Unit := (let m = Z; let c = (λ(k : Nat) : Nat => clone(m)); m := S(Z); let e : Eq(Π(k : Nat). Nat, c, λ(k : Nat) : Nat => Z) = refl; ())
  -- (G)
  def FP1 (h : Eq(Nat, Z, S(Z))) : Nat := Z
  def FP2 (h : Eq(Nat, Z, S(Z))) : Nat := S(Z)
  reject def GP : Eq(Π(h : Eq(Nat, Z, S(Z))). Nat, FP1, FP2) := refl
  def FV1 (v : Void) : Nat := Z
  def FV2 (v : Void) : Nat := match v {}
  reject def GV : Eq(Π(v : Void). Nat, FV1, FV2) := refl
  def FG1 (g : Π(m : Nat). Nat) : Nat := (let a = g(Z); g(S(Z)))
  def FG2 (g : Π(m : Nat). Nat) : Nat := g(S(Z))
  def GG : Eq(Π(g : Π(m : Nat). Nat). Nat, FG1, FG2) := refl
  def FH1 (g : Π(x : &Nat). Unit) (y : &Nat) : Unit := (g(&*y); g(&*y); ())
  def FH2 (g : Π(x : &Nat). Unit) (y : &Nat) : Unit := (g(&*y); ())
  reject def FHE : Eq(Π(g : Π(x : &Nat). Unit) (y : &Nat). Unit, FH1, FH2) := refl
  -- (H)
  def BX1 (x : &Nat) : &Nat := x
  def BY1 (x : &Nat) : &Nat := &*x
  def BXR : Eq(Π(x : &Nat). &Nat, BX1, BY1) := refl
  def BX (x : &Nat) (y : &Nat) : &Nat := x
  def BY (x : &Nat) (y : &Nat) : &Nat := y
  reject def BXY : Eq(Π(x : &Nat) (y : &Nat). &Nat, BX, BY) := refl
  def BA (p : &P2) : &Nat := &(*p).0
  def BB (p : &P2) : &Nat := &(*p).1
  reject def BAB : Eq(Π(p : &P2). &Nat, BA, BB) := refl
  -- (I)
  reject def EtaC (b : Box) : Unit := (let b1 = clone(b); let b2 = clone(b); let c1 = (λ(k : Nat) : Box => (let y = clone(b1.0); clone(b1))); let c2 = (λ(k : Nat) : Box => clone(b2)); let e : Eq(Π(k : Nat). Box, c1, c2) = refl; ())
  reject def EtaD (b : Box) : Unit := (let b1 = clone(b); let b2 = clone(b); let c1 = (λ(k : Nat) : Box => (let y = clone(b1.0); clone(b1))); let c4 = (λ(k : Nat) : Box => MkBox(clone(b2.0))); let e : Eq(Π(k : Nat). Box, c1, c4) = refl; ())
  reject def EtaF (b : Box) : Unit := (let b1 = clone(b); let b2 = clone(b); let c1 = (λ(k : Nat) : Box => (let y = clone(b1.0); clone(b1))); let c3 = (λ(k : Nat) : Box => MkBox(S(clone(b2.0)))); let e : Eq(Π(k : Nat). Box, c1, c3) = refl; ())
  reject def EtaG (b : Box) : Unit := (let b1 = clone(b); let b2 = clone(b); let c1 = (λ(k : Nat) : Box => (let y = clone(b1.0); MkBox(Z))); let c2 = (λ(k : Nat) : Box => clone(b2)); let e : Eq(Π(k : Nat). Box, c1, c2) = refl; ())
}

#guard (run "ConvAtkCode3" ConvAtkCode3).rejectedWith [
  ("MCc", "the ascribed term has type ⊤, expected Eq(Π(k : Nat). Nat, fix _ (k : Nat) : Nat := clone(κ1) where κ1 = 0, fix _ (k : Nat) : Nat := 1)"),
  ("WF", "a closure or Π-type captures the borrow x (closures capture no borrows, RULES §1)"),
  ("WF2", "the ascribed term has type ⊤, expected Eq(Π(k : Nat). Nat, fix _ (k : Nat) : Nat := clone(κ1) where κ1 = 0, fix _ (k : Nat) : Nat := clone(κ1) where κ1 = 1)"),
  ("SBf", "the ascribed term has type ⊤, expected Eq(Nat, ⌈σ2(S(σ3))⌉, ⌈σ2(0)⌉)"),
  ("FHE", "the body of FHE has type ⊤, but the goal is Eq(Π(g : Π(x : &Nat). Unit) (y : &Nat). Unit, FH1, FH2)"),
  ("BXY", "the body of BXY has type ⊤, but the goal is Eq(Π(x : &Nat) (y : &Nat). &Nat, BX, BY)"),
  ("BAB", "the body of BAB has type ⊤, but the goal is Eq(Π(p : &P2). &Nat, BA, BB)")]
