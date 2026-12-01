import Ochr.Test
import Ochr.Meaning.Closure
import Ochr.Meaning.DecisionsInst

/-!
# The ELIMINATION of a lemma's meaning; the fault found and repaired (lead62, 2026-11-30; docs/31 D351, D352)

A lemma's type at sort `Prop` means `TyM.prop (piProp R ds [] Q)` (`piTyAt` at `0`). The step for a call of a lemma has
the head's membership (`GlobalsOk.mem`: `•` a member of that proposition, so `piProp` holds) and each argument's meaning a
MEMBER of its domain (`DomMembers`); it must conclude the codomain at the arguments: the ELIMINATION.

**The fault (FINDING, D351).** `piProp` used to range each parameter over its domain's LEVEL-1 CARRIER (`el1`, encoded by
`code1`). Wherever a domain's own level is higher (`Type₁`, a `.t2` code; a function type of sort `3`) that carrier is
EMPTY (`TyM.code1` at `.t2` is `ULift PEmpty`), so `piProp` held vacuously there although the domain has members (`Prop`
is a `Type₁`). The bound `LevelsBelow 2` admits `Type₁`, and the checker accepts `def U1 (f : Π(A : Type₁). False) :
False := f(Prop)` (block `ElimP`); the model read `Π(A : Type₁). False` as TRUE and so U1's type as FALSE: `•` was not a
member, `GlobalsOk.mem` false once `U1` is accepted. The old reading is kept below as `piPropLevel1`, with the
counterexample PROVED against it (`level1_U1_type_false`).

**The repair (RULING-62-PIPROP, D352).** A Π into a proposition means "at EVERY member of each domain, the body holds"
(`Pi.lean`: `piProp` is defined by that, `piProp_iff`; `piProp_iff_domMembers`). The elimination is then the definition
(`piProp_elim`, `piTyAt0_elim`: no assumption), and the acceptance tests below hold at `U1`, `K1`/`C1` (the elimination
applied at `C1`'s real arguments, a `Type₁` among them) and `Rf1`.

The domains of the tests (`dsK1`, …) are written as the reference reads the parameter types (`runT`'s `.pi`: `runBinds`;
`Type₁` runs to `.ty (TyM.univ 2)` by the `.sort` clause, a variable to its argument's meaning, read as a type by
`Sem.asTy`); the sort of each Π-type is the checker's decision, pinned below (`piSort_*`). That link is read off the
clauses, not derived.
-/

open Ochr.Test

#guard_msgs (drop warning) in
ochr ElimP {
  def U1 (f : Π(A : Type₁). False) : False := f(Prop)
  def U1b (f : Π(A : Type₁). False) : False := f(Type)
  def K1 (A : Type₁) (P : Prop) (h : P) : P := h
  def C1 (P : Prop) (h : P) : P := K1(Prop, P, h)
  def Rf (A : Type) (x : A) : Eq(A, x, x) := refl
  def CRf (n : Nat) : Eq(Nat, n, n) := Rf(Nat, n)
  def Rf1 (A : Type₁) (x : A) : Eq(A, x, x) := refl
  reject inductive Box := mkB(f : Π(n : Nat). Nat)
  def Ux (x : &Nat) (h : Eq(Nat, *x, Z)) : Eq(Nat, *x, Z) := h
  def Vx (n : Nat) (h : Eq(Nat, n, Z)) : Eq(Nat, n, Z) := let r = &n; Ux(r, h)
  def F3 (f : Π(A : Type₁). Nat) : Nat := f(Prop)
  def S0 : Prop := Π(A : Type₁). False
  reject def S0b : Type₁ := Π(A : Type₁). False
  reject def S3 : Type₁ := Π(A : Type₁). Nat
  def S2 : Type₁ := Π(A : Type). Nat
  def S2b : Type₁ := Π(P : Prop). Nat
  reject def S1 : Type := Π(P : Prop). Nat
  reject inductive Big : Type₁ := mkBig(x : Nat)
  reject def nT : Type₁ := Nat
  reject def pT : Type := Eq(Nat, Z, Z)
  inductive Bx1 (A : Type₁) := mkB1(x : Nat)
  reject inductive Wrap (A : Type₁) := mkW(x : A)
  reject inductive By := mkY(A : Type₁)
  def LT (n : Nat) : Nat := let T = (Type₁); n
  inductive BxT (A : Type) := MkBxT(n : Nat)
  reject def I1 (h : Eq(Type, Bx1(Prop), Bx1(Type))) : False := h
  reject def I1b (h : Eq(Type, Bx1(Prop), Bx1(Type))) : Eq(Type₁, Prop, Type) := h
  reject def I2 (h : Eq(Type, BxT(Nat), BxT(Unit))) : False := h
  reject def I3 (h : Eq(Type, BxT(Nat), BxT(Unit))) : Eq(Type, Nat, Unit) := h
  reject def I4 (h : Eq(Type, BxT(Nat), Nat)) : False := h
  reject def I5 (h : Eq(Type, Nat, Unit)) : False := h
  reject def I6 (h : Eq(Type₁, Prop, Type)) : False := h
}

namespace Ochr.Meaning.Steps.LemmaCallElim

open Ochr Ochr.Meaning Ochr.Meaning.Steps

/-- Each program's verdict, with the rejection's message. -/
def verdicts : List (String × String) :=
  (Ochr.Test.runWith (some Prelude) "ElimP" ElimP {} (located := false)).rows.map fun r =>
    (r.name, match r.verdict with | .accepted => "accepted" | .rejected m _ => m | .undecided m => s!"undecided: {m}")

-- ACCEPTED: the lemmas with a `Type₁` parameter and their calls (`U1`, `U1b`, `K1`, `C1`, `Rf1`), a function into data
-- with a `Type₁` domain (`F3`), a data type with a `Type₁` parameter that heads no field (`Bx1`), a value of type `Type₂`
-- (`LT`). REFUSED (the sweep's pins, docs/31 D352): a data type with a function field (D36), any inductive above `Type`
-- (`Big`), a field at a `Type₁` parameter (D140) or at a universe (`By`); no cumulativity (`nT`, `pT`); and the sorts of
-- Π-types the checker reports: `Π(A : Type₁). False : Prop`, `Π(A : Type₁). Nat : Type₂`, `Π(P : Prop). Nat : Type₁`
#guard verdicts.filter (fun r => r.2 != "accepted") == [
  ("Box", "field f of mkB : Π(n : Nat). Nat: fields are first-order data (inductive types, Nat, Unit, ×, earlier type functions) or parameters, D36"),
  ("S0b", "the body of S0b has type Prop, but the goal is Type₁"),
  ("S3", "the body of S3 has type Type₂, but the goal is Type₁"),
  ("S1", "the body of S1 has type Type₁, but the goal is Type"),
  ("Big", "(surface) Big: an inductive type is in Prop or Type"),
  ("nT", "the body of nT has type Type, but the goal is Type₁"),
  ("pT", "the body of pT has type Prop, but the goal is Type"),
  ("Wrap", "[D140] field x of mkW: its type is the parameter A, declared at Type₁: a parameter heading a field's type is written Prop or Type"),
  ("By", "field A of mkY: its type must be in Prop or Type"),
  ("I1", "the body of I1 has type Eq(Type, Bx1(Prop), Bx1(Type)), but the goal is False"),
  ("I1b", "the body of I1b has type Eq(Type, Bx1(Prop), Bx1(Type)), but the goal is Eq(Type₁, Prop, Type)"),
  ("I2", "the body of I2 has type Eq(Type, BxT(Nat), BxT(Unit)), but the goal is False"),
  ("I3", "the body of I3 has type Eq(Type, BxT(Nat), BxT(Unit)), but the goal is Eq(Type, Nat, Unit)"),
  ("I4", "the body of I4 has type Eq(Type, BxT(Nat), Nat), but the goal is False"),
  ("I5", "the body of I5 has type Eq(Type, Nat, Unit), but the goal is False"),
  ("I6", "the body of I6 has type Eq(Type₁, Prop, Type), but the goal is False")]

-- `I1`–`I6` (the orchestrator's probe): the checker neither refutes nor decomposes an equation between types (no
-- injectivity, no disjointness of type formers in `Eq`). The model's identification of types that differ only in a
-- parameter above `Type` (`Bx1(Prop)` and `Bx1(Type)`: the record keeps no such parameter) is sound exactly while these
-- stay rejected.
#guard verdicts.length == 32

/-! ## The sorts the model's coding assumes, pinned at the decision the reference reads (`K.D.piSort`)

A Π into data is coded at its sort's level (`piTyAt l`: the telescope at `lvl (l - 1)`), whose codes for its domains are
their own only if the sort is at least each domain's level; at sort `0` (`piProp`) no level is read. The checker's decision
(`Decide.sortOf` on the Π-term, `DecisionsInst.piSort`) at the shapes in question: -/

namespace DecisionPins
variable (st : MState)

/-- U1's parameter type `Π(A : Type₁). Eq(Nat, 0, 1)` (a false codomain): a proposition, sort `0`. -/
theorem piSort_type1_prop :
    (checkerDecisions st 10).piSort [] (.pi [⟨"A"⟩] [.sort 2] (.eq .nat .zero (.succ .zero))) = 0 := rfl

/-- U1's type `Π(f : Π(A : Type₁). Eq(Nat, 0, 1)). Eq(Nat, 0, 1)`: sort `0`. -/
theorem piSort_U1 :
    (checkerDecisions st 10).piSort [] (.pi [⟨"f"⟩] [.pi [⟨"A"⟩] [.sort 2] (.eq .nat .zero (.succ .zero))]
      (.eq .nat .zero (.succ .zero))) = 0 := rfl

/-- `Π(A : Type₁). Nat`: sort `3` (`Type₂`), so it is coded at level 2, where `Type₁`'s code is its own. -/
theorem piSort_type1_data : (checkerDecisions st 10).piSort [] (.pi [⟨"A"⟩] [.sort 2] .nat) = 3 := rfl

/-- `Π(f : Π(A : Type₁). Nat). Nat`: sort `3`. -/
theorem piSort_type1_nested :
    (checkerDecisions st 10).piSort [] (.pi [⟨"f"⟩] [.pi [⟨"A"⟩] [.sort 2] .nat] .nat) = 3 := rfl

/-- `Π(A : Type₁). Type₁`: sort `3`. -/
theorem piSort_type1_type1 : (checkerDecisions st 10).piSort [] (.pi [⟨"A"⟩] [.sort 2] (.sort 2)) = 3 := rfl

/-- `Π(A : Type). Nat` and `Π(P : Prop). Nat`: sort `2`. -/
theorem piSort_type_data : (checkerDecisions st 10).piSort [] (.pi [⟨"A"⟩] [.sort 1] .nat) = 2 := rfl
theorem piSort_prop_data : (checkerDecisions st 10).piSort [] (.pi [⟨"P"⟩] [.sort 0] .nat) = 2 := rfl

end DecisionPins

/-- At sort `3`, `Type₁` is coded by its own code (`TyM.code2` of a `.t2` code is itself). -/
theorem type1_own_code_lvl2 (R : DataRead) : (lvl2 R).codeOf (TyM.univ 2) = ⟨_, Code2.univ2⟩ := rfl

/-! ## The elimination (MODEL; PROVED, no assumption) -/

section
variable (R : DataRead)

/-- **The elimination in the form the step uses**: at the head's type (`piTyAt` at sort `0`, a data codomain), true, and
arguments each a member of its domain at the earlier ones, the codomain at the arguments is true. -/
theorem piTyAt0_elim (ds : List PiDom) (out : PiCod) (hdata : out.isRef = false) (args : List Sem)
    (hT : (piTyAt R 0 ds out).true) (hm : DomMembers R ds args) : (out.cod args).true := by
  have := (piProp_iff_domMembers R (fun acc => if out.isRef then False else (out.cod acc).true) ds).mp hT args hm
  simpa [hdata] using this

/-- The same from the head's MEMBERSHIP (`GlobalsOk.mem`: `•` a member of the head's type). -/
theorem piTyAt0_elim_mem (ds : List PiDom) (out : PiCod) (hdata : out.isRef = false) (args : List Sem) (v : Sem)
    (hT : v ∈ₛ[R] piTyAt R 0 ds out) (hm : DomMembers R ds args) : (out.cod args).true := by
  obtain ⟨⟨h⟩, -⟩ := hT
  exact piTyAt0_elim R ds out hdata args h hm

/-- The introduction in the same form: a Π into a proposition (a data codomain) is true when its codomain is true at
every tuple of member arguments. -/
theorem piTyAt0_true_of (ds : List PiDom) (out : PiCod) (hdata : out.isRef = false)
    (h : ∀ args, DomMembers R ds args → (out.cod args).true) : (piTyAt R 0 ds out).true :=
  (piProp_iff_domMembers R (fun acc => if out.isRef then False else (out.cod acc).true) ds).mpr fun args hm => by
    simpa [hdata] using h args hm

/-- `Prop` is a member of `Type₁`. -/
theorem prop_mem_type1 : Sem.ty (TyM.univ 0) ∈ₛ[R] TyM.univ 2 := ⟨⟨_, ⟨Code1.univ0, rfl⟩⟩, rfl⟩

/-- A proposition is a member of `Prop`. -/
theorem prop_mem_prop (Q : Prop) : Sem.ty (TyM.prop Q) ∈ₛ[R] TyM.univ 0 := ⟨⟨Q⟩, rfl⟩

/-- `•` is a member of a true proposition. -/
theorem proof_mem_true {Q : Prop} (hq : Q) : Sem.proof ∈ₛ[R] TyM.prop Q := ⟨⟨hq⟩, rfl⟩

/-- A member of `Prop` is a proposition's type value. -/
theorem mem_univ0 {s : Sem} (h : s ∈ₛ[R] TyM.univ 0) : ∃ Q : Prop, s = Sem.ty (TyM.prop Q) := by
  obtain ⟨⟨Q⟩, rfl⟩ := h; exact ⟨Q, rfl⟩

/-- A member of a proposition is a proof of it. -/
theorem mem_prop {s : Sem} {Q : Prop} (h : s ∈ₛ[R] TyM.prop Q) : Q := by
  obtain ⟨⟨q⟩, -⟩ := h; exact q

/-- Three member arguments are a list of three. -/
theorem domMembers_three {ds : List PiDom} {args : List Sem} (hl : ds.length = 3) (hm : DomMembers R ds args) :
    ∃ a b c, args = [a, b, c] := by
  match args, hm.1.trans hl with
  | [a, b, c], _ => exact ⟨a, b, c, rfl⟩

end

/-! ## Acceptance tests at `U1`, `K1`/`C1`, `Rf1` (MODEL; PROVED): the type true, the token a member -/

section
variable (R : DataRead)

/-- A parameter at `Type₁`. -/
noncomputable def dT1 : PiDom := ⟨false, fun _ => TyM.univ 2⟩

/-- The codomain `False`. -/
def outFalse : PiCod := ⟨false, fun _ => TyM.prop False⟩

/-- U1's parameter, at `Π(A : Type₁). False`. -/
noncomputable def dF : PiDom := ⟨false, fun _ => piTyAt R 0 [dT1] outFalse⟩

/-- **`Π(A : Type₁). False` means a FALSE proposition** (`Prop` is a member of `Type₁`). -/
theorem allType1False_false : ¬ (piTyAt R 0 [dT1] outFalse).true := fun h =>
  piTyAt0_elim R [dT1] outFalse rfl [.ty (TyM.univ 0)] h ⟨rfl, fun i a d ha hd => by
    cases i with
    | zero =>
      simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hd
      subst ha; subst hd; exact prop_mem_type1 R
    | succ i => simp at ha⟩

/-- **U1's type means a TRUE proposition**, ... -/
theorem U1_type_true : (piTyAt R 0 [dF R] outFalse).true := by
  refine piTyAt0_true_of R [dF R] outFalse rfl fun args hm => ?_
  match args, hm with
  | [f], hm =>
    have hf : f ∈ₛ[R] piTyAt R 0 [dT1] outFalse := hm.2 0 f (dF R) rfl rfl
    exact absurd (mem_prop R hf) (allType1False_false R)

/-- ... and `•` is a member of it (what `GlobalsOk.mem` asks of `U1` once it is accepted). -/
theorem U1_member : Sem.proof ∈ₛ[R] piTyAt R 0 [dF R] outFalse := proof_mem_true R (U1_type_true R)

/-- K1's parameters `(A : Type₁) (P : Prop) (h : P)`, as the reference reads them. -/
noncomputable def dsK1 : List PiDom :=
  [⟨false, fun _ => TyM.univ 2⟩, ⟨false, fun _ => TyM.univ 0⟩, ⟨false, fun acc => (acc.getD 1 .err).asTy⟩]

/-- K1's codomain `P`. -/
def outK1 : PiCod := ⟨false, fun acc => (acc.getD 1 .err).asTy⟩

/-- **K1's type means a TRUE proposition**, so `•` is a member. -/
theorem K1_type_true : (piTyAt R 0 dsK1 outK1).true := by
  refine piTyAt0_true_of R dsK1 outK1 rfl fun args hm => ?_
  obtain ⟨a, P, h, rfl⟩ := domMembers_three R rfl hm
  obtain ⟨Q, rfl⟩ := mem_univ0 R (show P ∈ₛ[R] TyM.univ 0 by simpa [dsK1] using hm.2 1 P _ rfl rfl)
  have hh : h ∈ₛ[R] TyM.prop Q := by simpa [dsK1, Sem.asTy] using hm.2 2 h _ rfl rfl
  exact mem_prop R hh

theorem K1_member : Sem.proof ∈ₛ[R] piTyAt R 0 dsK1 outK1 := proof_mem_true R (K1_type_true R)

/-- **C1's call `K1(Prop, P, h)`, the elimination at its real arguments**: at an assignment where `P` means a
proposition `Q` and `h` means `•`, a member of it, K1's membership (`GlobalsOk.mem`) gives the codomain `P` true there.
The `Type₁` argument `Prop` is the one the old reading could not reach. -/
theorem C1_call_true (Q : Prop) (hq : Sem.proof ∈ₛ[R] TyM.prop Q) (v : Sem) (hK : v ∈ₛ[R] piTyAt R 0 dsK1 outK1) :
    (outK1.cod [.ty (TyM.univ 0), .ty (TyM.prop Q), .proof]).true :=
  piTyAt0_elim_mem R dsK1 outK1 rfl _ v hK ⟨rfl, fun i a d ha hd => by
    match i, ha, hd with
    | 0, ha, hd =>
      simp only [dsK1, List.getElem?_cons_zero, Option.some.injEq] at ha hd; subst ha; subst hd; exact prop_mem_type1 R
    | 1, ha, hd =>
      simp only [dsK1, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ha hd
      subst ha; subst hd; exact prop_mem_prop R Q
    | 2, ha, hd =>
      simp only [dsK1, List.getElem?_cons_succ, List.getElem?_cons_zero, Option.some.injEq] at ha hd
      subst ha; subst hd; simpa [Sem.asTy] using hq
    | n + 3, ha, _ => simp at ha⟩

/-- Rf1's parameters `(A : Type₁) (x : A)` and codomain `Eq(A, x, x)` (`runT`'s `.eq`: `prop (va = vb)`). -/
noncomputable def dsRf1 : List PiDom := [⟨false, fun _ => TyM.univ 2⟩, ⟨false, fun acc => (acc.getD 0 .err).asTy⟩]
def outRf1 : PiCod := ⟨false, fun acc => TyM.prop (acc.getD 1 .err = acc.getD 1 .err)⟩

/-- **Rf1's type means a TRUE proposition**, so `•` is a member. -/
theorem Rf1_type_true : (piTyAt R 0 dsRf1 outRf1).true :=
  piTyAt0_true_of R dsRf1 outRf1 rfl fun _ _ => rfl

theorem Rf1_member : Sem.proof ∈ₛ[R] piTyAt R 0 dsRf1 outRf1 := proof_mem_true R (Rf1_type_true R)

end

/-! ## The old reading, kept as the record of the fault (FINDING, D351; PROVED against it) -/

section
variable (R : DataRead)

/-- `piProp` as it was: each parameter over its domain's LEVEL-1 carrier. -/
def piPropLevel1 : List PiDom → List Sem → (List Sem → Prop) → Prop
  | [], acc, P => P acc
  | p :: ps, acc, P => ∀ a : (p.dom acc).el1, piPropLevel1 ps (acc ++ [(p.dom acc).code1.2.enc R a]) P

/-- The old reading of `Π(A : Type₁). False`: TRUE (`Type₁`'s level-1 carrier is empty). -/
theorem level1_allType1False_true : piPropLevel1 R [dT1] [] fun _ => False := by
  intro a
  cases a with
  | up x => cases x

/-- The old reading of U1's type: FALSE, although `U1` is accepted. -/
theorem level1_U1_type_false :
    ¬ piPropLevel1 R [⟨false, fun _ => TyM.prop (piPropLevel1 R [dT1] [] fun _ => False)⟩] [] fun _ => False :=
  fun h => h ⟨⟨level1_allType1False_true R⟩⟩

end

end Ochr.Meaning.Steps.LemmaCallElim
