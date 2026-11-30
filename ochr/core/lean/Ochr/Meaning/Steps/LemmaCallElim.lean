import Ochr.Test
import Ochr.Meaning.Closure

/-!
# The ELIMINATION of a lemma's meaning, and where it fails (lead62, 2026-11-30; docs/31 D351)

A lemma's type at sort `Prop` means `TyM.prop (piProp R ds [] Q)` (`piTyAt` at `0`), and `piProp` (`Pi.lean`) ranges each
parameter over its domain's LEVEL-1 carrier (`(p.dom acc).el1`, the argument its encoding `code1.2.enc`). The step for a
call of a lemma has the head's membership (`GlobalsOk.mem`: `•` a member of that proposition, so `piProp` holds) and each
argument's meaning a MEMBER of its domain (`DomMembers`); it must conclude the codomain at the arguments. That is the
elimination: a member of a domain must be an encoding of a carrier element.

* **Where it holds** (`piProp_elim`, PROVED, assuming only that each domain at the arguments is a level-0 or level-1
  code, `LevelFit 2`): membership at such a code IS being an encoding of a level-1 carrier element (`mem_enc1`: at a
  `.t0` code the level-1 carrier is the lifted carrier, at `.t1` the carrier itself), and decoding then encoding gives the
  member back, so the elimination picks, at each parameter, the decoding of the argument; a later domain is then read at
  the arguments' meanings themselves (a dependent telescope needs nothing more). This covers every kind of parameter but
  one: data, `Nat`, a proposition (a proof argument), a function at sort `0`, `1` or `2` (`Π(x : Nat). Nat` is a `.t0`
  code, `Π(x : Nat). Prop` a `.t1` one), a borrow parameter (its domain is the CONTENT type), `Type` and `Prop`
  (`univ 1`, `univ 0`: `.t1` codes; `Rf (A : Type) (x : A) : Eq(A, x, x)` is in reach).
* **Where it FAILS** (FINDING, MODEL; PROVED below): a domain that is a LEVEL-2 code (`.t2`): `Type₁` itself (`univ 2`),
  and a function type of sort `3` (`Π(A : Type₁). Type₁`). Its level-1 carrier is EMPTY (`TyM.code1` at `.t2` is
  `ULift PEmpty`), so `piProp` quantifies over nothing there and holds vacuously, while such a domain HAS members (`Prop`
  is a member of `Type₁`). The bound `LevelsBelow 2` admits it (`Type₁` is `sort 2`), and the checker accepts lemmas with
  such a parameter (block `ElimP` below). Worse than a gap in the elimination: in a negative position it makes the model
  read an ACCEPTED lemma's type as FALSE. `def U1 (f : Π(A : Type₁). False) : False := f(Prop)` is accepted; the model
  reads `Π(A : Type₁). False` as a TRUE proposition (`allType1False_true`), so U1's type `Π(f : …). False` means the
  FALSE one (`U1_type_false`) and `•` is not a member of it (`U1_not_member`): `GlobalsOk.mem` cannot hold after `U1` is
  accepted, and the call `f(Prop)` in its body (whose checker type is `False`) has no true meaning to be given.
* **The repair** (proposed, NOT made: the orchestrator's ruling first): range `piProp` over the LEVEL-2 carrier
  (`(p.dom acc).el2`, `code2.2.enc`), the carrier at which every code the model has is its own (`TyM.code2`: `.t0` and
  `.t1` codes lifted, `.t2` itself). Membership is then encoding at EVERY domain (`mem_enc2`, no assumption), the
  elimination holds with no assumption (`piProp2_elim`), the introduction keeps its form (`piProp2_of`), and at `U1` the
  model reads `Π(A : Type₁). False` as false and U1's type as true (`allType1False_false2`, `U1_type_true2`). In Lean it is
  a `∀` over a `Type 2` carrier inside a `Prop`, which impredicativity allows; `piProp` is used in four places
  (`Closure.lean`'s `piProp_of` and `closure_mem_prop'`, `FrameLocal/Agree.lean`'s `piProp_congr`, `TopLHlinks.lean`).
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
}

namespace Ochr.Meaning.Steps.LemmaCallElim

open Ochr Ochr.Meaning Ochr.Meaning.Steps

/-- Each program's verdict, with the rejection's message. -/
def verdicts : List (String × String) :=
  (Ochr.Test.runWith (some Prelude) "ElimP" ElimP {} (located := false)).rows.map fun r =>
    (r.name, match r.verdict with | .accepted => "accepted" | .rejected m _ => m | .undecided m => s!"undecided: {m}")

-- the lemmas with a `Type₁` parameter and their calls are ACCEPTED; a data type with a function field is refused (D36),
-- so no data domain holds a function
#guard verdicts == [("U1", "accepted"), ("U1b", "accepted"), ("K1", "accepted"), ("C1", "accepted"),
  ("Rf", "accepted"), ("CRf", "accepted"), ("Rf1", "accepted"),
  ("Box", "field f of mkB : Π(n : Nat). Nat: fields are first-order data (inductive types, Nat, Unit, ×, earlier type functions) or parameters, D36"),
  ("Ux", "accepted"), ("Vx", "accepted")]

/-! ## The elimination at level-0 and level-1 domains (MODEL; PROVED) -/

section
variable (R : DataRead)

/-- At a level-0 or level-1 code, a member IS the encoding of an element of the level-1 carrier. -/
theorem mem_enc1 (T : TyM) (s : Sem) (hT : LevelFit 2 T) (hs : s ∈ₛ[R] T) :
    ∃ a : T.el1, T.code1.2.enc R a = s := by
  cases T with
  | t0 A c => obtain ⟨a, ha⟩ := hs; exact ⟨⟨a⟩, ha⟩
  | t1 A c => exact hs
  | t2 A c => exact absurd hT (by simp [LevelFit])

/-- **The elimination** (MODEL; PROVED, assuming only that each domain at the arguments is a level-0 or level-1 code):
a Π into a proposition, applied to arguments each a member of its domain at the earlier ones, gives its body at them. -/
theorem piProp_elim (Q : List Sem → Prop) :
    ∀ (ds : List PiDom) (acc rest : List Sem), piProp R ds acc Q → DomMembersFrom (lvl1 R) ds acc rest →
      (∀ (i : Nat) (d : PiDom), ds[i]? = some d → LevelFit 2 (d.dom (acc ++ rest.take i))) → Q (acc ++ rest)
  | [], acc, rest, h, hm, _ => by
    have : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hm.1)
    subst this; simpa [piProp] using h
  | p :: ps, acc, [], _, hm, _ => by simp [DomMembersFrom] at hm
  | p :: ps, acc, x :: rest, h, hm, hfit => by
    have hx : x ∈ₛ[R] p.dom acc := by simpa using hm.2 0 x p rfl rfl
    obtain ⟨a, ha⟩ := mem_enc1 R (p.dom acc) x (by simpa using hfit 0 p rfl) hx
    have h' := h a
    rw [ha] at h'
    have := piProp_elim Q ps (acc ++ [x]) rest h'
      ⟨by simpa using hm.1, fun i a' d ha' hd => by simpa [List.take_succ_cons] using hm.2 (i + 1) a' d ha' hd⟩
      (fun i d hd => by simpa [List.take_succ_cons] using hfit (i + 1) d hd)
    simpa using this

/-- The elimination in the form the step uses: at the head's type (`piTyAt` at sort `0`, a data codomain) and
arguments given by `DomMembers`, the codomain at the arguments is true. -/
theorem piTyAt0_elim (ds : List PiDom) (out : PiCod) (hdata : out.isRef = false) (args : List Sem)
    (hT : (piTyAt R 0 ds out).true) (hm : DomMembers R ds args)
    (hfit : ∀ (i : Nat) (d : PiDom), ds[i]? = some d → LevelFit 2 (d.dom (args.take i))) :
    (out.cod args).true := by
  have := piProp_elim R (fun acc => if out.isRef then False else (out.cod acc).true) ds [] args hT
    ⟨hm.1, fun i a d ha hd => by simpa using hm.2 i a d ha hd⟩ (fun i d hd => by simpa using hfit i d hd)
  simpa [hdata] using this

end

/-! ## Which domains fit (MODEL; PROVED, one line each): every type a parameter can have but `Type₁` and the
function types of sort `3` -/

section
variable (R : DataRead)

/-- A level-0 code (`Nat`, `Unit`, a data type, a proposition, `err`) fits. -/
theorem fit_t0 (A : Type) (c : Code0 A) : LevelFit 2 (.t0 A c) := by simp [LevelFit]

/-- `Prop` and `Type` (`univ 0`, `univ 1`) fit: a lemma polymorphic in a proposition or a type is in reach. -/
theorem fit_univ0 : LevelFit 2 (TyM.univ 0) := by simp [LevelFit, TyM.univ]
theorem fit_univ1 : LevelFit 2 (TyM.univ 1) := by simp [LevelFit, TyM.univ]

/-- `Type₁` (`univ 2`) does NOT fit. -/
theorem not_fit_univ2 : ¬ LevelFit 2 (TyM.univ 2) := by simp [LevelFit, TyM.univ]

/-- A function type at sort `0` (a proof-valued function), `1` (`Π(x : Nat). Nat`, borrow parameters included) or `2`
(`Π(x : Nat). Prop`) fits; at sort `3` (`Π(A : Type₁). Type₁`) it does not. -/
theorem fit_pi (l : Nat) (hl : l ≤ 2) (ds : List PiDom) (out : PiCod) : LevelFit 2 (piTyAt R l ds out) := by
  rcases (show l = 0 ∨ l = 1 ∨ l = 2 by omega) with rfl | rfl | rfl
  · simp [piTyAt, TyM.prop, LevelFit]
  · simp [piTyAt, piTyL, LevelFit]
  · simp [piTyAt, piTyL, LevelFit, TyM.of1]

theorem not_fit_pi3 (ds : List PiDom) (out : PiCod) : ¬ LevelFit 2 (piTyAt R 3 ds out) := by
  simp [piTyAt, piTyL, LevelFit, TyM.of2]

end

/-! ## FINDING (MODEL; PROVED): at a `Type₁` domain the elimination fails, and an accepted lemma's type means `False`

The reference reads a Π-type's parameters off their type terms (`runT`'s `.pi`: `runBinds`, `psOf`; the domain `Type₁`
runs by the `.sort` clause to `.ty (TyM.univ 2)`) and the sort of a Π into a proposition is `0` (`Machine.piSort`:
`if lb == 0 then 0`), so `Π(A : Type₁). False` means `piTyAt R 0 [dT1] outFalse` and U1's type
`Π(f : Π(A : Type₁). False). False` means `piTyAt R 0 [dF R] outFalse` (read off the clauses, not derived here). -/

section
variable (R : DataRead)

/-- A parameter at `Type₁` (the universe of level-2 codes, a `.t2` code). -/
noncomputable def dT1 : PiDom := ⟨false, fun _ => TyM.univ 2⟩

/-- The codomain `False`. -/
def outFalse : PiCod := ⟨false, fun _ => TyM.prop False⟩

/-- A parameter at `Π(A : Type₁). False`. -/
noncomputable def dF : PiDom := ⟨false, fun _ => piTyAt R 0 [dT1] outFalse⟩

/-- **The model reads `Π(A : Type₁). False` as a TRUE proposition**: `Type₁`'s level-1 carrier is empty. -/
theorem allType1False_true : (piTyAt R 0 [dT1] outFalse).true := by
  intro a
  cases a with
  | up x => cases x

/-- `Prop` is a member of `Type₁`: the domain at which `piProp` quantifies over nothing has members. -/
theorem prop_mem_type1 : Sem.ty (TyM.univ 0) ∈ₛ[R] TyM.univ 2 := ⟨⟨_, ⟨Code1.univ0, rfl⟩⟩, rfl⟩

/-- **The elimination fails** without its level hypothesis: a true lemma type, a member argument, a false codomain. -/
theorem piTyAt0_elim_fails : ∃ (ds : List PiDom) (out : PiCod) (args : List Sem), out.isRef = false ∧
    (piTyAt R 0 ds out).true ∧ DomMembers R ds args ∧ ¬ (out.cod args).true := by
  refine ⟨[dT1], outFalse, [.ty (TyM.univ 0)], rfl, allType1False_true R, ⟨rfl, fun i a d ha hd => ?_⟩, id⟩
  cases i with
  | zero =>
    simp only [List.getElem?_cons_zero, Option.some.injEq] at ha hd
    subst ha; subst hd
    exact prop_mem_type1 R
  | succ i => simp at ha

/-- **The type of the ACCEPTED `U1` (`def U1 (f : Π(A : Type₁). False) : False := f(Prop)`) means a FALSE proposition**
in the model: its hypothesis means a true one (`allType1False_true`), so "for every proof of it, `False`" is false. -/
theorem U1_type_false : ¬ (piTyAt R 0 [dF R] outFalse).true := by
  intro h
  exact h ⟨⟨allType1False_true R⟩⟩

/-- So `•` is not a member of U1's type: `GlobalsOk.mem` cannot hold of `U1` once it is accepted. -/
theorem U1_not_member : ¬ Sem.proof ∈ₛ[R] piTyAt R 0 [dF R] outFalse := by
  rintro ⟨⟨h⟩, -⟩
  exact U1_type_false R h

end

/-! ## The repair, PROPOSED (not made): `piProp` over the LEVEL-2 carrier

`piProp2` is `piProp` with `el2`/`code2` for `el1`/`code1`. Every code the model has is its own at level 2 (`TyM.code2`),
so membership is encoding at every domain, and the elimination and the introduction hold with no assumption. -/

section
variable (R : DataRead)

/-- `piProp` ranging each parameter over its domain's level-2 carrier. -/
def piProp2 : List PiDom → List Sem → (List Sem → Prop) → Prop
  | [], acc, P => P acc
  | p :: ps, acc, P => ∀ a : (p.dom acc).el2, piProp2 ps (acc ++ [(p.dom acc).code2.2.enc R a]) P

/-- At EVERY code, a member is the encoding of an element of the level-2 carrier. -/
theorem mem_enc2 (T : TyM) (s : Sem) (hs : s ∈ₛ[R] T) : ∃ a : T.el2, T.code2.2.enc R a = s := by
  cases T with
  | t0 A c => obtain ⟨a, ha⟩ := hs; exact ⟨⟨⟨a⟩⟩, ha⟩
  | t1 A c => obtain ⟨a, ha⟩ := hs; exact ⟨⟨a⟩, ha⟩
  | t2 A c => exact hs

/-- The elimination at the repaired form: NO assumption. -/
theorem piProp2_elim (Q : List Sem → Prop) :
    ∀ (ds : List PiDom) (acc rest : List Sem), piProp2 R ds acc Q → DomMembersFrom (lvl2 R) ds acc rest →
      Q (acc ++ rest)
  | [], acc, rest, h, hm => by
    have : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hm.1)
    subst this; simpa [piProp2] using h
  | p :: ps, acc, [], _, hm => by simp [DomMembersFrom] at hm
  | p :: ps, acc, x :: rest, h, hm => by
    have hx : x ∈ₛ[R] p.dom acc := by simpa using hm.2 0 x p rfl rfl
    obtain ⟨a, ha⟩ := mem_enc2 R (p.dom acc) x hx
    have h' := h a
    rw [ha] at h'
    have := piProp2_elim Q ps (acc ++ [x]) rest h'
      ⟨by simpa using hm.1, fun i a' d ha' hd => by simpa [List.take_succ_cons] using hm.2 (i + 1) a' d ha' hd⟩
    simpa using this

/-- The introduction at the repaired form (`piProp_of`'s statement, `lvl2`'s encodings). -/
theorem piProp2_of (Q : List Sem → Prop) :
    ∀ (ds : List PiDom) (acc : List Sem), (∀ rest, DomMembersFrom (lvl2 R) ds acc rest → Q (acc ++ rest)) →
      piProp2 R ds acc Q
  | [], acc, h => by
    have := h [] ⟨rfl, fun i a d ha _ => by simp at ha⟩
    simpa [piProp2] using this
  | p :: ps, acc, h => fun a => by
    apply piProp2_of Q ps _
    intro rest hr
    have := h ((p.dom acc).code2.2.enc R a :: rest) ⟨by simp [hr.1], fun i a' d ha' hd => by
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha' hd
        subst ha'; subst hd
        simpa using (lvl2_fits R).enc_mem (p.dom acc) a
      | succ i =>
        simp only [List.getElem?_cons_succ] at ha' hd
        simpa [List.take_succ_cons] using hr.2 i a' d ha' hd⟩
    simpa using this

/-- So the repaired form IS "the body holds at every member argument tuple". -/
theorem piProp2_iff (Q : List Sem → Prop) (ds : List PiDom) :
    piProp2 R ds [] Q ↔ ∀ args, DomMembers R ds args → Q args :=
  ⟨fun h args hm => by
    simpa using piProp2_elim R Q ds [] args h ⟨hm.1, fun i a d ha hd => by simpa using hm.2 i a d ha hd⟩,
   fun h => piProp2_of R Q ds [] fun rest hr =>
    by simpa using h rest ⟨hr.1, fun i a d ha hd => by simpa using hr.2 i a d ha hd⟩⟩

/-- The repaired meaning of a Π-type at sort `0`. -/
noncomputable def piTy0R (ds : List PiDom) (out : PiCod) : TyM :=
  TyM.prop (piProp2 R ds [] fun acc => if out.isRef then False else (out.cod acc).true)

/-- At the repaired form the model reads `Π(A : Type₁). False` as FALSE (`Prop` is a `Type₁`) ... -/
theorem allType1False_false2 : ¬ (piTy0R R [dT1] outFalse).true := fun h =>
  h ⟨_, ⟨Code1.univ0, rfl⟩⟩

/-- ... and U1's type as TRUE. -/
theorem U1_type_true2 : (piTy0R R [⟨false, fun _ => piTy0R R [dT1] outFalse⟩] outFalse).true := fun a =>
  absurd a.down.down.down (allType1False_false2 R)

end

end Ochr.Meaning.Steps.LemmaCallElim
