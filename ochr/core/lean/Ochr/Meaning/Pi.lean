import Ochr.Meaning.Sem

/-!
# The type the reference run returns, and what it reads a function type off a term as

A type's meaning is a code (`Sem.lean`, docs/31 D59), which carries its whole structure: a function
type's telescope, a data type's declaration and parameters. So the type the reference run returns
with a meaning (`TyS`) is the code and, for a borrow-typed result, the label of the borrow; nothing
is carried beside the code.

To build a function type's code the reference run reads its parameters and codomain off the term
as functions of the earlier arguments (`PiDom`, `PiCod`): the type each domain term and the codomain
term run to, at each tuple of arguments. These describe how a code is computed; they are not
stored in a type (`Apply.lean`'s `telL` turns them into the telescope code).
-/

namespace Ochr.Meaning

/-- A type as the reference run knows it: its meaning (a code), and for a borrow-typed result the
label of the borrow. -/
structure TyS : Type 3 where
  m : TyM
  label : Option Nat := none

/-- A type with no borrow label. -/
def TyS.plain (T : TyM) : TyS := ⟨T, none⟩

/-- The declaration's name and record of a data type, read off its code: what a constructor value
that records no parameters is read at (docs/31 D8, docs/34 §14). -/
def TyS.data (T : TyS) : Option (String × Rec) := T.m.dataRec?

/-- A parameter of a function type as the reference run reads it off the term: whether it is a
borrow (`&A`), and its (content) type at each tuple of earlier arguments. -/
structure PiDom : Type 3 where
  isRef : Bool
  dom : List Sem → TyM

/-- The codomain of a function type as the reference run reads it: a returned borrow `&U` or
borrow-free data `B`, at each tuple of arguments. -/
structure PiCod : Type 3 where
  isRef : Bool
  cod : List Sem → TyM

/-- **A Π into a proposition means: at EVERY member of each domain, the body holds** (docs/31 D351, D352;
RULING-62-PIPROP). The arguments after `acc` range over the MEMBERS of their domains, each domain read at the arguments
before it; impredicativity lets the domains be as large as they like (`Π(A : Type₁). P(A)`, `Π(P : Prop). Q(P)`).
A borrow parameter ranges over its CONTENT type's members (the argument's meaning is the content, `PiDom.dom`).
It used to range each parameter over its domain's LEVEL-1 CARRIER (`el1`, encoded by `code1`): wherever a domain's own
level was higher (`Type₁`, a function type of sort `3`) that range was EMPTY, so a universally quantified falsehood read
as true: the model read `Π(A : Type₁). False` as true and the accepted `U1 (f : Π(A : Type₁). False) : False` as false
(`Steps/LemmaCallElim.lean`). Membership (`Sem.mem`) is "an encoding at the type's own code", so ranging over members is
ranging over every carrier at once. -/
def piProp (R : DataRead) (ds : List PiDom) (acc : List Sem) (P : List Sem → Prop) : Prop :=
  ∀ rest : List Sem, (rest.length = ds.length ∧
    ∀ (i : Nat) (a : Sem) (d : PiDom), rest[i]? = some a → ds[i]? = some d → a ∈ₛ[R] d.dom (acc ++ rest.take i)) →
    P (acc ++ rest)

/-- **The headline**: a Π into a proposition holds iff its body holds at every tuple of member arguments, each a member
of its domain at the earlier ones (`Steps.DomMembers`' clauses; `piProp_iff_domMembers` in `Closure.lean`). -/
theorem piProp_iff (R : DataRead) (ds : List PiDom) (Q : List Sem → Prop) :
    piProp R ds [] Q ↔ ∀ args : List Sem, (args.length = ds.length ∧
      ∀ (i : Nat) (a : Sem) (d : PiDom), args[i]? = some a → ds[i]? = some d → a ∈ₛ[R] d.dom (args.take i)) →
      Q args := by
  simp [piProp]

/-- The unfolding at no parameter: the body at the arguments so far. -/
theorem piProp_nil (R : DataRead) (acc : List Sem) (P : List Sem → Prop) : piProp R [] acc P ↔ P acc := by
  refine ⟨fun h => by simpa using h [] ⟨rfl, fun i a d ha _ => by simp at ha⟩, fun h rest hr => ?_⟩
  have : rest = [] := List.eq_nil_of_length_eq_zero (by simpa using hr.1)
  subst this; simpa using h

/-- The unfolding at a parameter: for every member of its domain at the arguments so far, the rest. -/
theorem piProp_cons (R : DataRead) (p : PiDom) (ps : List PiDom) (acc : List Sem) (P : List Sem → Prop) :
    piProp R (p :: ps) acc P ↔ ∀ a, a ∈ₛ[R] p.dom acc → piProp R ps (acc ++ [a]) P := by
  constructor
  · intro h a ha rest hr
    have := h (a :: rest) ⟨by simp [hr.1], fun i a' d ha' hd => by
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at ha' hd
        subst ha'; subst hd; simpa using ha
      | succ i =>
        simp only [List.getElem?_cons_succ] at ha' hd
        simpa [List.take_succ_cons] using hr.2 i a' d ha' hd⟩
    simpa using this
  · intro h rest hr
    match rest, hr with
    | [], hr => simp at hr
    | x :: rest, hr =>
      have hx : x ∈ₛ[R] p.dom acc := by simpa using hr.2 0 x p rfl rfl
      have := h x hx rest ⟨by simpa using hr.1, fun i a' d ha' hd => by
        simpa [List.take_succ_cons] using hr.2 (i + 1) a' d ha' hd⟩
      simpa using this

end Ochr.Meaning
