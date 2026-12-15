/-!
# A type checker that returns what the program means

`check` takes untyped syntax and returns its type and its value as ordinary Lean objects. A
function type means a Lean function type, so a checked function is a Lean function, and running
it is calling it.

Three ideas:
* A meaning depends on the environment: a type is `E → Type` and a term is `(ρ : E) → T ρ`,
  where `E` is the type of environments (one value per variable in scope).
* Syntax is indexed by what it means, so a function from `Ty Γ T` to `Ty Γ T` preserves
  meaning because of its type.
* Comparing two types returns a proof that their meanings are equal, which `check` uses to cast.

## What `E` is

`E` is the type of environments of a context `Γ : Ctx E`: either `Unit` (no variables), or
`(ρ : E') × A ρ` (the environment of the other variables, then the newest one, whose type may
depend on them). So `E` is a list of the variables' types ending in `Unit`, and for `p : E`,
`p.2` is the newest variable and `p.1` the rest. `Ctx`'s two constructors enforce this wherever
a `Γ : Ctx E` is in scope; a bare `E : Type`, as in `Sem E`, could be anything.

## Conventions

* **Letters.** `Γ`, `Δ` are contexts and `E`, `D` their environment types. `ρ`, `δ` are
  environments, and `p` is an environment of a context with one more variable. `T` and `t` are
  the meanings of a type and of a term. `A` and `B` are the meanings of a function's argument
  and result types; `B` takes the extended environment. A name ending in `Val` is the meaning
  of the term of that name: `fVal` is what `f` means. `v` is a Lean value bound inside a
  meaning.
* **The last index is the meaning.** `Ty Γ T` is syntax in `Γ` meaning `T`. `Tm Γ T t` is syntax
  in `Γ` of type `T` meaning `t`.
* **`none` from `conv` means "not shown equal", never "different".** Only `some` says anything.
* **Renaming runs backwards.** In `Ren Δ Γ s`, `s` takes environments of `Δ` to environments of
  `Γ`, while syntax moves from `Γ` to `Δ`.
-/

set_option autoImplicit false

namespace MutLean

/-- What the programmer (or a macro) writes: untyped syntax. Variables are numbered from the
nearest binder outwards. -/
inductive Raw where
  -- "the variable bound i binders out"
  | var (i : Nat)
  -- "the type of natural numbers"
  | nat
  -- "the number zero"
  | zero
  -- "one more than n"
  | succ (n : Raw)
  -- "the type of functions from an x of type A to a B, where B may mention x"
  | pi (A B : Raw)
  -- "the function taking an x of type A to b, where b may mention x"
  | lam (A b : Raw)
  -- "f applied to a"
  | app (f a : Raw)
  -- "the type of proofs that a equals b"
  | eq (a b : Raw)
  -- "the proof that a equals itself"
  | refl (a : Raw)

/-- A context: the meanings of the types of the variables in scope. It is indexed by `E`, the
Lean type of its environments. -/
inductive Ctx : Type → Type 1 where
  -- "the empty context has exactly one environment, the empty one"
  | nil : Ctx Unit
  -- "Γ with one more variable, whose type A may depend on Γ's environment; an environment of
  --  the result is an environment ρ of Γ paired with a value of A at ρ"
  | cons {E : Type} (Γ : Ctx E) (A : E → Type) : Ctx ((ρ : E) × A ρ)

/-- A meaning in environments of type `E`: a type that may depend on the environment, and a
value of that type for each environment. -/
structure Sem (E : Type) where
  T : E → Type
  t : (ρ : E) → T ρ

/-- What variable `i` means in `Γ`: its type, and how to read it out of an environment. -/
def Ctx.get {E : Type} : Ctx E → Nat → Option (Sem E)
  | .nil, _ => none
  | .cons _ A, 0 => some ⟨fun p => A p.1, fun p => p.2⟩
  | .cons Γ _, i+1 => (Γ.get i).map fun m => ⟨fun p => m.T p.1, fun p => m.t p.1⟩

mutual
/-- Type syntax. `Ty Γ T`: a type in context `Γ` that is interpreted as `T`. -/
inductive Ty : {E : Type} → Ctx E → (E → Type) → Type 1 where
  -- "regardless of context, nat is interpreted as Nat"
  | nat {E : Type} {Γ : Ctx E} : Ty Γ (fun _ => Nat)
  -- "if A is a type in Γ, and B is a type in Γ extended with a variable of type A, then pi A B
  --  is a type in Γ, interpreted as the Lean functions taking each v in A to a value in B at v"
  | pi {E : Type} {Γ : Ctx E} {A : E → Type} {B : (ρ : E) × A ρ → Type} :
      Ty Γ A → Ty (Γ.cons A) B → Ty Γ (fun ρ => (v : A ρ) → B ⟨ρ, v⟩)
  -- "if a and b are terms of the same type, then eq a b is a type, interpreted as the proofs
  --  that a's value equals b's value" (PLift turns that Lean proposition into a Lean type)
  | eq {E : Type} {Γ : Ctx E} {A : E → Type} {aVal bVal : (ρ : E) → A ρ} :
      Tm Γ A aVal → Tm Γ A bVal → Ty Γ (fun ρ => PLift (aVal ρ = bVal ρ))
  -- "if B is a type in Γ extended with a variable of type A, and u is a term of type A, then
  --  inst B u is a type in Γ, interpreted as B with u's value for that variable"
  | inst {E : Type} {Γ : Ctx E} {A : E → Type} {B : (ρ : E) × A ρ → Type}
      {uVal : (ρ : E) → A ρ} :
      Ty (Γ.cons A) B → Tm Γ A uVal → Ty Γ (fun ρ => B ⟨ρ, uVal ρ⟩)

/-- Term syntax. `Tm Γ T t`: a term in context `Γ` whose type is interpreted as `T` and which is
itself interpreted as `t`. -/
inductive Tm : {E : Type} → (Γ : Ctx E) → (T : E → Type) → ((ρ : E) → T ρ) → Type 1 where
  -- "if looking up variable i in Γ gives the type T and the reader t, then var i is a term of
  --  type T, interpreted as reading that variable out of the environment"
  | var {E : Type} {Γ : Ctx E} {T : E → Type} {t : (ρ : E) → T ρ} (i : Nat) :
      Γ.get i = some ⟨T, t⟩ → Tm Γ T t
  -- "regardless of context, zero is a term of type nat, interpreted as 0"
  | zero {E : Type} {Γ : Ctx E} : Tm Γ (fun _ => Nat) (fun _ => 0)
  -- "if n is a term of type nat, then succ n is a term of type nat, interpreted as n's value
  --  plus one"
  | succ {E : Type} {Γ : Ctx E} {nVal : E → Nat} :
      Tm Γ (fun _ => Nat) nVal → Tm Γ (fun _ => Nat) (fun ρ => nVal ρ + 1)
  -- "if A is a type in Γ, and b is a term of type B in Γ extended with a variable of type A,
  --  then lam A b is a term of type pi A B, interpreted as the Lean function taking v to b's
  --  value with v for the variable"
  | lam {E : Type} {Γ : Ctx E} {A : E → Type} {B : (ρ : E) × A ρ → Type}
      {bVal : (p : (ρ : E) × A ρ) → B p} :
      Ty Γ A → Tm (Γ.cons A) B bVal →
      Tm Γ (fun ρ => (v : A ρ) → B ⟨ρ, v⟩) (fun ρ v => bVal ⟨ρ, v⟩)
  -- "if f is a term of type pi A B and u is a term of type A, then app f u is a term of type
  --  B-with-u-for-the-variable, interpreted as f's value applied to u's value" (the syntax of A
  --  and B is stored too, so that two applications can be compared)
  | app {E : Type} {Γ : Ctx E} {A : E → Type} {B : (ρ : E) × A ρ → Type}
      {fVal : (ρ : E) → (v : A ρ) → B ⟨ρ, v⟩} {uVal : (ρ : E) → A ρ} :
      Ty Γ A → Ty (Γ.cons A) B → Tm Γ (fun ρ => (v : A ρ) → B ⟨ρ, v⟩) fVal → Tm Γ A uVal →
      Tm Γ (fun ρ => B ⟨ρ, uVal ρ⟩) (fun ρ => fVal ρ (uVal ρ))
  -- "if a is a term of type A, then refl a is a term of type eq a a, interpreted as Lean's rfl"
  | refl {E : Type} {Γ : Ctx E} {A : E → Type} {aVal : (ρ : E) → A ρ} :
      Tm Γ A aVal → Tm Γ (fun ρ => PLift (aVal ρ = aVal ρ)) (fun _ => ⟨rfl⟩)
end

/-- What checking a term returns. -/
structure Checked {E : Type} (Γ : Ctx E) where
  /-- the type, as a Lean type -/
  T  : E → Type
  /-- the value, as a Lean value; that it has type `T` is what "well typed" means -/
  t  : (ρ : E) → T ρ
  /-- the type's syntax, kept only so that types can be compared -/
  ty : Ty Γ T
  /-- the term's syntax -/
  tm : Tm Γ T t

/-- What checking a type returns. -/
structure CheckedTy {E : Type} (Γ : Ctx E) where
  T  : E → Type
  ty : Ty Γ T

/-! ## Renaming

Moving syntax into a context with more variables. `check` needs it for one thing: a variable's
type was written where the variable was bound, and has to be read further in. -/

/-- `Ren Δ Γ s`: every variable of `Γ` is also a variable of `Δ`, and `s` turns an environment
of `Δ` into one of `Γ` by forgetting the others. -/
inductive Ren : {D E : Type} → Ctx D → Ctx E → (D → E) → Type 1 where
  -- "a context has all of its own variables, and the environment is left as it is"
  | id {E : Type} {Γ : Ctx E} : Ren Γ Γ (fun ρ => ρ)
  -- "if Δ has Γ's variables, so does Δ with one more variable of type A; the environment
  --  first forgets that variable"
  | skip {D E : Type} {Δ : Ctx D} {Γ : Ctx E} {s : D → E} (A : D → Type) :
      Ren Δ Γ s → Ren (Δ.cons A) Γ (fun p => s p.1)
  -- "if Δ has Γ's variables, then Δ with a variable of type A has the variables of Γ with a
  --  variable of type A; the environment keeps that last variable"
  | keep {D E : Type} {Δ : Ctx D} {Γ : Ctx E} {s : D → E} (A : E → Type) :
      Ren Δ Γ s → Ren (Δ.cons (fun δ => A (s δ))) (Γ.cons A) (fun p => ⟨s p.1, p.2⟩)

/-- Where variable `i` of `Γ` sits in `Δ`. -/
def Ren.get {D E : Type} {Δ : Ctx D} {Γ : Ctx E} {s : D → E} :
    Ren Δ Γ s → (i : Nat) → (m : Sem E) → Γ.get i = some m →
    { j : Nat // Δ.get j = some ⟨fun δ => m.T (s δ), fun δ => m.t (s δ)⟩ }
  -- nothing moved
  | .id, i, _, h => ⟨i, h⟩
  -- one more variable in front: one further out
  | .skip _ r, i, m, h =>
      let ⟨j, hj⟩ := r.get i m h
      ⟨j + 1, by simp [Ctx.get, hj]⟩
  -- the newest variable stays the newest
  | .keep _ _, 0, _, h => ⟨0, by
      simp only [Ctx.get, Option.some.injEq] at h; subst h; rfl⟩
  -- an older variable: find it among the older ones, then step past the newest
  | .keep (Γ := Γ₀) _ r, i+1, _, h =>
      match hg : Γ₀.get i with
      | none => False.elim (by simp [Ctx.get, hg] at h)
      | some m₀ =>
        let ⟨j, hj⟩ := r.get i m₀ hg
        ⟨j + 1, by
          simp only [Ctx.get, hg, Option.map_some, Option.some.injEq] at h
          subst h
          simp [Ctx.get, hj]⟩

mutual
/-- Rename a type. The result's meaning is the old meaning after `s`, by its type. -/
def Ty.ren {D E : Type} {Δ : Ctx D} {Γ : Ctx E} {s : D → E} {T : E → Type} :
    Ty Γ T → Ren Δ Γ s → Ty Δ (fun δ => T (s δ))
  | .nat, _ => .nat
  | .pi a b, r => .pi (a.ren r) (b.ren (.keep _ r))
  | .eq x y, r => .eq (x.ren r) (y.ren r)
  | .inst b u, r => .inst (b.ren (.keep _ r)) (u.ren r)
/-- Rename a term. -/
def Tm.ren {D E : Type} {Δ : Ctx D} {Γ : Ctx E} {s : D → E} {T : E → Type} {t : (ρ : E) → T ρ} :
    Tm Γ T t → Ren Δ Γ s → Tm Δ (fun δ => T (s δ)) (fun δ => t (s δ))
  | .var i h, r =>
      let ⟨j, hj⟩ := r.get i ⟨T, t⟩ h
      .var j hj
  | .zero, _ => .zero
  | .succ n, r => .succ (n.ren r)
  | .lam a body, r => .lam (a.ren r) (body.ren (.keep _ r))
  | .app a b f u, r => .app (a.ren r) (b.ren (.keep _ r)) (f.ren r) (u.ren r)
  | .refl x, r => .refl (x.ren r)
end

/-! ## Conversion

Compares syntax, and returns evidence that the meanings are the same. It is structural: it does
not compute, so it can answer `none` for two types that mean the same. It can never wrongly
answer `some`, because it would have to produce the evidence. -/

/-- Evidence that two types mean the same. Matching on `.rfl` makes Lean treat them as one. -/
inductive SameTy {E : Type} (T : E → Type) : (E → Type) → Type where
  -- "every type means the same as itself"
  | rfl : SameTy T T

/-- Evidence that two terms mean the same, and so do their types. -/
inductive SameTm {E : Type} {T : E → Type} (t : (ρ : E) → T ρ) :
    {T' : E → Type} → ((ρ : E) → T' ρ) → Type where
  -- "every term means the same as itself"
  | rfl : SameTm t t

/-- `guard_same e`, where `e` compares two things: answer `none` unless `e` found evidence that
they are the same, and from here on have Lean treat them as one. -/
local macro "guard_same " e:term : tactic =>
  `(tactic| (refine Option.bind $e fun same => ?_; cases same))

mutual
def Ty.conv {E : Type} {Γ : Ctx E} {T T' : E → Type} : Ty Γ T → Ty Γ T' → Option (SameTy T T')
  | .nat, .nat => some .rfl
  | .pi a b, .pi a' b' => by
      guard_same Ty.conv a a'
      guard_same Ty.conv b b'
      exact some .rfl
  | .eq x y, .eq x' y' => by
      guard_same Tm.conv x x'
      guard_same Tm.conv y y'
      exact some .rfl
  | .inst b u, .inst b' u' => by
      guard_same Tm.conv u u'
      guard_same Ty.conv b b'
      exact some .rfl
  | _, _ => none
def Tm.conv {E : Type} {Γ : Ctx E} {T T' : E → Type} {t : (ρ : E) → T ρ} {t' : (ρ : E) → T' ρ} :
    Tm Γ T t → Tm Γ T' t' → Option (SameTm t t')
  | .var i h, .var j h' =>
      -- the same variable: both lookups found the same meaning
      if e : i = j then some (by subst e; cases Option.some.inj (h.symm.trans h'); exact .rfl)
      else none
  | .zero, .zero => some .rfl
  | .succ n, .succ n' => by
      guard_same Tm.conv n n'
      exact some .rfl
  | .lam a body, .lam a' body' => by
      guard_same Ty.conv a a'
      guard_same Tm.conv body body'
      exact some .rfl
  | .app a b f u, .app a' b' f' u' => by
      guard_same Ty.conv a a'
      guard_same Ty.conv b b'
      guard_same Tm.conv f f'
      guard_same Tm.conv u u'
      exact some .rfl
  | .refl x, .refl x' => by
      guard_same Tm.conv x x'
      exact some .rfl
  | _, _ => none
end

/-! ## The checker -/

/-- The syntax of each variable's type. (`Ctx` holds only their meanings.) -/
inductive TCtx : {E : Type} → Ctx E → Type 1 where
  -- "the empty context has no types to record"
  | nil : TCtx .nil
  -- "for Γ with one more variable of type A: what was recorded for Γ, and the syntax of A"
  | cons {E : Type} {Γ : Ctx E} {A : E → Type} : TCtx Γ → Ty Γ A → TCtx (Γ.cons A)

/-- Variable `i`, checked: its type's syntax was recorded where it was bound, and is moved in. -/
def TCtx.lookup {E : Type} {Γ : Ctx E} : TCtx Γ → Nat → Option (Checked Γ)
  | .nil, _ => none
  | .cons (A := A) _ a, 0 => some ⟨_, _, a.ren (.skip A .id), .var 0 rfl⟩
  | .cons (A := A) Γt _, i+1 =>
      -- the variable was found further out: move its type and itself under one more variable
      (Γt.lookup i).map fun c => ⟨_, _, c.ty.ren (.skip A .id), c.tm.ren (.skip A .id)⟩

mutual
def checkTy {E : Type} {Γ : Ctx E} (Γt : TCtx Γ) : Raw → Except String (CheckedTy Γ)
  | .nat => pure ⟨_, .nat⟩
  | .pi A B => do
      let ⟨_, a⟩ ← checkTy Γt A
      let ⟨_, b⟩ ← checkTy (Γt.cons a) B
      pure ⟨_, .pi a b⟩
  | .eq x y => do
      let ⟨_, _, tx, x⟩ ← check Γt x
      let ⟨_, _, ty, y⟩ ← check Γt y
      let some same := Ty.conv ty tx | throw "eq: the two sides have different types"
      match (dependent := true) same with
      | .rfl => pure ⟨_, .eq x y⟩
  | _ => throw "not a type"

def check {E : Type} {Γ : Ctx E} (Γt : TCtx Γ) : Raw → Except String (Checked Γ)
  | .var i => do
      let some c := Γt.lookup i | throw "unbound variable"
      pure c
  | .zero => pure ⟨_, _, .nat, .zero⟩
  | .succ n => do
      let ⟨_, _, .nat, n⟩ ← check Γt n | throw "succ: not a number"
      pure ⟨_, _, .nat, .succ n⟩
  | .lam A b => do
      let ⟨_, a⟩ ← checkTy Γt A
      let ⟨_, _, tb, b'⟩ ← check (Γt.cons a) b
      pure ⟨_, _, .pi a tb, .lam a b'⟩
  | .app f u => do
      let f ← check Γt f
      let ⟨_, _, tu, u⟩ ← check Γt u
      let ⟨_, _, .pi a b, f⟩ := f | throw "app: not a function"
      let some same := Ty.conv tu a | throw "app: the argument has the wrong type"
      match (dependent := true) same with
      | .rfl => pure ⟨_, _, .inst b u, .app a b f u⟩
  | .refl a => do
      let ⟨_, _, _, a'⟩ ← check Γt a
      pure ⟨_, _, .eq a' a', .refl a'⟩
  | _ => throw "not a term"
end

/-! ## Examples

Each is checked when this file is built: `rfl` only succeeds if `check` computes that answer. -/

/-- Check a closed term. -/
def out (r : Raw) : Option (Checked Ctx.nil) := (check TCtx.nil r).toOption

/-- The type and value of a closed term. -/
def val? (r : Raw) : Option ((T : Type) × T) := (out r).map fun c => ⟨c.T (), c.t ()⟩

-- λ (n : nat). refl (succ n)   has type   (n : Nat) → n + 1 = n + 1
example : (out (.lam .nat (.refl (.succ (.var 0))))).map (·.T ())
    = some ((n : Nat) → PLift (n + 1 = n + 1)) := rfl

-- (λ (n : nat). succ n) 1   is   2
example : val? (.app (.lam .nat (.succ (.var 0))) (.succ .zero)) = some ⟨Nat, 2⟩ := rfl

-- a dependent application: (λ (n : nat). refl n) 1   has type   1 = 1
example : (out (.app (.lam .nat (.refl (.var 0))) (.succ .zero))).map (·.T ())
    = some (PLift (1 = 1)) := rfl

-- λ (n : nat). λ (h : eq n n). h
example : (out (.lam .nat (.lam (.eq (.var 0) (.var 0)) (.var 0)))).map (·.T ())
    = some ((n : Nat) → PLift (n = n) → PLift (n = n)) := rfl

-- comparing a dependent type: (λ (h : eq 0 0). h) (refl 0)
example : (out (.app (.lam (.eq .zero .zero) (.var 0)) (.refl .zero))).map (·.T ())
    = some (PLift (0 = 0)) := rfl

-- rejected: zero is not a function; a proof is not a number; no such variable;
-- the two sides of eq have different types
example : (out (.app .zero .zero)).isNone = true := rfl
example : (out (.app (.lam .nat (.var 0)) (.refl .zero))).isNone = true := rfl
example : (out (.var 3)).isNone = true := rfl
example : (out (.lam .nat (.lam (.eq (.var 0) (.refl .zero)) (.var 0)))).isNone = true := rfl

-- rejected although the meanings agree, because `conv` does not compute:
-- (λ (h : eq 1 1). h) (refl ((λ n. succ n) 0))
example : (out (.app (.lam (.eq (.succ .zero) (.succ .zero)) (.var 0))
    (.refl (.app (.lam .nat (.succ (.var 0))) .zero)))).isNone = true := rfl

end MutLean
