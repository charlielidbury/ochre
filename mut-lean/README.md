# mut-lean

Can mutable references work with dependent types? mut-lean is an experiment to find out: Lean 4, plus mutable references, and nothing else.

A reference `&T` is a unique, temporary right to read and write a `T` owned elsewhere, like Rust's `&mut T`. Because it is unique, mutating through it means the same as taking the old value and returning the new one. So a macro borrow-checks each definition and rewrites it into that pure form, as Aeneas does for Rust:

```
⟦T → U⟧   = T → U
⟦&T → U⟧  = T → T × U          -- the reference's final value is returned too
⟦&T → &U⟧ = T → U × (U → T)    -- a returned reference: its value now, and a function from its final value to the argument's
```

The result is ordinary Lean. Types, proofs and tactics are Lean's own and pass through unchanged, so code that mutates can appear in a type or a theorem like any other term.

An equation between code that mutates compares everything each side does: what it returns, and what it leaves in each variable either side can write. Each side runs on its own copy of the state, so the equation itself changes nothing, and when neither side writes it is Lean's `=`.

Lean checks everything the macro emits, so there is nothing new to trust: a proof of `False` in mut-lean is a proof of `False` in Lean.

## Example

The target (nothing is implemented yet):

```lean
mutLean
def addM (x : &Nat) (y : Nat) : Unit :=
  match x with
  | .zero   => *x := y      -- write through the reference
  | .succ p => addM p y     -- p : &Nat, the predecessor in place

def add (x y : Nat) : Nat :=
  let () := addM &x y       -- lend x
  x

-- Adding zero in place is the same as doing nothing:
-- both return (), and both leave *x as it was.
theorem addM_zero (x : &Nat) : addM x 0 = () :=
  match x with
  | .zero   => rfl
  | .succ p => by rw [addM, addM_zero p]    -- one step of addM; then the call on p does nothing

theorem add_zero (x : Nat) : add x 0 = x := by
  rw [add, addM_zero]                       -- inside add, the call does nothing
end
```

The macro rewrites the block into this, which is what Lean checks:

```lean
def addM (x : Nat) (y : Nat) : Nat × Unit :=
  match x with
  | .zero   => (y, ())
  | .succ p =>
    let (p, r) := addM p y
    (.succ p, r)

def add (x y : Nat) : Nat :=
  let (x, ()) := addM x y
  x

theorem addM_zero (x : Nat) : addM x 0 = (x, ()) :=
  match x with
  | .zero   => rfl
  | .succ p => by rw [addM, addM_zero p]

theorem add_zero (x : Nat) : add x 0 = x := by
  rw [add, addM_zero]
```

Only the statement of `addM_zero` changed: each side became the pair of what it leaves in `x` and what it returns. The proofs are untouched.
