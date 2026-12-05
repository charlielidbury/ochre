import Ochr.Meaning.Steps.Machine.Clean.Atoms

/-!
# The substitution and re-run leaves (mc3, 2026-12-06; the brief's step 1)

`substV`/`substT` (a substitution `x := r` into a value or a term), `nfSealed` (the re-run of a sealed program) and
`mkEqM` (an equation built) are functions of the checker's mutual block, so each is a STEP of the generated induction: its
field at fuel `n + 1` from its callees' fields at fuel `n`. The fields' forms are fixed here (the role table's overrides).

**The substitution's side condition** (`SubstOk`): the replacement is clean, and either a clean type that is not a borrow
type (a refinement, a generalisation: any `x`), or `x` is a loan (a fill, [End]: any clean `r`).

**What the substitution keeps** (`SubstVPost`): a clean value; and where a TYPE is read (a `&`-sensitive position, a
recorded type) the value had no loan and was not a borrow type, and so the result has none and is none. A value with no
loan is unchanged by a loan's fill; a refinement's replacement has no loan and is not a borrow type; what a re-run returns
there is the door's: (i) not a borrow type, (ii) no loan.

**The named clauses** (each the content of ONE test of the checker, D163 proposed, RULING-mc3-1 to -3; NOT proved; when
the test lands each is proved by unfolding): `NfSealedNotRef` (i), `NfSealedNoLoan` (ii, the walk, kept apart),
`MkEqSidesNotRef`, `EvalParamsNotRef`.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Machine

/-! ## The door clauses (named, not proved) -/

/-- **(i)** (D163 proposed: `nfSealed`'s `| some v => pure v`, Machine.lean:1229, tests `v.isRefV`): a successful re-run
from a clean state returns no borrow type. Its stuck branch returns the program itself or a record's expansion, not a
borrow type by `StClean`'s records (RULING-mc3-1 (F2)); the unfolding proof covers it when the test lands. -/
def NfSealedNotRef : Prop :=
  ∀ (n : Nat) (t : Term) (s : MState) (b : Nat) (r : Value) (s' : MState), StClean s →
    Runs (Ochr.nfSealed n t) s b r s' → r.isRefV = false

/-- **(ii)** (the WALK, kept apart, RULING-mc3-2: `v.hasLoanOrMark` at the same line): a successful re-run from a clean
state of a text holding no loan returns no loan or mark. Either the checker's test, or a fact about runs (an empty-state
run of a hole-free text). -/
def NfSealedNoLoan : Prop :=
  ∀ (n : Nat) (t : Term) (s : MState) (b : Nat) (r : Value) (s' : MState), StClean s → t.anyAtom loanAtom = false →
    Runs (Ochr.nfSealed n t) s b r s' → NoLoan r

/-- (D163 proposed: `mkEqM`'s `else pure (.tEq A a b)`, Machine.lean:2587, tests `A.isRefV || a.isRefV || b.isRefV`): an
equation `mkEqM` returns has no borrow type as its type or a side. -/
def MkEqSidesNotRef : Prop :=
  ∀ (n : Nat) (A a b : Value) (s : MState) (bb : Nat) (X Y Z : Value) (s' : MState),
    Runs (Ochr.mkEqM n A a b) s bb (.tEq X Y Z) s' → X.isRefV = false ∧ Y.isRefV = false ∧ Z.isRefV = false

/-- (D163 proposed: `evalParams`, Machine.lean:3267, tests `v.isRefV` of each parameter, typed or not): no parameter of a
data type or a constructor the core evaluates is a borrow type. -/
def EvalParamsNotRef : Prop :=
  ∀ (n : Nat) (nm : String) (as : List Term) (typed : Bool) (s : MState) (b : Nat)
    (r : Array Value × Array (Option Value)) (s' : MState),
    Runs (Ochr.evalParams n nm as typed) s b r s' → ∀ v ∈ r.1.toList, v.isRefV = false

/-! ## The fields -/

/-- The substitution's side condition at counter `n`. -/
def SubstOk (n : Nat) (x r : Value) : Prop := ValClean n r ∧ ((TyClean n r ∧ r.isRefV = false) ∨ ∃ l, x = .loan l)

theorem SubstOk.mono {n n' : Nat} {x r : Value} (h : SubstOk n x r) (hn : n ≤ n') : SubstOk n' x r :=
  ⟨h.1.mono hn, h.2.imp (fun h => ⟨h.1.mono hn, h.2⟩) id⟩

/-- What a substitution into `v` returns. -/
def SubstVPost (v w : Value) (s' : MState) : Prop :=
  ValClean s'.absTy.size w ∧ (NoLoan v → NoLoan w) ∧ (NoLoan v → v.isRefV = false → w.isRefV = false)

/-- `substV`'s field. -/
def FSubstV (n : Nat) : Prop :=
  ∀ (x r v : Value) (A : MState), SubstOk A.absTy.size x r → ValClean A.absTy.size v →
    CleanInA A (Ochr.substV n x r v) (fun w s' => SubstVPost v w s')

/-- `substT`'s field. -/
def FSubstT (n : Nat) : Prop :=
  ∀ (x r : Value) (t : Term) (A : MState), SubstOk A.absTy.size x r → TermClean A.absTy.size t →
    CleanInA A (Ochr.substT n x r t)
      (fun u s' => TermClean s'.absTy.size u ∧ (t.anyAtom loanAtom = false → u.anyAtom loanAtom = false))

/-- `nfSealed`'s field: a clean value; with (i), not a borrow type; with (ii), no loan when the text has none. -/
def FNfSealed (n : Nat) : Prop :=
  ∀ (t : Term) (A : MState), TermClean A.absTy.size t →
    CleanInA A (Ochr.nfSealed n t)
      (fun r s' => ValClean s'.absTy.size r ∧ r.isRefV = false ∧ (t.anyAtom loanAtom = false → NoLoan r))

/-- `mkEqM`'s field: at a clean type and two clean sides, none holding a loan, an equation clean where a type is read. -/
def FMkEqM (n : Nat) : Prop :=
  ∀ (T a b : Value) (A : MState), TyClean A.absTy.size T → TyClean A.absTy.size a → TyClean A.absTy.size b →
    CleanInA A (Ochr.mkEqM n T a b) (fun r s' => SensOk s'.absTy.size r)

/-! ## Combinators -/

/-- A `mapM` with a state-dependent, monotone per-element postcondition. -/
theorem cleanInA_mapM_mono {γ δ : Type} {f : γ → M δ} {R : γ → MState → Prop} {S : δ → MState → Prop}
    (hR : ∀ a B s, OnAnchorC B s → R a B → R a s) (hS : ∀ b B s, OnAnchorC B s → S b B → S b s)
    (hf : ∀ a B, R a B → CleanInA B (f a) (fun b s => S b s)) :
    ∀ (xs : List γ) (B : MState), (∀ a ∈ xs, R a B) → CleanInA B (xs.mapM f) (fun bs s => ∀ b ∈ bs, S b s)
  | [], _, _ => cleanInA_pure _ fun _ _ => by simp
  | a :: as, B, h => by
    rw [List.mapM_cons]
    refine cleanInA_bind (hf a B (h a (List.mem_cons_self ..))) fun b s₁ hs₁ hb => ?_
    refine cleanInA_bind (cleanInA_mapM_mono hR hS hf as s₁ fun x hx => hR x B s₁ hs₁ (h x (List.mem_cons_of_mem _ hx)))
      fun bs s₂ hs₂ hbs => ?_
    exact cleanInA_pure _ fun s hs => by
      intro y hy
      rcases List.mem_cons.1 hy with rfl | hy
      · exact hS _ _ _ (hs₂.trans hs) hb
      · exact hS _ _ _ hs (hbs y hy)

/-- A run's own property joined to a postcondition (a door clause read at the run). -/
theorem CleanInA.and_runs {A : MState} {α : Type} {x : M α} {P : α → MState → Prop} {R : α → Prop}
    (h : CleanInA A x P) (hR : ∀ s b a s', StClean s → Runs x s b a s' → R a) :
    CleanInA A x (fun a s => P a s ∧ R a) := fun s f l a s' f' l' hs e =>
  let ⟨h1, h2⟩ := h s f l a s' f' l' hs e
  ⟨h1, h2, by obtain ⟨b⟩ := f; exact hR s b a s' hs.clean (runs_of_runAll e)⟩

end Ochr.Meaning.Steps.Form.Master
