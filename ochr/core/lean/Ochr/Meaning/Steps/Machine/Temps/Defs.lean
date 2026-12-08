import Ochr.Meaning.Steps.Machine.Keeps.Core

/-!
# The third whole-checker fact: the temporaries (mc8, RULING-mc7-6; the statement)

A value the checker holds while something else runs sits in a frame's temporaries (D115: `pushTemp v; …; popTemp`).
Nothing in `MachineClean`'s hypothesis tied the popped value to the pushed one. This fact does, for the whole block,
in the shape of `machineGrows`/`machineKeeps` (a fact relative to an ANCHOR, kept by every function on every
successful run), with two halves:

* (H) THE STACK. `prof s` lists each frame's number of temporaries. Every function moves the profile as its ROLE
  says: most leave it as it was (the uniform role); a few move it (`pushTemp` adds one to the top frame, `popTemp`
  takes one off, a call consumes its head and argument temporaries, `pushFrame`/`popFrame` add and remove a frame).
* (L) THE CONTENT. Below a FLOOR `F` (a profile: the first `F[f]` temporaries of frame `f`), every temporary that held
  no loan and no mark at the anchor's state `s₀` is still there and still holds none.

The anchor is `(s₀, F, P)`: `Anc s₀ F P s` says `s` has the profile `P`, the floor lies within it, and below the
floor the loan-free temporaries of `s₀` are loan-free in `s`. `TIn s₀ F P P' x`: every successful run of `x` from a
state at the anchor `(s₀, F, P)` ends at `(s₀, F, P')`. The floor never moves inside a run: a function that takes
temporaries off (`popTemp`, a call) does so only ABOVE the floor (its side condition `F ≤ P'`), so the floor's
temporaries are never popped, and only rewritten by writes that keep loan-freedom.

The uniform role is `∀ s₀ F P, TIn s₀ F P P x`; at `s₀ := s`, `F := P := prof s` it is the relational form
`TempsKept s s'` (`TIn.kept`): the same frames, each with the same number of temporaries, and every loan-free
temporary of `s` loan-free in `s'`. That is what the other lane uses ("across the evaluation of a later sub-term, the
temporaries that were there at its start are still there"), and what makes `BorrowErased` and its siblings theorems:
at `pushTemp v; body; popTemp` with `body` uniform, the popped value is at the pushed value's position, which lies
below the floor `prof` after the push.

Nothing here mentions the model.
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps

/-- **The profile**: each frame's number of temporaries, frame by frame. -/
def prof (s : MState) : List Nat := s.env.toList.map (·.temps.size)

/-- The temporary at frame `f`, index `i`, if there is one. -/
def tempAt (s : MState) (f i : Nat) : Option Value := (s.env[f]?).bind fun fr => fr.temps[i]?

/-- `F ≤ P` frame by frame (a floor within a profile): no more frames, and no more temporaries in each. -/
def PLe (F P : List Nat) : Prop := F.length ≤ P.length ∧ ∀ f, F.getD f 0 ≤ P.getD f 0

/-- `a` is a value some successful run of `x` returns (from some state). -/
def Ret {α : Type} (x : M α) (a : α) : Prop :=
  ∃ s f l s' f' l', DecideScope.runAll x s f l = ((.ok (.ok (a, s')), f'), l')

/-- The records of refinements hold no loan and no mark (D156's principle for a record; `refine`'s test, D171). -/
def RefsLF (s : MState) : Prop := ∀ p ∈ s.refs, p.2.hasLoanOrMark = false

/-- `a` is a value some successful run of `x` returns from a state whose refinements' records hold no loan and no mark
(the anchor's states: a rewrite that reads the records is witnessed from one: `renormV` and `substV` through
`nfSealed`'s stuck branch, both through `canonNeutral`'s `expandRefs`; mc9, RULING-mc9-4 (a)). -/
def RetLF {α : Type} (x : M α) (a : α) : Prop :=
  ∃ s f l s' f' l', RefsLF s ∧ DecideScope.runAll x s f l = ((.ok (.ok (a, s')), f'), l')

/-- What every successful run of `x` from a state whose records hold no loan and no mark returns meets `P` (`RetK` with
the records' premise: `mapState`'s functions, each run at an anchor). -/
structure RetKR {α : Type} (x : M α) (P : α → Prop) : Prop where
  run : ∀ s f l a s' f' l', RefsLF s → DecideScope.runAll x s f l = ((.ok (.ok (a, s')), f'), l') → P a

/-- **One rewrite of a temporary's value in place**, named, with its parameters (RULING-mc8-2: the other lane cases on
them). By reading (mc8, RULING-mc8-1), every write of a temporary's position other than a push, a pop or a take is one of
these; a restore of a saved environment is no rewrite (the saved value is back). -/
inductive TStep : Value → Value → Prop
  /-- A substitution at every position (`substEnv` through `mapState`): a refinement `σ := r` (`refine`), a fill
  `loan_ℓ := c` (`endBorrow`, `closeCall`), a neutral's generalisation or its recorded unknown. The target is a loan or
  the value substituted holds no loan and no mark (D171's test in `refine`, `refineLoanFree`; the records `refs`, `RefsLF`). -/
  | subst (nf : Nat) (x r : Value) {v v' : Value} (hxr : (∃ l, x = .loan l) ∨ r.hasLoanOrMark = false)
      (h : RetLF (Ochr.substV nf x r v) v') : TStep v v'
  /-- Lending at every position (`lendEnv` through `mapState`). -/
  | lend (nf : Nat) (op : LendOp) {v v' : Value} (h : Ret (Ochr.lendV nf op v) v') : TStep v v'
  /-- Renormalisation at every position (`renormAll` through `mapState`), from a state whose refinements' records hold
  no loan and no mark (a re-run that comes back a recorded neutral is expanded from the records). -/
  | renorm (nf : Nat) {v v' : Value} (h : RetLF (Ochr.renormV nf v) v') : TStep v v'
  /-- The end of the borrow `ℓ` the value holds: its remainder, the borrow replaced by `⊥` (`endBorrow`). -/
  | remainder (l : Nat) {v c v' : Value} (h : v.takeBorrow l = some (c, v')) : TStep v v'
  /-- The content of the borrow `ℓ` the value holds set to a fresh unknown of type `T` (`unknownLent`). -/
  | content (nf l : Nat) (T σ : Value) {v : Value} (ht : (v.takeBorrow l).isSome) (hσ : Ret (Ochr.absOf nf T) σ) :
      TStep v (v.setBorrowContent l σ)

/-- The rewrites' closure: a temporary below the floor is what it was, rewritten by these, in order. -/
inductive TSteps : Value → Value → Prop
  | refl (v : Value) : TSteps v v
  | tail {u v w : Value} : TSteps u v → TStep v w → TSteps u w

theorem TSteps.trans {u v w : Value} (h₁ : TSteps u v) (h₂ : TSteps v w) : TSteps u w := by
  induction h₂ with
  | refl => exact h₁
  | tail _ h ih => exact .tail ih h

/-- **The content below the floor `F`**: every temporary of `s₀` below `F` is at `s` (same frame, same index),
rewritten only by `TStep`s. -/
def RelBelow (F : List Nat) (s₀ s : MState) : Prop :=
  ∀ f i v, i < F.getD f 0 → tempAt s₀ f i = some v → ∃ v', tempAt s f i = some v' ∧ TSteps v v'

/-- **The anchor `(s₀, F, P)`**: `s` has the profile `P`, the floor `F` lies within it, below `F` the temporaries of
`s₀` are at `s` rewritten only by `TStep`s, and the refinements' records hold no loan. Reads only `s.env` and
`s.refs`. -/
def Anc (s₀ : MState) (F P : List Nat) (s : MState) : Prop := prof s = P ∧ PLe F P ∧ RelBelow F s₀ s ∧ RefsLF s

/-- An Ω `e` at the anchor `(s₀, F, Pe)` (whatever the records): a body's start, D142. -/
def AncEnv (s₀ : MState) (F Pe : List Nat) (e : Env) : Prop := ∀ t : MState, RefsLF t → Anc s₀ F Pe { t with env := e }

/-- **A function's role**: every successful run of `x` from a state at the anchor `(s₀, F, P)` ends at `(s₀, F', P')`.
The floor changes only at a private copy (`env := #[{}]`: the floor `[]`, nothing kept) and at its restore (the saved
state's anchor, recorded where it was read). -/
def TIn (s₀ : MState) (F P F' P' : List Nat) {α : Type} (x : M α) : Prop :=
  ∀ s f l a s' f' l', Anc s₀ F P s → DecideScope.runAll x s f l = ((.ok (.ok (a, s')), f'), l') → Anc s₀ F' P' s'

/-- **The uniform role** (most functions): the profile as it was, the floor kept. -/
def TKeeps {α : Type} (x : M α) : Prop := ∀ s₀ F P, TIn s₀ F P F P x

/-- **The relational form of the uniform role** (corollary (ii)): the same frames, each with the same number of
temporaries, and every temporary of `s` is in `s'` at the same frame and index, rewritten only by `TStep`s. -/
def TempsKept (s s' : MState) : Prop := prof s' = prof s ∧ RelBelow (prof s) s s'

theorem PLe.refl (P : List Nat) : PLe P P := ⟨Nat.le_refl _, fun _ => Nat.le_refl _⟩

theorem RelBelow.refl (F : List Nat) (s : MState) : RelBelow F s s := fun _ _ v _ h => ⟨v, h, .refl v⟩

/-- **Corollary (ii)**: a function of the uniform role keeps the temporaries of every state it runs from whose records
hold no loan. -/
theorem TKeeps.kept {α : Type} {x : M α} (h : TKeeps x) {s f l a s' f' l'} (hs : RefsLF s)
    (hr : DecideScope.runAll x s f l = ((.ok (.ok (a, s')), f'), l')) : TempsKept s s' :=
  let ⟨h₁, _, h₃, _⟩ := h s (prof s) (prof s) s f l a s' f' l' ⟨rfl, PLe.refl _, RelBelow.refl _ _, hs⟩ hr
  ⟨h₁, h₃⟩

/-- Corollary (ii) in `Runs`' form (`Steps/Statements.lean`). -/
theorem TKeeps.kept_runs {α : Type} {x : M α} (h : TKeeps x) {s b a s'} (hs : RefsLF s) (hr : Runs x s b a s') :
    TempsKept s s' := by
  obtain ⟨L, left, log, hr⟩ := hr
  have key : runMachineL x s b L = (match DecideScope.runAll x s ⟨b⟩ L with
      | ((r, fl), log) => ((match r with
        | .error e => Outcome.exhausted e.msg
        | .ok (.error f) => .fail f
        | .ok (.ok (a, st')) => .ok a st'), fl.left, log)) := rfl
  rw [key] at hr
  rcases e : DecideScope.runAll x s ⟨b⟩ L with ⟨⟨e₁ | e₁ | ⟨a', s₁⟩, f₁⟩, l₁⟩ <;> rw [e] at hr
  · simp at hr
  · simp at hr
  · simp only [Prod.mk.injEq, Outcome.ok.injEq] at hr
    obtain ⟨⟨-, rfl⟩, -⟩ := hr
    exact h.kept hs e

/-! ## The profile's moves (the roles that are not uniform) -/

/-- Add `k` temporaries to frame `f` (`pushTempAt`; `bumpTop` for the top frame). -/
def bumpAt (f k : Nat) (P : List Nat) : List Nat := P.modify f (· + k)
/-- Take `k` temporaries off frame `f` (`takeCallTemps`). -/
def subAt (f k : Nat) (P : List Nat) : List Nat := P.modify f (· - k)
/-- The top frame's index (`topIdx`). -/
def topOf (P : List Nat) : Nat := P.length - 1
def bumpTop (k : Nat) (P : List Nat) : List Nat := bumpAt (topOf P) k P
def subTop (k : Nat) (P : List Nat) : List Nat := subAt (topOf P) k P

end Ochr.Meaning.Steps.Machine
