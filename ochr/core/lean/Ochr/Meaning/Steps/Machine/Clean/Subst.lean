import Ochr.Meaning.Steps.Machine.Clean.Atoms
import Ochr.Meaning.Steps.Machine.Clean.Tactic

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

**The door clauses** (each the content of ONE test of the checker, D163, main 6eba343f5): theorems below, or (the
re-run's two) inside `nfSealed_step`.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Machine

/-! ## The door clauses (D163, main 6eba343f5: theorems, by unfolding the checker's tests; mc4)

mc3 named four clauses here as hypotheses standing for tests the checker did not have. D163 landed them; two are proved
below as facts about every run (`mkEqM_sides_notRef`, `evalParams_notRef`, from what the computation can return:
`RetK`). The re-run's two (`nfSealed`: not a borrow type, no loan) are proved INSIDE `nfSealed_step` (`Neutral.lean`)
from `eval`'s field alone: its stuck branch reads a record of the state after the run, clean by the anchor, so they are
not facts about runs from a clean start by unfolding alone, and the standalone clauses are deleted. -/

/-- The checker's test `v matches .tRef _` (its shared matcher, `borrowDisagrees.match_1`) false: not a borrow type. -/
theorem isRefV_of_match {v : Value} (h : borrowDisagrees.match_1 (fun _ => Bool) v (fun _ => true) (fun _ => false) = false) :
    v.isRefV = false := by
  revert h; cases v <;> intro h <;> first | rfl | cases h

theorem RetK.err_bind {α β : Type} {m : String} {k : α → M β} {P : β → Prop} : RetK (err m >>= k) P :=
  RetK.bind_of (Q := fun _ => False) RetK.err' fun _ h => h.elim

theorem RetK.mapM_all {γ δ : Type} {f : γ → M δ} {P : δ → Prop} (hf : ∀ a, RetK (f a) P) :
    ∀ xs : List γ, RetK (xs.mapM f) (fun bs => ∀ b ∈ bs, P b)
  | [] => RetK.pure' (by simp)
  | a :: as => by
    rw [List.mapM_cons]
    exact RetK.bind_of (hf a) fun b hb => RetK.bind_of (RetK.mapM_all hf as) fun bs hbs =>
      RetK.pure' fun y hy => (List.mem_cons.1 hy).elim (fun e => e ▸ hb) (hbs y)

theorem RetK.forIn_list {γ β : Type} {I : β → Prop} {f : γ → β → M (ForInStep β)}
    (hf : ∀ a b, I b → RetK (f a b) (fun r => I r.value)) : ∀ (xs : List γ) (b : β), I b → RetK (forIn xs b f) I
  | [], _, hb => RetK.pure' hb
  | a :: as, b, hb => by
    rw [List.forIn_cons]
    refine RetK.bind_of (hf a b hb) fun r hr => ?_
    cases r with
    | done b' => exact RetK.pure' hr
    | yield b' => exact RetK.forIn_list hf as b' hr

/-- An `Eq` with no borrow type as its type or a side (anything else: no constraint). -/
def EqSidesOk : Value → Prop
  | .tEq X Y Z => X.isRefV = false ∧ Y.isRefV = false ∧ Z.isRefV = false
  | _ => True

theorem eqSidesOk_mkAnd {p q : Value} (hp : EqSidesOk p) (hq : EqSidesOk q) : EqSidesOk (mkAnd p q) := by
  unfold mkAnd; split <;> first | assumption | trivial

theorem eqSidesOk_andList : ∀ {es : List Value}, (∀ e ∈ es, EqSidesOk e) → EqSidesOk (andList es)
  | [], _ => trivial
  | [e], h => h e (by simp)
  | e :: e' :: es, h => by
    simp only [andList]
    exact eqSidesOk_mkAnd (h e (by simp)) (eqSidesOk_andList fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- What `mkEqM` returns (mc5, the table's `mkAnd` row): no `Eq` with a borrow type as its type or a side, and no borrow
type itself (its exits are `True`, `False`, an `Eq`, an `And` of those). -/
abbrev EqOk (r : Value) : Prop := EqSidesOk r ∧ r.isRefV = false

theorem isRefV_mkAnd {p q : Value} (hp : p.isRefV = false) (hq : q.isRefV = false) : (mkAnd p q).isRefV = false := by
  unfold mkAnd; split <;> first | assumption | rfl

theorem isRefV_andList : ∀ {es : List Value}, (∀ e ∈ es, e.isRefV = false) → (andList es).isRefV = false
  | [], _ => rfl
  | [e], h => h e (by simp)
  | e :: e' :: es, h => by
    simp only [andList]
    exact isRefV_mkAnd (h e (by simp)) (isRefV_andList fun x hx => h x (List.mem_cons_of_mem _ hx))

/-- An `if` whose branches see the condition (a test's exit, without splitting the matches inside its condition). -/
private theorem retK_ite_dep {α : Type} {c : Prop} [Decidable c] {x y : M α} {P : α → Prop} (hx : c → RetK x P)
    (hy : ¬c → RetK y P) : RetK (if c then x else y) P := by
  by_cases h : c
  · rw [if_pos h]; exact hx h
  · rw [if_neg h]; exact hy h

/-- D163's test passed: no side and not the type a borrow type. -/
theorem eqOk_tEq_of {A a b : Value}
    (h : ¬(borrowDisagrees.match_1 (fun _ => Bool) A (fun _ => true) (fun _ => false) ||
      borrowDisagrees.match_1 (fun _ => Bool) a (fun _ => true) (fun _ => false) ||
      borrowDisagrees.match_1 (fun _ => Bool) b (fun _ => true) (fun _ => false)) = true) : EqOk (.tEq A a b) := by
  simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at h
  exact ⟨⟨isRefV_of_match h.1.1, isRefV_of_match h.1.2, isRefV_of_match h.2⟩, rfl⟩

/-- **`mkEqM` returns no `Eq` with a borrow type as its type or a side, and no borrow type** (D163's test at its last
line; the other exits return `⊤`, `⊥`, a recursive call's equation, or `andList` of recursive calls' equations). Since
D173 the last line has two tests; the walk takes each `if` by `retK_ite_dep` (its exit sees the condition) instead of
generalising the join point by its text (mc10). -/
theorem retK_mkEqM : ∀ (n : Nat) (A a b : Value), RetK (Ochr.mkEqM n A a b) EqOk
  | 0, _, _, _ => by unfold Ochr.mkEqM; exact RetK.exhausted'
  | n + 1, A, a, b => by
    unfold Ochr.mkEqM
    simp only
    repeat' first
      | exact RetK.err'
      | exact RetK.exhausted'
      | exact RetK.err_bind
      | exact RetK.pure' ⟨trivial, rfl⟩
      | exact retK_mkEqM n _ _ _
      | exact RetK.bind_of (RetK.mapM_all (fun x => by obtain ⟨T, v, w⟩ := x; exact retK_mkEqM n T v w) _)
          fun eqs (heqs : ∀ e ∈ eqs, EqOk e) => RetK.pure' ⟨eqSidesOk_andList fun e he => (heqs e he).1,
            isRefV_andList fun e he => (heqs e he).2⟩
      | exact RetK.pure' (eqOk_tEq_of ‹_›)
      | refine retK_ite_dep (fun _ => ?_) (fun _ => ?_)
      | refine RetK.bind' fun _ => ?_
      | split

/-- D176's (D177's) walk found nothing: no borrow (mc13). -/
theorem nb_of_lmb {v : Value} (h : v.hasLoanMarkOrBorrow = false) : v.anyAtom borrowAtom = false := by
  unfold Value.hasLoanMarkOrBorrow at h
  exact anyAtom_false_of (fun a ha => by cases a <;> simp_all [borrowAtom]) h

theorem nb_mkAnd {p q : Value} (hp : p.anyAtom borrowAtom = false) (hq : q.anyAtom borrowAtom = false) :
    (mkAnd p q).anyAtom borrowAtom = false := by
  unfold mkAnd; split <;> first | assumption | simp [Value.anyAtom, Value.anyAtomList, borrowAtom, hp, hq]

theorem nb_andList : ∀ {es : List Value}, (∀ e ∈ es, e.anyAtom borrowAtom = false) →
    (andList es).anyAtom borrowAtom = false
  | [], _ => rfl
  | [e], h => h e (by simp)
  | e :: e' :: es, h => by
    simp only [andList]
    exact nb_mkAnd (h e (by simp)) (nb_andList fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem nb_tEq_of_lmb {A a b : Value}
    (h : ¬(A.hasLoanMarkOrBorrow || a.hasLoanMarkOrBorrow || b.hasLoanMarkOrBorrow) = true) :
    (Value.tEq A a b).anyAtom borrowAtom = false := by
  simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at h
  simp only [Value.anyAtom, borrowAtom, Bool.false_or, Bool.or_eq_false_iff]
  exact ⟨⟨nb_of_lmb h.1.1, nb_of_lmb h.1.2⟩, nb_of_lmb h.2⟩

/-- **`mkEqM` returns no borrow** (mc13, design (α): D177's walk at its last line; the other exits return `⊤`, `⊥`, a
recursive call's equation, or `andList` of recursive calls' equations). -/
theorem retK_mkEqM_nb : ∀ (n : Nat) (A a b : Value), RetK (Ochr.mkEqM n A a b) (·.anyAtom borrowAtom = false)
  | 0, _, _, _ => by unfold Ochr.mkEqM; exact RetK.exhausted'
  | n + 1, A, a, b => by
    unfold Ochr.mkEqM
    simp only
    repeat' first
      | exact RetK.err'
      | exact RetK.exhausted'
      | exact RetK.err_bind
      | exact RetK.pure' rfl
      | exact retK_mkEqM_nb n _ _ _
      | exact RetK.bind_of (RetK.mapM_all (fun x => by obtain ⟨T, v, w⟩ := x; exact retK_mkEqM_nb n T v w) _)
          fun eqs (heqs : ∀ e ∈ eqs, e.anyAtom borrowAtom = false) => RetK.pure' (nb_andList heqs)
      | exact RetK.pure' (nb_tEq_of_lmb ‹_›)
      | refine retK_ite_dep (fun _ => ?_) (fun _ => ?_)
      | refine RetK.bind' fun _ => ?_
      | split

/-- **No parameter `evalParams` returns is a borrow type** (D163's test after each parameter's evaluation, every run). -/
theorem retK_evalParams (n : Nat) (nm : String) (as : List Term) (typed : Bool) :
    RetK (Ochr.evalParams n nm as typed) (fun r => ∀ v ∈ r.1.toList, v.isRefV = false) := by
  cases n with
  | zero => unfold Ochr.evalParams; exact RetK.exhausted'
  | succ n =>
    unfold Ochr.evalParams
    simp only
    refine RetK.bind_of (RetK.forIn_list
      (I := fun (r : Array Value × Array (Option Value)) => ∀ v ∈ r.1.toList, v.isRefV = false) ?_ as _ ?_)
      fun r hr => RetK.pure' hr
    rotate_left
    · simp
    intro x acc hacc
    repeat' first
      | exact RetK.err'
      | exact RetK.err_bind
      | (refine RetK.pure' fun v hv => ?_
         simp only [ForInStep.value, Array.toList_push, List.mem_append, List.mem_singleton] at hv
         rcases hv with hv | rfl
         · exact hacc v hv
         · -- the door's test was false (`split` went in by the matcher: `∀ A, v ≠ &A`)
           generalize (‹Value × Option Value›).fst = w at *
           cases w <;> simp_all [Value.isRefV])
      | refine RetK.bind' fun _ => ?_
      | split

/-! ## The inferred parameters of an unchecked constructor (FINDING F6; D164's first test, merged by mc5) -/

/-- What an unchecked constructor run with no parameter written returns: no borrow type among the parameters it
records, in the value or in the type it returns. -/
def CtorInferredOk (r : Value × Option Value) : Prop :=
  (∀ ty' c' h' ps ws, r.1 = .ind ty' c' h' ps ws → ∀ p ∈ ps, p.isRefV = false) ∧
  (∀ ty' ps, r.2 = some (.tInd ty' ps) → ∀ p ∈ ps, p.isRefV = false)

/-- The tail's value and type, given D164's test found no borrow type among `ps` (any test `f` false only off borrow
types: the checker's matcher). -/
theorem ctorInferredOk_of_find {f : Value → Bool} (hf : ∀ v, f v = false → v.isRefV = false) {proof want : Bool}
    {sol : Array (Option Value)} {evs : List Value} {ty : String} {c : Nat} {h : Hint} {ws : List Value}
    (hfind : ∀ T, List.find? f (if (sol.all fun x => x.isSome) = true then List.filterMap id sol.toList else evs) =
      some T → False) :
    CtorInferredOk (if proof = true then Value.proof else .ind ty c h
        (if (sol.all fun x => x.isSome) = true then List.filterMap id sol.toList else evs) ws,
      if (want && sol.all fun x => x.isSome) = true then some (Value.tInd ty (List.filterMap id sol.toList)) else none) := by
  have key : ∀ PS : List Value, (∀ T, PS.find? f = some T → False) → ∀ p ∈ PS, p.isRefV = false := by
    intro PS hP p hp
    have hn : PS.find? f = none := by
      cases e : PS.find? f with
      | none => rfl
      | some T => exact (hP T e).elim
    exact hf p (Bool.eq_false_iff.2 (List.find?_eq_none.1 hn p hp))
  constructor
  · intro ty' c' h' ps ws' he
    cases proof
    · simp only [Bool.false_eq_true, if_false, Value.ind.injEq] at he
      obtain ⟨-, -, -, rfl, -⟩ := he
      exact key _ hfind
    · simp at he
  · intro ty' ps he
    by_cases hall : (sol.all fun x => x.isSome) = true
    · rw [if_pos hall] at hfind
      simp only [hall, Bool.and_true] at he
      cases want
      · simp at he
      · simp only [if_true, Option.some.injEq, Value.tInd.injEq] at he
        obtain ⟨-, rfl⟩ := he
        exact key _ hfind
    · simp [hall] at he

/-- **An unchecked constructor run with no parameter written records no borrow type as a parameter** (FINDING F6, its
stand-in `EvalCtorInferredNotRef` deleted): D164's test in `evalCtor`'s unchecked tail (`INTERNAL [Ctor]`), after
`let ps := if pts.isEmpty && sol.all (·.isSome) then sol.toList.filterMap id else evs.toList`; the returned type's
parameters are `sol.toList.filterMap id` when `sol` is fully solved, which is then `ps`. By unfolding. -/
theorem retK_evalCtor_inferred (n : Nat) (ty : String) (c : Nat) (h : Hint) (as : List Term) (hint : Option Value) :
    RetK (Ochr.evalCtor n false ty c h [] as hint) CtorInferredOk := by
  cases n with
  | zero => unfold Ochr.evalCtor; exact RetK.exhausted'
  | succ n =>
    unfold Ochr.evalCtor
    simp only [Bool.not_false, List.isEmpty_nil, if_true, Bool.true_and, Bool.not_true, Bool.false_and,
      Bool.false_eq_true, if_false, Bool.and_false]
    repeat' first
      | exact RetK.err'
      | exact RetK.exhausted'
      | exact RetK.err_bind
      | (rename_i hfind
         exact RetK.pure' (ctorInferredOk_of_find (fun v hv => by cases v <;> first | rfl | cases hv) hfind))
      | refine RetK.bind' fun _ => ?_
      | refine RetK.ite' ?_ ?_
      | split

/-- **The borrow type's one constructor returns `&T` with `T` no borrow type** (D166's test; by unfolding). -/
theorem retK_refTy (T : Value) : RetK (Ochr.refTy T) (fun R => R = .tRef T ∧ T.isRefV = false) := by
  unfold Ochr.refTy
  split <;> simp only [↓reduceIte]
  · exact RetK.err_bind
  · rename_i hm
    exact RetK.pure' ⟨rfl, by cases T <;> first | rfl | exact absurd rfl (hm _)⟩

/-! ## The closure and Π-type formers' test (FINDING F8, RULING-mc5-7; D167, landed: a theorem in `Clean/D167.lean`) -/

/-- **The closure and Π-type formers hold no loan and no mark** (FINDING F8; guards F8a, F8b in `CleanAtk.MC5`;
RULING-mc5-7, wording (b)): a successful run of the evaluator's closure former (`evalCore`'s `.fix` arm) returns a value
holding no loan and no mark (the closure: its captures, its code with the body, its recorded types), and a type holding
none; of its Π-type former (`.pi` arm), a Π-type holding none. mc5 stated it as a STAND-IN for checker tests not yet
made; D167 (main d813005f5, merged by mc6) made them (`if v.hasLoanOrMark then err …` in the fix arm, `if T.hasLoanOrMark
then err …` in the pi arm), and it is the theorem `fixPiNoLoan` (`Clean/D167.lean`), by unfolding, nothing assumed. -/
def FixPiNoLoan : Prop :=
  ∀ (n : Nat) (typed : Bool) (t : Term) (hint given : Option Value) (s : MState) (b : Nat) (r : Value × Option Value)
    (s' : MState),
    ((∃ f hs ds c d body, t = .fix f hs ds c d body) ∨ (∃ hs ds c, t = .pi hs ds c)) →
    Runs (Ochr.evalCore n typed t hint given) s b r s' →
    r.1.hasLoanOrMark = false ∧ ∀ T, r.2 = some T → T.hasLoanOrMark = false

/-! ## The fields -/

/-- The substitution's side condition at counter `n`. -/
def SubstOk (n : Nat) (x r : Value) : Prop :=
  ValClean n r ∧ ((TyClean n r ∧ r.isRefV = false) ∨ ∃ l, x = .loan l) ∧ r.anyAtom borrowAtom = false

theorem SubstOk.mono {n n' : Nat} {x r : Value} (h : SubstOk n x r) (hn : n ≤ n') : SubstOk n' x r :=
  ⟨h.1.mono hn, h.2.1.imp (fun h => ⟨h.1.mono hn, h.2⟩) id, h.2.2⟩

/-- What a substitution into `v` returns. NO BORROW BELOW ITS ROOT, and none at all where `v` held none (mc13, design
(α): the replacement holds no borrow, `SubstOk`'s third clause: a type's or a loan's fill, the content of a borrow). -/
def SubstVPost (v w : Value) (s' : MState) : Prop :=
  ValClean s'.absTy.size w ∧ (NoLoan v → NoLoan w) ∧ (NoLoan v → v.isRefV = false → w.isRefV = false) ∧
    w.borrowBelowRoot = false ∧ (v.anyAtom borrowAtom = false → w.anyAtom borrowAtom = false)

/-- `substV`'s field (mc13: at a value with no borrow below its root, every value the checker substitutes into: Ω's,
a type, an embedded value; a sealed program's text then holds no borrow, which its re-run's `eval` asks). -/
def FSubstV (n : Nat) : Prop :=
  ∀ (x r v : Value) (A : MState), SubstOk A.absTy.size x r → ValClean A.absTy.size v → v.borrowBelowRoot = false →
    CleanInA A (Ochr.substV n x r v) (fun w s' => SubstVPost v w s')

/-- `substT`'s field (mc13: and no borrow where the term held none). -/
def FSubstT (n : Nat) : Prop :=
  ∀ (x r : Value) (t : Term) (A : MState), SubstOk A.absTy.size x r → TermClean A.absTy.size t →
    CleanInA A (Ochr.substT n x r t)
      (fun u s' => TermClean s'.absTy.size u ∧ (t.anyAtom loanAtom = false → u.anyAtom loanAtom = false) ∧
        (t.anyAtom borrowAtom = false → u.anyAtom borrowAtom = false))

/-- `nfSealed`'s field: a clean value; with (i), not a borrow type; with (ii), no loan when the text has none; (mc13)
no borrow when the text has none (D176's test at the re-run's value; the text left sealed; a record's expansion). -/
def FNfSealed (n : Nat) : Prop :=
  ∀ (t : Term) (A : MState), TermClean A.absTy.size t →
    CleanInA A (Ochr.nfSealed n t)
      (fun r s' => ValClean s'.absTy.size r ∧ r.isRefV = false ∧ (t.anyAtom loanAtom = false → NoLoan r) ∧
        (t.anyAtom borrowAtom = false → r.anyAtom borrowAtom = false))

/-- `mkEqM`'s field: at a clean type and two clean sides, none holding a loan, an equation clean where a type is read,
holding no borrow (mc13: D177's walk at its last line, `retK_mkEqM_nb`). -/
def FMkEqM (n : Nat) : Prop :=
  ∀ (T a b : Value) (A : MState), TyClean A.absTy.size T → SideClean A.absTy.size a → SideClean A.absTy.size b →
    CleanInA A (Ochr.mkEqM n T a b) (fun r s' => SensOk s'.absTy.size r ∧ r.anyAtom borrowAtom = false)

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


/-- A run-level fact (`RetK`) joined to a postcondition (mc13). -/
theorem CleanInA.and_retK {A : MState} {α : Type} {x : M α} {P : α → MState → Prop} {R : α → Prop}
    (h : CleanInA A x P) (hR : RetK x R) : CleanInA A x (fun a s => P a s ∧ R a) := fun s f l a s' f' l' hs e =>
  let ⟨h1, h2⟩ := h s f l a s' f' l' hs e
  ⟨h1, h2, hR.run _ _ _ _ _ _ _ e⟩

/-! ## `substV`'s step -/

theorem exact_loan {v : Value} {l : Nat} (h : v.exact (.loan l) = true) : v = .loan l := by
  cases v <;> simp_all [Value.exact]

theorem noLoan_of_exact_loan_false {v : Value} {l : Nat} (h : NoLoan v) : v.anyAtom (·.exact (.loan l)) = false :=
  anyAtom_false_of (fun a ha => by rw [exact_loan ha]; rfl) h

theorem SubstVPost.mono {v w : Value} {s s' : MState} (h : SubstVPost v w s) (hn : s.absTy.size ≤ s'.absTy.size) :
    SubstVPost v w s' := ⟨h.1.mono hn, h.2⟩

/-- A value that is not a borrow holds no borrow below its root exactly when it holds none (mc13). -/
theorem bbr_iff_of_ne {v : Value} (hv : ∀ l w, v ≠ .borrow l w) :
    v.borrowBelowRoot = v.anyAtom borrowAtom := by
  cases v with
  | borrow l w => exact absurd rfl (hv l w)
  | _ => rfl

theorem noBorrow_clo {cs : List Value} {t : Term} {rd : List (DeclInfo × Value)} :
    (Value.clo cs t rd).anyAtom borrowAtom = false ↔ (∀ c ∈ cs, c.anyAtom borrowAtom = false) ∧
      t.anyAtom borrowAtom = false ∧ ∀ e ∈ rd, e.2.anyAtom borrowAtom = false := by
  simp only [Value.anyAtom, borrowAtom, Bool.false_or, Bool.or_eq_false_iff, anyAtomList_false_iff,
    anyAtomRd_eq_any, List.any_eq_false, Bool.not_eq_true]; simp only [and_assoc]

theorem noBorrow_tPi {cs : List Value} {t : Term} {rd : List (DeclInfo × Value)} :
    (Value.tPi cs t rd).anyAtom borrowAtom = false ↔ (∀ c ∈ cs, c.anyAtom borrowAtom = false) ∧
      t.anyAtom borrowAtom = false ∧ ∀ e ∈ rd, e.2.anyAtom borrowAtom = false := by
  simp only [Value.anyAtom, borrowAtom, Bool.false_or, Bool.or_eq_false_iff, anyAtomList_false_iff,
    anyAtomRd_eq_any, List.any_eq_false, Bool.not_eq_true]; simp only [and_assoc]

theorem noBorrow_ind {ty : String} {c : Nat} {h : Hint} {ps fs : List Value} :
    (Value.ind ty c h ps fs).anyAtom borrowAtom = false ↔ (∀ p ∈ ps, p.anyAtom borrowAtom = false) ∧
      ∀ f ∈ fs, f.anyAtom borrowAtom = false := by
  simp only [Value.anyAtom, borrowAtom, Bool.false_or, Bool.or_eq_false_iff, anyAtomList_false_iff]

theorem noBorrow_tInd {k : String} {ps : List Value} :
    (Value.tInd k ps).anyAtom borrowAtom = false ↔ ∀ p ∈ ps, p.anyAtom borrowAtom = false := by
  simp only [Value.anyAtom, borrowAtom, Bool.false_or, anyAtomList_false_iff]

theorem noBorrow_sealed {t : Term} : (Value.sealed t).anyAtom borrowAtom = false ↔ t.anyAtom borrowAtom = false := by
  simp only [Value.anyAtom, borrowAtom, Bool.false_or]


/-- The substitution kept clean where a type is read. -/
theorem SubstVPost.sens {n : Nat} {v w : Value} {s : MState} (h : SubstVPost v w s) (hv : SensOk n v) :
    SensOk s.absTy.size w := ⟨h.1, h.2.2.1 hv.2.2 hv.2.1, h.2.1 hv.2.2⟩

theorem SensOk.mono {n n' : Nat} {v : Value} (h : SensOk n v) (hn : n ≤ n') : SensOk n' v := ⟨h.1.mono hn, h.2⟩

theorem noLoan_clo {cs : List Value} {t : Term} {rd : List (DeclInfo × Value)} :
    NoLoan (.clo cs t rd) ↔ (∀ c ∈ cs, NoLoan c) ∧ t.anyAtom loanAtom = false ∧ ∀ e ∈ rd, NoLoan e.2 := by
  simp only [NoLoan, Value.anyAtom, loanAtom, Bool.false_or, Bool.or_eq_false_iff, anyAtomList_false_iff,
    anyAtomRd_eq_any, List.any_eq_false, Bool.not_eq_true]; simp only [and_assoc]

theorem noLoan_tPi {cs : List Value} {t : Term} {rd : List (DeclInfo × Value)} :
    NoLoan (.tPi cs t rd) ↔ (∀ c ∈ cs, NoLoan c) ∧ t.anyAtom loanAtom = false ∧ ∀ e ∈ rd, NoLoan e.2 := by
  simp only [NoLoan, Value.anyAtom, loanAtom, Bool.false_or, Bool.or_eq_false_iff, anyAtomList_false_iff,
    anyAtomRd_eq_any, List.any_eq_false, Bool.not_eq_true]; simp only [and_assoc]

theorem noLoan_ind {ty : String} {c : Nat} {h : Hint} {ps fs : List Value} :
    NoLoan (.ind ty c h ps fs) ↔ (∀ p ∈ ps, NoLoan p) ∧ ∀ f ∈ fs, NoLoan f := by
  simp only [NoLoan, Value.anyAtom, loanAtom, Bool.false_or, Bool.or_eq_false_iff, anyAtomList_false_iff]

theorem noLoan_tInd {k : String} {ps : List Value} : NoLoan (.tInd k ps) ↔ ∀ p ∈ ps, NoLoan p := by
  simp only [NoLoan, Value.anyAtom, loanAtom, Bool.false_or, anyAtomList_false_iff]

theorem noLoan_sealed {t : Term} : NoLoan (.sealed t) ↔ t.anyAtom loanAtom = false := by
  simp only [NoLoan, Value.anyAtom, loanAtom, Bool.false_or]

theorem NoLoan.sens {n : Nat} {v : Value} (h : SensOk n v) : NoLoan v := h.2.2

theorem substV_step {n : Nat} (hV : FSubstV n) (hT : FSubstT n) (hN : FNfSealed n) (hE : FMkEqM n) :
    FSubstV (n + 1) := by
  intro x r v A hx hv hb
  have hret : ∀ {B : MState} (w : Value), ValClean B.absTy.size w → SubstVPost v w B →
      CleanInA B (pure w : M Value) (fun w s' => SubstVPost v w s') :=
    fun w _ hw => cleanInA_pure _ fun s hs => hw.mono hs.le
  unfold Ochr.substV
  simp only
  split
  · exact hret v hv ⟨hv, id, fun _ h => h, hb, id⟩
  split
  · rename_i hex
    refine hret r hx.1 ⟨hx.1, fun hl => ?_, fun hl hr => ?_, bbr_of_noBorrow hx.2.2, fun _ => hx.2.2⟩
    · rcases hx.2.1 with ⟨h1, _⟩ | ⟨l, rfl⟩
      · exact NoLoan.of_tyClean h1
      · rw [exact_loan hex] at hl; cases hl
    · rcases hx.2.1 with ⟨_, h2⟩ | ⟨l, rfl⟩
      · exact h2
      · rw [exact_loan hex] at hl; cases hl
  rename_i hany hnx
  -- the lists: under a flag `L` (the whole value has no loan), each element keeps "clean, and no loan under `L`"; every
  -- element holds no borrow (mc13: a list sits below a root that is not a borrow)
  have hList : ∀ (L : Prop) (cs : List Value) (B : MState), SubstOk B.absTy.size x r →
      (∀ c ∈ cs, ValClean B.absTy.size c ∧ (L → NoLoan c) ∧ c.anyAtom borrowAtom = false) →
      CleanInA B (cs.mapM (Ochr.substV n x r)) (fun cs' s => ∀ c ∈ cs', ValClean s.absTy.size c ∧ (L → NoLoan c) ∧
        c.anyAtom borrowAtom = false) :=
    fun L cs B hxB hcs => cleanInA_mapM_mono
      (R := fun (c : Value) (B : MState) => SubstOk B.absTy.size x r ∧ ValClean B.absTy.size c ∧ (L → NoLoan c) ∧
        c.anyAtom borrowAtom = false)
      (S := fun (c : Value) (s : MState) => ValClean s.absTy.size c ∧ (L → NoLoan c) ∧ c.anyAtom borrowAtom = false)
      (fun _ _ _ hs h => ⟨h.1.mono hs.le, h.2.1.mono hs.le, h.2.2⟩) (fun _ _ _ hs h => ⟨h.1.mono hs.le, h.2⟩)
      (fun c B h => (hV x r c B h.1 h.2.1 (bbr_of_noBorrow h.2.2.2)).post' fun w s hw =>
        ⟨hw.1, fun hL => hw.2.1 (h.2.2.1 hL), hw.2.2.2.2 h.2.2.2⟩) cs B
      fun c hc => ⟨hxB, hcs c hc⟩
  have hSens : ∀ (cs : List Value) (B : MState), SubstOk B.absTy.size x r →
      (∀ c ∈ cs, SensOk B.absTy.size c ∧ c.anyAtom borrowAtom = false) →
      CleanInA B (cs.mapM (Ochr.substV n x r)) (fun cs' s => ∀ c ∈ cs', SensOk s.absTy.size c ∧
        c.anyAtom borrowAtom = false) :=
    fun cs B hxB hcs => cleanInA_mapM_mono
      (R := fun (c : Value) (B : MState) => SubstOk B.absTy.size x r ∧ SensOk B.absTy.size c ∧
        c.anyAtom borrowAtom = false)
      (S := fun (c : Value) (s : MState) => SensOk s.absTy.size c ∧ c.anyAtom borrowAtom = false)
      (fun _ _ _ hs h => ⟨h.1.mono hs.le, h.2.1.mono hs.le, h.2.2⟩)
      (fun _ _ _ hs h => ⟨h.1.mono hs.le, h.2⟩)
      (fun c B h => (hV x r c B h.1 h.2.1.1 (bbr_of_noBorrow h.2.2)).post' fun w s hw =>
        ⟨hw.sens h.2.1, hw.2.2.2.2 h.2.2⟩) cs B fun c hc => ⟨hxB, hcs c hc⟩
  have hRd : ∀ (rd : List (DeclInfo × Value)) (B : MState), SubstOk B.absTy.size x r →
      (∀ e ∈ rd, ValClean B.absTy.size e.2 ∧ NoLoan e.2 ∧ e.2.anyAtom borrowAtom = false) →
      CleanInA B (rd.mapM fun (e : DeclInfo × Value) => do pure (e.1, ← Ochr.substV n x r e.2))
        (fun rd' s => ∀ e ∈ rd', ValClean s.absTy.size e.2 ∧ NoLoan e.2 ∧ e.2.anyAtom borrowAtom = false) :=
    fun rd B hxB hrd => cleanInA_mapM_mono
      (R := fun (e : DeclInfo × Value) (B : MState) => SubstOk B.absTy.size x r ∧ ValClean B.absTy.size e.2 ∧
        NoLoan e.2 ∧ e.2.anyAtom borrowAtom = false)
      (S := fun (e : DeclInfo × Value) (s : MState) => ValClean s.absTy.size e.2 ∧ NoLoan e.2 ∧
        e.2.anyAtom borrowAtom = false)
      (fun _ _ _ hs h => ⟨h.1.mono hs.le, h.2.1.mono hs.le, h.2.2⟩) (fun _ _ _ hs h => ⟨h.1.mono hs.le, h.2⟩)
      (fun e B h => cleanInA_bind (hV x r e.2 B h.1 h.2.1 (bbr_of_noBorrow h.2.2.2)) fun w _ _ hw =>
        cleanInA_pure _ fun s hs => ⟨hw.1.mono hs.le, hw.2.1 h.2.2.1, hw.2.2.2.2 h.2.2.2⟩) rd B fun e he => ⟨hxB, hrd e he⟩
  cases v <;> simp only
  all_goals first | (exact hret _ hv ⟨hv, id, fun _ h => h, hb, id⟩) | skip
  case isFalse.isFalse.succ w =>
    have hb' : w.anyAtom borrowAtom = false := by simpa only [Value.borrowBelowRoot, hasBorrow_eq, Value.anyAtom, borrowAtom, Bool.false_or, Bool.or_eq_false_iff] using hb
    refine cleanInA_bind (hV x r w A hx (valClean_succ.1 hv) (bbr_of_noBorrow hb')) fun w' s₁ hs₁ hw' =>
      cleanInA_pure _ fun s hs => ?_
    have hn : (Value.succ w').anyAtom borrowAtom = false := by
      simp only [Value.anyAtom, borrowAtom, Bool.false_or]; exact hw'.2.2.2.2 hb'
    refine ⟨valClean_succ.2 (hw'.1.mono hs.le), fun hl => ?_, fun _ _ => rfl, bbr_of_noBorrow hn, fun _ => hn⟩
    simp only [NoLoan, Value.anyAtom, loanAtom, Bool.false_or] at hl ⊢; exact hw'.2.1 hl
  case isFalse.isFalse.borrow l w =>
    have hb' : w.anyAtom borrowAtom = false := by simpa only [Value.borrowBelowRoot, hasBorrow_eq] using hb
    refine cleanInA_bind (hV x r w A hx (valClean_borrow.1 hv) (bbr_of_noBorrow hb')) fun w' s₁ hs₁ hw' =>
      cleanInA_pure _ fun s hs => ?_
    refine ⟨valClean_borrow.2 (hw'.1.mono hs.le), fun hl => ?_, fun _ _ => rfl, hw'.2.2.2.2 hb', fun h => ?_⟩
    · simp only [NoLoan, Value.anyAtom, loanAtom, Bool.false_or] at hl ⊢; exact hw'.2.1 hl
    · simp [Value.anyAtom, borrowAtom] at h
  case isFalse.isFalse.gloan l w =>
    have hb' : w.anyAtom borrowAtom = false := by simpa only [Value.borrowBelowRoot, hasBorrow_eq, Value.anyAtom, borrowAtom, Bool.false_or, Bool.or_eq_false_iff] using hb
    refine cleanInA_bind (hV x r w A hx (valClean_gloan.1 hv) (bbr_of_noBorrow hb')) fun w' s₁ hs₁ hw' =>
      cleanInA_pure _ fun s hs => ?_
    have hn : (Value.gloan l w').anyAtom borrowAtom = false := by
      simp only [Value.anyAtom, borrowAtom, Bool.false_or]; exact hw'.2.2.2.2 hb'
    refine ⟨valClean_gloan.2 (hw'.1.mono hs.le), fun hl => ?_, fun _ _ => rfl, bbr_of_noBorrow hn, fun _ => hn⟩
    simp [NoLoan, Value.anyAtom, loanAtom] at hl
  case isFalse.isFalse.tRef B =>
    have hB := valClean_tRef.1 hv
    have hb' : B.anyAtom borrowAtom = false := by simpa only [Value.borrowBelowRoot, hasBorrow_eq, Value.anyAtom, borrowAtom, Bool.false_or, Bool.or_eq_false_iff] using hb
    refine cleanInA_bind (hV x r B A hx hB.1 (bbr_of_noBorrow hb')) fun w' s₁ hs₁ hw' => cleanInA_pure _ fun s hs => ?_
    have hn : (Value.tRef w').anyAtom borrowAtom = false := by
      simp only [Value.anyAtom, borrowAtom, Bool.false_or]; exact hw'.2.2.2.2 hb'
    refine ⟨valClean_tRef.2 ((hw'.sens hB).mono hs.le), fun _ => ?_, fun _ h => by simp [Value.isRefV] at h,
      bbr_of_noBorrow hn, fun _ => hn⟩
    simp only [NoLoan, Value.anyAtom, loanAtom, Bool.false_or]; exact hw'.2.1 hB.2.2
  case isFalse.isFalse.tEq B a b =>
    obtain ⟨hB, ha, hb⟩ := valClean_tEq.1 hv
    have hnb : (B.anyAtom borrowAtom = false ∧ a.anyAtom borrowAtom = false) ∧ b.anyAtom borrowAtom = false := by
      rename_i hbb; simpa only [Value.borrowBelowRoot, hasBorrow_eq, Value.anyAtom, borrowAtom, Bool.false_or, Bool.or_eq_false_iff] using hbb
    refine cleanInA_bind (hV x r B A hx hB.1 (bbr_of_noBorrow hnb.1.1)) fun B' s₁ hs₁ hB' => ?_
    refine cleanInA_bind (hV x r a s₁ (hx.mono hs₁.le) (ha.1.mono hs₁.le) (bbr_of_noBorrow hnb.1.2)) fun a' s₂ hs₂ ha' => ?_
    refine cleanInA_bind (hV x r b s₂ (hx.mono (hs₁.trans hs₂).le) (hb.1.mono (hs₁.trans hs₂).le)
      (bbr_of_noBorrow hnb.2)) fun b' s₃ hs₃ hb' => ?_
    have t1 := tyClean_iff.2 ⟨(hB'.1.mono (hs₂.trans hs₃).le), hB'.2.1 hB.2.2, hB'.2.2.2.2 hnb.1.1⟩
    have t2 := tyClean_iff.2 ⟨(ha'.1.mono hs₃.le), ha'.2.1 ha.2.2, ha'.2.2.2.2 hnb.1.2⟩
    have t3 := tyClean_iff.2 ⟨hb'.1, hb'.2.1 hb.2.2, hb'.2.2.2.2 hnb.2⟩
    exact (hE B' a' b' s₃ t1 t2.side t3.side).post' fun w s hw =>
      ⟨hw.1.1, fun _ => hw.1.2.2, fun _ _ => hw.1.2.1, bbr_of_noBorrow hw.2, fun _ => hw.2⟩
  case isFalse.isFalse.tInd k as =>
    have hnb : ∀ c ∈ as, c.anyAtom borrowAtom = false := by
      exact noBorrow_tInd.1 (by simpa only [Value.borrowBelowRoot, hasBorrow_eq] using hb)
    refine cleanInA_bind (hSens as A hx fun c hc => ⟨valClean_tInd.1 hv c hc, hnb c hc⟩)
      fun as' s₁ hs₁ has' => cleanInA_pure _ fun s hs => ?_
    have hs' : ∀ c ∈ as', SensOk s.absTy.size c := fun c hc => (has' c hc).1.mono hs.le
    have hn : (Value.tInd k as').anyAtom borrowAtom = false := noBorrow_tInd.2 fun c hc => (has' c hc).2
    exact ⟨valClean_tInd.2 hs', fun _ => noLoan_tInd.2 fun c hc => (hs' c hc).2.2, fun _ _ => rfl,
      bbr_of_noBorrow hn, fun _ => hn⟩
  case isFalse.isFalse.ind ty c h ps fs =>
    obtain ⟨hps, hfs⟩ := valClean_ind.1 hv
    have hnb := noBorrow_ind.1 (by simpa only [Value.borrowBelowRoot, hasBorrow_eq] using hb)
    refine cleanInA_bind (hSens ps A hx fun p hp => ⟨hps p hp, hnb.1 p hp⟩) fun ps' s₁ hs₁ hps' => ?_
    refine cleanInA_bind (hList (NoLoan (.ind ty c h ps fs)) fs s₁ (hx.mono hs₁.le)
      fun f hf => ⟨(hfs f hf).mono hs₁.le, fun hL => (noLoan_ind.1 hL).2 f hf, hnb.2 f hf⟩) fun fs' s₂ hs₂ hfs' => ?_
    have hn : (Value.ind ty c h ps' fs').anyAtom borrowAtom = false :=
      noBorrow_ind.2 ⟨fun p hp => (hps' p hp).2, fun f hf => (hfs' f hf).2.2⟩
    refine cleanInA_pure _ fun s hs => ⟨valClean_ind.2 ⟨fun p hp => (hps' p hp).1.mono (hs₂.trans hs).le,
      fun f hf => (hfs' f hf).1.mono hs.le⟩, fun hL => noLoan_ind.2 ⟨fun p hp => (hps' p hp).1.2.2,
      fun f hf => (hfs' f hf).2.1 hL⟩, fun _ _ => rfl, bbr_of_noBorrow hn, fun _ => hn⟩
  case isFalse.isFalse.sealed t =>
    have ht := valClean_sealed.1 hv
    have htb : t.anyAtom borrowAtom = false := noBorrow_sealed.1 (by simpa only [Value.borrowBelowRoot, hasBorrow_eq] using hb)
    refine cleanInA_bind (hT x r t A hx ⟨ht.1, ht.2, termAnyAtom_bbr_of_nb htb⟩) fun t' s₁ hs₁ ht' => ?_
    exact (hN t' s₁ ht'.1).post' fun w s hw =>
      ⟨hw.1, fun hL => hw.2.2.1 (ht'.2.1 (noLoan_sealed.1 hL)), fun _ _ => hw.2.1,
        bbr_of_noBorrow (hw.2.2.2 (ht'.2.2 htb)), fun _ => hw.2.2.2 (ht'.2.2 htb)⟩
  case isFalse.isFalse.clo cs t rd =>
    obtain ⟨hcs, ht, hrd, hrdl, hcsl, htl⟩ := valClean_clo.1 hv
    have hnb := noBorrow_clo.1 (by simpa only [Value.borrowBelowRoot, hasBorrow_eq] using hb)
    -- F8's clause (mc5): a clean closure / Π-type holds no loan anywhere
    have hL0 : NoLoan (.clo cs t rd) := noLoan_clo.2 ⟨hcsl, htl, hrdl⟩
    refine cleanInA_bind (cleanInA_mapM_mono
      (R := fun (e : DeclInfo × Value) (B : MState) => SubstOk B.absTy.size x r ∧ ValClean B.absTy.size e.2 ∧
        NoLoan e.2 ∧ e.2.anyAtom borrowAtom = false)
      (S := fun (e : DeclInfo × Value) (s : MState) => ValClean s.absTy.size e.2 ∧ NoLoan e.2 ∧
        e.2.anyAtom borrowAtom = false)
      (fun _ _ _ hs h => ⟨h.1.mono hs.le, h.2.1.mono hs.le, h.2.2⟩) (fun _ _ _ hs h => ⟨h.1.mono hs.le, h.2⟩)
      (fun e B h => ?hrd) rd A fun e he => ⟨hx, hrd e he, hrdl e he, hnb.2.2 e he⟩) fun rd' s₁ hs₁ hrd' => ?k
    case hrd =>
      obtain ⟨d, T⟩ := e
      exact cleanInA_bind (hV x r T B h.1 h.2.1 (bbr_of_noBorrow h.2.2.2)) fun w _ _ hw =>
        cleanInA_pure _ fun s hs => ⟨hw.1.mono hs.le, hw.2.1 h.2.2.1, hw.2.2.2.2 h.2.2.2⟩
    case k =>
      refine cleanInA_bind (hList (NoLoan (.clo cs t rd)) cs s₁ (hx.mono hs₁.le)
        fun c hc => ⟨(hcs c hc).mono hs₁.le, fun hL => (noLoan_clo.1 hL).1 c hc, hnb.1 c hc⟩) fun cs' s₂ hs₂ hcs' => ?_
      refine cleanInA_bind (hT x r t s₂ (hx.mono (hs₁.trans hs₂).le)
        (TermClean.mono (t := t) ⟨ht.1, ht.2, termAnyAtom_bbr_of_nb hnb.2.1⟩ (hs₁.trans hs₂).le))
        fun t' s₃ hs₃ ht' => cleanInA_pure _ fun s hs => ?_
      have hn : (Value.clo cs' t' rd').anyAtom borrowAtom = false :=
        noBorrow_clo.2 ⟨fun c hc => (hcs' c hc).2.2, ht'.2.2 hnb.2.1, fun e he => (hrd' e he).2.2⟩
      refine ⟨valClean_clo.2 ⟨fun c hc => (hcs' c hc).1.mono (hs₃.trans hs).le, (ht'.1.mono hs.le).atoms,
        fun e he => (hrd' e he).1.mono ((hs₂.trans hs₃).trans hs).le, fun e he => (hrd' e he).2.1,
        fun c hc => (hcs' c hc).2.1 hL0, ht'.2.1 htl⟩,
        fun hL => noLoan_clo.2 ⟨fun c hc => (hcs' c hc).2.1 hL, ht'.2.1 (noLoan_clo.1 hL).2.1,
          fun e he => (hrd' e he).2.1⟩, fun _ _ => rfl, bbr_of_noBorrow hn, fun _ => hn⟩
  case isFalse.isFalse.tPi cs t rd =>
    obtain ⟨hcs, ht, hrd, hrdl, hcsl, htl⟩ := valClean_tPi.1 hv
    have hnb := noBorrow_tPi.1 (by simpa only [Value.borrowBelowRoot, hasBorrow_eq] using hb)
    -- F8's clause (mc5): a clean closure / Π-type holds no loan anywhere
    have hL0 : NoLoan (.tPi cs t rd) := noLoan_tPi.2 ⟨hcsl, htl, hrdl⟩
    refine cleanInA_bind (cleanInA_mapM_mono
      (R := fun (e : DeclInfo × Value) (B : MState) => SubstOk B.absTy.size x r ∧ ValClean B.absTy.size e.2 ∧
        NoLoan e.2 ∧ e.2.anyAtom borrowAtom = false)
      (S := fun (e : DeclInfo × Value) (s : MState) => ValClean s.absTy.size e.2 ∧ NoLoan e.2 ∧
        e.2.anyAtom borrowAtom = false)
      (fun _ _ _ hs h => ⟨h.1.mono hs.le, h.2.1.mono hs.le, h.2.2⟩) (fun _ _ _ hs h => ⟨h.1.mono hs.le, h.2⟩)
      (fun e B h => ?hrd) rd A fun e he => ⟨hx, hrd e he, hrdl e he, hnb.2.2 e he⟩) fun rd' s₁ hs₁ hrd' => ?k
    case hrd =>
      obtain ⟨d, T⟩ := e
      exact cleanInA_bind (hV x r T B h.1 h.2.1 (bbr_of_noBorrow h.2.2.2)) fun w _ _ hw =>
        cleanInA_pure _ fun s hs => ⟨hw.1.mono hs.le, hw.2.1 h.2.2.1, hw.2.2.2.2 h.2.2.2⟩
    case k =>
      refine cleanInA_bind (hList (NoLoan (.tPi cs t rd)) cs s₁ (hx.mono hs₁.le)
        fun c hc => ⟨(hcs c hc).mono hs₁.le, fun hL => (noLoan_tPi.1 hL).1 c hc, hnb.1 c hc⟩) fun cs' s₂ hs₂ hcs' => ?_
      refine cleanInA_bind (hT x r t s₂ (hx.mono (hs₁.trans hs₂).le)
        (TermClean.mono (t := t) ⟨ht.1, ht.2, termAnyAtom_bbr_of_nb hnb.2.1⟩ (hs₁.trans hs₂).le))
        fun t' s₃ hs₃ ht' => cleanInA_pure _ fun s hs => ?_
      have hn : (Value.tPi cs' t' rd').anyAtom borrowAtom = false :=
        noBorrow_tPi.2 ⟨fun c hc => (hcs' c hc).2.2, ht'.2.2 hnb.2.1, fun e he => (hrd' e he).2.2⟩
      refine ⟨valClean_tPi.2 ⟨fun c hc => (hcs' c hc).1.mono (hs₃.trans hs).le, (ht'.1.mono hs.le).atoms,
        fun e he => (hrd' e he).1.mono ((hs₂.trans hs₃).trans hs).le, fun e he => (hrd' e he).2.1,
        fun c hc => (hcs' c hc).2.1 hL0, ht'.2.1 htl⟩,
        fun hL => noLoan_tPi.2 ⟨fun c hc => (hcs' c hc).2.1 hL, ht'.2.1 (noLoan_tPi.1 hL).2.1,
          fun e he => (hrd' e he).2.1⟩, fun _ _ => rfl, bbr_of_noBorrow hn, fun _ => hn⟩



/-! ## `substT`'s step -/

theorem substT_step {n : Nat} (hV : FSubstV n) (hT : FSubstT n) : FSubstT (n + 1) := by
  intro x r t A hx ht
  have hTL : ∀ (L Lb : Prop) (ts : List Term) (B : MState), SubstOk B.absTy.size x r →
      (∀ u ∈ ts, TermClean B.absTy.size u ∧ (L → u.anyAtom loanAtom = false) ∧ (Lb → u.anyAtom borrowAtom = false)) →
      CleanInA B (ts.mapM (Ochr.substT n x r))
        (fun ts' s => ∀ u ∈ ts', TermClean s.absTy.size u ∧ (L → u.anyAtom loanAtom = false) ∧
          (Lb → u.anyAtom borrowAtom = false)) :=
    fun L Lb ts B hxB hts => cleanInA_mapM_mono
      (R := fun (u : Term) (B : MState) => SubstOk B.absTy.size x r ∧ TermClean B.absTy.size u ∧
        (L → u.anyAtom loanAtom = false) ∧ (Lb → u.anyAtom borrowAtom = false))
      (S := fun (u : Term) (s : MState) => TermClean s.absTy.size u ∧ (L → u.anyAtom loanAtom = false) ∧
        (Lb → u.anyAtom borrowAtom = false))
      (fun _ _ _ hs h => ⟨h.1.mono hs.le, h.2.1.mono hs.le, h.2.2⟩) (fun _ _ _ hs h => ⟨h.1.mono hs.le, h.2⟩)
      (fun u B h => (hT x r u B h.1 h.2.1).post' fun w s hw =>
        ⟨hw.1, fun hL => hw.2.1 (h.2.2.1 hL), fun hL => hw.2.2 (h.2.2.2 hL)⟩) ts B
      fun u hu => ⟨hxB, hts u hu⟩
  unfold Ochr.substT
  simp only
  split
  · exact cleanInA_pure _ fun s hs => ⟨ht.mono hs.le, id, id⟩
  rename_i hany
  cases t <;> simp only
  all_goals first | (exact cleanInA_pure _ fun s hs => ⟨ht.mono hs.le, id, id⟩) | skip
  case isFalse.val v =>
    have hd := termClean_val.1 ht
    refine cleanInA_bind (hV x r v A hx hd.1 hd.2) fun p0 s1 hs1 q0 => ?_
    refine cleanInA_pure _ fun s hs => ⟨termClean_val.2 ⟨q0.1.mono (by clean_facts; omega), q0.2.2.2.1⟩, fun hL => ?_,
      fun hL => ?_⟩
    · simp only [Term.anyAtom] at hL ⊢
      exact q0.2.1 hL
    · simp only [Term.anyAtom] at hL ⊢
      exact q0.2.2.2.2 hL
  case isFalse.assign p u =>
    have hd := (termClean_one (C := fun u => Term.assign p u) (fun _ _ => by simp [Term.anyAtom])).1 ht
    refine cleanInA_bind (hT x r u A hx hd) fun p0 s1 hs1 q0 => ?_
    refine cleanInA_pure _ fun s hs => ⟨(termClean_one (C := fun u => Term.assign p u) (fun _ _ => by simp [Term.anyAtom])).2 (q0.1.mono (by clean_facts; omega)), fun hL => ?_, fun hL => ?_⟩
    all_goals
      simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff, Term.anyAtomArms_false_iff] at hL ⊢
      simp_all [NoLoan]
  case isFalse.succ u =>
    have hd := (termClean_one (C := fun u => Term.succ u) (fun _ _ => by simp [Term.anyAtom])).1 ht
    refine cleanInA_bind (hT x r u A hx hd) fun p0 s1 hs1 q0 => ?_
    refine cleanInA_pure _ fun s hs => ⟨(termClean_one (C := fun u => Term.succ u) (fun _ _ => by simp [Term.anyAtom])).2 (q0.1.mono (by clean_facts; omega)), fun hL => ?_, fun hL => ?_⟩
    all_goals
      simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff, Term.anyAtomArms_false_iff] at hL ⊢
      simp_all [NoLoan]
  case isFalse.ref u =>
    have hd := (termClean_one (C := fun u => Term.ref u) (fun _ _ => by simp [Term.anyAtom])).1 ht
    refine cleanInA_bind (hT x r u A hx hd) fun p0 s1 hs1 q0 => ?_
    refine cleanInA_pure _ fun s hs => ⟨(termClean_one (C := fun u => Term.ref u) (fun _ _ => by simp [Term.anyAtom])).2 (q0.1.mono (by clean_facts; omega)), fun hL => ?_, fun hL => ?_⟩
    all_goals
      simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff, Term.anyAtomArms_false_iff] at hL ⊢
      simp_all [NoLoan]
  case isFalse.letIn h0 u w =>
    have hd := (termClean_two (C := fun u w => Term.letIn h0 u w) (fun _ _ _ => by simp [Term.anyAtom])).1 ht
    refine cleanInA_bind (hT x r u A hx hd.1) fun p0 s1 hs1 q0 => ?_
    refine cleanInA_bind (hT x r w s1 (hx.mono (by clean_facts; omega)) (hd.2.mono (by clean_facts; omega))) fun p1 s2 hs2 q1 => ?_
    refine cleanInA_pure _ fun s hs => ⟨(termClean_two (C := fun u w => Term.letIn h0 u w) (fun _ _ _ => by simp [Term.anyAtom])).2 ⟨q0.1.mono (by clean_facts; omega), q1.1.mono (by clean_facts; omega)⟩, fun hL => ?_, fun hL => ?_⟩
    all_goals
      simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff, Term.anyAtomArms_false_iff] at hL ⊢
      simp_all [NoLoan]
  case isFalse.seq u w =>
    have hd := (termClean_two (C := fun u w => Term.seq u w) (fun _ _ _ => by simp [Term.anyAtom])).1 ht
    refine cleanInA_bind (hT x r u A hx hd.1) fun p0 s1 hs1 q0 => ?_
    refine cleanInA_bind (hT x r w s1 (hx.mono (by clean_facts; omega)) (hd.2.mono (by clean_facts; omega))) fun p1 s2 hs2 q1 => ?_
    refine cleanInA_pure _ fun s hs => ⟨(termClean_two (C := fun u w => Term.seq u w) (fun _ _ _ => by simp [Term.anyAtom])).2 ⟨q0.1.mono (by clean_facts; omega), q1.1.mono (by clean_facts; omega)⟩, fun hL => ?_, fun hL => ?_⟩
    all_goals
      simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff, Term.anyAtomArms_false_iff] at hL ⊢
      simp_all [NoLoan]
  case isFalse.cong u w =>
    have hd := (termClean_two (C := fun u w => Term.cong u w) (fun _ _ _ => by simp [Term.anyAtom])).1 ht
    refine cleanInA_bind (hT x r u A hx hd.1) fun p0 s1 hs1 q0 => ?_
    refine cleanInA_bind (hT x r w s1 (hx.mono (by clean_facts; omega)) (hd.2.mono (by clean_facts; omega))) fun p1 s2 hs2 q1 => ?_
    refine cleanInA_pure _ fun s hs => ⟨(termClean_two (C := fun u w => Term.cong u w) (fun _ _ _ => by simp [Term.anyAtom])).2 ⟨q0.1.mono (by clean_facts; omega), q1.1.mono (by clean_facts; omega)⟩, fun hL => ?_, fun hL => ?_⟩
    all_goals
      simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff, Term.anyAtomArms_false_iff] at hL ⊢
      simp_all [NoLoan]
  case isFalse.ascribe u w =>
    have hd := (termClean_two (C := fun u w => Term.ascribe u w) (fun _ _ _ => by simp [Term.anyAtom])).1 ht
    refine cleanInA_bind (hT x r u A hx hd.1) fun p0 s1 hs1 q0 => ?_
    refine cleanInA_bind (hT x r w s1 (hx.mono (by clean_facts; omega)) (hd.2.mono (by clean_facts; omega))) fun p1 s2 hs2 q1 => ?_
    refine cleanInA_pure _ fun s hs => ⟨(termClean_two (C := fun u w => Term.ascribe u w) (fun _ _ _ => by simp [Term.anyAtom])).2 ⟨q0.1.mono (by clean_facts; omega), q1.1.mono (by clean_facts; omega)⟩, fun hL => ?_, fun hL => ?_⟩
    all_goals
      simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff, Term.anyAtomArms_false_iff] at hL ⊢
      simp_all [NoLoan]
  case isFalse.matchNat p u w =>
    have hd := (termClean_two (C := fun u w => Term.matchNat p u w) (fun _ _ _ => by simp [Term.anyAtom])).1 ht
    refine cleanInA_bind (hT x r u A hx hd.1) fun p0 s1 hs1 q0 => ?_
    refine cleanInA_bind (hT x r w s1 (hx.mono (by clean_facts; omega)) (hd.2.mono (by clean_facts; omega))) fun p1 s2 hs2 q1 => ?_
    refine cleanInA_pure _ fun s hs => ⟨(termClean_two (C := fun u w => Term.matchNat p u w) (fun _ _ _ => by simp [Term.anyAtom])).2 ⟨q0.1.mono (by clean_facts; omega), q1.1.mono (by clean_facts; omega)⟩, fun hL => ?_, fun hL => ?_⟩
    all_goals
      simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff, Term.anyAtomArms_false_iff] at hL ⊢
      simp_all [NoLoan]
  case isFalse.eq a b c =>
    have hd := (termClean_three (C := fun a b c => Term.eq a b c) (fun _ _ _ _ => by simp [Term.anyAtom])).1 ht
    refine cleanInA_bind (hT x r a A hx hd.1) fun p0 s1 hs1 q0 => ?_
    refine cleanInA_bind (hT x r b s1 (hx.mono (by clean_facts; omega)) (hd.2.1.mono (by clean_facts; omega))) fun p1 s2 hs2 q1 => ?_
    refine cleanInA_bind (hT x r c s2 (hx.mono (by clean_facts; omega)) (hd.2.2.mono (by clean_facts; omega))) fun p2 s3 hs3 q2 => ?_
    refine cleanInA_pure _ fun s hs => ⟨(termClean_three (C := fun a b c => Term.eq a b c) (fun _ _ _ _ => by simp [Term.anyAtom])).2 ⟨q0.1.mono (by clean_facts; omega), q1.1.mono (by clean_facts; omega), q2.1.mono (by clean_facts; omega)⟩, fun hL => ?_, fun hL => ?_⟩
    all_goals
      simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff, Term.anyAtomArms_false_iff] at hL ⊢
      simp_all [NoLoan]
  case isFalse.id a b c =>
    have hd := (termClean_three (C := fun a b c => Term.id a b c) (fun _ _ _ _ => by simp [Term.anyAtom])).1 ht
    refine cleanInA_bind (hT x r a A hx hd.1) fun p0 s1 hs1 q0 => ?_
    refine cleanInA_bind (hT x r b s1 (hx.mono (by clean_facts; omega)) (hd.2.1.mono (by clean_facts; omega))) fun p1 s2 hs2 q1 => ?_
    refine cleanInA_bind (hT x r c s2 (hx.mono (by clean_facts; omega)) (hd.2.2.mono (by clean_facts; omega))) fun p2 s3 hs3 q2 => ?_
    refine cleanInA_pure _ fun s hs => ⟨(termClean_three (C := fun a b c => Term.id a b c) (fun _ _ _ _ => by simp [Term.anyAtom])).2 ⟨q0.1.mono (by clean_facts; omega), q1.1.mono (by clean_facts; omega), q2.1.mono (by clean_facts; omega)⟩, fun hL => ?_, fun hL => ?_⟩
    all_goals
      simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff, Term.anyAtomArms_false_iff] at hL ⊢
      simp_all [NoLoan]
  case isFalse.pi hs0 ds c =>
    have hd := (termClean_list_one (C := fun ds c => Term.pi hs0 ds c) (fun _ _ _ => by simp [Term.anyAtom])).1 ht
    refine cleanInA_bind (hTL (Term.anyAtom loanAtom (Term.pi hs0 ds c) = false) (Term.anyAtom borrowAtom (Term.pi hs0 ds c) = false) ds A hx (fun t ht => ⟨(hd.1 t ht).mono (by clean_facts; omega), fun hL => by simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff] at hL; simp_all, fun hL => by simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff] at hL; simp_all⟩)) fun p0 s1 hs1 q0 => ?_
    refine cleanInA_bind (hT x r c s1 (hx.mono (by clean_facts; omega)) (hd.2.mono (by clean_facts; omega))) fun p1 s2 hs2 q1 => ?_
    refine cleanInA_pure _ fun s hs => ⟨(termClean_list_one (C := fun ds c => Term.pi hs0 ds c) (fun _ _ _ => by simp [Term.anyAtom])).2 ⟨fun t ht => (q0 t ht).1.mono (by clean_facts; omega), q1.1.mono (by clean_facts; omega)⟩, fun hL => ?_, fun hL => ?_⟩
    all_goals
      first | have qq0 := fun a ha => (q0 a ha).2.1 hL | have qq0 := fun a ha => (q0 a ha).2.2 hL
      clear q0
      simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff, Term.anyAtomArms_false_iff] at hL ⊢
      simp_all [NoLoan]
  case isFalse.fix h0 hs0 ds c d0 b =>
    have hd := (termClean_list_two (C := fun ds c b => Term.fix h0 hs0 ds c d0 b) (fun _ _ _ _ => by simp [Term.anyAtom])).1 ht
    refine cleanInA_bind (hTL (Term.anyAtom loanAtom (Term.fix h0 hs0 ds c d0 b) = false) (Term.anyAtom borrowAtom (Term.fix h0 hs0 ds c d0 b) = false) ds A hx (fun t ht => ⟨(hd.1 t ht).mono (by clean_facts; omega), fun hL => by simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff] at hL; simp_all, fun hL => by simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff] at hL; simp_all⟩)) fun p0 s1 hs1 q0 => ?_
    refine cleanInA_bind (hT x r c s1 (hx.mono (by clean_facts; omega)) (hd.2.1.mono (by clean_facts; omega))) fun p1 s2 hs2 q1 => ?_
    refine cleanInA_bind (hT x r b s2 (hx.mono (by clean_facts; omega)) (hd.2.2.mono (by clean_facts; omega))) fun p2 s3 hs3 q2 => ?_
    refine cleanInA_pure _ fun s hs => ⟨(termClean_list_two (C := fun ds c b => Term.fix h0 hs0 ds c d0 b) (fun _ _ _ _ => by simp [Term.anyAtom])).2 ⟨fun t ht => (q0 t ht).1.mono (by clean_facts; omega), q1.1.mono (by clean_facts; omega), q2.1.mono (by clean_facts; omega)⟩, fun hL => ?_, fun hL => ?_⟩
    all_goals
      first | have qq0 := fun a ha => (q0 a ha).2.1 hL | have qq0 := fun a ha => (q0 a ha).2.2 hL
      clear q0
      simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff, Term.anyAtomArms_false_iff] at hL ⊢
      simp_all [NoLoan]
  case isFalse.call f as hd0 =>
    have hd := (termClean_one_list (C := fun f as => Term.call f as hd0) (fun _ _ _ => by simp [Term.anyAtom])).1 ht
    refine cleanInA_bind (hT x r f A hx hd.1) fun p0 s1 hs1 q0 => ?_
    refine cleanInA_bind (hTL (Term.anyAtom loanAtom (Term.call f as hd0) = false) (Term.anyAtom borrowAtom (Term.call f as hd0) = false) as s1 (hx.mono (by clean_facts; omega)) (fun t ht => ⟨(hd.2 t ht).mono (by clean_facts; omega), fun hL => by simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff] at hL; simp_all, fun hL => by simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff] at hL; simp_all⟩)) fun p1 s2 hs2 q1 => ?_
    refine cleanInA_pure _ fun s hs => ⟨(termClean_one_list (C := fun f as => Term.call f as hd0) (fun _ _ _ => by simp [Term.anyAtom])).2 ⟨q0.1.mono (by clean_facts; omega), fun t ht => (q1 t ht).1.mono (by clean_facts; omega)⟩, fun hL => ?_, fun hL => ?_⟩
    all_goals
      first | have qq1 := fun a ha => (q1 a ha).2.1 hL | have qq1 := fun a ha => (q1 a ha).2.2 hL
      clear q1
      simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff, Term.anyAtomArms_false_iff] at hL ⊢
      simp_all [NoLoan]
  case isFalse.prim nm as =>
    have hd := (termClean_list (C := fun as => Term.prim nm as) (fun _ _ => by simp [Term.anyAtom])).1 ht
    refine cleanInA_bind (hTL (Term.anyAtom loanAtom (Term.prim nm as) = false) (Term.anyAtom borrowAtom (Term.prim nm as) = false) as A hx (fun t ht => ⟨(hd t ht).mono (by clean_facts; omega), fun hL => by simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff] at hL; simp_all, fun hL => by simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff] at hL; simp_all⟩)) fun p0 s1 hs1 q0 => ?_
    refine cleanInA_pure _ fun s hs => ⟨(termClean_list (C := fun as => Term.prim nm as) (fun _ _ => by simp [Term.anyAtom])).2 (fun t ht => (q0 t ht).1.mono (by clean_facts; omega)), fun hL => ?_, fun hL => ?_⟩
    all_goals
      first | have qq0 := fun a ha => (q0 a ha).2.1 hL | have qq0 := fun a ha => (q0 a ha).2.2 hL
      clear q0
      simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff, Term.anyAtomArms_false_iff] at hL ⊢
      simp_all [NoLoan]
  case isFalse.tind nm as =>
    have hd := (termClean_list (C := fun as => Term.tind nm as) (fun _ _ => by simp [Term.anyAtom])).1 ht
    refine cleanInA_bind (hTL (Term.anyAtom loanAtom (Term.tind nm as) = false) (Term.anyAtom borrowAtom (Term.tind nm as) = false) as A hx (fun t ht => ⟨(hd t ht).mono (by clean_facts; omega), fun hL => by simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff] at hL; simp_all, fun hL => by simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff] at hL; simp_all⟩)) fun p0 s1 hs1 q0 => ?_
    refine cleanInA_pure _ fun s hs => ⟨(termClean_list (C := fun as => Term.tind nm as) (fun _ _ => by simp [Term.anyAtom])).2 (fun t ht => (q0 t ht).1.mono (by clean_facts; omega)), fun hL => ?_, fun hL => ?_⟩
    all_goals
      first | have qq0 := fun a ha => (q0 a ha).2.1 hL | have qq0 := fun a ha => (q0 a ha).2.2 hL
      clear q0
      simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff, Term.anyAtomArms_false_iff] at hL ⊢
      simp_all [NoLoan]
  case isFalse.ctor ty0 c0 h0 ps as =>
    have hd := (termClean_list_list (C := fun ps as => Term.ctor ty0 c0 h0 ps as) (fun _ _ _ => by simp [Term.anyAtom])).1 ht
    refine cleanInA_bind (hTL (Term.anyAtom loanAtom (Term.ctor ty0 c0 h0 ps as) = false) (Term.anyAtom borrowAtom (Term.ctor ty0 c0 h0 ps as) = false) ps A hx (fun t ht => ⟨(hd.1 t ht).mono (by clean_facts; omega), fun hL => by simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff] at hL; simp_all, fun hL => by simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff] at hL; simp_all⟩)) fun p0 s1 hs1 q0 => ?_
    refine cleanInA_bind (hTL (Term.anyAtom loanAtom (Term.ctor ty0 c0 h0 ps as) = false) (Term.anyAtom borrowAtom (Term.ctor ty0 c0 h0 ps as) = false) as s1 (hx.mono (by clean_facts; omega)) (fun t ht => ⟨(hd.2 t ht).mono (by clean_facts; omega), fun hL => by simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff] at hL; simp_all, fun hL => by simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff] at hL; simp_all⟩)) fun p1 s2 hs2 q1 => ?_
    refine cleanInA_pure _ fun s hs => ⟨(termClean_list_list (C := fun ps as => Term.ctor ty0 c0 h0 ps as) (fun _ _ _ => by simp [Term.anyAtom])).2 ⟨fun t ht => (q0 t ht).1.mono (by clean_facts; omega), fun t ht => (q1 t ht).1.mono (by clean_facts; omega)⟩, fun hL => ?_, fun hL => ?_⟩
    all_goals
      first | have qq0 := fun a ha => (q0 a ha).2.1 hL | have qq0 := fun a ha => (q0 a ha).2.2 hL
      first | have qq1 := fun a ha => (q1 a ha).2.1 hL | have qq1 := fun a ha => (q1 a ha).2.2 hL
      clear q0 q1
      simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff, Term.anyAtomArms_false_iff] at hL ⊢
      simp_all [NoLoan]
  case isFalse.matchInd p ty0 as =>
    have hd := (termClean_arms (C := fun as => Term.matchInd p ty0 as) (fun _ _ => by simp [Term.anyAtom])).1 ht
    refine cleanInA_bind (cleanInA_mapM_mono
      (R := fun (e : Hint × Term) (B : MState) => SubstOk B.absTy.size x r ∧ TermClean B.absTy.size e.2 ∧
        (Term.anyAtom loanAtom (Term.matchInd p ty0 as) = false → e.2.anyAtom loanAtom = false) ∧
        (Term.anyAtom borrowAtom (Term.matchInd p ty0 as) = false → e.2.anyAtom borrowAtom = false))
      (S := fun (e : Hint × Term) (s : MState) => TermClean s.absTy.size e.2 ∧
        (Term.anyAtom loanAtom (Term.matchInd p ty0 as) = false → e.2.anyAtom loanAtom = false) ∧
        (Term.anyAtom borrowAtom (Term.matchInd p ty0 as) = false → e.2.anyAtom borrowAtom = false))
      (fun _ _ _ hs h => ⟨h.1.mono hs.le, h.2.1.mono hs.le, h.2.2⟩) (fun _ _ _ hs h => ⟨h.1.mono hs.le, h.2⟩)
      (fun e B h => ?hrd) as A fun e he => ⟨hx, hd e he, fun hL => by
        simp only [Term.anyAtom, Term.anyAtomArms_false_iff] at hL; exact hL e he, fun hL => by
        simp only [Term.anyAtom, Term.anyAtomArms_false_iff] at hL; exact hL e he⟩) fun p0 s1 hs1 q0 => ?k
    case hrd =>
      obtain ⟨hh, a⟩ := e
      exact cleanInA_bind (hT x r a B h.1 h.2.1) fun w _ _ hw =>
        cleanInA_pure _ fun s hs => ⟨hw.1.mono hs.le, fun hL => hw.2.1 (h.2.2.1 hL), fun hL => hw.2.2 (h.2.2.2 hL)⟩
    case k =>
      refine cleanInA_pure _ fun s hs => ⟨(termClean_arms (C := fun as => Term.matchInd p ty0 as) (fun _ _ => by simp [Term.anyAtom])).2 (fun t ht => (q0 t ht).1.mono (by clean_facts; omega)), fun hL => ?_, fun hL => ?_⟩
      · simp only [Term.anyAtom, Term.anyAtomArms_false_iff]
        exact fun e he => (q0 e he).2.1 hL
      · simp only [Term.anyAtom, Term.anyAtomArms_false_iff]
        exact fun e he => (q0 e he).2.2 hL

end Ochr.Meaning.Steps.Form.Master
