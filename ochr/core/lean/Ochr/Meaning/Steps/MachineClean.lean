import Ochr.Meaning.Steps.Master
import Ochr.Meaning.Steps.DropOne

/-!
# `MachineClean`: the ONE named fact about what the checker's values contain (lead54, 2026-11-29; docs/31 D311)

The orchestrator's ruling on docs/31 D310: candidate (K′), on the predicate "clean" (`CleanDefs`), not `Inv` itself.
"Clean" is the part of the checker's invariant that composes across function boundaries (per value, monotone in the
counter of unknowns, insensitive to duplication); `Inv`'s borrow clauses do not (`borrowPlace` returns `borrow_l v` and
leaves `p ↦ loan_l`: WF2 fails at its boundary, `Inv` holds only with the result in flight).

`MachineClean` states, of the functions of the checker's block and the helpers the proof line runs, that from a clean
state (anchored: `CleanIn`) at clean arguments every successful run returns clean values and leaves a clean state. It is
the statement the whole-checker induction proves (`Keeps/gen/keeps.py`'s pipeline, docs/31 D311 and
`Machine/HANDOFF.md`'s plan): the induction's structure has one field per function of the block (114) and the helpers;
`MachineClean` has the fields the proof line consumes, each in exactly the form the induction's field takes, so it is a
projection of the induction's result. NOT proved.

The three leaves docs/31 D310 (c) read as the most likely to break "clean in, clean out" carry their side conditions here,
where they belong:
1. **A substitution's replacement** (`substEnv`; `refine` substitutes its refinement through it): not a borrow type at
   its top (`isRefV = false`: substituted under `Eq` or an inductive's parameter it would be a misplaced `&`), and,
   substituted into types (`types = true`), holding no loan. Guards: `CleanAttack.substRef` (without the condition the
   result is misplaced), and every refinement the probes make is clean.
2. **The conversion's compared values** (`conv`): both clean as TYPES (no loan): `convFnRun` types fresh unknowns and
   loans from the compared Π-type's domain terms and keeps them after the comparison (`restoreNames`). At `fixCont`
   these are the leaf's type (now asked clean by `KeepsClean`) and the goal.
3. **What a read in a type position returns** (`evalType`): a clean TYPE, no loan. NOT at the access: an erased read of
   a place whose value is a sealed program holding a loan (a stuck borrow-returning call's hole, `*r := loan_l`) returns
   that loan (`CleanAttack.erasedReadLoan`, at recorded states of `Drops`, `HoleSites`, `StaticEnds`, …): the condition
   is a property of the type's evaluation, which the probes (`T1` to `T4`: a type naming such a place) show clean.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-- **What main's D156 makes true of an evaluation in an erased position** (mc1, docs/31 D327, D328; restated by mc2,
docs/31 D333, against D156 as landed): every successful run of `eval` from a CLEAN start (the state, the term and the
hint as `MachineClean.eval` asks them) whose erased flag is raised returns a value holding no loan and no mark, a
sealed program's text, a closure's captures and the types it records for them included. Every type is evaluated so
(`evalType` runs `eval` under `inStatement`). It is a property of the whole evaluation, not of one leaf: the
whole-checker induction proves it as a second clause of every value-returning function's field, under the erased flag
of the start (carried by the anchor). D156's tests supply it at each door where Ω's content or a term's value enters a
value: `accessInside`'s exit, which every read, borrow and capture passes (`accessInside_exit`: the content's
`Value.loans` is empty), and an embedded value (`hasLoanOrMark`, the whole walk). `Value.loans` does not walk the
declared types a closure or Π-type records for its captures; that they hold no loan comes from "clean"
(`Value.loanMisplaced`'s second half, D333) and `anyAtom_loanAtom_of_loans`. As first stated (no clean start) it was
FALSE even after D156: at a state whose binding holds a closure with a mark in a recorded type the erased read passes
D156's test and returns the mark (`Machine/Clean/Attack.lean`, `MC2Rd`). -/
def EvalErasedFree : Prop :=
  ∀ (n : Nat) (typed : Bool) (t : Term) (hint given : Option Value) (s : MState) (b : Nat) (r : Value × Option Value)
    (s' : MState), StClean s → TermClean s.absTy.size t → HintClean s.absTy.size hint → OptTyClean s.absTy.size given →
      0 < s.erasedDepth → Runs (Ochr.eval n typed t hint given) s b r s' → r.1.anyAtom loanAtom = false

/-- **An evaluation from a clean start returns a value holding no loan and no mark, in EVERY run** (mc11, RULING-mc11-2
and -3; main's D175: D156's two tests, the access's and the embedded value's, in every position). The erased clause with
the flag's premise dropped: the first conjunct of the lead lane's `EvalRetLFG` (`Steps/TempsUniform.lean`); the second,
no borrow below the root, waits on D111's invariant in "clean" (RULING-mc11-3). -/
def EvalRetLFree : Prop :=
  ∀ (n : Nat) (typed : Bool) (t : Term) (hint given : Option Value) (s : MState) (b : Nat) (r : Value × Option Value)
    (s' : MState), StClean s → TermClean s.absTy.size t → HintClean s.absTy.size hint → OptTyClean s.absTy.size given →
      Runs (Ochr.eval n typed t hint given) s b r s' → r.1.anyAtom loanAtom = false

/-- The erased form follows. -/
theorem EvalRetLFree.erased (h : EvalRetLFree) : EvalErasedFree :=
  fun n typed t hint given s b r s' hs ht hh hg _ hr => h n typed t hint given s b r s' hs ht hh hg hr

/-- **The rewrite's goal is a clean type** (lead60, docs/31 D344, the orchestrator's RULING-MERGE-60 item 2; NAMED, NOT
proved, read true): the supplier of the given type at `rewrite h in u` (D157: `u` is checked against the rewritten goal).
`rewriteGoal` is no field of `MachineClean`: it runs `eval` on `h` (its type `Eq(A, a, b)` clean by `MachineClean.eval`), a
fresh unknown at `A` (`freshAbsR`), and two `substV`s (a value function no field covers). From a clean goal and a clean
proof term, the output names only unknowns below the counter, holds no loan, and has no misplaced `&` (a side of a clean
equation is not a borrow type at a `&`-sensitive position). Guarded at a goal holding an unknown and at a rewritten side
that is a stuck call (`GivenAttack`, block `RwClean`). -/
def RewriteGoalCleanG : Prop :=
  ∀ (n : Nat) (rev : Bool) (h : Term) (G : Value) (A : MState), TermClean A.absTy.size h → TyClean A.absTy.size G →
    CleanIn A (Ochr.rewriteGoal n rev h G) (fun G' s' => TyClean s'.absTy.size G')

/-- **The checker keeps every value clean** (the ONE named fact; NOT proved; docs/31 D311). Each field: from a clean state
grown from the anchor `A` (`CleanIn`), at arguments clean at `A`'s counter, every successful run ends clean, with the
result meeting the postcondition shown. A computation argument is asked to keep cleanliness at clean arguments from
anchors grown from `A` (`KeepsCleanFrom A`, lead55, docs/31 D314); a returned continuation keeps it from every base the
given one does. -/
structure MachineClean : Prop where
  /-- The end-of-body check, at a term whose embedded values are clean, with a continuation keeping cleanliness. -/
  checkTail : ∀ (n : Nat) (t : Term) (k : Value → Value → M Unit) (A : MState),
    TermClean A.absTy.size t → KeepsCleanFrom A k → CleanIn A (Ochr.checkTail n t k)
  /-- Evaluation: a clean value, a clean type, and the deferred call's record clean (read right after, by the `let`): its
  Π-type a clean TYPE, its arguments clean VALUES (mc6, RULING-mc6-1 (a): as first stated it asked clean TYPES of the
  arguments, FALSE: an argument holding a loan where no type is read, `f(S(⌜loan_1⌝))`, guard `CleanAtk.MC6`; the state's
  own lazy-type clause has asked clean values since D328).
  FALSE before main's D156 (docs/31 D327): at a fill over a dead hole (a call's returned borrow in flight), a constructor
  whose written parameter reads it returned the type `DP(⌈…loan…⌉)`; since D156 (merged, docs/31 D332) the parameter's
  read (erased) is rejected (`Machine/Clean/Attack.lean`, guarded).
  The value holds NO BORROW BELOW ITS ROOT (mc13, design (α), RULING-mc12-4: the generated post-clause of every
  value-returning role, here at `eval`; the second half of the lead lane's `EvalRetLFG`; D111, D177). -/
  eval : ∀ (n : Nat) (typed : Bool) (t : Term) (hint given : Option Value) (A : MState),
    TermClean A.absTy.size t → HintClean A.absTy.size hint → OptTyClean A.absTy.size given →
    CleanIn A (Ochr.eval n typed t hint given) (fun r s' => ValClean s'.absTy.size r.1 ∧ OptTyClean s'.absTy.size r.2 ∧
      (∀ P ws, s'.callTyLater = some (P, ws) → TyClean s'.absTy.size P ∧
        ∀ w ∈ ws, ValClean s'.absTy.size w ∧ w.borrowBelowRoot = false) ∧
      r.1.borrowBelowRoot = false)
  /-- Leaf 3: a type's evaluation returns a clean TYPE (no loan). FALSE before main's D156 (docs/31 D326, D327: a fill
  over a dead hole read, captured or borrowed into a type); since D156 every such door is rejected (`Machine/Clean/
  Attack.lean`, guarded). Not independent: it follows from `eval` and `evalErased` (`Machine/Clean/EvalType.lean`,
  `MachineClean.evalType_of`). -/
  evalType : ∀ (n : Nat) (t : Term) (A : MState), TermClean A.absTy.size t →
    CleanIn A (Ochr.evalType n t) (fun T s' => TyClean s'.absTy.size T)
  /-- The join's continuation: built cleanly, and keeping cleanliness where the given one does. -/
  joinCont : ∀ (m : Nat) (t : Term) (k : Value → Value → M Unit) (A : MState),
    CleanIn A (Ochr.joinCont m t k) (fun kc _ => ∀ B, KeepsCleanFrom B k → KeepsCleanFrom B kc)
  /-- Leaf 1: a substitution. Into types (`types = true`): at a replacement that is a clean type and not a borrow type.
  Into Ω's values only: of a LOAN (what [End] and the fills substitute), at any clean replacement: a loan never sits at a
  `&`-sensitive position (`ValClean`'s third clause), so the replacement lands where a type is not read (docs/31 D329;
  as first stated it asked `r.isRefV = false` always, which [End]'s caller, substituting a borrow's content, cannot
  supply: `Machine/Clean/Attack.lean`, section (ii), the regression). A loan's fill holds NO BORROW (mc13, design (α):
  it is a borrow's content, which holds none by Ω's root clause; a type holds none by `TyClean`). -/
  substEnv : ∀ (n : Nat) (x r : Value) (types : Bool) (A : MState), ValClean A.absTy.size r →
    (types = true → TyClean A.absTy.size r ∧ r.isRefV = false) → (types = false → (∃ l, x = .loan l) ∧ r.hasBorrow = false) →
    CleanIn A (Ochr.substEnv n x r types)
  /-- A refinement `σ := r` (through `substEnv … true`), of an unknown below the counter, at a clean refinement that is
  not a borrow type. `σ < A.absTy.size` added by mc2 (docs/31 D334): as first stated any `σ` was allowed, and the record
  `refs` (asked `σ` below the counter) took `σ1000` at a clean state (`Machine/Clean/Attack.lean`, `MC2Atk`); its
  callers refine the scrutinee's unknown, a place's content in a clean state (`StClean.absContent`). -/
  refine : ∀ (n σ : Nat) (r : Value) (A : MState), σ < A.absTy.size → TyClean A.absTy.size r → r.isRefV = false →
    CleanIn A (Ochr.refine n σ r)
  /-- A fresh unknown at a clean type: it is typed. -/
  freshAbsR : ∀ (n : Nat) (T : Value) (A : MState), TyClean A.absTy.size T →
    CleanIn A (Ochr.freshAbsR n T) (fun σ s' => σ < s'.absTy.size)
  /-- Leaf 2: the conversion, at two values clean as types. -/
  conv : ∀ (n : Nat) (v w : Value) (A : MState), TyClean A.absTy.size v → TyClean A.absTy.size w →
    CleanIn A (Ochr.conv n v w)
  natScrutinee : ∀ (n : Nat) (p : Place) (A : MState), CleanIn A (Ochr.natScrutinee n p)
  accessPath : ∀ (n : Nat) (p : Place) (A : MState), CleanIn A (Ochr.accessPath n p)
  accessNeutralHead : ∀ (n : Nat) (p : Place) (A : MState), CleanIn A (Ochr.accessNeutralHead n p)
  abstractMatchCheck : ∀ (p : Place) (ty : String) (A : MState), CleanIn A (Ochr.abstractMatchCheck p ty)
  /-- A sealed scrutinee (or an inert loan) generalised, at a clean value: the new unknown is typed. FALSE before main's
  D156 (docs/31 D327): the record `neutrals` (asked a clean TYPE) took the scrutinee's value, which at a fill over a
  dead hole holds the hole; since D156 the recorded value is tested in every mode (guarded). The value is asked CLEAN
  (mc2, docs/31 D333: as first stated it was any value, and a value naming an unknown above the counter was recorded,
  guarded in `Machine/Clean/Attack.lean`; its callers pass a place's content or a value found in the goal, clean). -/
  generalizeNeutral : ∀ (n : Nat) (p : Place) (v : Value) (A : MState), ValClean A.absTy.size v →
    CleanIn A (Ochr.generalizeNeutral n p v) (fun σ s' => σ < s'.absTy.size)
  /-- The scrutinee's declaration and parameters: the parameters clean types, none a borrow type (mc3, RULING-mc3-3
  (F4): they are the parameters of a clean type `D(ps)`, where a borrow type is misplaced). -/
  scrutType : ∀ (n : Nat) (p : Place) (ty : String) (A : MState),
    CleanIn A (Ochr.scrutType n p ty) (fun r s' => ∀ w ∈ r.2, TyClean s'.absTy.size w ∧ w.isRefV = false)
  /-- A constructor's refinement at clean parameters, none a borrow type: a clean value, not a borrow type. "None a
  borrow type" added by mc3 (RULING-mc3-3 (F4), docs/31): as first stated the parameters were asked clean TYPES only, and
  at `[&Nat]` the refinement recorded `&Nat` as a parameter, a misplaced `&` (`Machine/Clean/Attack.lean`,
  `CleanAtk.MC3`); its callers pass `scrutType`'s parameters. -/
  ctorRefinement : ∀ (n : Nat) (d : IndDecl) (ps : List Value) (c : Nat) (A : MState),
    (∀ w ∈ ps, TyClean A.absTy.size w ∧ w.isRefV = false) →
    CleanIn A (Ochr.ctorRefinement n d ps c) (fun r s' => TyClean s'.absTy.size r ∧ r.isRefV = false)
  /-- An unknown below the counter refined in place to its one constructor, at clean parameters, none a borrow type
  (mc3, RULING-mc3-3 (F4), as `ctorRefinement`). `σ < A.absTy.size` added by mc2 (docs/31 D334; as `refine`: the records `etaRefs` and `refs` took `σ1000`). -/
  etaInPlace : ∀ (n σ : Nat) (d : IndDecl) (ps : List Value) (A : MState), σ < A.absTy.size →
    (∀ w ∈ ps, TyClean A.absTy.size w ∧ w.isRefV = false) → CleanIn A (Ochr.etaInPlace n σ d ps)
  wholeReturned : ∀ (v : Value) (A : MState), CleanIn A (Ochr.wholeReturned v)
  bodyReturns : ∀ (n : Nat) (what : String) (v T : Value) (lent : List Place) (lw : String) (A : MState),
    ValClean A.absTy.size v → TyClean A.absTy.size T → CleanIn A (Ochr.bodyReturns n what v T lent lw)
  /-- The body's frame popped (from the body's start environment `env` for an erased body: clean at the anchor). -/
  popBody : ∀ (n : Nat) (start : Option Env) (v : Value) (T : Option Value) (site : String) (A : MState),
    ValClean A.absTy.size v → v.borrowBelowRoot = false → OptTyClean A.absTy.size T →
    (∀ env, start = some env → StClean { A with env := env }) →
    CleanIn A (Ochr.popBody n start v T site) (fun r s' => ValClean s'.absTy.size r)
  pushTemp : ∀ (v : Value) (T : Option Value) (site : String) (A : MState), ValClean A.absTy.size v →
    v.borrowBelowRoot = false → CleanIn A (Ochr.pushTemp v T site)
  /-- A temporary popped: clean, and (mc13, Ω's root clause) no borrow below its root. -/
  popTemp : ∀ (A : MState), CleanIn A Ochr.popTemp (fun v s' => ValClean s'.absTy.size v ∧ v.borrowBelowRoot = false)
  dropTopBind : ∀ (n : Nat) (A : MState), CleanIn A (Ochr.dropTopBind n)
  getFlags : ∀ (A : MState), CleanIn A Ochr.getFlags
  setFlags : ∀ (f : Bool × Bool) (A : MState), CleanIn A (Ochr.setFlags f)
  trace : ∀ (f : Unit → String) (A : MState), CleanIn A (Ochr.trace f)
  /-- A world left, back to a clean snapshot the current state grew from, at the current erased flag (the anchor
  carries the flag since mc2's step (a): `exitWorld` restores the snapshot's). -/
  exitWorld : ∀ (w : World) (A : MState), StClean w.saved → TablesGrow w.saved A →
    w.saved.absTy.size ≤ A.absTy.size → w.saved.erasedDepth = A.erasedDepth → CleanIn A (Ochr.exitWorld w)
  /-- The discard of a sequence's first value (`u; w`), at a clean value and a clean type (lead55, docs/31 D312: the
  `;` step's state before `w` is the end of this run; the value and type are `eval`'s, clean by the field above). -/
  dropValue : ∀ (n : Nat) (v : Value) (T : Option Value) (A : MState), ValClean A.absTy.size v →
    OptTyClean A.absTy.size T → CleanIn A (Ochr.dropValue n v T)
  /-- The hint a call's argument is handed (`evalCall`'s loop: the next domain with the earlier ones bound to the
  arguments, on a private copy), a clean TYPE, at a clean head and clean arguments (lead55, docs/31 D312: consumed by
  `CallHeadArgsG`'s eventual proof, which applies `eval` to each argument at this hint; the head's type is a value
  returned by `eval`, clean as a type). -/
  argHint : ∀ (n : Nat) (fv : Value) (fT : Option Value) (ws : Array Value) (A : MState), ValClean A.absTy.size fv →
    OptTyClean A.absTy.size fT → (∀ w ∈ ws.toList, ValClean A.absTy.size w) →
    CleanIn A (Ochr.argHint n fv fT ws) (fun r s' => OptTyClean s'.absTy.size r)
  /-- An evaluation from a clean start returns a value holding no loan and no mark, in every run (`EvalRetLFree`; mc11:
  the flag's premise dropped since main's D175; before, `EvalErasedFree`: FALSE before main's D156, docs/31 D327, D328;
  restated with the clean start, D333). The run-level form of the second clause the induction gives every
  value-returning function (the generated fields carry it; this is its projection at `eval`). -/
  evalRetLF : EvalRetLFree

/-! ## Monotonicity and the monad's combinators -/

theorem ValClean.mono {n n' : Nat} {v : Value} (h : ValClean n v) (hn : n ≤ n') : ValClean n' v :=
  ⟨fun σ hσ => Nat.lt_of_lt_of_le (h.1 σ hσ) hn, h.2⟩

theorem TyClean.mono {n n' : Nat} {v : Value} (h : TyClean n v) (hn : n ≤ n') : TyClean n' v :=
  ⟨h.1.mono hn, h.2⟩

theorem OnAnchorC.refl {s : MState} (h : StClean s) : OnAnchorC s s := ⟨TablesGrow.refl s, Nat.le_refl _, h, h, rfl⟩

theorem OnAnchorC.trans {A s s' : MState} (h₁ : OnAnchorC A s) (h₂ : OnAnchorC s s') : OnAnchorC A s' :=
  ⟨h₁.1.trans h₂.1, Nat.le_trans h₁.le h₂.le, h₁.anchorClean, h₂.clean, h₂.erased.trans h₁.erased⟩

/-- Bind, re-anchoring the rest of the run at the state the first part ends in. -/
theorem cleanIn_bind {A : MState} {α β : Type} {x : M α} {k : α → M β} {P : α → MState → Prop}
    {Q : β → MState → Prop} (hx : CleanIn A x P) (hk : ∀ a s₁, OnAnchorC A s₁ → P a s₁ → CleanIn s₁ (k a) Q) :
    CleanIn A (x >>= k) Q := by
  intro s b c s' hs h
  obtain ⟨a, s₁, b₁, h₁, h₂⟩ := Runs.bind_inv h
  obtain ⟨hs₁, hP⟩ := hx s b a s₁ hs h₁
  obtain ⟨hs', hQ⟩ := hk a s₁ hs₁ hP s₁ b₁ c s' (OnAnchorC.refl hs₁.clean) h₂
  exact ⟨hs₁.trans hs', hQ⟩

theorem cleanIn_pure {A : MState} {α : Type} (a : α) {Q : α → MState → Prop} (hQ : ∀ s, OnAnchorC A s → Q a s) :
    CleanIn A (pure a : M α) Q := by
  intro s b c s' hs h
  obtain ⟨rfl, rfl⟩ := runs_pure_inv h
  exact ⟨hs, hQ _ hs⟩

theorem cleanIn_err {A : MState} {α : Type} (m : String) {Q : α → MState → Prop} : CleanIn A (err m : M α) Q :=
  fun _ _ _ _ _ h => (runs_err_false h).elim

/-- A read of the state, the rest anchored at it. -/
theorem cleanIn_get_bind {A : MState} {β : Type} {k : MState → M β} {Q : β → MState → Prop}
    (hk : ∀ s, OnAnchorC A s → CleanIn s (k s) Q) : CleanIn A (get >>= k) Q := by
  intro s b c s' hs h
  obtain ⟨hs', hQ⟩ := hk s hs s b c s' (OnAnchorC.refl hs.clean) h
  exact ⟨hs.trans hs', hQ⟩

/-- A weaker postcondition. -/
theorem CleanIn.post {A : MState} {α : Type} {x : M α} {P Q : α → MState → Prop} (h : CleanIn A x P)
    (hPQ : ∀ a s, P a s → Q a s) : CleanIn A x Q := fun s b a s' hs hr =>
  let ⟨h₁, h₂⟩ := h s b a s' hs hr; ⟨h₁, hPQ a s' h₂⟩

theorem cleanIn_ite {A : MState} {α : Type} {c : Prop} [Decidable c] {x y : M α} {Q : α → MState → Prop}
    (hx : CleanIn A x Q) (hy : CleanIn A y Q) : CleanIn A (if c then x else y) Q := by
  split
  · exact hx
  · exact hy

/-- `KeepsClean` at a continuation's run: re-anchored at the run's start. -/
theorem KeepsClean.run {k : Value → Value → M Unit} (hk : KeepsClean k) {v T : Value} {s s' : MState} {b : Nat}
    (hs : StClean s) (hv : ValClean s.absTy.size v) (hvr : v.borrowBelowRoot = false) (hT : TyClean s.absTy.size T)
    (h : Runs (k v T) s b () s') : StClean s' := ((hk v T s hv hvr hT) s b () s' (OnAnchorC.refl hs) h).1.clean

/-- `KeepsCleanFrom` at a continuation's run from a state grown from the base: re-anchored at the run's start. -/
theorem KeepsCleanFrom.run {B : MState} {k : Value → Value → M Unit} (hk : KeepsCleanFrom B k) {v T : Value}
    {s s' : MState} {b : Nat} (hB : B.absTy.size ≤ s.absTy.size) (hs : StClean s) (hv : ValClean s.absTy.size v)
    (hvr : v.borrowBelowRoot = false) (hT : TyClean s.absTy.size T) (h : Runs (k v T) s b () s') : StClean s' :=
  ((hk v T s hB hv hvr hT) s b () s' (OnAnchorC.refl hs) h).1.clean

/-- A run of a computation keeping cleanliness from a clean state ends clean and grew. -/
theorem CleanIn.run {α : Type} {x : M α} {P : α → MState → Prop} {s s' : MState} {b : Nat} {a : α}
    (h : CleanIn s x P) (hs : StClean s) (hr : Runs x s b a s') : OnAnchorC s s' ∧ P a s' :=
  h s b a s' (OnAnchorC.refl hs) hr

theorem TermClean.mono {n n' : Nat} {t : Term} (h : TermClean n t) (hn : n ≤ n') : TermClean n' t :=
  ⟨fun σ hσ => Nat.lt_of_lt_of_le (h.1 σ hσ) hn, h.2⟩

/-- The atoms a clean type may not hold: an unknown, a loan, a borrow (mc13, design (α): no borrow inside data). -/
def badAtom : Value → Bool
  | .abs _ | .loan _ | .gloan _ _ | .borrow _ _ => true
  | _ => false

/-- A value with no unknown, no loan and no misplaced `&` is a clean type at every counter (for concrete states: both
hypotheses by `decide`; the third, no loan at a sensitive position, by `decide` by default). -/
theorem tyClean_of_closed {n : Nat} {T : Value} (h : T.anyAtom badAtom = false) (hm : T.refMisplaced = false)
    (hl : T.loanMisplaced = false := by decide) : TyClean n T := by
  have hb : T.hasBorrow = false := by
    cases e : T.hasBorrow
    · rfl
    · have := Value.anyAtom_mono (Q := badAtom) (fun a ha => by cases a <;> simp_all [badAtom]) T e
      rw [h] at this; cases this
  refine ⟨⟨fun σ hσ => ?_, hm, hl⟩, fun l => ?_, hb⟩
  · have := Value.anyAtom_mono (Q := badAtom) (fun a ha => by
      cases a <;> simp_all [BEq.beq, Value.beq, badAtom]) T hσ
    rw [h] at this; cases this
  · cases e : T.hasLoan l
    · rfl
    · have := Value.anyAtom_mono (Q := badAtom) (fun a ha => by cases a <;> simp_all [badAtom]) T e
      rw [h] at this; cases this

/-- A clean type is a clean value. -/
theorem TyClean.val {n : Nat} {T : Value} (h : TyClean n T) : ValClean n T := h.1

/-! ## A place's content in a clean state is clean (mc2, docs/31 D333) -/

/-- An atom-walk that finds nothing in a value finds nothing in its sub-value at a path. -/
theorem anyAtom_follow_false {P : Value → Bool} {ss : List Step} {v u : Value} (hf : v.follow ss = some u)
    (h : v.anyAtom P = false) : u.anyAtom P = false := by
  cases e : u.anyAtom P
  · rfl
  · rw [anyAtom_of_follow ss v u hf e] at h; cases h

/-- A sub-value at a path of a clean value is clean: each clause is an atom-walk. -/
theorem ValClean.follow {n : Nat} {ss : List Step} {v u : Value} (h : ValClean n v) (hf : v.follow ss = some u) :
    ValClean n u := by
  obtain ⟨h1, h2, h3⟩ := h
  refine ⟨fun σ hσ => h1 σ (anyAtom_of_follow ss v u hf hσ), ?_, ?_⟩
  · exact anyAtom_follow_false hf h2
  · unfold Value.loanMisplaced Value.sensAny Value.rdAny Value.closAny at h3 ⊢
    simp only [Bool.or_eq_false_iff] at h3 ⊢
    exact ⟨⟨anyAtom_follow_false hf h3.1.1, anyAtom_follow_false hf h3.1.2⟩, anyAtom_follow_false hf h3.2⟩

/-- A sub-value at a path of a value with no borrow below its root has none below its own (mc12's lemma, on the side
branch `mc12-inv`): a path into a borrow enters its content, which holds none; into anything else, a part of a value
holding none. -/
theorem bbr_follow {ss : List Step} {v u : Value} (hb : v.borrowBelowRoot = false) (hf : v.follow ss = some u) :
    u.borrowBelowRoot = false := by
  cases ss with
  | nil => simp only [Value.follow, Option.some.injEq] at hf; subst hf; exact hb
  | cons s ss =>
    apply bbr_of_noBorrow
    cases e : u.hasBorrow
    · rfl
    · exfalso
      cases v with
      | borrow l w =>
        cases s <;> simp only [Value.follow, stepV, Option.bind_some, Option.bind_none, reduceCtorEq] at hf
        have := anyAtom_of_follow ss w u hf e
        simp only [Value.borrowBelowRoot] at hb
        rw [Value.hasBorrow] at hb; rw [hb] at this; cases this
      | _ =>
        have := anyAtom_of_follow (s :: ss) _ u hf e
        simp only [Value.borrowBelowRoot] at hb
        rw [Value.hasBorrow] at hb; rw [hb] at this; cases this

/-- **A place's content in a clean state is clean, and holds no borrow below its root** (mc13: the root-sensitive
clause of Ω's values, `bbr_follow`). -/
theorem StClean.content' {st : MState} {p : Place} {v : Value} (h : StClean st) (hc : ckContent st.env p = some v) :
    ValClean st.absTy.size v ∧ v.borrowBelowRoot = false := by
  unfold ckContent ckVarPos at hc
  split at hc
  · rename_i hi
    simp only [Option.bind_some, valAt] at hc
    have hne : 0 < st.env.size := by
      rcases Nat.eq_zero_or_pos st.env.size with h0 | h0
      · exfalso
        have : st.env[st.env.size - 1]! = default := by
          rw [getElem!_neg st.env (st.env.size - 1) (by omega)]
        have h0' : (default : Frame).binds.size = 0 := rfl
        rw [this, h0'] at hi; omega
      · exact h0
    have hfr : st.env[st.env.size - 1]! ∈ st.env.toList := by
      rw [getElem!_pos st.env (st.env.size - 1) (by omega)]; exact Array.getElem_mem_toList ..
    have hb : (st.env[st.env.size - 1]!).binds[(st.env[st.env.size - 1]!).binds.size - 1 - p.steps.1]! ∈
        (st.env[st.env.size - 1]!).binds.toList := by
      rw [getElem!_pos (st.env[st.env.size - 1]!).binds _ (by omega)]; exact Array.getElem_mem_toList ..
    have h1 := ((h.frame hfr).2 _ hb).1
    exact ⟨h1.1.follow hc, bbr_follow h1.2 hc⟩
  · cases hc

/-- The root-sensitive half (mc13). -/
theorem StClean.contentRoot {st : MState} {p : Place} {v : Value} (h : StClean st)
    (hc : ckContent st.env p = some v) : v.borrowBelowRoot = false := (h.content' hc).2

/-- **A place's content in a clean state is clean** (PROVED, assumes nothing): the content is a sub-value of a binding's
value of the top frame (`ckContent`), and every binding's value is clean (`StClean`). What `generalizeNeutral`'s
precondition asks of the scrutinee's content at its callers. -/
theorem StClean.content {st : MState} {p : Place} {v : Value} (h : StClean st) (hc : ckContent st.env p = some v) :
    ValClean st.absTy.size v := (h.content' hc).1

/-- An unknown held at a place of a clean state is below the counter. -/
theorem StClean.absContent {st : MState} {p : Place} {σ : Nat} (h : StClean st)
    (hc : ckContent st.env p = some (.abs σ)) : σ < st.absTy.size :=
  (h.content hc).1 σ (by simp [Value.hasAbs, Value.anyAtom, BEq.beq, Value.beq])

/-! ## A split's worlds, in order

`WorldsReach R arm m t k stS stB`: `stB` is the base of some world of the split whose snapshot is `stS`: the snapshot
itself (the first world), or the exit to `stS` from the END of an earlier world, which ran from such a base its
refinement `R c`, the join's continuation and its arm with it (`checkTail`, the continuation's runs at the arm's leaves
included). The split's inversions (`TailMatchNatInv`, `TailMatchIndInv`) give each world's base so (lead54, docs/31
D311: they had asserted the earlier world's end clean, a whole-checker claim); `MachineClean` then gives every base, and
every earlier world's end, clean (`WorldsReach.clean`). -/
inductive WorldsReach {β : Type} (R : Nat → M β) (arm : Nat → Option Term) (m : Nat) (t : Term)
    (k : Value → Value → M Unit) (stS : MState) : MState → Prop
  | base : WorldsReach R arm m t k stS stS
  | next {stB stW stJ cur stB' : MState} {c : Nat} {a : Term} {r : β} {kc : Value → Value → M Unit}
      {bw bj b₁ bx : Nat} :
      WorldsReach R arm m t k stS stB → arm c = some a → Runs (R c) stB bw r stW →
      Runs (Ochr.joinCont m t k) stW bj kc stJ → ∀ {pt : List (Value × Bool)}, Runs (Ochr.checkTail m a kc) stJ b₁ pt cur →
      TablesGrow stS cur → TabInv cur → Runs (Ochr.exitWorld ⟨stS⟩) cur bx () stB' →
      WorldsReach R arm m t k stS stB'

/-- One world's run, from a clean base grown from the snapshot, ends clean and grown from the snapshot. -/
theorem world_clean (hcl : MachineClean) {β : Type} {R : Nat → M β} {m : Nat} {t a : Term}
    {k kc : Value → Value → M Unit} {stS stB stW stJ cur : MState} {c bw bj b₁ : Nat} {r : β}
    (hR : ∀ c (A : MState), stS.absTy.size ≤ A.absTy.size → CleanIn A (R c)) (ha : TermClean stS.absTy.size a)
    (hk : KeepsCleanFrom stS k) (hB : OnAnchorC stS stB) (hr : Runs (R c) stB bw r stW) (hj : Runs (Ochr.joinCont m t k) stW bj kc stJ)
    {pt_harm : List (Value × Bool)} (harm : Runs (Ochr.checkTail m a kc) stJ b₁ pt_harm cur) : OnAnchorC stS cur := by
  have hW := ((hR c stB hB.le).run hB.clean hr).1
  obtain ⟨hJ, hkc⟩ := (hcl.joinCont m t k stW).run hW.clean hj
  have hSJ := (hB.trans hW).trans hJ
  have hC := ((hcl.checkTail m a kc stJ (ha.mono hSJ.le) ((hkc stS hk).mono hSJ.le)).run hJ.clean harm).1
  exact hSJ.trans hC

/-- **Every world's base is clean** (from `MachineClean`, at a clean snapshot, clean arms and refinements, and a
continuation keeping cleanliness). -/
theorem WorldsReach.clean (hcl : MachineClean) {β : Type} {R : Nat → M β} {arm : Nat → Option Term} {m : Nat}
    {t : Term} {k : Value → Value → M Unit} {stS : MState}
    (hR : ∀ c (A : MState), stS.absTy.size ≤ A.absTy.size → CleanIn A (R c))
    (harm : ∀ c a, arm c = some a → TermClean stS.absTy.size a) (hk : KeepsCleanFrom stS k) (hS : StClean stS) :
    ∀ {stB : MState}, WorldsReach R arm m t k stS stB → OnAnchorC stS stB
  | _, .base => OnAnchorC.refl hS
  | _, .next (c := c) h ha hr hj hc hg _ hx => by
    have hcur := world_clean hcl hR (harm c _ ha) hk (WorldsReach.clean hcl hR harm hk hS h) hr hj hc
    have hE := ((hcl.exitWorld ⟨stS⟩ _ hS hg hcur.le hcur.erased.symm).run hcur.clean hx).1
    exact hcur.trans hE

end Ochr.Meaning.Steps.Form.Master
