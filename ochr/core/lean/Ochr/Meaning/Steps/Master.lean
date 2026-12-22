import Ochr.Meaning.Steps.FormTail
import Ochr.Meaning.Steps.Column
import Ochr.Meaning.Steps.ColumnC
import Ochr.Meaning.Steps.CleanDefs
import Ochr.Meaning.Steps.GivenFree
import Ochr.Meaning.DecisionsFF
import Ochr.Meaning.Steps.EvalReads
import Ochr.Meaning.Strict.VOkCongr

/-!
# The master induction of (II): the general step, by term former (lead22, 2026-11-22; docs/31 D150)

The checker's `eval` and `checkTail` recurse on fuel (one mutual block, `Machine.lean`), so (II) for
every term is one strong induction on fuel. This file fixes the statement that induction proves, its
induction hypothesis, and the list of what remains: one named step per term former of `eval` (the 26
constructors of `Term`) and one per shape `checkTail` matches (six), each "from the induction
hypothesis at every smaller fuel, the statement at this fuel for terms of this former". The induction
itself (`master`) is proved with no `sorry`; it ASSUMES the 32 step statements, bundled as `AllSteps`.

## The statement: `EvalAt`

`EvalAt K ρ φ n t` is the evaluation step at fuel `n` for one term. It is what `Form.lean`'s `eval_sim` stated,
for one term, with TWO more hypotheses (ruling (a) of docs/31 D150; `eval_sim` is deleted, D154), without which
the statement is false:

* `ModeR st` (no head evaluation, not copying, not in place; the erased depth free, D155). `Pre` reads the state's kernel (`MState.norm`),
  which forgets the mode, so `eval_sim` quantified over every mode; but in copying mode (inside `clone`) or in
  place (a call's head) the checker's read of a place of a non-copy type leaves the place as it was, where the
  reference's plain run of the same term moves it, and the states after are not related. Smallest program:
  `let x = S(Z); let y = clone(x); x`, at the read of `x` inside `clone` (`MasterGuards`).
* the reading handed down (`tailDecl`) is none or the table's reading of the term. A sequencing form hands its
  tail its own reading; a reading handed down that is not the table's would make the checker's pre-pass erase
  a term the reference runs.

`EvalAt` does NOT take `Column.EvalSim`'s hypothesis that the aligned table leaves the term unerased: the
master statement is for every term, erased ones included (each step owns its erased case).

**What a successful run keeps** (`Kept`, ruling (e) of D150; D154): its conclusion has, beside `Out`, that the
run ends in the mode it started in, with the frames and the top frame's readings it started with. Each step
proves it from its own facts and its sub-runs' induction hypotheses, so it is no whole-machine fact about the
checker (lead22's `EvalTop` was one, and is gone).

The statement for a run in tail position, `TailAt`, is `Form.TailSim` with the entry conditions of
`EvalAt` that a typed run needs (no `hok`: `checkTail` runs typed), and `Kept` at the leaf where the
continuation runs (`TailOutK`).

**The goal's meaning is kept** (the orchestrator's ruling on docs/31 D286, built by lead48, D290): `EvalAt`'s end and
`TailAt`'s leaf, in both of its forms, conclude, inside the existential where the end's assignment `ρ'` and `Δ'` live,
`hintM { K with Δ := Δ' } ρ' st'.goal = hintM K ρ st.goal`. The check at a function's leaf compares the result's type
with the goal AS REFINED along the path, and the knot needs the result to be a member of the codomain at the original
arguments: only this clause ties the two (`Top.Leaf.fixLeafG_of`). The goal is written only by a split's refinement, a
generalisation, an η-refinement, a re-normalisation after the refinements grow, a tail `rewrite`, and the saves and
restores around a nested check and a private copy (docs/31 D288's table); a step that does not write it keeps it by
equality (`goal_kept`), and `Kern` holds it.

## The induction hypothesis, and why it has this shape

`IH K φ n`: at every fuel below `n`, at EVERY `Δ` and assignment, `EvalAt` and `TailAt` for EVERY term.
* Every fuel below: `eval (n + 1)` runs `evalAt n`, which runs `evalCore (n - 1)`, whose sub-runs are at
  `n - 2` or below through the helpers (`evalMatch`, `evalCall`, `closeBlock`, `runBody`, …); each step
  decides how far down its sub-runs are.
* Every `Δ` and assignment: a sub-run after the first starts under the extension the earlier ones
  handed on (`Ext`: `ρ'`, `Δ'`), as the fragment's `let` and `;` cases take their tails' hypotheses
  (`FragLet.letF_core`'s `ihw`). The other fields of the context (`dm`, `Γ`, `C`, `D`, `Λ`, `cur`) stay
  fixed within one check: a recursive function's stage changes `C` and `cur` (column `R`), but only
  between checks, outside this induction (the knot's induction on the bound is outside it).
* Both statements in one induction: `checkTail`'s default case runs `eval`, and `eval` reaches
  `checkTail` through `.fix` (`checkFix`), so the two are mutually recursive on fuel; one strong
  induction on the conjunction covers both, and no second induction is needed.
* Typed and untyped runs alike: an in-place call runs the callee's body untyped (`runBody`), so the
  hypothesis covers `typed = false`, with the strict run's success (`hok`) as its entry condition.
* The decision table: `DecTab K.D st'` at the END of each sub-run, which every step gets from its own
  end by `DecTab.back` (the checker's runs only extend the tables), the callee's body in place included.

The erased depth (ruling (b) of D150, applied in D155): the statements hold at EVERY erased depth (`ModeR`), so
the hypothesis covers the sub-runs one depth down: an erased term's `evalCore` (`inStatement`), the body of a
function whose calls are erased (`withErasedIf`), `clone`/`peek`'s operand (`withErased`). What it does NOT cover:
a sub-run in copying mode or in place (`clone`/`peek`'s operand under `withCopying`, a call's head); those steps
need their own statement (`clone`/`peek` of a place reads in place on both sides).
-/

namespace Ochr.Meaning.Steps.Form.Master

/-- A place the checker reads directly: no positional projection `q.i` (which it runs as the one-constructor match
naming the field, D81 [Proj], `projIn`; a number's `.0` included, conservatively). Read by the direct place read (`MasterPlace`) and, since
main's D145, by the end-of-body match inversions (`TailMatchNatInv`, `TailMatchIndInv`). -/
def _root_.Ochr.Place.Direct : Place → Prop
  | .var _ => True
  | .deref q => q.Direct
  | .field _ q => q.Direct
  | .proj _ _ => False


open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-! ## What a successful run keeps -/

theorem _root_.Ochr.Meaning.Steps.Form.ModeEq.rfl' (a : MState) : ModeEq a a := ⟨rfl, rfl, rfl, rfl⟩

theorem _root_.Ochr.Meaning.Steps.Form.ModeEq.symm {a b : MState} (h : ModeEq a b) : ModeEq b a :=
  ⟨h.headEval.symm, h.copying.symm, h.inPlace.symm, h.erased.symm⟩

theorem _root_.Ochr.Meaning.Steps.Form.ModeEq.trans {a b c : MState} (h₁ : ModeEq a b) (h₂ : ModeEq b c) : ModeEq a c :=
  ⟨h₁.headEval.trans h₂.headEval, h₁.copying.trans h₂.copying, h₁.inPlace.trans h₂.inPlace,
    h₁.erased.trans h₂.erased⟩

/-- Two states in the plain mode are in one mode. -/
theorem _root_.Ochr.Meaning.Steps.Form.ModeEq.of_modes {a b : MState} (ha : Mode a) (hb : Mode b) : ModeEq a b :=
  ⟨ha.headEval.trans hb.headEval.symm, ha.copying.trans hb.copying.symm, ha.inPlace.trans hb.inPlace.symm,
    ha.erased.trans hb.erased.symm⟩

/-- **The mode at any erased depth** (ruling (b) of docs/31 D150; D155): no head evaluation, not copying, not in
place; the erased depth is FREE. `EvalAt` and `TailAt` are stated at it, because the checker runs every erased
term (`inStatement`), a function body whose calls are erased (`withErasedIf`) and `clone`'s operand one depth
down, and the hypothesis must cover those sub-runs. The checker reads the depth only in the runtime checks K2/K3
(`atRuntime`) and the capture-move checks (`readPlace`, `capture`), each of which rejects at depth `0` only; the
reference reads none of them (D155). -/
structure ModeR (st : MState) : Prop where
  headEval : st.headEval = false
  copying : st.copying = false
  inPlace : st.inPlace = false
  /-- The reading mode (lead164's (L), the orchestrator's ruling of 23 December): the checker's decision procedure
  reads a variable beyond its explicit scope from the top frame only when `liveScope` is set (`Decide.placeDecl`),
  and the checker sets it only inside `withLive`, which restores it, also on failure. With it set, `sortOf` of a
  Π-type value whose term reads a variable beyond its captures reads the state's top frame, where the decision
  table's `piSort` reads `.other` (`PiSortTableG`'s counterexample). Kept across a run by `Kept.live`, across a
  bookkeeping stretch by `Kern.liveScope`. -/
  liveScope : st.liveScope = false

theorem _root_.Ochr.Meaning.Steps.Form.Mode.toR {st : MState} (h : Mode st) (hl : st.liveScope = false) : ModeR st :=
  ⟨h.headEval, h.copying, h.inPlace, hl⟩

/-- The mode across a stretch whose reading mode is given. -/
theorem ModeR.of_modeEq {a b : MState} (hm : ModeR a) (h : ModeEq a b) (hl : a.liveScope = b.liveScope) : ModeR b :=
  ⟨h.headEval ▸ hm.headEval, h.copying ▸ hm.copying, h.inPlace ▸ hm.inPlace, hl ▸ hm.liveScope⟩

/-- The mode across a bookkeeping stretch: the kernel carries the reading mode. -/
theorem ModeR.of_kern {a b : MState} (hm : ModeR a) (hk : Kern a b) (h : ModeEq a b) : ModeR b :=
  hm.of_modeEq h hk.liveScope

/-- **What a successful run keeps** (docs/31 D154; ruling (e) of D150): the mode it started in, its frames
(their number), and the top frame's readings. A conjunct of `EvalAt`'s conclusion beside `Out`, and of
`TailAt`'s at the leaf: each step proves it from its own facts and its sub-runs' induction hypotheses. -/
structure Kept (a b : MState) : Prop where
  mode : ModeEq a b
  size : b.env.size = a.env.size
  top : DecideScope.topReadings b = DecideScope.topReadings a
  /-- The [Rec] stack (R1, docs/31 D284): a run produces it and the next sub-run's entry condition `RecTie` reads it, so
  the run CONCLUDES it kept. True of every successful run: only `checkFix` pushes an entry, and only at a top-level
  definition's check; `recCheck` keeps a singleton `cands` or fails; `restoreKeep` and `exitWorld` restore the saved
  stack; `sealedType?`'s `tests := false` is on its private copy. -/
  stack : b.recStack = a.recStack
  /-- The reading mode (`ModeR.liveScope`): the checker writes `liveScope` only in `withLive`, which restores it. -/
  live : b.liveScope = a.liveScope

theorem Kept.rfl' (a : MState) : Kept a a := ⟨ModeEq.rfl' a, rfl, rfl, rfl, rfl⟩

theorem Kept.trans {a b c : MState} (h₁ : Kept a b) (h₂ : Kept b c) : Kept a c :=
  ⟨h₁.mode.trans h₂.mode, h₂.size.trans h₁.size, h₂.top.trans h₁.top, h₂.stack.trans h₁.stack, h₂.live.trans h₁.live⟩

/-- Bookkeeping that keeps the kernel and the mode keeps what `Kept` asks. -/
theorem Kept.of_kern {a b : MState} (hk : Kern a b) (hm : ModeEq a b) : Kept a b :=
  ⟨hm, (ColumnC.size_of_erase hk.env).symm, (ColumnC.topReadings_kern hk).symm, hk.recStack.symm, hk.liveScope.symm⟩

/-- The mode across a run that keeps what `Kept` asks. -/
theorem ModeR.of_kept {a b : MState} (hm : ModeR a) (h : Kept a b) : ModeR b :=
  hm.of_modeEq h.mode h.live.symm

/-! ## R1: the [Rec] stack's tie to the function under check (docs/31 D284) -/

/-- **The functions under check, as the context knows them** (MIXED; docs/31 D205, D218; moved from `UnderCheck` by
lead47 for R1): a global on the checker's [Rec] stack is `K.cur`'s. `callFn` closes a call off at once when its head is
on the stack (D135, `Machine.underCheck`), and the context knows the function under check only as `K.cur`. -/
def RecCurG (K : RunCtx) (st : MState) : Prop :=
  ∀ h : String, st.recStack.any (·.fn == .gfn h) = true → K.cur.map (·.1) = some h

/-- **The recursion's rank** (MIXED; a condition on the assignment against the checker's [Rec] stack; moved from
`MasterCall` by lead47 for R1). While the definition `n` is checked at the stage bound `b` (`K.cur = some (n, b)`), every
[Rec] entry of the checker's state for it records, at each surviving decreasing position, an unknown whose value has
rank at most `b`: a call of `n` the check tests against the entry then lands where the stage-`b` closure is the
function, its decreasing argument a strict part of a value of rank at most `b`. -/
def RecRankG (K : RunCtx) (ρ : Assignment) (st : MState) : Prop :=
  ∀ (n : String) (b : Nat), K.cur = some (n, b) → ∀ ctx ∈ st.recStack, ctx.fn = .gfn n →
    ∀ (j σ : Nat), j ∈ ctx.cands → ctx.entries[j]? = some (some σ) → semRank (ρ σ) ≤ b

/-- **R1: the [Rec] stack is tied to the function under check** (the orchestrator's ruling R1, 2026-11-28; docs/31 D253
item 3, D284): an ENTRY CONDITION of `EvalAt` and `TailAt`, not a fact about every state. The stack is empty exactly
when `K.cur = none`, and otherwise holds `K.cur`'s global and nothing else (`glob`, `cur`, `on`: `RecCurG` both ways), at
a rank the bound in `K.cur` speaks of (`rank`, D247's plan), its entries naming unknowns below the counter (`below`, so
the rank moves along an extension). Without it `hsteps` was false as quantified: at a junk `K.cur` naming an earlier
global with an empty stack the checker runs a call in place where the reference applies the junk closure, and at the
top's own context of a recursive definition with its entry missing the checker runs the unchecked body in place where
the reference applies the stage closure; both are excluded by `on`. Supplied at each item's start: a constant's check
empties the stack (`K.cur = none`); a `by` function's check pushes its entry alone (`FixStartAt`). Passed through every
step: within a check the stack never changes (`Kept.stack`, `Kern.recStack`). -/
structure RecTie (K : RunCtx) (ρ : Assignment) (st : MState) : Prop where
  glob : ∀ ctx ∈ st.recStack, ∃ g, ctx.fn = .gfn g
  cur : RecCurG K st
  on : ∀ g, K.cur.map (·.1) = some g → st.recStack.any (·.fn == .gfn g) = true
  rank : RecRankG K ρ st
  below : ∀ ctx ∈ st.recStack, ∀ (j σ : Nat), ctx.entries[j]? = some (some σ) → σ < st.absTy.size
  /-- every candidate decreasing position on the stack is the context's (lead149; lead146's report §3 item 3): `checkFix`
  pushes `[j]` for the `by` position `j` (`Machine.lean`'s `cands := [j]`), which the context names (`RunCtx.curDec`), and
  `recCheck` only filters. What `recCheck_rank_lt` reads to bound the decreasing argument by the stage bound. -/
  cands : ∀ ctx ∈ st.recStack, ∀ i ∈ ctx.cands, K.curDec = some i

/-- **The tie moves to a later state of the same check**: the stack the same, the unknowns only grown, the assignment
the same on the old ones; any `Δ` (no clause reads it). -/
theorem RecTie.move {K : RunCtx} {ρ ρ' : Assignment} {Δ' : Nat → TyS} {st st' : MState} (h : RecTie K ρ st)
    (hs : st'.recStack = st.recStack) (ha : st.absTy.size ≤ st'.absTy.size)
    (hag : ∀ σ, σ < st.absTy.size → ρ' σ = ρ σ) : RecTie { K with Δ := Δ' } ρ' st' where
  glob := by rw [hs]; exact h.glob
  cur := fun g hg => h.cur g (by rw [hs] at hg; exact hg)
  on := fun g hg => by rw [hs]; exact h.on g hg
  rank := fun n b hc ctx hctx hfn j σ hj he => by
    rw [hs] at hctx
    rw [hag σ (h.below ctx hctx j σ he)]
    exact h.rank n b hc ctx hctx hfn j σ hj he
  below := fun ctx hctx j σ he => by
    rw [hs] at hctx; exact Nat.lt_of_lt_of_le (h.below ctx hctx j σ he) ha
  cands := fun ctx hctx => by rw [hs] at hctx; exact h.cands ctx hctx

/-- The tie across bookkeeping (one kernel). -/
theorem RecTie.of_kern {K : RunCtx} {ρ : Assignment} {st st' : MState} (h : RecTie K ρ st) (hk : Kern st st') :
    RecTie K ρ st' :=
  h.move (Δ' := K.Δ) hk.recStack.symm (by rw [hk.absTy]; exact Nat.le_refl _) fun _ _ => rfl

/-- The tie across a sub-run: its extension and what it kept. -/
theorem RecTie.of_ext {K : RunCtx} {ρ ρ' : Assignment} {Δ' : Nat → TyS} {π π' : Nat → Nat} {st st' : MState}
    (h : RecTie K ρ st) (he : Ext K ρ π st st' ρ' Δ' π') (hs : st'.recStack = st.recStack) :
    RecTie { K with Δ := Δ' } ρ' st' :=
  h.move hs he.abs fun σ hσ => (he.agree σ hσ).1

/-- The tie at an empty stack with no function under check (a constant's check). -/
theorem RecTie.nil {K : RunCtx} {ρ : Assignment} {st : MState} (hc : K.cur = none) (hs : st.recStack = []) :
    RecTie K ρ st where
  glob := by rw [hs]; intro _ h; cases h
  cur := fun g hg => by rw [hs] at hg; cases hg
  on := fun g hg => by rw [hc] at hg; cases hg
  rank := fun n b hcur => by rw [hc] at hcur; cases hcur
  below := by rw [hs]; intro _ h; cases h
  cands := by rw [hs]; intro _ h; cases h

/-- The tie gives the call phase's two entry conditions (`CallFnGW`): `RecCurG`, and `RecRankG` at every site. -/
theorem RecTie.recCur {K : RunCtx} {ρ : Assignment} {st : MState} (h : RecTie K ρ st) : RecCurG K st := h.cur

/-! ## The statements -/

/-- **The hint names only the state's unknowns** (the lead's ruling on docs/31 D176, D179): every unknown of the
handed-down type is below the counter. The same condition `absBelow` puts on the term, on the other thing a run is
handed. In tail position an untyped `let`/`;` hands its tail the hint after its first sub-run has extended the
assignment above the counter, and moving the tail's run back (`runT_congrA`) needs the hint's meaning unchanged. -/
def HintBelow (hint : Option Value) (n : Nat) : Prop := ∀ T, hint = some T → ∀ σ, T.hasAbs σ = true → σ < n

theorem hintBelow_none (n : Nat) : HintBelow none n := fun _ h => by cases h

theorem HintBelow.mono {hint : Option Value} {a b : Nat} (h : HintBelow hint a) (hab : a ≤ b) : HintBelow hint b :=
  fun T hT σ hσ => Nat.lt_of_lt_of_le (h T hT σ hσ) hab

/-- A clean hint names only the state's unknowns. -/
theorem OptTyClean.hintBelow {hint : Option Value} {n : Nat} (h : OptTyClean n hint) : HintBelow hint n :=
  fun T hT σ hσ => (h T hT).1.1 σ hσ

/-- **A deferred call type means the reference's result type** (the lead's ruling on docs/31 D180; D183): for a run
of a CALL from a state with the deferral flag set (`deferCallTy`: how an untyped `let` of a call starts it,
`Machine.LetCallInvU`), a pair `(P, ws)` the end state records (`callTyLater`), `P` a Π-type with `|ds|`
domains, reads at its codomain (`CodeMeaning.paramTy`, as `Env.hintAt` reads a lazily typed binding) as the
reference's result type `R`. Vacuous for every other term and every other start. Restated at main's D130 (machine12):
`evalAt` clears the record when every evaluation starts, so the premise "the record clear at the start" is gone (a
record at the end was left by this run; before D130 a run could end with a stale one, `LaterGuards`). -/
def LaterOk (K : RunCtx) (ρ : Assignment) (t : Term) (st st' : MState) (R : TyS) : Prop :=
  (∃ f as hd, t = .call f as hd) → st.deferCallTy = true →
    ∀ caps hs ds cod rd ws, st'.callTyLater = some (.tPi caps (.pi hs ds cod) rd, ws) →
      K.M.paramTy ρ (.tPi caps (.pi hs ds cod) rd) ws ds.length = R

theorem laterOk_of_not_call {K : RunCtx} {ρ : Assignment} {t : Term} {st st' : MState} {R : TyS}
    (ht : ∀ f as hd, t ≠ .call f as hd) : LaterOk K ρ t st st' R :=
  fun ⟨f, as, hd, e⟩ => absurd e (ht f as hd)

/-- `LaterOk` where the run leaves no record (an erased call runs on a private copy, which puts back the record its
`evalAt` cleared at the start: lead65, docs/31 D358). -/
theorem laterOk_of_clear {K : RunCtx} {ρ : Assignment} {t : Term} {st st' : MState} {R : TyS}
    (h : st'.callTyLater = none) : LaterOk K ρ t st st' R :=
  fun _ _ _ _ _ _ _ _ e => by rw [h] at e; cases e

/-- **The run promises its type** (the lead's ruling (ii) on D185, built by lead28, docs/31 D190): a typed run, or an
untyped one whose type is wanted (`wantTy`, what `evalAt` reads) and not deferred (`deferCallTy` clear; a deferred
call's type is `LaterOk`'s). -/
def TyWanted (typed : Bool) (st : MState) : Prop := typed = true ∨ (st.wantTy = true ∧ st.deferCallTy = false)

/-- **A successful run ends with the deferral flag clear** (the lead's ruling (2) on D185; lead28, docs/31 D190; restated by
machine12 at main's D130, docs/31 D191, the lead's ruling (c): the premise "the flag clear at the start" dropped, since
`evalAt` consumes the flag when every evaluation starts). Checker; READ TRUE, UNPROVED: an induction over the whole
mutual block (every function keeps the flag clear; only the `let` sets it, immediately before an `eval` that consumes
it; a failure inside a `try` resumes from the state at the `try`, the state living inside `M`'s success result). The
`;` step will need it where its tail starts in the state its first part ends in. Guarded in `Steps/MasterKind.lean`. -/
def DeferClearG : Prop :=
  ∀ (n : Nat) (typed : Bool) (t : Term) (hint given : Option Value) (st st' : MState) (bh : Nat) (r : Value × Option Value),
    Runs (Ochr.eval n typed t hint given) st bh r st' → st'.deferCallTy = false

/-! ## The goal clause (the ruling on docs/31 D286; D288's plan, built by lead48, D290) -/

/-- `hintM` at a hint that is not D124's deferred form: its meaning as a type value. -/
theorem hintM_of_none {K : RunCtx} {ρ : Assignment} {T : Value} (h : deferredHint? T = none) :
    hintM K ρ (some T) = Value.tyS K.dm K.M K.Γ ρ T := by
  simp only [hintM, h]

/-- `hintM` at D124's deferred hint: the codomain of the function type at the arguments (docs/31 D243). -/
theorem hintM_of_some {K : RunCtx} {ρ : Assignment} {T P : Value} {ws : List Value} (h : deferredHint? T = some (P, ws)) :
    hintM K ρ (some T) = K.M.paramTy ρ P ws (piArity P) := by
  simp only [hintM, h]

/-- **The hint means the same across an extension** (docs/31 D180): a hint naming only unknowns below `n`
(`HintBelow`, D179) has the same meaning at an assignment and `Δ` that agree with the old ones below `n`, as
every extension a step hands on does (`Ext.agree`). The reason `EvalAt` assumes `HintBelow`: an untyped `let`/`;`
in tail position hands its tail the hint after its first sub-run extended the assignment. (Moved here from
`MasterUntyped` by lead48: the goal clause rests on it.) -/
theorem hintM_congrA {K : RunCtx} {ρ ρ₁ : Assignment} {Δ₁ : Nat → TyS} {hint : Option Value} {n : Nat}
    (hb : HintBelow hint n) (hag : ∀ σ, σ < n → ρ₁ σ = ρ σ ∧ Δ₁ σ = K.Δ σ) :
    hintM { K with Δ := Δ₁ } ρ₁ hint = hintM K ρ hint := by
  cases hint with
  | none => rfl
  | some T =>
    have hT : ∀ σ, T.anyAtom (· == .abs σ) = true → AgreeA K Δ₁ ρ ρ₁ σ := fun σ hσ => by
      obtain ⟨a, d⟩ := hag σ (hb T rfl σ hσ)
      exact ⟨a.symm, d.symm⟩
    cases hd : deferredHint? T with
    | none =>
      rw [hintM_of_none hd, hintM_of_none hd]
      show TyS.plain (Value.mean K.dm (codeMeaning { K with Δ := Δ₁ }) K.Γ ρ₁ (fun _ => .err) (.plain TyM.err) T).asTy =
        TyS.plain (Value.mean K.dm (codeMeaning K) K.Γ ρ (fun _ => .err) (.plain TyM.err) T).asTy
      rw [meanV_eq_mean { K with Δ := Δ₁ } ρ₁, meanV_eq_mean K ρ, meanV_congrA K Δ₁ ρ ρ₁ _ T _ hT]
    | some Pw =>
      obtain ⟨P, ws⟩ := Pw
      -- the deferred hint (docs/31 D243): its function type and arguments are atoms of the hint
      rw [hintM_of_some hd, hintM_of_some hd]
      exact (paramTy_congrA K Δ₁ ρ ρ₁ P ws (piArity P)
        (fun σ h => hT σ ((deferredHint?_atoms hd _).1 h)) (fun σ h => hT σ ((deferredHint?_atoms hd _).2 h))).symm

/-- **The goal names only the state's unknowns** (`Pre`'s (WF6), `Refd.goal`; docs/31 D179). -/
theorem _root_.Ochr.Meaning.Steps.Form.Pre.goalBelow {K : RunCtx} {ρ : Assignment} {st : MState} (hp : Pre K ρ st) :
    HintBelow st.goal st.absTy.size :=
  fun G hG σ hσ => hp.inv.2.2.2.2.1.1 σ (MState.Refd.goal G hG hσ)

/-- **A step that does not write the goal keeps its meaning** (the one lemma most steps pass the clause on with): the
goal the same, the assignment and `Δ` extended. -/
theorem goal_kept {K : RunCtx} {ρ ρ' : Assignment} {Δ' : Nat → TyS} {π π' : Nat → Nat} {st st' : MState}
    (hp : Pre K ρ st) (he : Ext K ρ π st st' ρ' Δ' π') (hg : st'.goal = st.goal) :
    hintM { K with Δ := Δ' } ρ' st'.goal = hintM K ρ st.goal := by
  rw [hg]; exact hintM_congrA hp.goalBelow he.agree

/-! ## The general statement's TWELFTH change (lead87, MEASURED on `spine-lead87-temps`, RULING-87-4): the values waiting
across a sub-evaluation keep their meanings -/

/-- The temporary at frame `f`, index `i` (`Temps.tempAt`'s reading, stated here to keep the import light). -/
def tempAtM (s : MState) (f i : Nat) : Option Value := (s.env[f]?).bind fun fr => fr.temps[i]?

/-- **A waiting value its parent vouches for** (lead89, RULING-89-1): it holds no loan and no mark, and no borrow below
its root. The clause asks it of the entry's temporaries (a PREMISE, per temporary: the parent says it of the values it
names, from `EvalRetLFG` for a value an evaluation returned) and concludes it of the exit's (so it chains). Nothing is
claimed of a temporary nobody vouches for (the discarded value `dropValue` pushes). -/
def WaitOk (w : Value) : Prop := w.hasLoanOrMark = false ∧ w.borrowBelowRoot = false

/-- **What a waiting temporary becomes across a run** (the TWELFTH change, ADOPTED in its two-case form, RULING-88-1,
-2): from `w` at the entry to `w'` at the exit, EITHER
(a) the same held label, `⊥` kept `⊥`, vouched for again (`WaitOk`, lead89), and every meaning the parent reads it at
    kept: read at a good reference result `r`
    (it means `r.1` at `r.2` under the entry's ρ, Δ, π), it means `r.1` at `r.2` under the exit's ρ', Δ', π'; OR
(b) the entry value held a label and the exit value is `⊥`: its borrow was ENDED. The checker does this only inside a
    private copy, where [Access]'s refusal to end a borrow a value in flight holds is off (D106, `Machine.lean`
    `endTopLoan`, `if (← get).privateDepth == 0`): `CurrentState.TwoPhase`, `SubM(&*x, 0, LeZero(*x))`, accepted, ends
    the waiting `&*x` inside the proof's copy; the copy's restore (`restoreKeep`: `env := saved.env`) puts it back. Every
    parent that holds a value across a sub-run refuses case (b) by its own test, at every depth (lead88's attack,
    `TLAttacks88`, `TLAttacks88b`): the call ([Call] `callFn`: an argument `⊥` at the call point), the constructor (its
    tail: a field's returned borrow TYPE at a field not declared one; no field declared a borrow). So the clause does
    not carry the private depth: no step consumes "(b) never at depth 0" (rows TL02 record it).
About the checker's two states and two assignments alone (RULING-87-4). NOT a corollary of `Rel`: `SimEq` ties a
label-holder to the reference's parked temporary (`pushTempShaped (fun _ => v) l`, a constant, the parent's `r.1`) at
the ADMISSIBLE futures and at the checker's STORED type; this clause speaks at the run's future and at `r.2` (OPEN.md). -/
def TempKept (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (ρ' : Assignment) (Δ' : Nat → TyS)
    (π' : Nat → Nat) (w w' : Value) : Prop :=
  (Value.heldLabel w' = Value.heldLabel w ∧ (w = .bot → w' = .bot) ∧ WaitOk w' ∧
    ∀ r : Res, Strict.GoodRes K.dm.read r → meanV K ρ (fun l => φ (π l)) r.2 w = r.1 →
      meanV { K with Δ := Δ' } ρ' (fun l => φ (π' l)) r.2 w' = r.1) ∨
  ((Value.heldLabel w).isSome ∧ w' = .bot)

theorem WaitOk.bot : WaitOk .bot := ⟨rfl, rfl⟩

/-- The exit value of a kept temporary is vouched for again (case (a) concludes it; case (b) is `⊥`). -/
theorem TempKept.waitOk {K : RunCtx} {ρ ρ' : Assignment} {φ : Future} {π π' : Nat → Nat} {Δ' : Nat → TyS}
    {w w' : Value} (h : TempKept K ρ φ π ρ' Δ' π' w w') : WaitOk w' := by
  rcases h with ⟨-, -, hw, -⟩ | ⟨-, rfl⟩
  · exact hw
  · exact WaitOk.bot

theorem TempKept.refl (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) {w : Value} (hw : WaitOk w) :
    TempKept K ρ φ π ρ K.Δ π w w :=
  .inl ⟨rfl, id, hw, fun _ _ h => h⟩

theorem TempKept.trans {K : RunCtx} {ρ ρ₁ ρ₂ : Assignment} {φ : Future} {π π₁ π₂ : Nat → Nat} {Δ₁ Δ₂ : Nat → TyS}
    {w w₁ w₂ : Value} (h₁ : TempKept K ρ φ π ρ₁ Δ₁ π₁ w w₁) (h₂ : TempKept { K with Δ := Δ₁ } ρ₁ φ π₁ ρ₂ Δ₂ π₂ w₁ w₂) :
    TempKept K ρ φ π ρ₂ Δ₂ π₂ w w₂ := by
  rcases h₁ with ⟨hl₁, hb₁, -, hm₁⟩ | ⟨hs₁, rfl⟩
  · rcases h₂ with ⟨hl₂, hb₂, hw₂, hm₂⟩ | ⟨hs₂, rfl⟩
    · exact .inl ⟨hl₂.trans hl₁, fun h => hb₂ (hb₁ h), hw₂, fun r hg hm => hm₂ r hg (hm₁ r hg hm)⟩
    · exact .inr ⟨hl₁ ▸ hs₂, rfl⟩
  · rcases h₂ with ⟨-, hb₂, -, -⟩ | ⟨hs₂, rfl⟩
    · exact .inr ⟨hs₁, hb₂ rfl⟩
    · exact .inr ⟨hs₁, rfl⟩

/-- **The waiting temporaries across a run** (the TWELFTH change): every temporary of `st` below the profile `F` that is
vouched for (`WaitOk`: no loan, no mark, no borrow below its root; lead89, RULING-89-1) is at `st'` at the SAME frame and
index, and is what `TempKept` allows, vouched for again (a pointwise frame rule: a parent reads any list of (frame,
index, result) it holds, the constructor's earlier fields, a call's head and arguments, and says of each that it is
vouched for: every value a parent pushes is one an evaluation returned, `EvalRetLFG`). -/
def TempsMeanBelow (F : List Nat) (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st st' : MState)
    (ρ' : Assignment) (Δ' : Nat → TyS) (π' : Nat → Nat) : Prop :=
  ∀ (f i : Nat) (w : Value), i < F.getD f 0 → tempAtM st f i = some w → WaitOk w →
    ∃ w', tempAtM st' f i = some w' ∧ TempKept K ρ φ π ρ' Δ' π' w w'

/-- The profile: each frame's number of temporaries (`Temps.prof`). -/
def profM (s : MState) : List Nat := s.env.toList.map (·.temps.size)

/-- **The clause with a FLOOR** (RULING-87-6 (b), the third fact's shape, `RelBelow F`): `TempsMeanBelow F` asks it only
of the temporaries below the profile `F`. `EvalAt` (through `OutG`/`OutL`) and the tail forms' leaf take the ENTRY'S WHOLE
PROFILE (`TempsMean`; rows TM01 0 in 9,195 evaluations, TM02L 0 in 273 leaves); the call family's facts take
`subTop (n+1)` of it, `popFrame` its `dropLast`, `assignPlace` `subTop 1` (their roles in `Temps/IH.lean`); a parent
chains floors by `TempsMeanBelow.trans` at one floor and `TempsMeanBelow.mono` down to a smaller one. -/
def TempsMean (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st st' : MState) (ρ' : Assignment)
    (Δ' : Nat → TyS) (π' : Nat → Nat) : Prop :=
  TempsMeanBelow (profM st) K ρ φ π st st' ρ' Δ' π'

/-- A smaller floor. -/
theorem TempsMeanBelow.mono {F F' : List Nat} {K : RunCtx} {ρ ρ' : Assignment} {φ : Future} {π π' : Nat → Nat}
    {st st' : MState} {Δ' : Nat → TyS} (hF : ∀ f, F'.getD f 0 ≤ F.getD f 0)
    (h : TempsMeanBelow F K ρ φ π st st' ρ' Δ' π') : TempsMeanBelow F' K ρ φ π st st' ρ' Δ' π' :=
  fun f i w hi => h f i w (Nat.lt_of_lt_of_le hi (hF f))

/-- At one floor the clause is transitive. -/
theorem TempsMeanBelow.trans {F : List Nat} {K : RunCtx} {ρ ρ₁ ρ₂ : Assignment} {φ : Future} {π π₁ π₂ : Nat → Nat}
    {st st₁ st₂ : MState} {Δ₁ Δ₂ : Nat → TyS} (h₁ : TempsMeanBelow F K ρ φ π st st₁ ρ₁ Δ₁ π₁)
    (h₂ : TempsMeanBelow F { K with Δ := Δ₁ } ρ₁ φ π₁ st₁ st₂ ρ₂ Δ₂ π₂) : TempsMeanBelow F K ρ φ π st st₂ ρ₂ Δ₂ π₂ :=
  fun f i w hi hw ho => by
    obtain ⟨w₁, hw₁, hk₁⟩ := h₁ f i w hi hw ho
    obtain ⟨w₂, hw₂, hk₂⟩ := h₂ f i w₁ hi hw₁ hk₁.waitOk
    exact ⟨w₂, hw₂, hk₁.trans hk₂⟩

/-- The whole-profile clause chains where the middle state's profile covers the entry's (an evaluation keeps the profile:
the third fact, `TempsKept`). -/
theorem TempsMean.trans {K : RunCtx} {ρ ρ₁ ρ₂ : Assignment} {φ : Future} {π π₁ π₂ : Nat → Nat} {st st₁ st₂ : MState}
    {Δ₁ Δ₂ : Nat → TyS} (h₁ : TempsMean K ρ φ π st st₁ ρ₁ Δ₁ π₁)
    (h₂ : TempsMean { K with Δ := Δ₁ } ρ₁ φ π₁ st₁ st₂ ρ₂ Δ₂ π₂) (hP : ∀ f, (profM st).getD f 0 ≤ (profM st₁).getD f 0) :
    TempsMean K ρ φ π st st₂ ρ₂ Δ₂ π₂ :=
  TempsMeanBelow.trans h₁ (TempsMeanBelow.mono hP h₂)

/-- The same kernel holds the same temporaries. -/
theorem tempAtM_of_kern {a b : MState} (hk : Kern a b) (f i : Nat) : tempAtM a f i = tempAtM b f i := by
  have h := congrArg (fun e : Env => (e[f]?).bind fun fr => fr.temps[i]?) hk.env
  simp only [Env.erase_get?] at h
  cases ha : a.env[f]? <;> cases hb : b.env[f]? <;> simp_all [tempAtM]

/-- The clause across kernel-equal ends. -/
theorem TempsMean.of_kern {K : RunCtx} {ρ ρ' : Assignment} {φ : Future} {π π' : Nat → Nat} {st₀ st₁ st st' : MState}
    {Δ' : Nat → TyS} (h₀ : Kern st st₀) (h₁ : Kern st₁ st') (h : TempsMean K ρ φ π st₀ st₁ ρ' Δ' π') :
    TempsMean K ρ φ π st st' ρ' Δ' π' :=
  fun f i w hi hw ho => by
    have hp : profM st = profM st₀ := by
      have := congrArg (fun e : Env => e.toList.map (·.temps.size)) h₀.env
      simpa [profM, Env.erase, Frame.erase, Function.comp_def] using this
    rw [tempAtM_of_kern h₀] at hw
    rw [hp] at hi
    obtain ⟨w', hw', hk'⟩ := h f i w hi hw ho
    exact ⟨w', by rw [← tempAtM_of_kern h₁]; exact hw', hk'⟩

/-- **(α) A value's meaning is stable under an extension the run produces** (lead87, PROVED): its unknowns below the
entry's counter, its loans below the entry's label counter; from `meanV_congrA` (the assignment and `Δ`) and
`meanV_congr` (the future, the globals unlabelled). Needs no cleanliness. -/
theorem meanV_ext_stable {K : RunCtx} {ρ ρ' : Assignment} {Δ' : Nat → TyS} {π π' : Nat → Nat} {st st' : MState}
    (φ : Future) (hK : ∀ n, (K.C.global n).2.label = none) (he : Ext K ρ π st st' ρ' Δ' π') (T : TyS) (v : Value)
    (hab : ∀ σ, v.anyAtom (· == .abs σ) = true → σ < st.absTy.size) (hl : ∀ l, v.hasLoanM l → l < st.nextLoan) :
    meanV { K with Δ := Δ' } ρ' (fun l => φ (π' l)) T v = meanV K ρ (fun l => φ (π l)) T v := by
  rw [meanV_congr { K with Δ := Δ' } ρ' (fun l => φ (π' l)) (fun l => φ (π l)) T v hK
    (fun l h => by simp only [he.ren l (hl l h)])]
  exact (meanV_congrA K Δ' ρ ρ' (fun l => φ (π l)) v T fun σ h =>
    let ⟨e1, e2⟩ := he.agree σ (hab σ h); ⟨e1.symm, e2.symm⟩).symm

/-- What the invariant says of a temporary (as `MasterCtor.bounds_of_values` of any value of Ω): its unknowns below the
counter, its loans below the label counter. -/
theorem tempBounds_of_pre {K : RunCtx} {ρ : Assignment} {st : MState} (hp : Pre K ρ st) (f i : Nat) (w : Value)
    (hw : tempAtM st f i = some w) :
    (∀ σ, w.anyAtom (· == .abs σ) = true → σ < st.absTy.size) ∧ (∀ l, w.hasLoanM l → l < st.nextLoan) := by
  obtain ⟨fr, hfr, hi⟩ : ∃ fr, st.env[f]? = some fr ∧ fr.temps[i]? = some w := by
    unfold tempAtM at hw
    cases h : st.env[f]? with
    | none => rw [h] at hw; cases hw
    | some fr => rw [h] at hw; exact ⟨fr, rfl, hw⟩
  have hmem : w ∈ Env.values st.env := by
    unfold Env.values
    refine List.mem_map.mpr ⟨.temp f i, temp_mem_allPos _ _ _ fr w hfr hi, ?_⟩
    rw [valAt_temp_eq, hfr]; simp [hi]
  have hwn : w ∈ Env.values st.norm.env := by
    show w ∈ Env.values st.env.erase; rw [values_erase]; exact hmem
  exact ⟨fun σ hσ => hp.inv.wf6.1 σ (.val w hwn hσ), fun l hl => hp.labels l ⟨w, hmem,
    Value.anyAtom_mono (fun a ha => by simp [ha]) w hl⟩⟩

/-- The clause at a run that changes nothing (the same state, no extension). -/
theorem TempsMean.refl (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st : MState) :
    TempsMean K ρ φ π st st ρ K.Δ π :=
  fun _ _ w _ hw ho => ⟨w, hw, TempKept.refl K ρ φ π ho⟩

/-- **The clause where the run leaves the waiting temporaries as they are** (by (α)): every temporary of the entry at
the exit unchanged, its unknowns and loans below the entry's counters. -/
theorem TempsMean.of_same {K : RunCtx} {ρ ρ' : Assignment} {φ : Future} {π π' : Nat → Nat} {st st' : MState}
    {Δ' : Nat → TyS} (hK : ∀ n, (K.C.global n).2.label = none) (he : Ext K ρ π st st' ρ' Δ' π')
    (hsame : ∀ f i w, tempAtM st f i = some w → tempAtM st' f i = some w)
    (hb : ∀ f i w, tempAtM st f i = some w →
      (∀ σ, w.anyAtom (· == .abs σ) = true → σ < st.absTy.size) ∧ (∀ l, w.hasLoanM l → l < st.nextLoan)) :
    TempsMean K ρ φ π st st' ρ' Δ' π' :=
  fun f i w _ hw ho => ⟨w, hsame f i w hw, .inl ⟨rfl, id, ho, fun r _ hm => by
    rw [meanV_ext_stable φ hK he r.2 w (hb f i w hw).1 (hb f i w hw).2]; exact hm⟩⟩

/-- The same, the bounds from `Pre` at the entry and the globals unlabelled from its context. -/
theorem TempsMean.of_pre {K : RunCtx} {ρ ρ' : Assignment} {φ : Future} {π π' : Nat → Nat} {st st' : MState}
    {Δ' : Nat → TyS} (hp : Pre K ρ st) (he : Ext K ρ π st st' ρ' Δ' π')
    (hsame : ∀ f i w, tempAtM st f i = some w → tempAtM st' f i = some w) : TempsMean K ρ φ π st st' ρ' Δ' π' :=
  TempsMean.of_same hp.ctx.noLabel he hsame (tempBounds_of_pre hp)

/-- **`Out` with the goal's meaning kept** (the ruling on docs/31 D286): at the extended context and assignment, the end
state's goal means what the start's goal meant. The conclusion of the column forms `CoreSimK`, `EvalSimK` and of the full
tail form `TailOutK`. -/
def OutG (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st st' : MState) (s : SState)
    (x : SM Res) (v : Value) (T? : Option Value) : Prop :=
  ∃ (ρ' : Assignment) (Δ' : Nat → TyS) (π' : Nat → Nat) (r : Res) (s' : SState),
    Ext K ρ π st st' ρ' Δ' π' ∧ x s = some (r, s') ∧
    meanV { K with Δ := Δ' } ρ' (fun l => φ (π' l)) r.2 v = r.1 ∧
    (∀ T, T? = some T → AgreeOwed K v → StrAgree { K with Δ := Δ' } ρ' T r.2) ∧
    r.2.label = (Value.heldLabel v).map π' ∧
    Pre { K with Δ := Δ' } ρ' (st'.withTempT v T?) ∧
    Rel { K with Δ := Δ' } ρ' φ π' (st'.withTempT v T?) s' ∧
    hintM { K with Δ := Δ' } ρ' st'.goal = hintM K ρ st.goal ∧ TempsMean K ρ φ π st st' ρ' Δ' π'

theorem OutG.out {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st st' : MState} {s : SState}
    {x : SM Res} {v : Value} {T? : Option Value} (h : OutG K ρ φ π st st' s x v T?) : Out K ρ φ π st st' s x v T? :=
  let ⟨ρ', Δ', π', r, s', he, hx, hm, ha, hl, hp, hr, _⟩ := h
  ⟨ρ', Δ', π', r, s', he, hx, hm, ha, hl, hp, hr⟩

/-- `Out` of a run that leaves the goal as it was gives `OutG` (`goal_kept`). -/
theorem OutG.of_out {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st st' : MState} {s : SState}
    {x : SM Res} {v : Value} {T? : Option Value} (hp : Pre K ρ st) (hg : st'.goal = st.goal)
    (hT : ∀ ρ' Δ' π', Ext K ρ π st st' ρ' Δ' π' → TempsMean K ρ φ π st st' ρ' Δ' π')
    (h : Out K ρ φ π st st' s x v T?) : OutG K ρ φ π st st' s x v T? :=
  let ⟨ρ', Δ', π', r, s', he, hx, hm, ha, hl, hp', hr⟩ := h
  ⟨ρ', Δ', π', r, s', he, hx, hm, ha, hl, hp', hr, goal_kept hp he hg, hT ρ' Δ' π' he⟩

/-- `OutG` carries across the bookkeeping around a step (`Out.of_kern`; `Kern` holds the goal and the unknowns). -/
theorem OutG.of_kern {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st₀ st₁ st st' : MState} {s : SState}
    {x : SM Res} {v : Value} {T? : Option Value} (h₀ : Kern st st₀) (h₁ : Kern st₁ st')
    (h : OutG K ρ φ π st₀ st₁ s x v T?) : OutG K ρ φ π st st' s x v T? := by
  obtain ⟨ρ', Δ', π', r, s', he, hx, hm, ha, hl, hp, hr, hg, hT⟩ := h
  refine ⟨ρ', Δ', π', r, s', ⟨?_, ?_, ?_, ?_⟩, hx, hm, ha, hl, hp.of_kern (h₁.withTempT v T?), hr.of_kern (h₁.withTempT v T?),
    by rw [← h₁.goal, h₀.goal]; exact hg, hT.of_kern h₀ h₁⟩
  · rw [h₀.absTy, ← h₁.absTy]; exact he.abs
  · rw [h₀.nextLoan, ← h₁.nextLoan]; exact he.lab
  · intro σ hσ; rw [h₀.absTy] at hσ; exact he.agree σ hσ
  · intro l hl; rw [h₀.nextLoan] at hl; exact he.ren l hl

/-- **`Out` with the deferred type** (the lead's rulings on D180, D183): `Out`, and inside its existential, at its
extended context and assignment, `LaterOk` for the run of `t`, and the goal's meaning kept (the ruling on docs/31 D286;
D290). `EvalAt`'s conclusion. Its clause R4 (ruling (ii) on D185: where the run promises its type, `TyWanted`, a missing
type reads as the reference's, `T? = none → r.2.m = err`) is DELETED (lead60, docs/31 D342): its only consumers were the
`let` steps, relating a binding with no type, and since main's D158 a `let` binds its value at a type or a deferred one
in every run (an internal error otherwise: `LetInvD`, `LetInvDUn`, `LetCallInvU` conclude it), so nothing consumed it. -/
def OutL (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st st' : MState) (s : SState)
    (x : SM Res) (v : Value) (T? : Option Value) (t : Term) : Prop :=
  ∃ (ρ' : Assignment) (Δ' : Nat → TyS) (π' : Nat → Nat) (r : Res) (s' : SState),
    Ext K ρ π st st' ρ' Δ' π' ∧ x s = some (r, s') ∧
    meanV { K with Δ := Δ' } ρ' (fun l => φ (π' l)) r.2 v = r.1 ∧
    (∀ T, T? = some T → AgreeOwed K v → StrAgree { K with Δ := Δ' } ρ' T r.2) ∧
    r.2.label = (Value.heldLabel v).map π' ∧
    Pre { K with Δ := Δ' } ρ' (st'.withTempT v T?) ∧
    Rel { K with Δ := Δ' } ρ' φ π' (st'.withTempT v T?) s' ∧
    LaterOk { K with Δ := Δ' } ρ' t st st' r.2 ∧
    hintM { K with Δ := Δ' } ρ' st'.goal = hintM K ρ st.goal ∧ TempsMean K ρ φ π st st' ρ' Δ' π'

theorem OutL.out {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st st' : MState} {s : SState}
    {x : SM Res} {v : Value} {T? : Option Value} {t : Term} (h : OutL K ρ φ π st st' s x v T? t) :
    Out K ρ φ π st st' s x v T? :=
  let ⟨ρ', Δ', π', r, s', he, hx, hm, ha, hl, hp, hr, _⟩ := h
  ⟨ρ', Δ', π', r, s', he, hx, hm, ha, hl, hp, hr⟩

theorem OutL.outG {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st st' : MState} {s : SState}
    {x : SM Res} {v : Value} {T? : Option Value} {t : Term} (h : OutL K ρ φ π st st' s x v T? t) :
    OutG K ρ φ π st st' s x v T? :=
  let ⟨ρ', Δ', π', r, s', he, hx, hm, ha, hl, hp, hr, _, hg', hT⟩ := h
  ⟨ρ', Δ', π', r, s', he, hx, hm, ha, hl, hp, hr, hg', hT⟩

/-- `OutL` of a step for a term that is not a call (`LaterOk` is vacuous there). -/
theorem OutL.of_out {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st st' : MState} {s : SState}
    {x : SM Res} {v : Value} {T? : Option Value} {t : Term} (ht : ∀ f as hd, t ≠ .call f as hd)
    (h : OutG K ρ φ π st st' s x v T?) : OutL K ρ φ π st st' s x v T? t :=
  let ⟨ρ', Δ', π', r, s', he, hx, hm, ha, hl, hp, hr, hg, hT⟩ := h
  ⟨ρ', Δ', π', r, s', he, hx, hm, ha, hl, hp, hr, laterOk_of_not_call ht, hg, hT⟩

/-- `EvalAt`'s conclusion read as `Out`'s (every consumer but the `let` of a call). -/
theorem outK_of_outLK {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st st' : MState} {s : SState}
    {x : SM Res} {v : Value} {T? : Option Value} {t : Term} (h : OutL K ρ φ π st st' s x v T? t ∧ Kept st st') :
    Out K ρ φ π st st' s x v T? ∧ Kept st st' :=
  ⟨h.1.out, h.2⟩

/-- R3 (the general statement's ninth change, lead80, docs/31 D412): a value that is no borrow has every type's kind. -/
theorem _root_.Ochr.Value.KindOf.of_notBorrow {v : Value} {T? : Option Value} (h : ∀ l c, v ≠ .borrow l c) :
    v.KindOf T? :=
  fun _ _ l c e => absurd e (h l c)

theorem _root_.Ochr.Value.KindOf.none (v : Value) : v.KindOf none := fun _ e => by cases e

/-- `EvalAt`'s conclusion read as `OutG`'s. -/
theorem outGK_of_outLK {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st st' : MState} {s : SState}
    {x : SM Res} {v : Value} {T? : Option Value} {t : Term} (h : OutL K ρ φ π st st' s x v T? t ∧ Kept st st' ∧ v.KindOf T?) :
    OutG K ρ φ π st st' s x v T? ∧ Kept st st' ∧ v.KindOf T? :=
  ⟨h.1.outG, h.2⟩

/-- A step for a term that is not a call concludes `EvalAt`'s form from `OutG`'s. -/
theorem outLK_of_outK {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st st' : MState} {s : SState}
    {x : SM Res} {v : Value} {T? : Option Value} {t : Term} (ht : ∀ f as hd, t ≠ .call f as hd)
    (h : OutG K ρ φ π st st' s x v T? ∧ Kept st st' ∧ v.KindOf T?) : OutL K ρ φ π st st' s x v T? t ∧ Kept st st' ∧ v.KindOf T? :=
  ⟨OutL.of_out ht h.1, h.2⟩

/-- The unknowns a term names in its embedded values, closed under the unknowns the checker's type of each names (the
closure `MState.Refd.dep` takes). -/
inductive _root_.Ochr.Term.AbsReach (st : MState) (t : Term) : Nat → Prop
  | base (σ : Nat) : t.anyAtom (· == .abs σ) = true → Term.AbsReach st t σ
  | dep (σ : Nat) (T : Value) (τ : Nat) : Term.AbsReach st t σ → st.absTy[σ]? = some T → T.hasAbs τ = true →
      Term.AbsReach st t τ

/-- **An unknown TYPED at `st`** (RULING-75-PREMISE, docs/31 D390; membership added by RULING-76-T3, D392): below the
counter, the context's type of it the checker's CURRENT type (`deltaOf`), with a level (`Asg.absLv`'s clause), and the
assignment's value a MEMBER of it (`TypedAssignment.mem`'s clause): exactly what `Asg` asks of a REFERENCED unknown.
Without membership `StepVal` could not be met (`ValsP` gives membership OR `moved`; `stepVal_pre_fails`). -/
def TypedAt (K : RunCtx) (ρ : Assignment) (st : MState) (σ : Nat) : Prop :=
  σ < st.absTy.size ∧ K.Δ σ = deltaOf K ρ st σ ∧ (MState.absTyM K.dm K.M K.Γ ρ st σ).level.isSome ∧
    ρ σ ∈ₛ[K.dm.read] MState.absTyM K.dm K.M K.Γ ρ st σ

/-- **Every unknown a term's embedded values name, and every one their types name, is typed at `st`** (the general
statement's EIGHTH change, docs/31 D390: the entry condition `StepVal`'s `Asg` and type's agreement need at an unknown
the state does not reference). -/
def _root_.Ochr.Term.EmbTyped (K : RunCtx) (ρ : Assignment) (st : MState) (t : Term) : Prop :=
  ∀ σ, t.AbsReach st σ → TypedAt K ρ st σ

theorem _root_.Ochr.Term.AbsReach.of_absTy {st st₀ : MState} {t : Term} (h : st₀.absTy = st.absTy) {σ : Nat}
    (hr : t.AbsReach st σ) : t.AbsReach st₀ σ := by
  induction hr with
  | base σ hσ => exact .base σ hσ
  | dep σ T τ _ hT hτ ih => exact .dep σ T τ ih (h ▸ hT) hτ

/-- Typedness reads the table of unknowns' types only. -/
theorem _root_.Ochr.Term.EmbTyped.of_absTy {K : RunCtx} {ρ : Assignment} {st st₀ : MState} {t : Term}
    (h : st₀.absTy = st.absTy) (he : t.EmbTyped K ρ st) : t.EmbTyped K ρ st₀ := fun σ hr => by
  obtain ⟨h1, h2, h3, h4⟩ := he σ (hr.of_absTy h.symm)
  refine ⟨h ▸ h1, ?_, ?_, ?_⟩
  · rw [h2]; unfold deltaOf; rw [h]
  · unfold MState.absTyM at h3 ⊢; rw [h]; exact h3
  · unfold MState.absTyM at h4 ⊢; rw [h]; exact h4

/-- A sub-term's embedded unknowns are among its parent's. -/
theorem _root_.Ochr.Term.EmbTyped.sub {K : RunCtx} {ρ : Assignment} {st : MState} {t u : Term}
    (hs : ∀ σ, u.anyAtom (· == .abs σ) = true → t.anyAtom (· == .abs σ) = true) (he : t.EmbTyped K ρ st) :
    u.EmbTyped K ρ st := fun σ hr => he σ (by
  induction hr with
  | base σ hσ => exact .base σ (hs σ hσ)
  | dep σ T τ _ hT hτ ih => exact .dep σ T τ ih hT hτ)

/-- A term naming no unknown is typed at every state. -/
theorem _root_.Ochr.Term.EmbTyped.of_noAbs {K : RunCtx} {ρ : Assignment} {st : MState} {t : Term}
    (h : ∀ σ, t.anyAtom (· == .abs σ) = false) : t.EmbTyped K ρ st := fun σ hr => by
  exfalso
  induction hr with
  | base σ hσ => rw [h σ] at hσ; cases hσ
  | dep _ _ _ _ _ _ ih => exact ih

/-- **Typedness moves to a state whose table agrees on the OLD entries, under an assignment and `Δ` agreeing on the
old unknowns** (lead76, docs/31 D391; PROVED): every unknown reached at the new state is reached at the old one (the
old entries are the same), hence typed there, hence old; the meaning of its entry reads only unknowns its closure
reaches, on which the two contexts agree (`meanV_congrA`). -/
theorem _root_.Ochr.Term.EmbTyped.of_oldSame {K : RunCtx} {ρ ρ' : Assignment} {Δ' : Nat → TyS} {st st' : MState}
    {t : Term} (hold : ∀ σ, σ < st.absTy.size → st'.absTy[σ]? = st.absTy[σ]?)
    (hag : ∀ σ, σ < st.absTy.size → ρ' σ = ρ σ ∧ Δ' σ = K.Δ σ) (he : t.EmbTyped K ρ st) :
    t.EmbTyped { K with Δ := Δ' } ρ' st' := by
  have hreach : ∀ σ, t.AbsReach st' σ → t.AbsReach st σ := by
    intro σ hr
    induction hr with
    | base σ hσ => exact .base σ hσ
    | dep σ T τ _ hT hτ ih =>
      rw [hold σ (he σ ih).1] at hT
      exact .dep σ T τ ih hT hτ
  intro σ hr
  have hr0 := hreach σ hr
  obtain ⟨h1, h2, h3, h4⟩ := he σ hr0
  have hT : st.absTy[σ]? = some st.absTy[σ] := Array.getElem?_eq_getElem h1
  have hT' : st'.absTy[σ]? = some st.absTy[σ] := (hold σ h1).trans hT
  have hagT : ∀ τ, (st.absTy[σ]).anyAtom (· == .abs τ) = true → AgreeA K Δ' ρ ρ' τ := fun τ hτ => by
    obtain ⟨a, d⟩ := hag τ (he τ (.dep σ _ τ hr0 hT hτ)).1
    exact ⟨a.symm, d.symm⟩
  have hmean : Value.mean K.dm (codeMeaning { K with Δ := Δ' }) K.Γ ρ' (fun _ => .err) (.plain TyM.err) st.absTy[σ] =
      Value.mean K.dm (codeMeaning K) K.Γ ρ (fun _ => .err) (.plain TyM.err) st.absTy[σ] := by
    rw [meanV_eq_mean { K with Δ := Δ' } ρ', meanV_eq_mean K ρ, meanV_congrA K Δ' ρ ρ' _ _ _ hagT]
  refine ⟨(Array.getElem?_eq_some_iff.mp hT').1, ?_, ?_, ?_⟩
  · show Δ' σ = deltaOf { K with Δ := Δ' } ρ' st' σ
    rw [(hag σ h1).2, h2]
    unfold deltaOf
    rw [hT, hT']
    show TyS.plain _ = TyS.plain _
    rw [hmean]
  · unfold MState.absTyM at h3 ⊢
    rw [hT] at h3
    rw [hT']
    unfold Value.tyM at h3 ⊢
    show (Value.mean K.dm (codeMeaning { K with Δ := Δ' }) K.Γ ρ' (fun _ => .err) (.plain TyM.err) st.absTy[σ]).asTy.level.isSome
    rw [hmean]
    exact h3
  · unfold MState.absTyM at h4 ⊢
    rw [hT] at h4
    rw [hT', (hag σ h1).1]
    unfold Value.tyM at h4 ⊢
    show ρ σ ∈ₛ[K.dm.read]
      (Value.mean K.dm (codeMeaning { K with Δ := Δ' }) K.Γ ρ' (fun _ => .err) (.plain TyM.err) st.absTy[σ]).asTy
    rw [hmean]
    exact h4

/-- The state with a value in flight, or not. -/
def _root_.Ochr.MState.withTemp? (st : MState) : Option (Value × Option Value) → MState
  | none => st
  | some (v, T?) => st.withTempT v T?

/-- **A machine function keeps typedness** (lead75, RULING-75-TYPED; docs/31 D390): after a successful run of `x`, under
an extension that agrees on the old unknowns, with `Pre` at both ends (each with or without a value in flight), every
unknown a term's embedded values name (closed under the types) that was typed at the start is typed at the end. Where
`x` leaves the old entries of the table of unknowns' types as they are, this is immediate from `EmbTyped.of_absTy` and
the extension's agreement; the checker rewrites an old entry only by a substitution a recorded equation justifies (a
refinement, a generalisation), a renormalisation, or a restore. -/
def KeepsTyped {α : Type} (x : M α) : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (π : Nat → Nat) (st st' : MState) (b : Nat) (a : α) (ρ' : Assignment)
    (Δ' : Nat → TyS) (π' : Nat → Nat) (t : Term) (w w' : Option (Value × Option Value)),
    Pre K ρ (st.withTemp? w) → Runs x st b a st' → Ext K ρ π st st' ρ' Δ' π' →
    Pre { K with Δ := Δ' } ρ' (st'.withTemp? w') → t.EmbTyped K ρ st → t.EmbTyped { K with Δ := Δ' } ρ' st'

/-- **A machine function leaves the OLD entries of the table of unknowns' types as they are** (CHECKER alone; lead76,
docs/31 D391): after a successful run, every entry below the start's counter is the start's. What a function that
never substitutes into the table's types outside a restore satisfies: new entries are only pushed (`freshAbs`), and a
restore (`restoreKeep`, `restoreNames`, `exitWorld`) puts the old entries back as saved. -/
def KeepsOldTy {α : Type} (x : M α) : Prop :=
  ∀ (st st' : MState) (b : Nat) (a : α), Runs x st b a st' → ∀ σ, σ < st.absTy.size → st'.absTy[σ]? = st.absTy[σ]?

/-- **`KeepsTyped` from the checker-alone `KeepsOldTy`** (PROVED, lead76): the extension agrees on the old unknowns,
and typedness reads only the old entries (`EmbTyped.of_oldSame`). Neither end's `Pre` is used. -/
theorem keepsTyped_of_keepsOldTy {α : Type} {x : M α} (h : KeepsOldTy x) : KeepsTyped x := by
  intro K ρ π st st' b a ρ' Δ' π' t w w' _ hrun hext _ he
  exact he.of_oldSame (h st st' b a hrun) hext.agree

/-- **The checker's functions keep typedness** (mixed, NEW, lead75, RULING-75-PREMISE, RULING-75-TYPED; docs/31 D390;
READ TRUE, UNPROVED; to be proved once on the machine lane as `machineGrows`/`machineKeeps` were): the ONE fact every
composite step takes to re-establish `EmbTyped` at a later sub-run, one clause per machine function that runs between
two sub-runs. Four clauses rest on the checker-alone `OldTyKeptM` (`typedKeptG_of`, lead76, docs/31 D391); the other
three (`eval`, `generalizeNeutral`, `etaInPlace`) rewrite old entries by a substitution whose new unknowns a record
names (`neutrals`, `etaRefs`). -/
def TypedKeptG : Prop :=
  (∀ n typed u hint given, KeepsTyped (Ochr.eval n typed u hint given)) ∧
  (∀ n v T?, KeepsTyped (Ochr.dropValue n v T?)) ∧
  (∀ m p, KeepsTyped (do Ochr.natScrutinee m p; Ochr.accessPath m p; Ochr.accessNeutralHead m p)) ∧
  (∀ m p ty, KeepsTyped (do Ochr.abstractMatchCheck p ty; Ochr.accessPath m p; Ochr.accessNeutralHead m p)) ∧
  (∀ m p v, KeepsTyped (Ochr.generalizeNeutral m p v)) ∧
  (∀ m p ty, KeepsTyped (Ochr.scrutType m p ty)) ∧
  (∀ m σ d ps, KeepsTyped (Ochr.etaInPlace m σ d ps))

/-! ### The constructor's two seams that run between its sub-runs (lead81, `Steps/MasterCtor.lean`; moved here at the
landing, lead82, so that their typedness clauses are `OldTyKeptM`'s) -/

/-- Seam 1: `evalCtor`'s lines before the field loop. Returns the declaration, the parameters known before the
fields, and the written parameters' values. -/
def ctorHead (fuel : Nat) (typed : Bool) (ty : String) (c : Nat) (h : Hint) (pts as : List Term)
    (hint : Option Value) : M (IndDecl × Array (Option Value) × Array Value × Bool × Bool) := do
  let d ← Ochr.lookupInd ty
  if d.declaring then err (d.declaringMsg s!"the constructor {h.name}")
  if d.abstract && (← Ochr.atRuntime) then
    err s!"[K3] the constructor {h.name} of the abstract type {ty} at runtime, outside model code (an `implemented by` body, or a function taking or returning an unsized value)"
  let some (_, fields) := d.ctors[c]? | err s!"{ty} has no constructor {c}"
  if fields.length != as.length then err s!"{h.name} takes {fields.length} fields, given {as.length}"
  let np := d.params.length
  if !pts.isEmpty && pts.length != np then err s!"{h.name} takes {np} parameters, given {pts.length}"
  let (evs, etys) ← Ochr.evalParams fuel ty pts typed
  if typed && !pts.isEmpty then Ochr.checkParams fuel d ty evs etys
  let hint ← if pts.isEmpty then Ochr.forceHint fuel hint else pure hint
  let sol : Array (Option Value) := if !pts.isEmpty then evs.map some else match hint with
    | some (.tInd m ps) => if m == ty && ps.length == np then (ps.map some).toArray else Array.replicate np none
    | _ => Array.replicate np none
  let stmtC ← Ochr.ctorIsProof ty
  let want ← Ochr.wanted
  pure (d, sol, evs, stmtC, want)

/-- Seam 2: field `i`'s hint (`evalCtor`'s `fh`): its declared type at the known parameters and the earlier fields'
values, on a private copy, where `Ochr.argTakesHint` says the field takes one. -/
def ctorHintRun (fuel : Nat) (typed : Bool) (d : IndDecl) (sol : Array (Option Value)) (c i : Nat)
    (earlier : List Value) (a : Term) : M (Option Value) := do
  if ← Ochr.argTakesHint fuel typed false a then Ochr.fieldTypeAt fuel d sol c i earlier else pure none

/-- **Four of `TypedKeptG`'s seven clauses rest on a fact about the checker alone** (lead76, docs/31 D391): `dropValue`,
the two scrutinee accesses and `scrutType` leave the old entries of the table as they are (`OldTyKeptM`, CHECKER,
swept: `lake exe sweep --typed`), so their clauses are `keepsTyped_of_keepsOldTy`. -/
def OldTyKeptM : Prop :=
  (∀ n v T?, KeepsOldTy (Ochr.dropValue n v T?)) ∧
  (∀ m p, KeepsOldTy (do Ochr.natScrutinee m p; Ochr.accessPath m p; Ochr.accessNeutralHead m p)) ∧
  (∀ m p ty, KeepsOldTy (do Ochr.abstractMatchCheck p ty; Ochr.accessPath m p; Ochr.accessNeutralHead m p)) ∧
  (∀ m p ty, KeepsOldTy (Ochr.scrutType m p ty)) ∧
  -- lead81, RULING-81-L1 (rows Q08, Q09, gating; Q08b, Q09b report a new unknown an old entry names): the constructor's
  -- prefix and a field's private hint computation (a private copy's exit keeps the new entries and restores the rest);
  -- `CtorOldTyKeptM` beside this fact until the landing (lead82)
  (∀ (m : Nat) (typed : Bool) (ty : String) (c : Nat) (h : Hint) (pts as : List Term) (hint : Option Value),
    KeepsOldTy (ctorHead m typed ty c h pts as hint)) ∧
  (∀ (m : Nat) (typed : Bool) (d : IndDecl) (sol : Array (Option Value)) (c i : Nat) (earlier : List Value)
    (a : Term), KeepsOldTy (ctorHintRun m typed d sol c i earlier a))

/-- `TypedKeptG` from the checker-alone `OldTyKeptM` and the three clauses that rewrite old entries (`eval`,
`generalizeNeutral`, `etaInPlace`: a recorded substitution). PROVED. -/
theorem typedKeptG_of (hO : OldTyKeptM) (hE : ∀ n typed u hint given, KeepsTyped (Ochr.eval n typed u hint given))
    (hG : ∀ m p v, KeepsTyped (Ochr.generalizeNeutral m p v)) (hEt : ∀ m σ d ps, KeepsTyped (Ochr.etaInPlace m σ d ps)) :
    TypedKeptG :=
  ⟨hE, fun n v T? => keepsTyped_of_keepsOldTy (hO.1 n v T?), fun m p => keepsTyped_of_keepsOldTy (hO.2.1 m p),
    fun m p ty => keepsTyped_of_keepsOldTy (hO.2.2.1 m p ty), hG, fun m p ty => keepsTyped_of_keepsOldTy (hO.2.2.2.1 m p ty),
    hEt⟩

/-- **The entry conditions the nine Master-side statement forms share** (lead94, RULING-94-2 (2): the thirteenth change's
(i), the factoring): `Pre`, the [Rec] tie, the relation, the model's invariant, the embedded values' condition, the
unknowns below the counter, the embedded values typed; then the form's own conclusion `C`. ONE curried definition, so
that `intro` and application see through it (no site changed); a later premise is added as a conjunct of one of these
fields, so that only the sites of that field change. Used by `EvalAt`, `EvalAtO`, `EvalAtH`, `TailAt`, `CoreSimK`,
`EvalSimK` (here), `CoreSimKT` (MasterPlace), `EvalAtIf` (MasterCall), `EvalAtWhen` (MatchLend). Column's `EvalSim` and
`CoreSim` (the fragment's forms) carry another block (no tie, no typed embedded values) and are left as they are.

THE EMBEDDED VALUES' CONDITION (lead123): every value embedded in the term meets `Strict.ValsE`: `ValsP` (as before) AND
is SOUND (`Strict.VOk K ρ φ true`, the semantic invariant on values: `Strict/VOk.lean`). The conjunct is POINTWISE (one
predicate under `valsOk`), so that the projections to subterms, generic in the predicate, carry it unchanged; the
halves are `valsP_of_E` and `vok_of_E`. `ValsP` follows from `VOk` at a label-free value (`Strict.VOk_valsP`) and is
kept until that is used everywhere. The extension a step hands on keeps both (`ValsCongrA`, restated at `ValsE`; the
soundness half is `Strict.vok_congrA`). The named facts that take the induction hypothesis together with the entry
(`CallHeadArgsG`, `CallHeadArgsPlaceG`, `LemmaCallRunG`, `BlockCallPtG`, `SealRerunG`) take the same `ValsE`, so that
their derivations can hand it on. -/
def EntryC (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st : MState) (s : SState) (t : Term)
    (C : Prop) : Prop :=
  Pre K ρ st → RecTie K ρ st → Rel K ρ φ π st s → Strict.SGood K.dm K.Γ φ s →
    t.valsOk (Strict.ValsE K ρ φ) → t.absBelow st.absTy.size → t.EmbTyped K ρ st → t.CurHeadOnly K → C

/-- The entry condition's `ValsP` half (lead123). -/
theorem valsP_of_E {K : RunCtx} {ρ : Assignment} {φ : Future} {t : Term} (h : t.valsOk (Strict.ValsE K ρ φ)) :
    t.valsOk (Strict.ValsP K ρ φ) :=
  valsOk_mono (fun _ h => h.1) t h

/-- The entry condition's soundness half (lead123). -/
theorem vok_of_E {K : RunCtx} {ρ : Assignment} {φ : Future} {t : Term} (h : t.valsOk (Strict.ValsE K ρ φ)) :
    t.valsOk (Strict.VOk K ρ φ true) :=
  valsOk_mono (fun _ h => h.2) t h

/-- **The evaluation step at fuel `n`, for one term**: from a state in the plain mode at any erased depth
(`ModeR`) with a frame,
whose handed-down reading, if any, is the table's reading of `t`, meeting `Pre` and the [Rec] stack's tie to the function
under check (`RecTie`, R1, docs/31 D284: an ENTRY CONDITION, the orchestrator's ruling), CLEAN (`EvalClean`, lead55, docs/31
D312: the state clean, the term's embedded values with no misplaced `&`, the hint a clean type; what `MachineClean.eval`
asks, so a step storing a returned type gets it clean from that fact at its own sub-run, and nothing new is concluded;
as `EvalAt` stood, `LetPushG` read FALSE at a returned `Eq(&Nat, 0, 0)` and `StepVal` at an embedded one, D310), related
to a good reference state, the checker's successful run of `eval` makes the reference's run of `t` succeed (`Out`, with the deferred
type a call records: `OutL`, D183), and the run keeps the mode, the frames, the top frame's readings and the [Rec] stack
(`Kept`). -/
def EvalAt (K : RunCtx) (ρ : Assignment) (φ : Future) (n : Nat) (t : Term) : Prop :=
  ∀ (st st' : MState) (typed : Bool) (hint : Option Value) (v : Value) (T? : Option Value) (s : SState)
    (π : Nat → Nat),
    UcEntry K typed st → ModeR st → (typed = true → st.tailNext = false) → 0 < st.env.size →
    (st.tailDecl = none ∨ (st.tailDecl = some (K.D.declOf (DecideScope.topReadings st) t) ∧ ReadsAt st t)) →
    EntryC K ρ φ π st s t (HintBelow hint st.absTy.size → EvalClean K.Γ st t hint →
    t.hasHolePrim = false →
    (typed = false → (runT K ρ φ st.tailNext (hintM K ρ hint) t s).isSome) →
    DecTab K.D st' →
    ∀ (given : Option Value), OptTyClean st.absTy.size given →
    ∀ bh, Runs (Ochr.eval n typed t hint given) st bh (v, T?) st' →
    OutL K ρ φ π st st' s (runT K ρ φ st.tailNext (hintM K ρ hint) t) v T? t ∧ Kept st st' ∧ v.KindOf T?)

/-- **The forms the reference hints and an unchecked run may not** (lead85, the general statement's eleventh change): the
argument forms (`Term.argHinted`: a constructor, an embedded value, `rewrite`, `rewriteR`, a hole) but a constructor whose
parameters its hint gives. The reference hands each of them a type at a field, an argument, `S`'s argument and (a
constructor or an embedded value) a write's right-hand side, as the TYPED checker does (D119); the UNTYPED checker hands
one only where the run reads it (`readsHint`), which at these forms it does not (with no borrow parameter: `typeRead`
false). At the constructor the checker does hint (no parameters written, some declared) the reference reads its hint too. -/
def _root_.Ochr.Term.hintOpen (Γ : List IndDecl) : Term → Bool
  | .ctor ty _ _ ps _ => !ps.isEmpty || (match Γ.find? (·.name == ty) with | some d => d.params.isEmpty | none => true)
  | .val _ => true
  | .prim n _ => n == "rewrite" || n == "rewriteR" || n == "hole"
  | _ => false

/-- **The evaluation step's OPEN case** (lead85, the general statement's ELEVENTH change, docs/31 D427): `EvalAt` with the
reference's hint an argument `H` of the statement, at the one place it is not the checker's: an UNCHECKED run handed NO
hint at a form the reference hints (`Term.hintOpen`). There the statement holds at ANY `H` at which the reference's run
succeeds (its entry condition), since the checker's run reads no hint it is not given. `EvalAt` is the case `H` the
checker's hint's meaning; the two together are `EvalAtH` (`evalAtH_iff`). Before the change the parents that hand such a
form a type the checker does not (a constructor's field, D419; `S`'s argument; a write's right-hand side, D426; a call's
argument) met the induction hypothesis at the reference's run at `err`, which the reference FAILS where it tests the
value at the hint (`⋆`, a sealed program: `strictVal`), and each patched the seam with a stated class. -/
def EvalAtO (K : RunCtx) (ρ : Assignment) (φ : Future) (n : Nat) (t : Term) : Prop :=
  t.hintOpen K.Γ = true →
  ∀ (st st' : MState) (H : TyS) (v : Value) (T? : Option Value) (s : SState) (π : Nat → Nat),
    UcEntry K false st → ModeR st → 0 < st.env.size →
    (st.tailDecl = none ∨ (st.tailDecl = some (K.D.declOf (DecideScope.topReadings st) t) ∧ ReadsAt st t)) →
    EntryC K ρ φ π st s t (EvalClean K.Γ st t none →
    t.hasHolePrim = false →
    (runT K ρ φ st.tailNext H t s).isSome →
    DecTab K.D st' →
    ∀ (given : Option Value), OptTyClean st.absTy.size given →
    ∀ bh, Runs (Ochr.eval n false t none given) st bh (v, T?) st' →
    OutL K ρ φ π st st' s (runT K ρ φ st.tailNext H t) v T? t ∧ Kept st st' ∧ v.KindOf T?)

/-- The open case is vacuous at a form the reference does not hint. -/
theorem EvalAtO.of_closed {K : RunCtx} {ρ : Assignment} {φ : Future} {n : Nat} {t : Term}
    (h : t.hintOpen K.Γ = false) : EvalAtO K ρ φ n t :=
  fun ho => absurd ho (by rw [h]; decide)

/-- The open case from the closed one at a form whose reference run reads no hint at all (the same run, type included,
at every hint): the closed case at no hint (`hintM none`) is the open case at every `H`. -/
theorem EvalAtO.of_hintEq {K : RunCtx} {ρ : Assignment} {φ : Future} {n : Nat} {t : Term} (hE : EvalAt K ρ φ n t)
    (heq : ∀ (tl : Bool) (H : TyS), runT K ρ φ tl H t = runT K ρ φ tl (hintM K ρ none) t) : EvalAtO K ρ φ n t := by
  intro _ st st' H v T? s π hue hm hne htd hp hrt hr hS hv hab het hcho hec hnh hok hD given hgc bh h
  rw [heq] at hok ⊢
  exact hE st st' false none v T? s π hue hm (fun e => absurd e (by decide)) hne htd hp hrt hr hS hv hab het hcho
    (hintBelow_none _) hec hnh (fun _ => hok) hD given hgc bh h

/-- **The general statement as ONE statement** (lead85, the eleventh change, D427): the evaluation step with the
reference's hint `H` an argument, tied to the checker's hint (`H` its meaning) except at an unchecked run handed none at a
form the reference hints (`Term.hintOpen`), where `H` is any hint at which the reference's run succeeds. It is carried as
its two cases, `EvalAt` (the tie's first disjunct) and `EvalAtO` (its second), so that every consumer of the closed case
reads it as before (`evalAtH_iff`). -/
def EvalAtH (K : RunCtx) (ρ : Assignment) (φ : Future) (n : Nat) (t : Term) : Prop :=
  ∀ (st st' : MState) (typed : Bool) (hint : Option Value) (H : TyS) (v : Value) (T? : Option Value) (s : SState)
    (π : Nat → Nat),
    (H = hintM K ρ hint ∨ (typed = false ∧ hint = none ∧ t.hintOpen K.Γ = true)) →
    UcEntry K typed st → ModeR st → (typed = true → st.tailNext = false) → 0 < st.env.size →
    (st.tailDecl = none ∨ (st.tailDecl = some (K.D.declOf (DecideScope.topReadings st) t) ∧ ReadsAt st t)) →
    EntryC K ρ φ π st s t (HintBelow hint st.absTy.size → EvalClean K.Γ st t hint →
    t.hasHolePrim = false →
    (typed = false → (runT K ρ φ st.tailNext H t s).isSome) →
    DecTab K.D st' →
    ∀ (given : Option Value), OptTyClean st.absTy.size given →
    ∀ bh, Runs (Ochr.eval n typed t hint given) st bh (v, T?) st' →
    OutL K ρ φ π st st' s (runT K ρ φ st.tailNext H t) v T? t ∧ Kept st st' ∧ v.KindOf T?)

/-- The one statement is its two cases. PROVED. -/
theorem evalAtH_iff {K : RunCtx} {ρ : Assignment} {φ : Future} {n : Nat} {t : Term} :
    EvalAtH K ρ φ n t ↔ EvalAt K ρ φ n t ∧ EvalAtO K ρ φ n t := by
  constructor
  · intro h
    refine ⟨fun st st' typed hint v T? s π => h st st' typed hint _ v T? s π (.inl rfl), ?_⟩
    intro ho st st' H v T? s π hue hm hne htd hp hrt hr hS hv hab het hcho hec hnh hok hD given hgc bh hx
    exact h st st' false none H v T? s π (.inr ⟨rfl, rfl, ho⟩) hue hm (fun e => absurd e (by decide)) hne htd hp hrt hr
      hS hv hab het hcho (hintBelow_none _) hec hnh (fun _ => hok) hD given hgc bh hx
  · rintro ⟨hE, hO⟩ st st' typed hint H v T? s π htie hue hm htl hne htd hp hrt hr hS hv hab het hcho hhb hec hnh hok hD
      given hgc bh hx
    rcases htie with rfl | ⟨rfl, rfl, ho⟩
    · exact hE st st' typed hint v T? s π hue hm htl hne htd hp hrt hr hS hv hab het hcho hhb hec hnh hok hD given hgc bh hx
    · exact hO ho st st' H v T? s π hue hm hne htd hp hrt hr hS hv hab het hcho hec hnh (hok rfl) hD given hgc bh hx

/-- **A tail step's conclusion, with what the run keeps**: `TailOut` (some leaf `stl` where the continuation
ran, `Out` there) with `Kept` from the start to the leaf, and the goal's meaning kept at the leaf (`OutG`; the ruling on
docs/31 D286, D290). -/
def TailOutK (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st : MState) (s : SState) (x : SM Res)
    (k : Value → Value → M Unit) : Prop :=
  ∃ (stl : MState) (v T : Value), (∃ bk stk, Runs (k v T) stl bk () stk) ∧ OutG K ρ φ π st stl s x v (some T) ∧
    Kept st stl

theorem TailOutK.tailOut {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st : MState} {s : SState}
    {x : SM Res} {k : Value → Value → M Unit} (h : TailOutK K ρ φ π st s x k) : TailOut K ρ φ π st s x k :=
  let ⟨stl, v, T, hk, hO, _⟩ := h
  ⟨stl, v, T, hk, hO.out⟩

/-- **The erased tail form** (docs/31 D248, ruled (P1) by the orchestrator, 2026-11-28): what the end-of-body check of
a term the table reads as a PROOF concludes. `checkTail` recurses into such a term by its shape and runs its unerased
parts on the real state, where the reference erases it as a whole (`SM.erasedIf`, which restores its state;
`MatchAtk.runT_tailShaped_erased_state`): so the leaf's state is NOT related to the reference's (`MatchAtk.L9`). The
form asks a leaf where the continuation ran, the reference's run succeeding from the start's state, the checker's value
meaning its result and its type the result's type (for a proof the reference's type is `prop True`, so the type is
true), `Pre` and `Kept` at the leaf, and no relation there. Reasons (the ruling): a fact about a run concludes only what
is used after it, and after the leaf of a lemma's body nothing reads the state (the type is compared with the goal
formed before, the frame is popped, the whole state is restored); and the model does not mirror the effects of erased
code. With the goal's meaning kept at the leaf (the ruling on docs/31 D286, D290): at a lemma, the leaf's `True`
converts to the refined goal, and only this clause ties that to the statement at the original arguments. -/
def TailOutE (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st : MState) (s : SState) (x : SM Res)
    (k : Value → Value → M Unit) : Prop :=
  ∃ (stl : MState) (v T : Value), (∃ bk stk, Runs (k v T) stl bk () stk) ∧
    (∃ (ρ' : Assignment) (Δ' : Nat → TyS) (π' : Nat → Nat) (r : Res) (s' : SState),
      Ext K ρ π st stl ρ' Δ' π' ∧ x s = some (r, s') ∧
      meanV { K with Δ := Δ' } ρ' (fun l => φ (π' l)) r.2 v = r.1 ∧ StrAgree { K with Δ := Δ' } ρ' T r.2 ∧
      Pre { K with Δ := Δ' } ρ' (stl.withTempT v (some T)) ∧
      hintM { K with Δ := Δ' } ρ' stl.goal = hintM K ρ st.goal) ∧
    Kept st stl

/-- The full tail form gives the erased one (it drops the relation at the leaf). -/
theorem TailOutK.toE {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st : MState} {s : SState}
    {x : SM Res} {k : Value → Value → M Unit} (hu : K.uc = none) (h : TailOutK K ρ φ π st s x k) :
    TailOutE K ρ φ π st s x k :=
  let ⟨stl, v, T, hk, ⟨ρ', Δ', π', r, s', he, hx, hm, ha, _, hp, _, hg, _⟩, hK⟩ := h
  ⟨stl, v, T, hk, ⟨ρ', Δ', π', r, s', he, hx, hm, ha T rfl (.inl hu), hp, hg⟩, hK⟩

/-- **The tail step's conclusion** (docs/31 D248, ruling (P1)): the erased form always, and the full form (`TailOutK`,
the relation at the leaf) where the table does not read the term as a proof. As first stated (`TailOutK` everywhere)
it was FALSE at a tail-shaped term the table reads as a proof (`MatchAtk.L9`), so the five tail steps of a shape were
false as stated. -/
def TailConcl (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st : MState) (s : SState) (t : Term)
    (x : SM Res) (k : Value → Value → M Unit) : Prop :=
  ((K.D.flags (scopeOf s) t).2 = false → TailOutK K ρ φ π st s x k) ∧ TailOutE K ρ φ π st s x k

/-- The full form everywhere gives the conclusion. -/
theorem TailConcl.of_K {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st : MState} {s : SState}
    {t : Term} {x : SM Res} {k : Value → Value → M Unit} (hu : K.uc = none) (h : TailOutK K ρ φ π st s x k) :
    TailConcl K ρ φ π st s t x k :=
  ⟨fun _ => h, h.toE hu⟩

/-- **The tables' invariant, their SHAPE** (docs/31 D250; restated D306 on the orchestrator's ruling): the counter of
unknowns is the number of their types and of their frozen readings, and an unknown whose frozen reading is a sort has that
sort as its type (`WF6`'s fourth clause, `ShapeFacts.readingsSorted`; `TabInv.of_pre`). It reads no value: what an
unknown's type may CONTAIN (no loan, no misplaced `&`, only typed unknowns: `Inv`'s WF11, WF8, WF6 clauses about every
unknown's type) is not part of it, and after a continuation is the separate condition `KeepsClean`. What a split's later
world inherits from the state an earlier world ENDED in: `exitWorld` keeps the counters, the new unknowns' types and the
frozen readings from there. As first stated it lacked the second conjunct (`freshAbs` from a state with one reading fewer
writes the reading `Sort l` beside an old type: `TabInvAttack.misaligned`) and had the stored-types clause, which reads
values (`TabInvAttack`, the `σ9` guard). -/
def TabInv (st : MState) : Prop :=
  CounterAligned st ∧ st.absDecl.size = st.nextAbs ∧ ReadingsSorted st

/-- **A computation keeps the tables' invariant** (docs/31 D250): every successful run from a state meeting `TabInv` ends
in one. Machine code does (`freshAbs` grows the counter and the types together; `restoreKeep` and `exitWorld` keep a
copy's or a world's counter with its whole list of types). -/
def KeepsTab {α : Type} (x : M α) : Prop := ∀ st b a st', Runs x st b a st' → TabInv st → TabInv st'

/-- `Pre` gives the tables' invariant. -/
theorem TabInv.of_pre {K : RunCtx} {ρ : Assignment} {st : MState} (hp : Pre K ρ st) : TabInv st :=
  have hs := hp.inv.2.2.2.2.2.2.2.2.2.2.2.2.1.readingsSorted
  ⟨hp.inv.2.2.2.2.1.2.2.2.1, hs.1.trans hp.inv.2.2.2.2.1.2.2.2.1, hs⟩

/-- **Every unknown's type is clean** (`Inv`'s three clauses about EVERY unknown's type: it names only typed unknowns, WF6;
holds no loan, WF11; has no misplaced `&`, WF8): what a split's later world needs of the types the state an earlier world
ENDED in leaves it (`exitWorld` keeps the types of the unknowns the earlier world made), beside the tables' shape
(`TabInv`). Separate from `TabInv`, which reads no value (docs/31 D306 to D309, the orchestrator's ruling). -/
def TypesClean (st : MState) : Prop :=
  (∀ T ∈ st.absTy.toList, ∀ σ, T.hasAbs σ → σ < st.absTy.size) ∧ (∀ T ∈ st.absTy.toList, ∀ l, T.hasLoan l = false) ∧
    (∀ T ∈ st.absTy.toList, T.refMisplaced = false)

/-- `Pre` gives it. -/
theorem TypesClean.of_pre {K : RunCtx} {ρ : Assignment} {st : MState} (hp : Pre K ρ st) : TypesClean st :=
  ⟨hp.inv.2.2.2.2.1.2.1, hp.inv.2.2.2.2.2.2.2.1.2.1, hp.inv.2.2.2.2.2.1.2.2.1⟩

/-- A clean state's unknowns' types are clean. -/
theorem StClean.typesClean {st : MState} (h : StClean st) : TypesClean st :=
  ⟨fun T hT σ hσ => (h.2.1 T hT).1.1 σ hσ, fun T hT l => (h.2.1 T hT).2.1 l, fun T hT => (h.2.1 T hT).1.2.1⟩

/-- **The tail step at fuel `n`, for one term**: `Form.TailSim` for `t` with every continuation that only
extends the tables (`GrowsM`: so the table aligned at the run's end, after the continuation, is aligned at
each leaf, `DecTab.back`; `checkFix`'s continuation and every one `checkTail` builds from it are machine
code) and keeps the tables' invariant (`KeepsTab`, docs/31 D250: without it the step for a split is FALSE, since a later
world inherits the counters the continuation left at an earlier world's leaf, `MatchRd.kCheck`; PROVED of every continuation
the checker builds, `Top.keepsTab_fixCont`, `joinCont_keepsTab`, docs/31 D308) and keeps cleanliness at a clean value and
type (`KeepsClean`, docs/31 D309 to D311, `CleanDefs`: the later world inherits the types too, `TabInvAttack.leftover`;
PROVED of every continuation the checker builds from the ONE named fact `MachineClean`), at anchors grown from this start
(`KeepsCleanFrom st k`, lead55, docs/31 D314: over every anchor it was FALSE at an erased body's continuation, which
restores the start's environment), from a CLEAN state (`StClean`)
at a term whose embedded values have no misplaced `&` (`RefOk`; with `absBelow`, `TermClean`: as `ValsP` stood it admitted a misplaced `&`, since `⟦&A⟧ = ⟦A⟧`;
docs/31 D311), from a state in the plain
mode at any erased depth with no reading handed down, meeting `Pre` and the [Rec] stack's tie (`RecTie`, R1, docs/31
D284), for a term the strict run accepts the
embedded values of, holding the state's unknowns and no hole; the leaf keeps what `Kept` asks. At a term the table reads
as a proof the leaf is asked the erased form only (`TailConcl`, docs/31 D248). -/
def TailAt (K : RunCtx) (ρ : Assignment) (φ : Future) (n : Nat) (t : Term) : Prop :=
  ∀ (st : MState) (k : Value → Value → M Unit) (s : SState) (π : Nat → Nat) (bh : Nat) (st' : MState),
    K.uc = none → ModeR st → st.tailNext = false → 0 < st.env.size → st.tailDecl = none → (∀ v T, GrowsM (k v T)) →
    (∀ v T, KeepsTab (k v T)) → KeepsCleanFrom st k → StClean st → t.valsOk (EmbOk K.Γ) →
    EntryC K ρ φ π st s t (t.hasHolePrim = false →
    DecTab K.D st' →
    ∀ {pt : List (Value × Bool)}, Runs (Ochr.checkTail n t k) st bh pt st' →
    TailConcl K ρ φ π st s t (runT K ρ φ true (hintM K ρ st.goal) t) k)

/-- **The induction hypothesis at fuel `n`**: at every smaller fuel, every `Δ`, every assignment and every boundary of
the unchecked suffix (`RunCtx.uc`, lead63, RULING-63-PORT: a call run in place applies it at the body with the boundary
set, as it applies it at a new context of unknowns), the evaluation step and the tail step for every term. -/
def IH (K : RunCtx) (φ : Future) (n : Nat) : Prop :=
  ∀ m, m < n → ∀ (Δ : Nat → TyS) (ρ : Assignment),
    (∀ u t, EvalAt { K with Δ := Δ, uc := u } ρ φ m t) ∧ (∀ u t, TailAt { K with Δ := Δ, uc := u } ρ φ m t) ∧
    -- lead85 (the eleventh change, D427): the open case
    (∀ u t, EvalAtO { K with Δ := Δ, uc := u } ρ φ m t)

/-! ## The column's forms with what a run keeps

`CoreSimK` and `EvalSimK` are `Column.CoreSim` and `Column.EvalSim` at any erased depth (`ModeR` for `Mode`)
with `Kept` beside `Out`: the forms a general step proves for a class of states before it is closed into
`EvalAt`. -/

/-- `Column.CoreSim` at any erased depth, with `Kept`, and the goal's meaning kept (`OutG`, D290). -/
def CoreSimK (K : RunCtx) (ρ : Assignment) (φ : Future) (n : Nat) (t : Term) (P : MState → Prop := fun _ => True)
    (TY : Bool → Prop := fun _ => True) : Prop :=
  ∀ (st st' : MState) (typed : Bool) (hint : Option Value) (v : Value) (T? : Option Value) (s : SState)
    (π : Nat → Nat),
    UcEntry K typed st → P st → TY typed → ModeR st → (typed = true → st.curTail = false) → st.tailNext = false → st.tailDecl = none →
    (st.curDecl = some (K.D.declOf (DecideScope.topReadings st) t) ∧ ReadsAt st t) → EntryC K ρ φ π st s t (HintBelow hint st.absTy.size → EvalClean K.Γ st t hint →
    t.hasHolePrim = false →
    K.D.flags (scopeOf s) t = (false, false) →
    (typed = false → (runT K ρ φ st.curTail (hintM K ρ hint) t s).isSome) →
    DecTab K.D st' →
    ∀ (given : Option Value), OptTyClean st.absTy.size given →
    ∀ bh, Runs (Ochr.evalCore n typed t hint given) st bh (v, T?) st' →
    OutG K ρ φ π st st' s (runT K ρ φ st.curTail (hintM K ρ hint) t) v T? ∧ Kept st st' ∧ v.KindOf T?)

/-- `Column.EvalSim` at any erased depth, with `Kept`, and the goal's meaning kept (`OutG`, D290). -/
def EvalSimK (K : RunCtx) (ρ : Assignment) (φ : Future) (n : Nat) (t : Term) (P : MState → Prop := fun _ => True)
    (TY : Bool → Prop := fun _ => True) : Prop :=
  ∀ (st st' : MState) (typed : Bool) (hint : Option Value) (v : Value) (T? : Option Value) (s : SState)
    (π : Nat → Nat),
    UcEntry K typed st → P st → TY typed → ModeR st → (typed = true → st.tailNext = false) →
    (st.tailDecl = none ∨ (st.tailDecl = some (K.D.declOf (DecideScope.topReadings st) t) ∧ ReadsAt st t)) →
    EntryC K ρ φ π st s t (HintBelow hint st.absTy.size → EvalClean K.Γ st t hint →
    t.hasHolePrim = false →
    K.D.flags (scopeOf s) t = (false, false) →
    (typed = false → (runT K ρ φ st.tailNext (hintM K ρ hint) t s).isSome) →
    DecTab K.D st' →
    ∀ (given : Option Value), OptTyClean st.absTy.size given →
    ∀ bh, Runs (Ochr.eval n typed t hint given) st bh (v, T?) st' →
    OutG K ρ φ π st st' s (runT K ρ φ st.tailNext (hintM K ρ hint) t) v T? ∧ Kept st st' ∧ v.KindOf T?)

/-- **`eval` around `evalCore`, at any erased depth** (a fact about the checker alone; `Machine.EvalInvR` with
`ModeR` for `Mode` and the mode's equalities for its `Mode` conclusions; PROVED, `MasterDepth.evalInvD`, by
`EvalInvR`'s proof: `evalAt`'s code reads no depth). The deferral flag (restated at main's D130 by machine12; before,
`st₀.deferCallTy = st.deferCallTy`): `evalAt` consumes it, so `evalCore` starts with it CLEAR, its copy `deferHere`
holding the entry's flag (what `evalCall` reads) and the record `callTyLater` cleared. -/
def EvalInvD : Prop :=
  ∀ (n : Nat) (typed : Bool) (t : Term) (hint : Option Value) {given : Option Value} (st st' : MState) (bh : Nat)
    (v : Value) (T? : Option Value) (D : Decisions),
    ModeR st → DecTab D st' → (∀ w, t ≠ .val w) → (∀ f as h, t ≠ .call f as h) →
    D.declOf (DecideScope.topReadings st) t ≠ .any → (D.declOf (DecideScope.topReadings st) t).isProof = false →
    (st.tailDecl = none ∨ st.tailDecl = some (D.declOf (DecideScope.topReadings st) t)) →
    Runs (Ochr.eval (n + 2) typed t hint given) st bh (v, T?) st' →
    ∃ (st₀ st₁ : MState) (bh' : Nat), Kern st st₀ ∧ ModeEq st st₀ ∧ st₀.curTail = st.tailNext ∧
      st₀.tailNext = false ∧ st₀.tailDecl = none ∧ st₀.curDecl = some (D.declOf (DecideScope.topReadings st₀) t) ∧
      Runs (Ochr.evalCore n typed t hint given) st₀ bh' (v, T?) st₁ ∧ Kern st₁ st' ∧ ModeEq st₁ st' ∧
      st₀.deferCallTy = false ∧ st₀.deferHere = st.deferCallTy ∧ st₀.callTyLater = none

/-- **`eval` around `evalCore`, with what the run keeps**: `Column.eval_of_core` at any erased depth, carrying
`Kept` (the mode by `EvalInvD`'s equalities, the frames and readings by the kernel). -/
theorem eval_of_coreK {K : RunCtx} {ρ : Assignment} {φ : Future} (hE : EvalInvD) {n : Nat} {t : Term}
    {P : MState → Prop} {TY : Bool → Prop}
    (hP : ∀ a b, Kern a b → b.deferCallTy = false → P a → P b) (ht : ∀ w, t ≠ .val w)
    (hcall : ∀ f as h, t ≠ .call f as h)
    (hany : ∀ st, P st → K.D.declOf (DecideScope.topReadings st) t ≠ .any ∧
      (K.D.declOf (DecideScope.topReadings st) t).isProof = false) (hc : CoreSimK K ρ φ n t P TY) :
    EvalSimK K ρ φ (n + 2) t P TY := by
  intro st st' typed hint v T? s π hue hPs hty hm htl htd hp hrt hr hS hv hab het hcho hhb hec hnh hfl hok hD given hgc bh h
  obtain ⟨st₀, st₁, bh', hk₀, hm₀, hct, htn, htd₀, hcd₀, h₀, hk₁, hm₁, hdf₀⟩ :=
    hE n typed t hint st st' bh v T? K.D hm hD ht hcall (hany st hPs).1 (hany st hPs).2 (htd.imp id And.left) h
  -- the procedure's reading succeeds at the start: computed by the pre-pass (`eval_reads`) or handed down (`EvalAt`)
  have hrd : ReadsAt st₀ t := ReadsAt.of_kern hk₀ (by
    rcases htd with h' | h'
    · exact readsAt_of_eval hm.headEval ht h' h
    · exact h'.2)
  obtain ⟨hc', hkp, hkind⟩ := hc st₀ st₁ typed hint v T? s π (hue.mono (Nat.le_of_eq (ColumnC.size_of_erase hk₀.env))) (hP st st₀ hk₀ hdf₀.1 hPs) hty (hm.of_kern hk₀ hm₀) (fun e => hct.trans (htl e)) htn htd₀ ⟨hcd₀, hrd⟩ (hp.of_kern hk₀)
    (hrt.of_kern hk₀) (hr.of_kern hk₀) hS hv
    (by rw [← hk₀.absTy]; exact hab) (het.of_absTy hk₀.absTy.symm) hcho (by rw [← hk₀.absTy]; exact hhb) (hec.of_kern hk₀) hnh hfl (by rw [hct]; exact hok)
    (DecTab.of_kern hk₁.symm hD) given (by rw [← hk₀.absTy]; exact hgc) bh' h₀
  rw [hct] at hc'
  exact ⟨OutG.of_kern hk₀ hk₁ hc', ((Kept.of_kern hk₀ hm₀).trans hkp).trans (Kept.of_kern hk₁ hm₁), hkind⟩

/-! ## The shapes `checkTail` matches -/

/-- The terms `Machine.checkTailAt` treats by their shape: `let`, `;`, the two matches, and the
primitives `split f in u` and `rewrite`/`rewriteR` with two arguments. Every other term in
tail position is evaluated (`eval fuel' true t goal`) and handed to the continuation. The patterns are
`checkTailAt`'s, in its order. (The braces form `split f { … }`, the primitive `splitArms`, is gone from the core
since main's D126: `split f(ā) { … }` resolves to `split f in match f(ā) { … }`; docs/31 D184.) -/
def tailShaped : Term → Bool
  | .letIn .. | .seq .. | .matchNat .. | .matchInd .. => true
  | .prim "split" [.const _, _] => true
  | .prim "rewrite" [_, _] | .prim "rewriteR" [_, _] => true
  | _ => false

/-! ## The steps, one per term former of `eval`

Each is "from the induction hypothesis at fuel `n`, at every `Δ` and assignment, `EvalAt` at fuel `n`
for every term of this former". -/

section
variable (K : RunCtx) (φ : Future)

/-- The step for a read of a place (`[Read]`; a place with a field step runs as a match, `projMatch`). -/
def StepPlace : Prop := ∀ n, IH K φ n → ∀ Δ ρ p, EvalAt { K with Δ := Δ } ρ φ n (.place p)
/-- The step for `&p` (`[Borrow]`). -/
def StepBorrow : Prop := ∀ n, IH K φ n → ∀ Δ ρ p, EvalAt { K with Δ := Δ } ρ φ n (.borrow p)
/-- The step for `p := u` (`[Assign]`). -/
def StepAssign : Prop := ∀ n, IH K φ n → ∀ Δ ρ p u, EvalAt { K with Δ := Δ } ρ φ n (.assign p u)
/-- The step for `let x = u; w` (`[Let]`, `[Drop]`). -/
def StepLetIn : Prop := ∀ n, IH K φ n → ∀ Δ ρ x u w, EvalAt { K with Δ := Δ } ρ φ n (.letIn x u w)
/-- The step for `u; w`. -/
def StepSeq : Prop := ∀ n, IH K φ n → ∀ Δ ρ u w, EvalAt { K with Δ := Δ } ρ φ n (.seq u w)
/-- The step for a match on a number (`evalMatch`: a known tag, a split closed off, [Entry], [Join]). -/
def StepMatchNat : Prop := ∀ n, IH K φ n → ∀ Δ ρ p z u, EvalAt { K with Δ := Δ } ρ φ n (.matchNat p z u)
/-- The step for a global's name (`const`). -/
def StepConst : Prop := ∀ n, IH K φ n → ∀ Δ ρ c, EvalAt { K with Δ := Δ } ρ φ n (.const c)
/-- The step for an embedded value (`val`; outside `eval_of_core`: the pre-pass does not classify it). -/
def StepVal : Prop :=
  ∀ n, IH K φ n → ∀ Δ ρ w, EvalAt { K with Δ := Δ } ρ φ n (.val w) ∧ EvalAtO { K with Δ := Δ } ρ φ n (.val w)
/-- The step for a universe (`sort`). -/
def StepSort : Prop := ∀ n, IH K φ n → ∀ Δ ρ l, EvalAt { K with Δ := Δ } ρ φ n (.sort l)
/-- The step for a Π-type (`[T-Pi]`, its captures on a copy). -/
def StepPi : Prop := ∀ n, IH K φ n → ∀ Δ ρ hs ds c, EvalAt { K with Δ := Δ } ρ φ n (.pi hs ds c)
/-- The step for a function value (`[Closure]`, `checkFix`'s body in tail position). -/
def StepFix : Prop :=
  ∀ n, IH K φ n → ∀ Δ ρ self hs ds c dec body, EvalAt { K with Δ := Δ } ρ φ n (.fix self hs ds c dec body)
/-- The step for a call (`evalCall`, `callFn`, the body in place, [Call-type], [Close]). -/
def StepCall : Prop := ∀ n, IH K φ n → ∀ Δ ρ f as hd, EvalAt { K with Δ := Δ } ρ φ n (.call f as hd)
/-- The step for the type `Nat`. -/
def StepNat : Prop := ∀ n, IH K φ n → ∀ Δ ρ, EvalAt { K with Δ := Δ } ρ φ n .nat
/-- The step for `Z`. -/
def StepZero : Prop := ∀ n, IH K φ n → ∀ Δ ρ, EvalAt { K with Δ := Δ } ρ φ n .zero
/-- The step for `S(u)`. -/
def StepSucc : Prop := ∀ n, IH K φ n → ∀ Δ ρ u, EvalAt { K with Δ := Δ } ρ φ n (.succ u)
/-- The step for the type `Unit`. -/
def StepUnit : Prop := ∀ n, IH K φ n → ∀ Δ ρ, EvalAt { K with Δ := Δ } ρ φ n .unit
/-- The step for `()`. -/
def StepTt : Prop := ∀ n, IH K φ n → ∀ Δ ρ, EvalAt { K with Δ := Δ } ρ φ n .tt
/-- The step for `Eq(A, a, b)` (each side on its own copy). -/
def StepEq : Prop := ∀ n, IH K φ n → ∀ Δ ρ A a b, EvalAt { K with Δ := Δ } ρ φ n (.eq A a b)
/-- The step for `cong f h`. -/
def StepCong : Prop := ∀ n, IH K φ n → ∀ Δ ρ f h, EvalAt { K with Δ := Δ } ρ φ n (.cong f h)
/-- The step for the borrow type `&A`. -/
def StepRef : Prop := ∀ n, IH K φ n → ∀ Δ ρ A, EvalAt { K with Δ := Δ } ρ φ n (.ref A)
/-- The step for `Id(A, t, u)` (`idType`, `observe`). -/
def StepId : Prop := ∀ n, IH K φ n → ∀ Δ ρ A a b, EvalAt { K with Δ := Δ } ρ φ n (.id A a b)
/-- The step for `(u : A)`. -/
def StepAscribe : Prop := ∀ n, IH K φ n → ∀ Δ ρ u A, EvalAt { K with Δ := Δ } ρ φ n (.ascribe u A)
/-- The step for a primitive (`J`, `symm`, `trans`, `rewrite`, `rewriteR`, `split`, a hole,
`clone`, `peek`, `inplace`, an unknown name). -/
def StepPrim : Prop :=
  ∀ n, IH K φ n → ∀ Δ ρ nm as, EvalAt { K with Δ := Δ } ρ φ n (.prim nm as) ∧ EvalAtO { K with Δ := Δ } ρ φ n (.prim nm as)
/-- **The step for `J(A, a, b, P, h, t)`** (lead27, docs/31 D184), the part of `StepPrim` at `J`. Since main's D124 the
checker hands the transported term `t` the hint `P(a)` on both typed paths (`Machine.jMotiveAt`: `P` called at `a`'s
value, on a private copy; the untyped run where `t` reads its hint), and the reference does the same on every run (its
`J` clause calls the motive's meaning at the first endpoint's, on a copy, `callOf`). What the step will need, beside
the induction hypothesis at `t` (and at `A`, `a`, `b`, `P`, `h` on copies): [Entry] and [Join] as for a match with one
arm (`MatchEntryOk`, `JoinDropOk`: D93's open leaves); [J-stuck] as a block (`closeBlock`, the typed run at endpoints
that do not convert); the two hints agree, the checker's `P(a)` meaning the reference's (a mixed fact, to be stated
with the step: `jMotiveAt`'s value against `callOf`'s); the erased mode where the table reads `J` as a proof. -/
def StepJ : Prop :=
  ∀ n, IH K φ n → ∀ Δ ρ (A a b P h t : Term), EvalAt { K with Δ := Δ } ρ φ n (.prim "J" [A, a, b, P, h, t])

/-- The step for a declared inductive type at its parameters (`evalTInd`). -/
def StepTInd : Prop := ∀ n, IH K φ n → ∀ Δ ρ nm as, EvalAt { K with Δ := Δ } ρ φ n (.tind nm as)
/-- The step for a constructor application (`evalCtor`). -/
def StepCtor : Prop :=
  ∀ n, IH K φ n → ∀ Δ ρ ty c h ps as,
    EvalAt { K with Δ := Δ } ρ φ n (.ctor ty c h ps as) ∧ EvalAtO { K with Δ := Δ } ρ φ n (.ctor ty c h ps as)
/-- The step for a match on a declared inductive (`evalMatchInd`, `evalMatchByType`). -/
def StepMatchInd : Prop := ∀ n, IH K φ n → ∀ Δ ρ p ty arms, EvalAt { K with Δ := Δ } ρ φ n (.matchInd p ty arms)

/-! ## The steps in tail position, one per shape `checkTail` matches -/

/-- `let x = u; w` in tail position (`u` evaluated, `w` checked in tail position with the drop in the
continuation). -/
def TStepLetIn : Prop := ∀ n, IH K φ n → ∀ Δ ρ x u w, TailAt { K with Δ := Δ } ρ φ n (.letIn x u w)
/-- `u; w` in tail position. -/
def TStepSeq : Prop := ∀ n, IH K φ n → ∀ Δ ρ u w, TailAt { K with Δ := Δ } ρ φ n (.seq u w)
/-- A match on a number in tail position (the split into worlds, column `P`'s general form). -/
def TStepMatchNat : Prop := ∀ n, IH K φ n → ∀ Δ ρ p z u, TailAt { K with Δ := Δ } ρ φ n (.matchNat p z u)
/-- A match on a declared inductive in tail position (column `Not`'s general form). -/
def TStepMatchInd : Prop :=
  ∀ n, IH K φ n → ∀ Δ ρ p ty arms, TailAt { K with Δ := Δ } ρ φ n (.matchInd p ty arms)
/-- `split f in u`, `rewrite h u`, `rewriteR h u` in tail position. -/
def TStepPrim : Prop :=
  ∀ n, IH K φ n → ∀ Δ ρ nm as, tailShaped (.prim nm as) = true → TailAt { K with Δ := Δ } ρ φ n (.prim nm as)
/-- Every other term in tail position: evaluated with the goal as its hint, the result handed to the
continuation. -/
def TStepOther : Prop :=
  ∀ n, IH K φ n → ∀ Δ ρ t, tailShaped t = false → TailAt { K with Δ := Δ } ρ φ n t

/-- **The 32 step statements**: what remains of (II) for `eval` and `checkTail`, as a list one can count. -/
structure AllSteps : Prop where
  place : StepPlace K φ
  borrow : StepBorrow K φ
  assign : StepAssign K φ
  letIn : StepLetIn K φ
  seq : StepSeq K φ
  matchNat : StepMatchNat K φ
  const : StepConst K φ
  val : StepVal K φ
  sort : StepSort K φ
  pi : StepPi K φ
  fix : StepFix K φ
  call : StepCall K φ
  nat : StepNat K φ
  zero : StepZero K φ
  succ : StepSucc K φ
  unit : StepUnit K φ
  tt : StepTt K φ
  eq : StepEq K φ
  cong : StepCong K φ
  ref : StepRef K φ
  id : StepId K φ
  ascribe : StepAscribe K φ
  prim : StepPrim K φ
  tind : StepTInd K φ
  ctor : StepCtor K φ
  matchInd : StepMatchInd K φ
  tLetIn : TStepLetIn K φ
  tSeq : TStepSeq K φ
  tMatchNat : TStepMatchNat K φ
  tMatchInd : TStepMatchInd K φ
  tPrim : TStepPrim K φ
  tOther : TStepOther K φ

end

/-! ## The context a program's check runs in (lead79, RULING-79-B1, docs/31 D404)

The top theorem asked the 32 steps at EVERY context meeting `FundCtx`, which says nothing of the decision table `K.D`:
facts about the table (the `let`'s and `;`'s readings, a match's flags and moves, a root's reading) are false at an
arbitrary `D`, so that hypothesis could never be discharged. `TableOf D K` is the premise the top now gives with it:
the table is `D` at some checker state. At the top, `D` is `chainDecisions fuel` (the decision procedure read fuel-free),
every context it builds satisfies it (`⟨st, rfl⟩`), and it mentions no `Δ`, boundary or function under check, so a
run's sub-contexts keep it. `ProgTable K` is the same with the procedure named; a fact about the table is stated once
for the procedure's tables (`OfTables`) and instantiated at `K.D` from it. -/

/-- The context's decision table is `D` at some checker state. -/
def TableOf (D : MState → Decisions) (K : RunCtx) : Prop := ∃ st, K.D = D st

-- `ProgTable K` (the table is the procedure's at some state) moved to `Steps/Form.lean` (lead161), a field of `CtxS`.

/-- A property of decision tables, at every table the decision procedure gives. -/
def OfTables (P : Decisions → Prop) : Prop := ∀ fuel st, P (chainDecisions fuel st)

theorem OfTables.at {P : Decisions → Prop} (h : OfTables P) {K : RunCtx} (hK : ProgTable K) : P K.D := by
  obtain ⟨fuel, st, e⟩ := hK; rw [e]; exact h fuel st

theorem ProgTable.of_tableOf {K : RunCtx} {fuel : Nat} (h : TableOf (chainDecisions fuel) K) : ProgTable K := by
  obtain ⟨st, e⟩ := h; exact ⟨fuel, st, e⟩

/-! ## The induction -/

/-- `{ { K with Δ := Δ } with Δ := Δ' }` is `{ K with Δ := Δ' }`. -/
theorem IH.restate {K : RunCtx} {φ : Future} {n : Nat} {Δ : Nat → TyS} (h : IH { K with Δ := Δ } φ n) :
    IH K φ n := h

/-- One step of the induction: the steps at fuel `n` from the hypothesis at `n`. -/
theorem master_step {K : RunCtx} {φ : Future} (hs : AllSteps K φ) {n : Nat} (ih : IH K φ n)
    (Δ : Nat → TyS) (ρ : Assignment) :
    (∀ t, EvalAt { K with Δ := Δ } ρ φ n t) ∧ (∀ t, TailAt { K with Δ := Δ } ρ φ n t) ∧
      (∀ t, EvalAtO { K with Δ := Δ } ρ φ n t) := by
  refine ⟨fun t => ?_, fun t => ?_, fun t => ?_⟩
  · cases t with
    | place p => exact hs.place n ih Δ ρ p
    | borrow p => exact hs.borrow n ih Δ ρ p
    | assign p u => exact hs.assign n ih Δ ρ p u
    | letIn x u w => exact hs.letIn n ih Δ ρ x u w
    | seq u w => exact hs.seq n ih Δ ρ u w
    | matchNat p z u => exact hs.matchNat n ih Δ ρ p z u
    | const c => exact hs.const n ih Δ ρ c
    | val w => exact (hs.val n ih Δ ρ w).1
    | sort l => exact hs.sort n ih Δ ρ l
    | pi hs' ds c => exact hs.pi n ih Δ ρ hs' ds c
    | fix self hs' ds c dec body => exact hs.fix n ih Δ ρ self hs' ds c dec body
    | call f as hd => exact hs.call n ih Δ ρ f as hd
    | nat => exact hs.nat n ih Δ ρ
    | zero => exact hs.zero n ih Δ ρ
    | succ u => exact hs.succ n ih Δ ρ u
    | unit => exact hs.unit n ih Δ ρ
    | tt => exact hs.tt n ih Δ ρ
    | eq A a b => exact hs.eq n ih Δ ρ A a b
    | cong f h => exact hs.cong n ih Δ ρ f h
    | ref A => exact hs.ref n ih Δ ρ A
    | id A a b => exact hs.id n ih Δ ρ A a b
    | ascribe u A => exact hs.ascribe n ih Δ ρ u A
    | prim nm as => exact (hs.prim n ih Δ ρ nm as).1
    | tind nm as => exact hs.tind n ih Δ ρ nm as
    | ctor ty c h ps as => exact (hs.ctor n ih Δ ρ ty c h ps as).1
    | matchInd p ty arms => exact hs.matchInd n ih Δ ρ p ty arms
  · cases t with
    | letIn x u w => exact hs.tLetIn n ih Δ ρ x u w
    | seq u w => exact hs.tSeq n ih Δ ρ u w
    | matchNat p z u => exact hs.tMatchNat n ih Δ ρ p z u
    | matchInd p ty arms => exact hs.tMatchInd n ih Δ ρ p ty arms
    | prim nm as =>
      by_cases hsh : tailShaped (.prim nm as) = true
      · exact hs.tPrim n ih Δ ρ nm as hsh
      · exact hs.tOther n ih Δ ρ _ (by simpa using hsh)
    | _ => exact hs.tOther n ih Δ ρ _ rfl
  · -- the open case (lead85, D427): the three steps of the forms the reference hints; vacuous elsewhere
    cases t with
    | val w => exact (hs.val n ih Δ ρ w).2
    | prim nm as => exact (hs.prim n ih Δ ρ nm as).2
    | ctor ty c h ps as => exact (hs.ctor n ih Δ ρ ty c h ps as).2
    | _ => exact EvalAtO.of_closed rfl

/-- **The master induction**: from the 32 step statements at every boundary of the unchecked suffix (lead63,
RULING-63-PORT), the evaluation step and the tail step at every fuel, `Δ`, assignment and boundary, for every term. ASSUMES the 32 step statements (`AllSteps`) and nothing
else; what each step assumes in turn is its own (docs/31 D152's table). -/
theorem master {K : RunCtx} {φ : Future} (hs : ∀ u, AllSteps { K with uc := u } φ) :
    ∀ n (Δ : Nat → TyS) (ρ : Assignment),
      (∀ u t, EvalAt { K with Δ := Δ, uc := u } ρ φ n t) ∧ (∀ u t, TailAt { K with Δ := Δ, uc := u } ρ φ n t) ∧
      (∀ u t, EvalAtO { K with Δ := Δ, uc := u } ρ φ n t) := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro Δ ρ
    exact ⟨fun u => (master_step (K := { K with uc := u }) (hs u) (fun m hm Δ ρ => ih m hm Δ ρ) Δ ρ).1,
      fun u => (master_step (K := { K with uc := u }) (hs u) (fun m hm Δ ρ => ih m hm Δ ρ) Δ ρ).2.1,
      fun u => (master_step (K := { K with uc := u }) (hs u) (fun m hm Δ ρ => ih m hm Δ ρ) Δ ρ).2.2⟩

/-- **(II) for `eval`, at the run's own context**: every fuel, every term (the `Δ` and the boundary of `K` itself). -/
theorem eval_all {K : RunCtx} {φ : Future} (hs : ∀ u, AllSteps { K with uc := u } φ) (ρ : Assignment) (n : Nat)
    (t : Term) : EvalAt K ρ φ n t :=
  (master hs n K.Δ ρ).1 K.uc t

/-- **(II) for `checkTail`, at the run's own context.** -/
theorem tail_all {K : RunCtx} {φ : Future} (hs : ∀ u, AllSteps { K with uc := u } φ) (ρ : Assignment) (n : Nat)
    (t : Term) : TailAt K ρ φ n t :=
  (master hs n K.Δ ρ).2.1 K.uc t

end Ochr.Meaning.Steps.Form.Master
