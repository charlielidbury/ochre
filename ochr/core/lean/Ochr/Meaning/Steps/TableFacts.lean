import Ochr.Meaning.Steps.MasterUntyped
import Ochr.Meaning.Steps.Machine.CallJEval
import Ochr.Meaning.Regress.GenNeutralContent
import Ochr.Meaning.Steps.TopRStart
import Ochr.Meaning.Steps.Machine.DecideFuel

/-!
# The table facts at the decision procedure's tables (lead79, RULING-79-B1 item 2; docs/31 D405)

Since D404 the named table facts are claims about the decision procedure's own output (`OfTables`). Here, by
unfolding the procedure:
* `SeqTailDeclG` PROVED: a sequence's reading is its second's (`declOf`'s `.seq` clause reads `u` only when it checks,
  so the two decisions succeed at the same answers, one fuel apart, and the fuel-free reading is the same).
* `LetTailDeclG` FALSE as stated: where the right-hand side's reading FAILS (an inductive the state does not declare),
  the `let`'s reading fails too and the table answers its default `.other`, while the body's reading at the extended
  scope (`.other` pushed) succeeds: `let x = D(); ()` reads `.other`, its body `.unit`. Decided below at the procedure.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps

theorem declOf_seq_succ (f : Nat) (u w : Term) :
    Ochr.declOf (f + 1) false [] [] (.seq u w) = Ochr.declOf f false [] [] w := by
  rw [Ochr.declOf]; simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]

/-- The decision procedure's reading fails at fuel 0. -/
theorem declOf_zero_fails (t : Term) (st : MState) (b : Nat) (a : DeclInfo) (st' : MState) :
    ¬ Runs (withLive true (Ochr.declOf 0 false [] [] t)) st b a st' := by
  intro h
  obtain ⟨b₁, s₁, L, left, log, h⟩ := Machine.Runs.withLive_inv h
  unfold Ochr.declOf at h
  simp only [runMachineL_exhausted] at h
  cases h

/-- The fuel-free reading depends on a decision only through the answers at which it succeeds. -/
theorem readDecisionFF_congr {α : Type} {st : MState} {d : α} {x y : Nat → M α}
    (h : ∀ a, SucceedsAt x st a ↔ SucceedsAt y st a) : readDecisionFF st d x = readDecisionFF st d y := by
  unfold readDecisionFF
  by_cases hx : ∃ a, SucceedsAt x st a
  · have hy : ∃ a, SucceedsAt y st a := let ⟨a, ha⟩ := hx; ⟨a, (h a).1 ha⟩
    rw [dif_pos hx, dif_pos hy]
    have key : ∀ (P Q : α → Prop) (hP : ∃ a, P a) (hQ : ∃ a, Q a), P = Q → hP.choose = hQ.choose := by
      intro P Q hP hQ e; subst e; rfl
    exact key _ _ hx hy (funext fun a => propext (h a))
  · have hy : ¬ ∃ a, SucceedsAt y st a := fun ⟨a, ha⟩ => hx ⟨a, (h a).2 ha⟩
    rw [dif_neg hx, dif_neg hy]

theorem succeedsAt_declOf_seq (st : MState) (u w : Term) (a : DeclInfo) :
    SucceedsAt (declOfD (.seq u w)) st a ↔ SucceedsAt (declOfD w) st a := by
  constructor
  · rintro ⟨f, b, st', h⟩
    cases f with
    | zero => exact absurd h (declOf_zero_fails _ _ _ _ _)
    | succ f =>
      refine ⟨f, b, st', ?_⟩
      simpa only [declOfD, declOf_seq_succ] using h
  · rintro ⟨f, b, st', h⟩
    refine ⟨f + 1, b, st', ?_⟩
    simpa only [declOfD, declOf_seq_succ] using h

/-- **`SeqTailDeclG` PROVED** (no hypothesis): at every table the decision procedure gives, `u; w` reads as `w`. -/
theorem seqTailDecl_tables : SeqTailDeclG := by
  intro fuel st sc u w
  exact readDecisionFF_congr (succeedsAt_declOf_seq _ u w)

/-! ## `LetTailDeclG` is FALSE where the right-hand side's reading fails -/

/-- A `let` whose right-hand side names an inductive the state does not declare. -/
def letNope : Term := .letIn ⟨"x"⟩ (.tind "Nope" []) .tt

open Ochr.Meaning.Regress.GenNeutralContent in
-- the `let`'s reading fails (at the procedure's fuels tried; the failure is `lookupInd`'s, whatever the fuel), so the
-- table answers `.other`; the body's reading at the scope with `.other` pushed succeeds with `.unit` (fuel agreement of
-- `declOf` is PROVED, `Machine.fuelAgree_declOf`, so that answer is the table's)
#guard [1, 2, 10, 1000].all fun f => !isOk (declOfD letNope f) (scopeState {} []) 100000
open Ochr.Meaning.Regress.GenNeutralContent in
#guard isOk (declOfD .tt 1000) (scopeState {} [.other]) 100000 && outVal (declOfD .tt 1000) (scopeState {} [.other]) 100000 == .unit

/-! ## `LetTailDecl` restated where its consumers stand (RULING-79-LTD)

The old form is false where the right-hand side's reading fails (above). Its consumers stand at a successful `let`: the
table aligned with the run's START (`DecTab` at the start: `EvalAt` hands it at the end, and `DecTab.back` carries it
back along the run's growth of the tables, as `MasterSeq` does at a sub-run's end) and the `let`'s own reading
succeeding at the start's scope. At such a table the two sides are the procedure's answers at that scope, and the claim is
the procedure's own `.letIn` clause read at an extended scope, which needs `DeclOfScopeG`. -/

/-- **`LetTailDecl` where its consumers stand** (the named fact replacing `LetTailDeclG`; STATED, not derived: needs
`DeclOfScopeG`; its consumers NOT YET re-pointed: they hold the start's alignment by `DecTab.back`, but the `let`'s own
reading succeeding at the start is an inversion of `eval`'s pre-pass where no reading is handed down, and of the
parent's where one is, not yet stated). -/
def LetTailDeclStartG : Prop :=
  ∀ (D : Decisions) (st : MState) (sc : List DeclInfo) (x : Hint) (u w : Term), DecTab D st →
    (∃ fuel d b st', Runs (declOfD (.letIn x u w) fuel) (scopeState st sc) b d st') →
    D.declOf sc (.letIn x u w) = D.declOf (D.declOf sc u :: sc) w

/-- **Reading with a parameter scope is reading at the extended scope** (UNPROVED: an induction over the decision
procedure; what `LetTailDeclStartG` needs): the procedure's reading of `t` with the scope parameter `p` at the state
whose top frame is `s` succeeds exactly where, and with the answer, its reading with no parameter at the state whose top
frame is `p` over `s`. -/
def DeclOfScopeG : Prop :=
  ∀ (st : MState) (p s : List DeclInfo) (t : Term) (d : DeclInfo),
    (∃ fuel b st', Runs (withLive true (Ochr.declOf fuel false p (p.map fun _ => "_") t)) (scopeState st s) b d st') ↔
    (∃ fuel b st', Runs (withLive true (Ochr.declOf fuel false [] [] t)) (scopeState st (p ++ s)) b d st')

/-! ## `PlaceDeclRootTablesG` from one computation -/

/-- **The procedure reads a scope state's root as its top binding's reading** (UNPROVED: a computation of the monad at a
symbolic scope state; `liveDecl 0` at `scopeState st (du :: sc)` is `du`). -/
def PlaceDeclRootRunG : Prop :=
  ∀ (st : MState) (du : DeclInfo) (sc : List DeclInfo), ∃ b st', Runs (placeDeclD (.var 0) 1) (scopeState st (du :: sc)) b du st'

/-- **`PlaceDeclRootTablesG` DERIVED** from `PlaceDeclRootRunG` (fuel agreement of `placeDecl` is PROVED). -/
theorem placeDeclRoot_tables (h : PlaceDeclRootRunG) : PlaceDeclRootTablesG := by
  intro fuel st du sc p hp
  obtain rfl := Top.RT.steps_nil hp
  obtain ⟨b, st', hr⟩ := h st du sc
  exact readDecisionFF_of_runs (Machine.fuelAgreeFF_of (Machine.fuelAgree_placeDecl (.var 0)) _) hr

end Ochr.Meaning.Steps.Form.Master
