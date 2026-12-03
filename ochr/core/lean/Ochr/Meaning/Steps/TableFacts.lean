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

/-! ## (e5): `UncheckedRootReadG`'s first clause, reduced (lead81, RULING-79-B3 item 5; docs/31 D415)

`UncheckedRootReadG`'s first clause reads the TABLE `K.D` at the run's start scope: "an `.ind m` reading names an
inductive the end state declares". The table is the procedure's at SOME state (`ProgTable K`), possibly later than the
run's. Below, the clause is DERIVED (`rootReadInd_of`, PROVED) from four pieces:
1. the table aligned with the run's START (`DecTab K.D st₀`: derivable, `DecTab.back` from the end);
2. the procedure's own reading of the right-hand side SUCCEEDING at the start's scope (`eval`'s pre-pass runs it
   where no reading is handed down: an inversion of the run, shared with `LetTailDeclStartG`'s consumers; not stated
   as a named fact here);
3. `DeclOfIndDeclaredG`, a fact about the decision procedure alone: an `.ind m` reading it computes at a state names
   an inductive the state declares, AT A SCOPE WHOSE OWN READINGS DO (stated, attempted by unfolding: see below);
4. that scope premise at the start's own readings (`ScopeDeclared st₀ (topReadings st₀)`): a property of the STATE,
   a candidate clause of the invariant, swept (row F12s).

The attempt found the procedure fact FALSE as first worded ("an `.ind m` reading the procedure computes at a state
names an inductive the state declares", RULING-79-B3 item 5): the procedure reads a place's reading off the scope, and
`scopeState st sc` takes ANY list `sc`, so at a scope reading `.ind Nope []` the read of variable 0 is `.ind Nope []`
at a state declaring nothing (the guard below). Its truth leaned on the scope's readings; the premise says so.
Unfolding the procedure's other `.ind` producers: `typeDecl`'s `.tind` clause, `declOf`'s `.ctor` clause and
`closedTypeDecl`'s `.tInd` clause each build `.ind n` only after `lookupInd n` SUCCEEDS (a declared name); `placeDecl`
reads the scope's readings (the premise) and a field's declared type through `lookupInd`; `joinAlt`, `throughMatch`
and the `.alt`/`.pi`/`.ref` readings only recombine readings already built. Read true on that unfolding; the
induction over the procedure's mutual block is not done. -/

mutual
/-- Every inductive a reading names (at any depth: its arguments, a Π's codomain, a borrow's content, the
alternatives) passes `ok`. -/
def declIndsOk (ok : String → Bool) : DeclInfo → Bool
  | .ind n args => ok n && declIndsOkList ok args
  | .pi c | .ref c => declIndsOk ok c
  | .alt ds => declIndsOkList ok ds
  | _ => true

def declIndsOkList (ok : String → Bool) : List DeclInfo → Bool
  | [] => true
  | d :: ds => declIndsOk ok d && declIndsOkList ok ds
end

/-- A scope whose readings name only inductives the state declares. -/
def ScopeDeclared (st : MState) (sc : List DeclInfo) : Prop :=
  ∀ d ∈ sc, declIndsOk (fun m => st.inds.any (·.name == m)) d = true

/-- **`DeclOfIndDeclaredG`** (CHECKER (table), a fact about the decision procedure alone; lead81, docs/31 D415; STATED,
attempted by unfolding, read true; row F12d): at a scope whose readings name only declared inductives, an `.ind m`
reading the procedure computes names an inductive the state declares. -/
def DeclOfIndDeclaredG : Prop :=
  ∀ (fuel : Nat) (st : MState) (sc : List DeclInfo) (t : Term) (m : String) (args : List DeclInfo) (b : Nat)
    (st' : MState), ScopeDeclared st sc →
    Runs (withLive true (Ochr.declOf fuel false [] [] t)) (scopeState st sc) b (.ind m args) st' →
    st.inds.any (·.name == m) = true

open Ochr.Meaning.Regress.GenNeutralContent in
-- the fact WITHOUT its scope premise is false: at a scope reading `.ind Nope []` the read of variable 0 is that
-- reading, at a state (`{}`) declaring nothing
#guard isOk (declOfD (.place (.var 0)) 1000) (scopeState {} [.ind "Nope" []]) 100000 &&
  (match outVal (declOfD (.place (.var 0)) 1000) (scopeState {} [.ind "Nope" []]) 100000 with
    | .ind "Nope" [] => true | _ => false) && ({} : MState).inds.isEmpty

/-- **`UncheckedRootReadG`'s first clause, DERIVED** (lead81, docs/31 D415; PROVED from its hypotheses): from the table
aligned with the run's start, the procedure's reading succeeding there, the procedure fact and the scope premise at
the start's readings. The program-declaration premise of the clause is not needed. -/
theorem rootReadInd_of {K : RunCtx} {n : Nat} {u : Term} {st₀ st₁ : MState} {bh : Nat} {v₀ : Value}
    {T₀ : Option Value} (hP : DeclOfIndDeclaredG) (hdt : DecTab K.D st₀)
    (hsc : ScopeDeclared st₀ (DecideScope.topReadings st₀))
    (hsucc : ∃ f b d s', Runs (withLive true (Ochr.declOf f false [] [] u))
      (scopeState st₀ (DecideScope.topReadings st₀)) b d s')
    (hru : Runs (Ochr.eval n false u none) st₀ bh (v₀, T₀) st₁) :
    ∀ m args, K.D.declOf (DecideScope.topReadings st₀) u = .ind m args → st₁.inds.any (·.name == m) = true := by
  intro m args hd
  obtain ⟨f, b, d, s', hr⟩ := hsucc
  have he := hdt.declOf f _ u d b s' hr
  rw [hd] at he
  subst he
  rw [(hru.grows (grows_eval n false u none)).inds]
  exact hP f st₀ _ u m args b s' hsc hr

open Ochr.Meaning.DecideScope Ochr.Meaning.Steps.Machine in
set_option maxHeartbeats 4000000 in
/-- **The inversion of `eval`'s reading pre-pass** (lead81, RULING-81-T1; CHECKER alone; PROVED): where the context hands
the term no reading (`tailDecl = none`), the run is not a head's and the term is not an embedded value, a successful run
of `eval` ran the decision procedure's reading of the term, and that reading SUCCEEDED; it succeeds alike at the start's
own scope (`scopeState st (topReadings st)`, by `runs_envRel`: the reading reads only what `EnvRel` keeps). Where a
reading IS handed down (`tailDecl = some d`), the run uses `d` and computes none: nothing to invert (that case is the
parent's). Row F12p: the reading at the start scope never fails at a covered unchecked run (0 in 873,153). -/
theorem eval_reads {n : Nat} {typed : Bool} {t : Term} {hint given : Option Value} {st st' : MState} {bh : Nat}
    {r : Value × Option Value} (hh : st.headEval = false) (hv : ∀ w, t ≠ .val w) (htd : st.tailDecl = none)
    (h : Runs (Ochr.eval n typed t hint given) st bh r st') :
    ∃ f b d s', Runs (withLive true (Ochr.declOf f false [] [] t)) (scopeState st (DecideScope.topReadings st)) b d s' := by
  cases n with
  | zero =>
    exfalso; obtain ⟨L, left, log, h⟩ := h
    unfold Ochr.eval at h; simp only [runMachineL_exhausted] at h; cases h
  | succ n =>
  rw [Ochr.eval.eq_1] at h
  obtain ⟨sa, ba, sb, hla, hna, hlb⟩ := Runs.located_inv h
  obtain ⟨ba', hat⟩ := Runs.noteValue_inv hna
  obtain ⟨hhe, htde, -⟩ := hla.tail
  cases n with
  | zero =>
    exfalso; obtain ⟨L, left, log, hat⟩ := hat
    unfold Ochr.evalAt at hat; simp only [runMachineL_exhausted] at hat; cases hat
  | succ n =>
  unfold Ochr.evalAt at hat
  peel hat
  rw [if_pos] at hat
  rotate_left
  · rw [← hhe, hh]; cases t <;> first | rfl | exact absurd rfl (hv _)
  rw [← htde, htd] at hat
  obtain ⟨d?, s₁, b₁, hd, -⟩ := Runs.bind_inv hat
  obtain ⟨d, hd', rfl⟩ := Runs.map_inv hd
  refine (runs_envRel (s₂ := scopeState st (DecideScope.topReadings st))
    (sim_withLive true ((decideSim _).2.2.2.2.2.2.2.2.1 false [] [] t)) ?_ hd').elim fun s' hr => ⟨_, _, _, _, hr⟩
  refine EnvRel.trans ?_ (envRel_scopeState st).symm
  unfold LocsEq at hla; rw [← hla]; exact ⟨rfl, rfl, rfl, rfl, fun i => rfl⟩

end Ochr.Meaning.Steps.Form.Master
