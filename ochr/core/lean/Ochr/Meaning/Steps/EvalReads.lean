import Ochr.Meaning.Steps.Machine.Inv
import Ochr.Meaning.Steps.Machine.EvalInv
import Ochr.Meaning.Steps.ColumnC

/-!
# The decision procedure's reading at a run's start (lead82, step 4; RULING-81-CTOR's form (A))

`ReadsAt st t`: the procedure's reading of `t` SUCCEEDS at the scope of `st`'s top readings. `EvalAt` asks it where a
reading is handed down (an entry condition, proved by the step that hands the reading down); `eval_reads` (lead81,
moved here from `TableFacts.lean`) gives it where none is (the pre-pass computes it).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-- **The decision procedure's reading of `t` succeeds at the scope of `st`'s top readings.** -/
def ReadsAt (st : MState) (t : Term) : Prop :=
  ∃ (f b : Nat) (d : DeclInfo) (s' : MState),
    Runs (withLive true (Ochr.declOf f false [] [] t)) (scopeState st (DecideScope.topReadings st)) b d s'

/-- The reading reads only what `EnvRel` keeps, which `Kern` keeps (with the top readings). -/
theorem ReadsAt.of_kern {st st₀ : MState} {t : Term} (hk : Kern st st₀) (h : ReadsAt st t) : ReadsAt st₀ t := by
  obtain ⟨f, b, d, s', hr⟩ := h
  have htop : DecideScope.topReadings st₀ = DecideScope.topReadings st := (ColumnC.topReadings_kern hk).symm
  obtain ⟨s₂', hr'⟩ := runs_envRel (s₁ := scopeState st (DecideScope.topReadings st))
    (s₂ := scopeState st₀ (DecideScope.topReadings st₀))
    (DecideScope.sim_withLive true ((DecideScope.decideSim _).2.2.2.2.2.2.2.2.1 false [] [] t))
    ⟨hk.globals, hk.inds, hk.absDecl, hk.liveScope, fun i => by rw [htop]; rfl⟩ hr
  exact ⟨f, b, d, s₂', hr'⟩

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


theorem declOf_seq_succ (f : Nat) (u w : Term) :
    Ochr.declOf (f + 1) false [] [] (.seq u w) = Ochr.declOf f false [] [] w := by
  rw [Ochr.declOf]; simp only [Bool.false_eq_true, ↓reduceIte, pure_bind]

private theorem runs_withLive_inv' {α : Type} {lv : Bool} {x : M α} {st st' : MState} {b : Nat} {a : α}
    (h : Runs (withLive lv x) st b a st') : ∃ b₁ s₁, Runs x { st with liveScope := lv } b₁ a s₁ := by
  unfold withLive at h
  peel h
  obtain ⟨r, s₁, b₁, hx, h2⟩ := Runs.bind_inv h
  replace hx := Machine.Runs.onFail_inv hx
  peel h2
  obtain ⟨rfl, -⟩ := runs_pure_inv h2
  exact ⟨_, _, hx⟩

/-- The decision procedure's reading fails at fuel 0. -/
theorem declOf_zero_fails (t : Term) (st : MState) (b : Nat) (a : DeclInfo) (st' : MState) :
    ¬ Runs (withLive true (Ochr.declOf 0 false [] [] t)) st b a st' := by
  intro h
  obtain ⟨b₁, s₁, L, left, log, h⟩ := runs_withLive_inv' h
  unfold Ochr.declOf at h
  simp only [runMachineL_exhausted] at h
  cases h

/-- **(S): the reading a `;` hands its tail** (lead82, step 4): the procedure reads `u; w` as `w` one fuel down, so where
the `;`'s reading succeeds, its tail's does at the same scope. -/
theorem ReadsAt.seq {st : MState} {u w : Term} (h : ReadsAt st (.seq u w)) : ReadsAt st w := by
  obtain ⟨f, b, d, s', hr⟩ := h
  cases f with
  | zero => exact absurd hr (declOf_zero_fails _ _ _ _ _)
  | succ f => exact ⟨f, b, d, s', by rw [declOf_seq_succ] at hr; exact hr⟩

/-- **A successful reading stays successful as the tables grow** (the one-way simulation of the decisions' block,
`Machine.decideFwd`, PROVED; what `DecTab.back` rests on), at the same top readings. -/
theorem ReadsAt.grow {st st' : MState} {t : Term} (hg : TablesGrow st st')
    (htop : DecideScope.topReadings st' = DecideScope.topReadings st) (h : ReadsAt st t) : ReadsAt st' t := by
  obtain ⟨f, b, d, s', hr⟩ := h
  refine ⟨f, b, d, scopeState st' (DecideScope.topReadings st'), ?_⟩
  rw [htop]
  exact Machine.runs_fwd ((Machine.fwd_withLive_true ((Machine.decideFwd f).declOf false [] [] t)).2 _ _
    (Machine.envTab_scopeState hg _)) hr

/-- `eval_reads` as `ReadsAt`. -/
theorem readsAt_of_eval {n : Nat} {typed : Bool} {t : Term} {hint given : Option Value} {st st' : MState} {bh : Nat}
    {r : Value × Option Value} (hh : st.headEval = false) (hv : ∀ w, t ≠ .val w) (htd : st.tailDecl = none)
    (h : Runs (Ochr.eval n typed t hint given) st bh r st') : ReadsAt st t :=
  let ⟨f, b, d, s', hr⟩ := eval_reads hh hv htd h
  ⟨f, b, d, s', hr⟩

/-! ## The reading a `let` hands its body (lead82, step 4; RULING-82-READS)

The `let` cores rested on `LetTailDeclG` ("the table reads a `let` as its body at the extended scope", at every scope),
which is FALSE where the right-hand side's own reading fails (`TableFacts.letNope`). They now rest on `DeclOfScopeG`, a fact
about the decision procedure alone, through two lemmas: the equation at a `let` whose own reading succeeds
(`LetTailDeclStartG`), and the body's reading succeeding at the body's start (`readsAt_letBody`, (L)). -/

/-- **Reading with a parameter scope is reading at the extended scope** (CHECKER, about the decision procedure alone;
STATED by lead81 in `TableFacts.lean` with the parameters' names `"_"`, RESTATED by lead82 over any names list of the
parameters' length, which the procedure's `.letIn` clause hands (`h.name :: ns`): the names are read only by error
messages; row Q13): the procedure's reading of `t` with the scope parameter `p` at the state whose top frame is `s`
succeeds exactly where, and with the answer, its reading with no parameter at the state whose top frame is `p` over
`s`. -/
def DeclOfScopeG : Prop :=
  ∀ (st : MState) (p s : List DeclInfo) (ns : List String) (t : Term) (d : DeclInfo), ns.length = p.length →
    ((∃ fuel b st', Runs (withLive true (Ochr.declOf fuel false p ns t)) (scopeState st s) b d st') ↔
    (∃ fuel b st', Runs (withLive true (Ochr.declOf fuel false [] [] t)) (scopeState st (p ++ s)) b d st'))

/-- **`LetTailDecl` where its consumers stand** (lead81, RULING-79-LTD; now DERIVED from `DeclOfScopeG`,
`letTailDeclStart_of`): at a table aligned with the state and a `let` whose own reading succeeds at the scope, the table
reads the `let` as its body at the scope extended by the right-hand side's reading. -/
def LetTailDeclStartG : Prop :=
  ∀ (D : Decisions) (st : MState) (sc : List DeclInfo) (x : Hint) (u w : Term), DecTab D st →
    (∃ fuel d b st', Runs (declOfD (.letIn x u w) fuel) (scopeState st sc) b d st') →
    D.declOf sc (.letIn x u w) = D.declOf (D.declOf sc u :: sc) w

theorem letTailDeclStart_of (hDS : DeclOfScopeG) : LetTailDeclStartG := by
  sorry

/-- **(L): the reading a `let` hands its body succeeds** at the body's start, from the `let`'s own reading succeeding at
its start, the table aligned there, and the body's start reached by growing the tables with the right-hand side's
reading pushed. -/
theorem readsAt_letBody (hDS : DeclOfScopeG) {D : Decisions} {st stB : MState} {x : Hint} {u w : Term}
    (hD : DecTab D st) (h : ReadsAt st (.letIn x u w)) (hg : TablesGrow st stB)
    (htop : DecideScope.topReadings stB = D.declOf (DecideScope.topReadings st) u :: DecideScope.topReadings st) :
    ReadsAt stB w := by
  sorry

end Ochr.Meaning.Steps.Form.Master
