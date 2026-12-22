# Machine lane: working note (keep current; a successor continues from this alone)

Worktree `/home/charlielidbury/repos/ochre-machine5`, branch `spine-machine5` (machine5, 2026-11-21; before it
machine4 in `ochre-machine4`/`spine-machine4`, machine3 in `ochre-machine3`/`spine-machine3`, machine2 in `ochre-machine2`/`spine-machine2`; push to your own branch; never `spine` or `main`). Lean project `ochr/core/lean`; build `taskset -c 0-14 lake build <Module>` (long builds in
the background), and `taskset -c 0-14 lake build OchrMeaning` before each push. Report to the lead
(`team-lead`) by SendMessage, then end the turn. Owned: `Steps/MachineMono.lean`, everything under
`Steps/Machine/`. Never edit the checker or other files (to check a consumer, copy it into a scratch
module here, build that, delete it).

STATUS LINE: see "Build state" at the end (kept current at every push).

## What is proved (standard axioms only: `propext`, `Classical.choice`, `Quot.sound`)

### (a) The tables only grow (`grows_*`)

The property is `GrowsIn tb x` (`GrowsIn.lean`): every successful run of `x` from a state whose
globals and declarations are `tb` only extends the tables (`TablesGrow`, `Defs.lean`). Relative to
`tb` because a private copy's exit (`restoreKeep saved`, `exitWorld w`) takes the globals and the
declarations from the saved state, which keeps them only if the saved state had them: true when it
was read earlier in the same run (`get`, `enterWorld` give `OnTab tb s`).
`GrowsM x ↔ ∀ tb, GrowsIn tb x` (`growsM_of_growsIn`, `growsIn_of_growsM`, `GrowsIn.runs`).

- `Comb.lean`: the monad's combinators, Env's brackets (`withLive`, `withErased`, `withRuntime`,
  `withCopying`, `privately`, `inStatement`, `restoreKeep`, worlds), `freshAbs`, `freshLoan`;
  `GrowsAt s x` for read-then-write-back code; `growsIn_get_restore` (`closeBlock`'s `set e … set cur`).
- `EnvLeaves`, `DecideLeaves`, `MachineLeaves`: every function outside the machine's mutual block
  that the block calls.
- `IH.lean`: `MachineGrows tb nf`, one field per function of the block (generated; functions taking
  no fuel, `joinLogged` and `lentInFields`, proved on their own); `joinContRet` (`RetOk`).
- `Zero.lean`, `Step*.lean`, `All.lean`: `machineGrows : ∀ nf, MachineGrows tb nf`.
- The files `IH`'s fields, `Zero`, `Step*` and `All`'s two structure instances are GENERATED from
  `Machine.lean`'s signatures by the scratchpad scripts `gen.py`/`gen2.py`/`regen.py` (described under
  "Regenerating" below); hand edits in them are `evalType_succ`, `observe_succ` (the `n + 1`
  unfolding by `rfl`: those two functions' equation lemmas time out when generated) and the
  heartbeats of `step_callFn`.
- `MachineMono.lean`'s `grows_*` follow from these; `restoreKeep_grows` is the corrected
  `grows_restoreKeep` (hypothesis `TablesGrow saved cur`); `grows_closeBlock_of` the corrected
  `grows_closeBlock` (hypothesis: every arm grows). The two false ones stay, flagged, until
  `EqJAsm` moves (`False.lean` has `not_grows_restoreKeep`; `eq_step_asm` goes through with
  `restoreKeep_grows`, checked on a scratch copy: a forward chain of `TablesGrow` along the run,
  then the same `back`s; `J_split` must give the arm's growth for `grows_closeBlock_of`).

### Decisions agree across fuels (`FuelDefs.lean`, `DecideFuel.lean`)

`FuelLe x y`: every success of `x` is one of `y` (same value and final state) from the same state and
ANY budget and log (the decision procedures never touch either). Each function of Decide's block the
decisions reach is `FuelLe` itself one fuel up (`decideFuelLe`, `jdFuelLe`, `jaFuelLe`,
`fuelLe_typeState`; macro tactics `fuel_go`, `fuel_ih`, both bodies walked in step). Hence
`FuelAgree`/`FuelMono` for each field of `Decisions` as `checkerDecisions₀` and `DecTab` read it
(`fuelAgree_flags`, `_placeDecl`, `_declOf`, `_copy`, `_piSort`, `_joinMoves`, `_rePointed`,
`_typeState`, `_typeDecl`). `DecisionsFF.decide_fuel_agree` (a `sorry` on `spine`) is proved in its
own form as `decide_fuel_agree'` (`DecideFuelFF.lean`); `DecisionsFF` imports only `Statements`, so it
can import `DecideFuel` and take that proof term verbatim. NOT the block captures (`ckBlockCaps` runs the machine: a fuel induction over the
whole block, the same shape as (a) but relational; see the queue).

### machine2: `DecTab.back` and the column's inversions (2026-11-21 evening)

- `DecBack.lean`: `decTab_back` (= `MachineMono.DecTab.back`, = `ColumnC.DecBack`). One-way simulation
  `Fwd R x` = `Keep x` and every success from `s₁` is one from each `R`-related `s₂` (same value,
  budget, log). Keep is bundled so binds need `R` only at start states. Relations: `TabLe` (tables;
  `declCopy` at raw states), `LiveLe` (+ mode, + top readings when `liveScope`), `EnvTab` (+ same
  frames: the `scopeState` pairs), `LiveEq` (a state against `scopeState` at its own readings:
  `decTab_declOf_at`, `decTab_placeDecl_at`, the machine's own reading is the table's).
- `Inv.lean`: run inversions (`runs_get_bind`/`runs_modify_bind` as `Iff.rfl` for `rw`, `Runs.tick_bind`,
  `Runs.log_bind`, `Runs.onFail_inv`, `Runs.located_inv` (equal up to `locs`), `Runs.noteValue_inv`,
  Keep lemmas, `preFlags_inv`, the `peel` macro for SMALL hypotheses).
- `EvalInv.lean`: `evalAt_inv`, `evalInvR`. `StepInv.lean`: `quiet_conv` (D103), `expectTy_inv`,
  `succInvR`, `letInvR`, inversions of `refineDecl`, `getFlags`, `pushBind`, `pushTemp`, `popTemp`.
- TECHNIQUE (what worked): `unfold Ochr.evalCore at h` is fast (no zeta); peel `tick`/`get`/`wanted`;
  then either `change Runs (case's do block) _ _ _ _ at h` (cheap for small cases, `succInvR`) or
  `simp only [Term.placeOperand?] at h` (reduces the 40-arm match to the case, `letInvR`; a verbatim
  `change` for `let` took 4 min and failed). Equation lemmas: `f.eq_1` is the `n+1` case where it
  exists (`eval`, `dropTopBind`, `conv`, `endLoansOfTopBind`); `evalAt.eq_1`/`evalCore`'s time out.
  Big hypotheses: never `simp`/`split` (zeta duplicates join points, `split`'s simp hits its step
  limit): targeted `rw [runs_get_bind]`, `rw [if_pos]` with the condition as a side goal,
  `Runs.bind_inv`, and `clear` what `obtain := Runs.bind_inv h` leaves behind. Witnesses: an `rfl`
  or a hypothesis about `st₀.field` in an anonymous constructor assigns the state metavariable by
  first-order approximation before the run does: give states explicitly, or `?_` and fill after,
  `by exact ⟨rfl, …⟩` to delay. A record literal spanning lines must keep its fields at one indent.
- Proposed forms (reported to the lead; each docstring says why): `EvalInvR` (pre-pass pinned by the
  reading, not `D.flags`), `SuccInvR` (typed clause on `T₀` as returned, no `some`), `LetInvR` (`u`'s
  reading at the ENTRY, `T₀ : Option`, `ModeEq` for the mode, no Inv clause, no `0 < size`).
  `AssignNumInv` is FALSE without `b.ty = some .tNat` (a field step under a non-number is a match).
- `ReadInv.lean`: `varNumInv` (= the lead's `VarNumInv`, exact). `BorrowInv.lean`: `borrowNumInv` (= the
  lead's `BorrowNumInv`, exact, spine-lead8). The read machinery at a variable holding a number:
  `NumAt`, `runs_placeType_var`, `runs_repackAt_num`, `runs_accessPath_num`, `runs_accessInside_num`,
  `runs_content_var`, `runs_readPlace_num`, `runs_borrowPlace_num`, `runs_copyRead_inv`,
  `runs_isCapture_inv`, `runs_unsizedCheck_num`, `runs_openWrite_var`, `runs_freshLoan_inv`.
  Two traps: a case split on `bd.val`'s shape (`rcases hx _ hn.num with e | ⟨w, e⟩; rw [e] at h`)
  reduces readPlace's `match v`; `obtain ⟨rfl, rfl⟩` on a state equation may eliminate the NAMED state
  (`st`) in favour of the local one, so state a sub-lemma over an arbitrary state (`varNum_read`)
  rather than naming states after substitutions.
- Ruled by the orchestrator (2026-11-21, OPEN.md on spine-lead8): `InvCore` DROPPED; the invariant is
  carried by state-level lemmas `Inv D Γ st.norm → Inv D Γ st'.norm`, one per kernel shape an
  inversion fact concludes (first column: a number binding set to ⊥, a binding pushed at Nat holding
  a number, the top binding popped, a number temporary pushed, `setAtE (.succ v₀)`; the borrow
  column's five are listed in OPEN.md). The lead states them in `FormMachine.lean`; this lane proves
  them. `Inv` under `Kern` is free (`Kern a b` is `a.norm = b.norm`).
- Reviewed (reported 2026-11-21): `AssignDerefInv` FALSE by reading (y's old content a borrow:
  assignPlace's [Drop] ends it; fix `(∀ m z, w ≠ .borrow m z)` in the Kern clause's antecedent);
  `SeqInv` needs `ModeEq st₁ stW` for `Mode stW` and loses its Inv clause; lead8's LetInv conjunct
  `topReadings st₁ = topReadings st` is provable only for u without a write (Z, S, variables, let:
  an induction through `eval`; a write at a non-Nat variable runs the [Proj] match); `VarEndInv` true
  (its work: `endTopLoan`/`endBorrow` inverted at the two-binding state).
- `InvShape.lean`: `inv_of_kern` (free), `runs_conv_of_beq` / `runs_expectTy_of_beq` (a comparison of
  `==`-equal values is the identity: the column's `S(u)` with `u : Nat`). Its docstring warns: the
  state-level lemmas over a push/pop of a binding meet `ShapeFacts.fits`, which reads `D.placeDecl`
  at the TOP READINGS, so they need the table aligned at the new state; a number set where a place
  reads `.ind n _` violates `fits`. The general "every run keeps `absTy.size = nextAbs`" (WF6 across a
  private exit) is a whole-machine induction like `machineGrows`, to schedule when a step needs it.
- `lead9` (origin/spine-lead9 332b0a1e) adopted `SuccInvR`/`LetInvR` word for word, deleted `InvCore` and
  `ColTerm`, and bundled ten state-level Props as `InvSteps` (top of `OPEN.md`); `column_C_ff` now
  assumes exactly `VarNumInv` + `InvSteps`. Its finding: `Inv` across a `Quiet` stretch is not
  state-level (`Quiet` leaves `nextAbs` and the new unknowns' types free; WF6's `absTy.size = nextAbs`
  and WF8/WF11 on `absTy` read them). It added `KeepsInv st st₁` beside each `Quiet` (in `VarNumInv`,
  `BorrowNumInv`, `AssignNumInv`, `AssignDerefInv`, `VarEndInv`) and `InvExpectTy` for `S`. This
  RESTATES `VarNumInv` and `BorrowNumInv` (proved here in the earlier form).
- JUDGEMENT (machine2) between `KeepsInv` (lead9's) and extending `Quiet` with two fields (`nextAbs` in
  step with `absTy`'s size; the new unknowns' types clean): both are true of the code, and for a
  comparison of values that are not `==` BOTH rest on the same whole-machine invariant (every run keeps
  `absTy.size = nextAbs` and makes only clean types: an induction of `machineGrows`' size), so neither
  avoids it in general. For the columns NOW, `KeepsInv` is cheaper: every `Quiet` witness in
  `varNumInv` and `borrowNumInv` is the state itself (`Quiet.refl`), so the new conjunct is
  `fun _ _ h => h`, a one-line change to each proof; `InvExpectTy` for the column's `S(u)` with
  `u : Nat` follows from `runs_expectTy_of_beq` (the check is the identity). Extending `Quiet` is the
  more uniform endpoint but forces `quiet_conv` to prove the two fields for EVERY comparison at once,
  i.e. the whole-machine induction immediately. Recommendation: keep `KeepsInv` now; move to the
  extended `Quiet` (with the induction) when a column first needs a comparison of unequal values.
- NEXT, in order (the orchestrator's, 2026-11-21 night):
  1. settle the `KeepsInv` / `Quiet` decision above with the orchestrator (recommended: `KeepsInv`);
  2. the ten `InvSteps` (review each for truth first; note `ShapeFacts.fits` reads `D.placeDecl` at
     the TOP READINGS: a push/pop needs the table aligned at the new state, and a number where a
     place reads `.ind n _` violates `fits`);
  3. re-prove `VarNumInv` and `BorrowNumInv` in lead9's restated form (add `fun _ _ h => h`);
  4. `VarEndInv` (the inversion of `endTopLoan`/`endBorrow` at the two-binding state);
  5. the unconditional corollary of `ColumnCFF.column_C_ff` (`varNumInv` + the `InvSteps`);
  6. then merge `origin/main` into the proof line (D115 at 226dcdd6: calls' heads and arguments,
     constructor fields, an assignment's right-hand side, a borrow made during invalidation, an arm's
     result at the join, the comparison's generic arguments held as typed temporaries; `evalCall`,
     `callFn`, `runBodyCore`, `closeCall`, `evalCtor`, `joinEnds`, `convFnRun` changed; D116 pending:
     `clone` of a proof place returns the proof), re-run the generator (`gen/`, "Regenerating" above)
     so `machineGrows` holds, repair `Steps/` minimally, list every `sorry` left with its reason; a
     statement the change makes false is a finding.
  Still owed from the borrow column's review: `AssignDerefInv` and `SeqInv` in their fixed forms, the
  LetInv readings conjunct for a write-free `u`.

### machine3 (2026-11-21 night): InvSteps, PlaceLocal, the first unconditional column, SeqInv

- Form point RULED: keep `KeepsInv` (lead9's). The extended `Quiet` (fields: `nextAbs` in step with
  `absTy`, the new unknowns' types clean, AND `absDecl`: old readings kept, new ones sorted, since
  `ShapeFacts.readingsSorted` reads it) with the whole-machine induction is scheduled for when a
  column first compares unequal values (`InvExpectTy` beyond `==`).
- Six of the ten `InvSteps` were false at a free table (`Inv D Γ` takes any `D`; `ShapeFacts.fits`
  reads `D.placeDecl` at the top readings). Fix adopted word for word by lead9: `Form.PlaceLocal`
  (root-locality + no inductive under `.other`/`.ref .other`), on the push/pop and write lemmas.
- Proved (standard axioms; `FormFacts` prints all): `invSteps : InvSteps` (`InvEnv.lean` generic
  value-level transfer `inv_step`; `InvPos.lean` position-level `PosRel`/`inv_of_posRel`;
  `PlaceLocal.lean` `readClauses_reroot` for a binding pushed/popped; `InvSteps.lean` the ten,
  `invLend`/`invEndRead'` via `inv_step` directly); `invExpectTyEq`; `placeLocal_ff`
  (`PlaceLocalFF.lean`: `Fwd2` two-computation simulation of `placeDecl` on a re-rooted place,
  `ResIn` result invariant); `column_C_free` (`ColumnCFree.lean`; the lead must import it from
  `Ochr/Meaning.lean`); `seqInvR` (`SeqInv.lean`, `SeqInv` with `ModeEq` under the Kern
  antecedent, reported: unconditional it is a whole-machine fact) and `runs_dropValue_inert`.
- NEXT (the borrow column, for `column_B_free` = `column_B_ff` with everything discharged):
  1. `VarEndInv`: TRUE by reading; ALL PIECES PROVED in `VarEndInv.lean`, only the assembly
     `varEndInv : VarEndInv` remains (pattern: `ReadInv.varNumInv`, lines ~353-391):
     - `runs_repackAt_lent` (repackAt at `x ↦ loan_l` is the identity);
     - `runs_accessPath_lent` (the path access ends `l`: result `{st with env := setAtE (setAtE env
       (bind 0 1) ⊥) (bind 0 0) w}`), built from `runs_endTopLoan_two`, `runs_endBorrow_two`,
       `runs_endTail_two`, `runs_mapState_two`, `runs_substV_hit/miss`, `runs_lendV_miss`,
       `setAtE_same`, `setAtE_comm`, `findBorrow_two`;
     - `runs_readPlace_after` (machine2's `runs_readPlace_num` with its access step generic: give
       `hacc` = `runs_accessPath_lent`, and `NumAt` at the ended state).
     Assembly: `DecTab.back` to `st`; unfold `evalCore`, tick, `wanted`, `placeOperand?`,
     `runs_projIn_var`; typed: `runs_placeType_var` (needs `ckVarPos st.env 1 = some (bind 0 0)`:
     NOT a hypothesis of `VarEndInv` (an extra empty frame above would make the top frame empty);
     derive it from the run's success: `varPos 1` succeeded, so `ckVarPos st.env 1 = some pos`
     (`runs_varPos_inv`), `pos ∈ allPos` (`ckVarPos_mem`, InvSteps), and `pos = bind 0 1` would
     need a third binding in frame 0, contradicting `allPos = [b00, b01]`; simplest is a lemma
     taking `∃ pos, ckVarPos st.env 1 = some pos`, the pos obtained inside placeType's inversion or
     before it), then `runs_repackAt_lent`, then `runs_readPlace_after`; untyped: `placeTypeQ` or
     none, as varNumInv. The copy decision: `decTab_placeDecl_at` at the ENDED state; its top
     readings equal `st`'s (setAtE keeps decls: `back_setAtE`), so `D.copy (D.placeDecl (topReadings
     st) (.var 1))` is the run's `c`. `Quiet st st` (`Quiet.refl`), `KeepsInv` trivially; Kern:
     the ended state with `placeLog := X` (move) is `Kern`-equal to the conclusion's.
  2. `AssignDerefInv` (fixed form, `w` not a borrow): review against `evalCore`'s `.assign`
     (lentProofAssign, the hint/`Tp0` placeType?, `eval u`, the type check, accessPath at `*y`
     (no ending: `firstLiveLoanOnPath` on `borrow l w` at `[deref]` meets a number), `assignPlace`,
     `openWrite`), then prove. Not yet reviewed.
  3. Then `column_B_free` (as `column_C_free`; `SeqInv` is now restated in FormMachine and proved,
     `FormFacts.seqInv`, 9a54a71e, the orchestrator having let this lane apply forced statement fixes
     itself while the lead lane is empty: edit FormMachine + the minimal consumer lines, keep
     OchrMeaning green, list every edit in the report).
  4. Asked by the orchestrator (from the retired lead): `DropNoopInv` concludes only `Kern`; also
     conclude `ModeEq st st'` if true of the code (dropTopBind on a loan-free, borrow-free binding:
     topIdx, gets, `endLoansOfTopBind` no-op, the pop: no mode field touched, so it should be), prove
     the stronger form, apply the statement change (FormMachine + consumers in ColumnLet/ColumnLetB),
     report it.
  5. The model lane (`model4`) is changing the reference run under the columns (SGood `uniq`, `.letIn`
     reading before `u`, typed hints); after it lands, merge `origin/spine` and check `column_C_free`
     still builds unchanged; tell the orchestrator at once if not.

### machine4 (2026-11-21 night): the borrow column closed with nothing assumed

- `varEndInv` (`VarEndInv.lean`, "The assembly"): the variable's position is derived from the run's
  success (`ckVarPos_one_two`: every branch of `.place` runs `varPos 1` first; `allPos = [b00, b01]`
  does not fix `env.size = 1`); the copy decision read at the ENDED state, whose top readings and
  tables are the entry's.
- `AssignDerefInv` was FALSE (y lent at u's end: the access ends y's borrower) and two conjuncts were
  whole-machine facts (ModeEq across an ending, KeepsInv across a comparison of unequal types);
  RESTATED in FormMachine (conditions on u's END state `st₁`, under the conclusion), consumers
  adapted (`assignDeref_core`'s `hnum` also gives u's type is Nat; `run_write`; `sim_write_read`),
  proved (`AssignDerefInv.lean`). Trap met: the hint's `if … (u matches …)` is duplicated by the
  do-elaborator's inlined join point; naming the condition (`by_cases`, `generalize`) timed out at
  whnf; `Runs.ite_bind_inv` (shared continuation) inverts it without naming it.
- `column_B_free` (`ColumnBFree.lean`, root-imported), `dropNoopInvM` (DropNoopInv + `ModeEq st st'`;
  FormMachine's `DropNoopInv` NOT restated: no consumer needs the mode; its `holdsBorrow` hypothesis
  is unused).
- NEXT: step 5 of the brief (merge `origin/main`: D115/D116; regenerate `gen/`; repair; list sorries),
  only after telling the orchestrator.

### machine5 (2026-11-21): the fragment's facts (`FragOpen`, 18 statements in `Steps/FragMachine.lean`)

Target: `frag_run_free` = `FragTop.frag_run_ff` with all 18 `FragOpen` fields proved, in
`Steps/Machine/FragFree.lean` (root-imported; header: the checker's run existing is not proved; a
fragment; the meaning from the model half). Reports to `team-lead` by appending to
`…/scratchpad/reports/machine<N>.md`; SendMessage only for a non-minimal false statement or the stop.

PROVED (standard axioms, root-imported):
- `DropLentFail` (machine4, `FragFacts.lean`, restated: the temporary the only holder).
- `FragInv.lean`: `invPopBot`, `invSetBotNum`, `invPopUnit`, `invBindUnit`, `invEnd`, `invLendG`. Tool:
  `inv_of_fval` (Inv across a change to an all-`FVal` environment; the position-reading clauses from
  loan/borrow uniqueness, read at the old state off WF2's count (`inv_loan1`) and WF1's shapes
  (`inv_bor1`)); `setAtE` lemmas for any position (`*_setAtE_any`, temporaries too); `FEnd.erase'`.
  `InvSteps` generalised in place for a unit binding (`BindsFrom` admits `Unit`; `noInd`,
  `inv_pushBind` take `.unit`). `PlaceLocal.unit` added (FormMachine) and `placeLocal_ff` extended.
- `FragRuns.lean`: `evalLow` (goal-directed `NoRun` walk of `evalAt 1`; walking the hypothesis timed out),
  `varBotInv`, `borrowBotInv` (⊥ versions of the read machinery: `runs_content_at`, `runs_repackAt_bot`,
  `runs_accessPath_bot`, `runs_accessInside_bot`, `noRun_readPlace_bot`, `noRun_borrowPlace_bot`).
- `FragEndRuns.lean` (the shared core, IN PROGRESS): `setAtE_valAt_self` (writing a position's own value is
  the identity), `foldl_setAtE_id`, `foldl_setAtE_one`, `runs_forIn_fold`, `runs_mapState_fold`
  (`mapState f false` = the fold of `setAtE p (φ (valAt p))` when `f` acts as a pure `φ`).

RESTATED (minimal, in the lead's files): `SeqBorInv` gains `(∀ q ∈ allPos st₁.env, valAt st₁.env q = .loan l → q
= px)` (the end's `substEnv` gives `c` to EVERY holder of `loan_l`); `FragSeqB.seqB_core` supplies it
from `hF₁.loan1`.

REVIEWED TRUE, NOT YET PROVED, in the order to do them:
1. `runs_endBorrow_fend` / `runs_endTopLoan_fend` (FragEndRuns, next): `FEnd s.env px ph l c` → a run of
   `endBorrow k l` ends at `{s with env := endE s.env px ph c}`. Copy `VarEndInv.runs_endBorrow_two`
   (its `hK` continuation, the obsFrame split) with `ph` general: `findBorrow s.env l = some ph` from
   `FragFacts.findBorrow_unique` + `FEnd.bor1` (an FVal value holds borrow `l` only as `borrow_l _`);
   `cases ph` before the obsFrame `match p`; the tail = `runs_endTail_fend`: `setAt ph ⊥`, then
   `substEnv` by `runs_mapState_fold` with `φ v = if v = loan l then c else v`, `P = FVal` (substV hit
   at `loan l`: `runs_substV_hit`; miss elsewhere: `runs_substV_miss`, an FVal value other than `loan_l`
   has no `exact (loan l)` atom), the fold computed by `foldl_setAtE_one` at `px` (FEnd.loan1); then
   `lendEnv (.ended l [])` by `runs_mapState_fold` with `φ = id`, `P v = FVal v ∧ no label l`
   (`runs_lendV_miss`), fold = identity (`foldl_setAtE_id`). Then `endE` is `setAtE (setAtE E ph ⊥) px c`
   (exactly the order of the run). `endTopLoan`: holder `ph = .bind f' j'` (the F4 check errs or passes;
   no D106 error at a binding).
2. `DropBorrowInv`: `dropTopBind` → `topIdx`, `b.val = borrow l c` → `endBorrow` (1) → pop. Quiet = refl.
3. `VarLentInv`: `varNumInv`'s skeleton (`ReadInv.lean`) with `runs_repackAt_lent` (VarEndInv), the
   access through `runs_endTopLoan_fend` (accessPath loops once: after the end `x ↦ c`, a number), then
   `runs_readPlace_after` (VarEndInv) at the ended state; the copy decision at the ended state (top
   readings unchanged: `back_setAtE_any`).
4. `BorrowLentInv`: `borrowNumInv` (BorrowInv.lean) with the access ending `m` as in 3.
5. `SeqBorInv` (restated): `seqInvR` (SeqInv.lean) + `dropValue` of `borrow_l c`: `pushTemp`, `endBorrow`
   at the temporary (FEnd at the pushed env: holder the new temp), `popTemp` (now ⊥).
6. `AssignVarInv`, `AssignDerefInvF`: `assignDerefInv` (AssignDerefInv.lean) is the template; for
   `AssignDerefInvF` re-prove inside the same inversion adding the conjunct (y ↦ ⊥ at u's end: the
   assignment's `accessInside` runs `content (*y)`, which errs through ⊥); `AssignVarInv`: `x` a number/⊥
   overwritten, or lent (the access ends `m` by (1)).
7. `FragDec` (at the fuel-free table): for every fragment term, `declOfD t` succeeds at some fuel at
   `scopeState st₀ sc` with `A.rd` when `sc` reads Γ's variables `A.rd` (induction on `FTy`, the scope
   generalised; `.var i` reads `sc[i]`, `letIn` extends the scope); then `readDecisionFF_of_runs` with
   `decide_fuel_agree'`; `preFlags` of `.other`/`.unit`/`.ref .other` at a non-call is `(false,false)`.
8. `FragRun`: the checker-only induction over `FTy` mirroring `frag_sim`'s cases (EvalInv, then each
   form's inversion fact, IH on sub-terms, the FSt/FStT transfer lemmas of `Frag*.lean`). The largest.

Traps met (machine5): `by_contra`, `convert`, `split_ifs` do not exist (no Mathlib): `Classical.byContradiction`;
a `match` written in a lemma statement elaborates to its own matcher, so `rw` with `occ_loan` /
`occ_numBorrow` fails against `MState.Occurs`'s lambda: use `(occ_loan _ _).symm.trans h` (defeq);
`subst` after `runs_getAt_inv` keeps the OLD state name (`s`), the new one (`s₂`) is gone; an
`induction` hypothesis's argument order is the reverted order: state a loop lemma separately with
explicit arguments (`runs_forIn_fold`); `(… : c.Bland)` type ascriptions do not give dot-notation on
`Value.Bland`: call `Ochr.Value.Bland.anyAtom (v := c) …`.

### machine6 (2026-11-21): 17 of 18 `FragOpen` facts proved; `FragRun` false as stated, its proof under way

PROVED (standard axioms, root-imported, branch `spine-machine6`):
- `FragEndRuns.lean`: `runs_endBorrow_fend`, `runs_endTopLoan_fend` (from `EndAt` = `FEnd` without the
  temporaries clause, which no end reads; `FEnd.endAt` converts): `endBorrow l` ends at exactly
  `{ s with env := endE s.env px ph c }`.
- `FragEnds.lean`: `dropBorrowInv` (+ `dropBorrowInvM`, which also gives `ModeEq st st'`), `varLentInv`,
  `borrowLentInv`, `seqBorInv` (`runs_dropValue_borrow`, `popTempE_endE_push`).
- `FragAssign.lean`: `assignVarInv` (`runs_assignPlace_after`: [Assign] at a root after its path access),
  `assignDerefInvF` (`noRun_assignPlace_deref_bot`).
- `FragDecs.lean`: `fragDec` (any end state, any `bc`): `declOf_frag` builds the unchecked `declOf` run as
  a `runAll` equation (forward runs: `runAll_bind`, `runAll_withLive_pure`, `runs_of_runAll`).
RESTATED: `AssignVarInv`'s `ModeEq st₁ st'` conjunct gained the antecedent "x's old content is a number,
`⊥`, or lent to a binding (`FEnd`)" (unconditional it is a whole-machine fact; consumer unchanged).

FALSE: `FragRun` (Steps/Frag.lean). `FSt` says nothing about the label counter; `&x` lends at the counter.
Counterexample: `z ↦ loan_0`, `w ↦ borrow_0 Z`, `x ↦ Z`, `nextLoan = 0`; `&x` gives `x ↦ loan_0` and
`borrow_0 Z` in flight; the run succeeds; `FStT.loan1`/`bor1` fail. Proposed to the lead (fix (A)): one
more antecedent, `∀ l, st.norm.Occurs l → l < st.nextLoan` (Inv's last conjunct; every consumer has it
from `Pre`). AWAITING THE LEAD'S RULING (A, or (B): a freshness field in `FSt`/`FStT`).

IN PROGRESS: `FragRunF` (`FragRunProof.lean`): `FragRun` with `Fresh st` at the entry and `Fresh` at the
end with the value in flight (`RunOut`). Done: `frag_lift_run` (a case at `evalCore`, `CoreCase`, gives the
step at `eval`: `evalLow`, `evalInvR`, the Kern transfers), `core_zero`. The groundwork, all proved
(`FragRunLemmas.lean`): `Fresh`; `SameSkel`; `FStT.mono` (a value change with one skeleton adding no
label); `FSt.toT`, `FStT.toFSt`, `FStT.of_erase`; `FSt.pushNum` (number or `()` in flight); `FStT.setAt`;
`FStT.ofEnd` (end at bindings); `FSt.lend` (`&x`, needs `Fresh`); `FStT.popBind`; `frag_drop` (the `let`'s
drop: `DropOut` = FStT Γ, Fresh, ModeEq, top temps, readings `.tail`, size); Fresh across each. In
`FragRunProof.lean`: `FSt.setInert`, `FSt.ofEnd`, `topReadings_setAt`, `FSt.nat_at`.

NEXT (the recipe): prove `fragRunF (hdec : FragDec D) : FragRunF D` by `induction hty`, each case
`frag_lift_run hdec hty (core_X …)`, the IH an `eval`-level `RunOut`. Cases:
1. `var` (`FSt.var_cases`): number: `varNumInv` (T? from `hTs`/`hT` and `b.ty = Nat`), `Quiet` → `FSt.of_erase`
   and `Fresh.of_erase`; copy: `Kern` then `pushNum`; move (`cases hc : D.copy …`): `FSt.setInert` with `⊥`
   (`holds_bot`) then `Kern`, `pushNum`. Lent: `varLentInv`, `FSt.ofEnd hF.endAt` (then `setInert` ⊥ on a
   move). Moved: `varBotInv` contradiction. topReadings: `topReadings_of_erase`, `topReadings_setAt`,
   `topReadings_endE`.
2. `bor`: number: `borrowNumInv`, then `FSt.lend` at `stq` (Fresh from `Quiet.nextLoan`); lent:
   `borrowLentInv`, `FSt.ofEnd` then `FSt.lend` at the ended state; moved: `borrowBotInv`.
3. `succ`: `succInv`, IH on `u` (`.inl` tail), `FStT.untemp` (FragSeq), `Quiet` → of_erase, `pushNum`.
4. `asg`: `assignVarInv`, IH on `u` (hint `hu`), `untemp`; x at `st₁` by `FSt.top`: number/⊥ → `setInert`;
   loan → `FSt.fend` then `FSt.ofEnd` then `setInert`; mode via the restated antecedent; `pushNum .unit`.
5. `asgD`: `assignDerefInvF`, IH, `untemp`; y holds ⊥ (contradiction by the new conjunct) or `borrow l w`:
   `FStT.setAt` with `borrow l v₀` (labels kept), `toFSt`.
6. `letIn`: `letInvR`/`LetInv`, IH on `u`, `du = A.rd` (FragDec), `fst_push` (FragLet) then `Kern`; Fresh of
   the pushed state from Fresh with the value in flight; IH on `w` (tailDecl `.inr` via FragDec, as
   `letF_core`); `frag_drop` at `st₂.withTempT r T?`; `popped_of_topTemps` (FragLet) gives `v = r`;
   readings: `topReadings_pushBindE`/`popBindE` (InvSteps).
7. `seq`: `A ≠ ref`: `seqInv` (its `Kern stu stW ∧ ModeEq` under no-borrow/no-loan), `untemp`, IH on `w`;
   `A = ref`: `seqBorInv`, its antecedents from `FStT` at `stu.withTempT` (`FStT.noHold`), `FStT.endTemp`
   (FragSeqB) gives `FSt` after `px ↦ c`; Fresh by `Fresh.setAt`.
Then `frag_run_free` in `FragFree.lean` = `frag_run_ff` with `FragOpen` built from the proved facts and
`fragRunF` adapted to the lead's ruling (under (A): `FragRun` restated with the counter antecedent; its
consumers pass `Inv`'s last conjunct; `Fresh` from it via `occurs_of_pos` + `occ_loan`/`occ_numBorrow`).

RULING (lead, 2026-11-21): fix (A); FSt/FStT unchanged; the restatement and the consumer edits on this branch,
one line per consumer passing Inv's last conjunct (`hp.inv`'s 14th conjunct, from the `Pre` each consumer
holds at that state). NOT DONE (machine6 at its context limit). The call sites of FragRun: FragLet.lean
693 (u at st₀: `hp.of_kern hk₀`) and 728 (w at stB: `hpB`), FragSeq.lean 100, FragSeqB.lean 233, FragAsg.lean
116 and 241, FragTop.lean 58 (`(pre_stC dm D ρ).of_kern hk`), and FragSim.lean 75 through `FragRun.nat`
(FragNatRun). SNAG at the last: FragSim's `S(u)` case calls FragNatRun inside `Column.succ_core`'s `hnum`
callback, which receives only `Pu st₀` (= FSt Γ), not `Pre`; so FragNatRun cannot be given the counter
fact there without changing `succ_core`'s `hnum` to also receive it (Column.lean: one line in the
statement, one at its use (line 330: `(hp.of_kern hk₀).inv`), and one binder in each of its two other
callers, ColumnC.lean 257 and ColumnBSim.lean 146). Reported to the lead.

Traps met (machine6): the names `FT`, `topTemps` are ambiguous inside `Machine` (write `Form.FT`,
`Form.topTemps`); a lemma named `Fresh.endE`/`FStT.endE` shadows `endE` inside its own statement (named
`ofEnd`); a lemma about `FSt`/`FStT` must be declared `_root_.Ochr.Meaning.Steps.Form.FSt.x` for dot
notation; `{ s with a := …, b := … }` split over two lines needs newline-separated fields without commas;
`subst` after `obtain ⟨…, h⟩` can re-expose a shadowed `h` (name the new hypothesis freshly); `show` of
a goal on `{ s with env := E }.env` with metavariables fails (use `change` with explicit terms).

### machine7 (2026-11-21): all 18 `FragOpen` facts proved; `frag_run_free` has no assumed fact

PROVED (standard axioms, root-imported, branch `spine-machine7`):
- `FragRun` RESTATED per the lead's ruling (fix A): one more antecedent, the label counter above every
  label that occurs (`∀ l, st.norm.Occurs l → l < st.norm.nextLoan`, Inv's last conjunct); `FragNatRun`
  likewise; `FSt`/`FStT` unchanged. Consumers pass the conjunct from the `Pre` they hold; `Column.succ_core`'s
  `hnum` takes it too (ColumnC/ColumnBSim: one ignored binder). Commit a4d0ef081 (edits by machine6).
- `FragRunProof.lean`: `fragRunF` (by induction on `FTy`, each case at `evalCore` lifted by
  `frag_lift_run`): `core_zero`, `core_var`, `core_bor`, `core_succ`, `core_asg`, `core_asgD`, `core_let`,
  `core_seq_inert` (first part `Nat`/`Unit`, `seqInv`), `core_seq_bor` (first part `&Nat`, `seqBorInv`);
  `fresh_of_counter` (Inv's conjunct gives `Fresh` at a fragment state); `fragRun : FragDec D → FragRun D`.
  Helpers there: `core_out_of`/`core_out_num` (a case's end from the state of its last write),
  `Fresh.pushBind`, `FSt.setKeep`, `FSt.holds_nat`, `FSt.ty_at`, `topReadings_lent`, `quiet_size`.
- `FragFree.lean`: `fragOpen_ff st' : FragOpen (checkerDecisionsFF st')` and `frag_run_free` = `frag_run_ff`
  with it: the fragment's run theorem with NO assumed fact.
Not touched: `FragTop.lean`'s docstrings still call `FragOpen` "the facts not yet proved" (outside this
lane's files).

READ, NOT PROVED (lead14's statements in `Steps/ParFacts.lean` on `spine-lead14`, against the checker):
- `VarNumAInv`: TRUE as stated. The read of a variable holding `Sᵏ(Z)` or `Sᵏ(σ)` takes the number's
  code path in `evalCore`/`readPlace`/`repackAt`: `hasDependent` is false on `.abs` (so [Repack]
  returns at once), `firstLiveLoanOnPath`, `loans`, `ownedLoans`, `outerLoans`, `hasHole` see no atom in
  `.abs σ`, the read's `match` takes the `_` arm. The one new step is `unsizedCheck` on a bare `.abs σ`
  at runtime (`absType σ`, `isUnsizedType`): it only reads the state, or fails. Proof = `varNumInv`'s
  (`ReadInv.lean`) with `NumAt.num` generalised, `runs_hasDependent` and `runs_unsizedCheck` for NumA,
  and the value split `zero | succ | abs`.
- `InvNumA`: all three TRUE as stated. A numeral over an unknown holds no loan, borrow, `⊥`, closure,
  sealed program or constructor value, so every clause of `Inv` reading Ω's values is as for a number;
  the one new obligation is (WF6)'s bound on the unknowns occurring in Ω (`Refd σ → σ < absTy.size`),
  which `push` gets from `NumAt` (`absTy[σ]? = some Nat`); `pop` and `setBot` only remove atoms
  (`fitsInd ⊥ = true` for (V); the `⊥` at a path-free binding holding no loan meets (WF14)).

### machine8 (2026-11-21): main merged (D118, D119); the four facts read TRUE; `ConstRunJ` proved; `CallJInv` half-built

Branch `spine-machine8` (worktree `ochre-machine5`). Merge of main 9c6ebe88 into the proof line done (7cb2cd800): no
`machineGrows` repair needed (generator reproduces every Step file; no mutual-block signature changed); D119 flipped
`Regress/TailJoin` (leaves now `n ↦ ⊥`; `[Join]` counts T1/T4/T7 = 2, T6 = 3, T5 = 6) and `Regress/JoinPrefixBorrow.TU`
(still rejected, now by [Access] at the join in world Z, as main's own copy says). D118's `undeclaredCheck` only reads.

READ (step 1, against the merged checker): `FixRunI`, `ConstRunJ`, `CallJInv`, `BodyLazyInv` all TRUE as stated (reasons
in the 7cb2cd800..HEAD commit messages and the report). Points that matter for proofs: the read inside `S(#0)` is never
"wanted" (the outer `evalAt` clears `wantTy`; `.succ` calls `eval` without `demand`), so the lazy type is never read;
a PROOF reading of `#0` makes the read a statement (env restored) but then `declCopy` is `true`, so `BodyLazyInv`'s copy
branch covers it; `.any` → no pre-pass, `leafProof` false.

PROVED (standard axioms; root-imported through `ColumnJFree.lean`, whose `ColumnJ.column_J_def4` is `column_J_def`
with `ConstRunJ` discharged: it ASSUMES 4 facts, `FixRunI`, `CallJInv`, `VarNumAInv`, `InvNumA`):
- `ConstRunJ.lean`: `constRunJ : ColumnJ.ConstRunJ` (checkDef's guards via `rfl`-decided conditions; `keep_declared`,
  `keep_fuelLeft`, `keep_undeclaredCheck`; `runs_evalType_nat` for the goal).
- `CallJLeaves.lean`: `piNat`'s decisions at every fuel (`fnClass` 0, `isPropV`, `declKind`, `paramDecls`, `paramFlags`,
  `typeDecl Nat`, the telescope) — reusable for `FixRunI`.
- `CallJEval.lean`: `evalCall_J_inv` (I(Z) down to `callFn` from `stJ2` = stJ + head and argument temporaries),
  `evalAt_inv_call`, `eval_const_I_inv`, `eval_zero_inv`, `eval_nat_inv`, `runs_evalType_nat`, `runs_callType_J`,
  `Runs.privately_inv`, `Runs.withErased_inv`, `Runs.withLive_inv`, `runs_restoreKeep_same`, `Kern.size/temps/binds`,
  `Kern.withTempT'`, `callTemps_J`. `EvalInv.evalAt_inv'` (= `evalAt_inv` + tailDecl kept).
- `NoStuck.lean`: `NSAt x s` ("x from s never ends `Fail.stuck`"), `nsAt_bind` (over successful prefixes),
  `nsAt_onFail`, `nsAt_privately`, `nsAt_withErased`, leaf `ns_*` lemmas and tactics `ns_go`/`ns_go2`/`ns_go3`,
  `decideNS` (the whole Decide block never stuck, by the decideKeep induction), `nsAt_readPlace_num`,
  `nsAt_evalAt` (evalAt stuck only where its evalCore is; hyps headEval false, tailDecl none, not a value).
- `CallJBody.lean`: `nsAt_locateErrors`, `nsAt_atLoc`, `nsAt_noteStateAt_bind`, `nsAt_log_bind`, `nsAt_set_bind`,
  `nsAt_noteValue`, `nsAt_evalCore_varNum` (untyped unwanted read of a numeral never stuck).

FINDING: `CallJInv` needs a fact about FAILING runs. `callFn` runs `runBody` under `catchStuck`; a stuck body run would
close the call off ([App-close]) and the call would return a sealed program, not `S(Z)` (all CallJInv's hypotheses
still hold on that path). So the proof needs `NSAt (runBody …) sR`; `NoStuck.lean` is the infrastructure.

NEXT for `CallJInv` (the plan, in order):
1. `nsAt_located` (∀ LocsEq-states NSAt x → NSAt (located t x fl ot) s). Automation over `located`'s join points blew
   up (dsimp zeta + repeat); do it by hand: `unfold located locatedCore; simp only [bind_assoc]; refine nsAt_get_bind`,
   then split `deep`, `nsAt_log_bind`, split `table.isEmpty`, `nsAt_noteStateAt_bind`, `nsAt_set_bind`, `nsAt_atLoc`.
   Then `nsAt_eval` = located + `nsAt_noteValue` + `nsAt_evalAt`.
2. NSAt of the untyped `eval` of `S(#0)` from the callee state: `evalCore .succ` (tick, wanted, `placeOperand?` none,
   `eval` of `#0`, pure) with `nsAt_evalCore_varNum` (NumAt transfers: it reads env only; `wantHere` false because
   `nsAt_evalAt` hands `wantTy = false` on).
3. Success side of the body: the lazy read (copy `varNumInv`'s `| false` branch with `want = false`; `ty = none`), then
   `evalInvR`/`succInv` for `S(#0)` (reading `.other`, via `DecTab` back from the end of the whole run).
4. `runBodyCore`/`runBody` from the callFn state: depth check; `paramFlags`/`paramDecls` (leaves exist); `paramTypes`
   with need `[]` returns `#[none]`; `funType` of `.gfn I`; push frame; `takeCallTemps`; `pushBind` self and `n ↦ Z`
   (ty none, lazyTy set); `fnClass` 0 (erasedFn false); `needsCtx bodyI` false (`runs_needsCtx_bodyI`); tailNext; body;
   `wholeReturned`; `pushTempAt`; `popFrame` (two drops, no loans: `runs_endLoansOfTopBind_noop`); `popTemp`. Both the
   Runs inversion and the NSAt walk.
5. `callFn` inversion (plan in `CallJEval.lean`'s history: callTemps_J; findIdx none; funType; `runs_callType_J`;
   setLater; `recCheck` writes only recStack or errors; `funType?`/`declKind`/`fnClass` leaves; lent []; fixOf;
   `catchStuck` inversion with the NSAt; setFlags), then `CallJInv` from `evalAt_inv_call` + `evalCall_J_inv`.
Then `FixRunI` (checkDef → checkFix → checkTail → locatedTail → checkTailAt's `_` case; leaves mostly exist: piNat,
evalType Nat; new: `absAt`, `modelSignature`, `borrowParamCheck`, `markCapRec`, `markLastRec`, `popFrameRaw`, a
`locatedTail` inversion), `VarNumAInv` and `InvNumA` (machine7's notes above), `BodyLazyInv` in full.

### machine9 (2026-11-22): the nine column facts read TRUE; main merged (D117, D122, D124)

READ (against the proof line's checker at f6c59f58, before this merge): `SplitPInv`, `FixRunP`, `SplitRInv`,
`FixRunR`, `CallJ2Inv`, `BlockQInv`, `FixRunQ`, `BodyWInv`, `BodyKInv` all TRUE as stated (reasons field by field in
the lane report). Points for the proofs: `catchStuck`'s handler runs from the state AT THE CALL POINT (Lean's
`StateT` `tryCatch`), so a stuck callee leaves nothing, counters included; `recCheck` only rewrites `recStack` or
rejects; `exitWorld` keeps `nextAbs`, `nextLoan`, `absDecl` and `absTy`'s new tail, which is all `KeepsAtZ` needs;
`readPlace` moves a borrow before reading the copy or in-place flags.

MERGE (branch `spine-machine10`, origin/spine b54f9c83 + origin/main e0b73bce, no conflict): the checker gained
`forceHint` inside the mutual block (D124's deferred hint), and `readsHint`, `hintLater`, `resolveLoans` outside it.
Regenerated with the scripts (their paths name the worktree `ochre-machine`: copy them to a scratch directory and
`sed` the path; `regen.py`'s groups now list `forceHint` under `StepCall`); `IH.lean` gained the `forceHint` field;
`MachineLeaves.lean` the grows leaves of `readsHint`, `resolveLoans`; `HintKeep.lean` their `Keep` lemmas. Repairs:
- the typed `let`/`;` tail's hint is now `if typed || !tail then none else hint`: `simp only [Bool.true_or, …]` at
  `StepInv`, `SeqInv`, `FragEnds`, `MasterDepth`, `MasterSeq`;
- an assignment's and a call argument's hint test now runs `readsHint` first (a nested `←` is lifted before the
  `if`, typed runs included): one `Runs.bind_inv` + `runs_keep keep_readsHint` at `AssignDerefInv`, `FragAssign` (two
  sites), `CallJEval` (`runs_needsCtx_zero` no longer used there);
- the untyped inversions `SeqInvDU`, `LetInvDUn`, `LetCallInvU` (`Steps/MasterUntyped.lean`) RESTATED: the tail runs
  at `if st.curTail then hint else none` (they said `hint`, false out of tail position since D124); consumers take
  them at `none` and `rw [ite_self]`.
- `runBodyCore`'s hint is now `readsHint fuel' true false body` (then `hintLater` unless a borrow argument), not
  `needsCtx`: the `CallJInv` plan's step 4 needs `readsHint … bodyI = false` in place of `runs_needsCtx_bodyI`.
PROVED (`HintFacts.lean`): `HintSites.UntypedLetTailNoHint`, `UntypedSeqTailNoHint`, `UntypedMatchNatArmNoHint`,
`UntypedMatchIndArmNoHint` (`runMachineL` of the two runs equal past the tail flag's read), `ClonePeekPlace`.

After the merge (same branch, commits da155db36, 1d97ac932):
- READ: `TailOtherInv` FALSE as stated (`located` restores `locs.callArgs`/`locs.here` after the continuation when the
  editor's table is non-empty; counterexample `MasterTail.TailGuards.stE`/`kLocs`); restated (`∃ st₂, Runs (k v T)
  st₁ b₂ () st₂ ∧ { st₂ with locs := st'.locs } = st'`) and PROVED (`TailOther.lean`: `Runs.locatedTail_inv`, then
  `checkTailAt`'s default case; `tStepOther_free`). `SplitNotInv`, `CallKInv`, `InvMoveBorrow`, `InvPushType`,
  `CheckIndGivesChecks` read TRUE (reasons in the commit message of da155db36).
- Tools for the next proofs: `Runs.locatedTail_inv` (any `checkTail` run reaches its `checkTailAt` from a `LocsEq`
  state and ends `LocsEq`); `tailOtherInv` turns any `checkTail` of a non-tail-shaped body into its typed `eval` at
  the goal (so `FixRunI`/`FixRunQ` reduce to inverting `checkDef`/`checkFix` down to `checkTail`).
- NOT DONE, with the obstacle: `InvPushType` needs `Value.Bland`/`Simple` (InvEnv) widened to the atoms `Nat`/`Unit`
  (`PosRel`'s fwd/bwd and `inv_step`'s per-value condition use them; every lemma destructing them gets two cases);
  `InvMoveBorrow` needs `PosRel`'s moved-borrow clause (`NumBorrow`, `w.Num`) widened to a borrow of a `NumAt`
  numeral (K's `borrow₀ σ0`), with `τ` the swap of the binding and the new temporary (injective; the binding then
  holds `⊥`, bland). `checkFix`'s inversion (for `FixRunI`, `FixRunP`, `FixRunR`, `FixRunQ`, shared): the steps are
  listed in machine8's plan above.

### machine10 (2026-11-22): main merged (D125, D126, D124 for J and for an embedded value); step 1 found six facts false; eight proofs

Branch `spine-machine11` (worktree `ochre-machine5`). Merge: origin/spine 36c6f669 + main up to 021ca7cd5, no
conflict; one new block function, `jMotiveAt` (regen.py lists it under StepEval; IH, Zero, All gained its lines).
Guards flipped, all in `Steps/HintSites.lean`: SplitData's braces form is `split IsZ(n) { … }` and H/H2/H3 are
accepted (D125); the untyped run of `split` runs its term; JHint.JL2 is accepted.

READ (step 1; reasons in the lane report, scratchpad `reports/machine10.md`):
- FALSE: `ItemFacts` (twice: an embedded value in an arbitrary item's field type, `EV := MkEV(x : L(⟨0⟩))`;
  `VaryValFree` on the surface program `TL (A : Type) (B : (let z = A; Type)) := MkTL(x : B)`, because
  `paramIsType` is syntactic while D55 reads the declared reading); `DecLocal.join` (the join regrains entry
  places: a CHECKER BUG, `f3`/`h` in `reports/machine10-JoinRegrain.lean` falsely rejected; fix: grain only the
  places the arms add); `DecStable` (unconstrained `st0`); `SuccFlightG` (untyped, a borrow under `S`, WF1);
  `LetPushG` (the binding's reading unconstrained, `ShapeFacts.fits`).
- TRUE: `inds_prefix`, `NamesFact` (resolved items), `FieldLevels`' checker part, `DecLocal`'s caps/rep/inv,
  `ReadInvD`, `PlaceInvD`, `EvalInvDT`, the checker parts of `PlaceTypeG`, `AccessG`, `SuccStrictG`, `LetDropG`,
  `DropValueG`.

PROVED (standard axioms, root-imported):
- `EvalInvT.lean`: `evalInvDT`; `PlaceInv.lean`: `placeInvD`, `stepPlace_direct5` (`stepPlace_direct` assuming 5).
- `CheckItem.lean`: `runs_checkInd_tables`, `runs_checkDef_tables`, `checkItem_tables` (what an accepted item does
  to the declarations and globals), `indsOf_take_prefix` (= `Consistency.inds_prefix` with no hypothesis; the lead
  lane can replace that `sorry` by it after importing CheckItem), Keep/grows lemmas for checkInd's checks.
- `CheckIndChecks.lean`: `runs_forIn_all`, `runs_fieldTele_vals`, `firstOrder_foB`, `readViolation_rvB`.

NOT DONE: `CheckIndGivesChecks`'s assembly (the plan is in CheckIndChecks.lean's docstring: re-peel `checkInd` as
`runs_checkInd_tables` does, keeping `declared`'s answer for `fresh`, the [Ind] loop's `late.isEmpty` for `TeleOk`
via `runs_forIn_all` twice, and through `runs_forIn_all` + `runs_fieldTele_vals` the continuation's run at each
field: peel its ifs, `firstOrder_foB`/`readViolation_rvB` at a state whose declarations are `declEnv Γ0 d'`
(TablesGrow from the stub write), and `sortNestViolation` = none; `nest` by `nestableSet` not reading `nestable`).
`ReadInvD` needs "the access keeps the mode" (copying/inPlace), which no lemma gives yet (a mode analogue of
`machineGrows` would). Then the predecessor's list: `checkDef`/`checkFix` down to the end-of-body check,
`InvPushType`, `InvMoveBorrow`.

TRAPS found here: (1) `MachineMono.lean` declares a `grows_go` MACRO (for `GrowsM`) beside `Tactic.lean`'s
elaborator; a module importing both gets the macro, which does nothing on `GrowsIn`: use `grows_goI` (declared in
CheckItem.lean). (2) `lake env lean` does not run imported `initialize`, so `@[grows]` is empty there: test with
`lake build <module>`. (3) After `unfold f at h`, `dsimp only at h` reduces instance projections and breaks the
`@[grows]` lookup; use `dsimp (config := { proj := false }) only at h`. (4) `split at h` on a large `if` exceeds
simp's step limit: `cases`/`by_cases` the condition and `rw [if_pos …]`/`rw [if_neg …]`.

### machine11 (2026-11-22): main merged (D127, D129); step 1 found five facts false; BorrowReadWhole and DecLocal.join proved

Branch `spine-machine12` (worktree `ochre-machine5`) = `spine-lead27` ecd0f74c + main 400644c6 (D127, D129; D128 and
D130 were not on main). No conflict, no regeneration of `machineGrows` (D127/D129 change bodies only). Guards flipped:
`PlaceGuards.MB2` rejected, `readR` fails; `FactsCE.join_regrains` gone (historical note; `join_keeps_entry` pins the
new answer).

READ (reasons and states in scratchpad `reports/machine11.md`):
- FALSE: `EvalFitsT` and `EvalFitsU` (their (C⋆) part; and the invariant's `ShapeFacts.proofCopy` after the `let`): a
  CHECKER BUG, `Steps/Machine/FitProofCE.lean`: `J(…, λ(x : Nat) : PropF(x) => ⊤, …)` with `PropF (n) : Type₁ := Prop`
  is a proof read `other` (typeFnDecl does not read a sort through a body), and the join then drops it at an instance:
  `V1` accepted, `V2 := V1(Z)` rejected. `SuccArgNoBorrowT` (unconstrained state: no `Inv` clause ties a stored type
  to a borrow value, `StoredTypeCE.runX`). `NamesFact`'s inductive parameter part (`NamesCE.lean`: `Q6` names
  itself in a parameter type's dead match arm; `undeclaredCheck (some n)`).
- TRUE: `BorrowReadWhole`, `DecLocal.join` (both now PROVED), `NoValFact`, `SuccFlightG`'s and `LetPushG`'s checker
  parts, `LetCallInvU` as stated (the gap under it is pinned, `StoredTypeCE.runC`: the deferred call records the
  head's stored type unchecked). `SuccMeanG` has no checker part; nothing is stated under `Master.StepJ`.

PROVED (standard axioms, root-imported):
- `BorrowRead.lean`: `borrowReadWhole`; the tool `RetP P x` (every value a successful run returns satisfies `P`) with
  lemmas for pure/bind/err/if/dif; walk goal-first.
- `JoinLocal.lean`: `decLocal_join_ff`, `decLocal_join_chain`, `jd_local` (jdMoves/jdMovesList/jdMatch invariant),
  `retP_jdMatch_succ`, `retP_jdGrain`, `retP_jdFns`, `blockOccs_pk`/`blockOccs_sub`, `fnOccs_ok`, `RetP.forIn'`,
  `RetP.bind_of`, `RetP.withLive'`, `Place.beq_refl`.

NOT DONE (in the lead's order): `NoValFact` (true; needs a run-predicate tool for the resolver's monad `R`, then an
induction on `resolveF`'s fuel: no clause builds `Term.val`); `CheckIndGivesChecks`' assembly (plan in
`CheckIndChecks.lean`; `RetP` should make the ifs cheaper than hypothesis-side peeling); `ReadInvD`; the inversion of
`checkDef`/`checkFix`; DecLocal's caps/rep/inv.

TRAPS found here: (1) Core `repeat` continues on the FIRST goal only: use `repeat (any_goals first | …)`. (2) Inside
`first`, `rcases`/`obtain`/`exact … (by tac)` log elaboration errors (sorry) instead of failing: use `refine`/`apply`
and run sub-proofs as tactic steps. (3) Inside `first`, `done` sees every goal: wrap in `focus`. (4) Hypothesis-side
`split` on readPlace's code hits simp's step limit (the do-notation inlines continuations into both arms of every
`if`); goal-side `RetP` walking does not. (5) `split` on a match over a prim's string patterns leaves impossible
equations: `split <;> try (injections <;> subst_vars)` and `contradiction`. (6) Probes: `ulimit -v 60000000` (16 GB
is too little for Lean's threads); `inductive Q3 (A : Type) (n : Nat) (x : Q3(A, n, n)) := MkQ3` makes the checker run
away (a run was SIGTERMed): never unguarded.

### machine12 (2026-11-22): main merged twice (D128, D130, D132, D133; then D131, D134); the kind facts read; rulings R1–R3

Branch `spine-machine13` (worktree `ochre-machine5`). Merges: no conflict, no regeneration of `machineGrows` (body
changes; D131's `readingAgrees` and D134's `callPi` sit outside the mutual block, their `@[grows]` lemmas are in
`MachineLeaves.lean`). docs/31 D191 (first merge), D192 (rulings), D193 (second merge, `EvalFitsT` re-read).

PROVED: `expectRefNat` (`KindFacts.lean`); `LetCallInvU` restated (D130, D132) and re-proved; `evalAt_invF`/`EvalInvD`
restated for D130 (the core starts with the flag clear, `deferHere` the entry's flag, the record clear).

READ (verdicts and states in scratchpad `reports/machine12.md`; counterexamples in `KindCE.lean`): (K) TRUE at reachable
states; `EvalKindT`/`EvalKindW`/`LaterPiG` FALSE at states `Pre` admits (deferred types; an ill-typed global; an unknown
head); `TableSoundL1` FALSE as stated (restated at `scopeOf s`); `MemShapeL2` false at a borrow (note left);
`VaryValFact`, `FieldHeads`' parameter part, `NamesFact`'s parameter part TRUE after D128/D133; `EvalFitsT`'s proof
clause still FALSE as stated (about the run alone) but no `let` binds the counterexample since D131 (attacks:
`SweepProbes.ProofReadAttacks`).

RULINGS built: R1 (function half of (K) dropped); R2 (syntactic clause for a deferred borrow) NOT added, broken by a
stuck block's codomain `.val (&Nat)` (`CloseOffModel`), its variant ("`&A` or embedded `&A`") holds on every block that
has deferred borrows (awaiting the lead's re-ruling); R3 recorded in docstrings.

FOR THE NEXT LEAD LANE (the lead's ruling (b)): the `let` steps' entry-class conjunct `st.deferCallTy = false` is no longer
needed at `eval`'s entry (`EvalInvD` hands the core `deferCallTy = false`); deleting it means giving `eval_of_coreK` two
classes (entry `P`, core `P ∧ flag clear`).

LATER (same session): R2 re-ruled and BUILT (the deferred component is a borrow type as written: the term `&A` or an
embedded `.val (&A)`; docs/31 D194); `EvalFitsT` restated at the value the `let` binds (`LetInvD` exposes D131's test);
`spine-lead29` merged (8c32025e).

`LaterPiG` with D134 (NOT PROVED; what stands in the way): (a) AS STATED IT IS STILL FALSE for a call the pre-pass ERASES
(the statement has no hypothesis excluding it): `evalAt` runs an erased call inside `inStatement`, whose private copy is
discarded with the record `callFn` set, so the run returns no type and no record. Since main's D132 the `let` never sets
the flag for an erased call, so the fix is a hypothesis "the pre-pass does not erase the call" (`preFlags` not
`(true, _)`), which `LetCallInvU`'s deferred branch can expose (its `erasedU = false`). (b) Then a full inversion of
`eval`/`evalAt`/`evalCall`/`callFn`: a proof head returns a type (`want` holds); otherwise `B = none` iff `later`, and
`later` passed `callPi` (D134: `.tPi _ (.pi …) _`); the class-2 return comes right after the first `setLater` with only
state-reading decisions between (check `endBorrowArgs` runs no evaluation); the main path ends with the second
`setLater`; nothing after `callFn` (`evalCall`'s and `evalAt`'s epilogues for a `.call`: `getFlags`, the pre-pass
assertion) touches the record. `RetP` (`BorrowRead.lean`) is the tool; budget ~200 lines.

NOT DONE: `NoValFact` (work in progress, NOT in the repo, at scratchpad `NoVal.lean.wip`, copy it to
`Steps/Machine/NoVal.lean`: the `RRet` tool for the resolver's monad (`RRun_bind`, `RRun_tryCatch`, pure/bind/onFail/
mapM/forIn/map lemmas) and the walk `rret_walk` work; three goals left, all in `resolveF`'s `matchGen` arm loop: the
`forIn` body (its `match List.find? …` and `<$>` were simp'd before the walk reached them: run the walk before the
closing `simp_all`) and two `Term.anyAtomArms … out.toList = false` (from the loop invariant via `anyAtomArms_noVal`);
then `bindersF` (the `sorry` after it), `resolveDecl`'s `.ind` branch, and `ResolvesTo → NoValFact`); `DeferClearG`'s induction
(see whether `machineGrows`' generated skeleton can be reused: `GrowsIn` is fixed to `TablesGrow`, so it needs its own
relation or a parallel generated family); `NamesFact`, `CheckIndGivesChecks`, `DecLocal`'s other parts, `ReadInvD`,
`checkDef`/`checkFix` inversion.

TRAPS: (1) the do-notation duplicates a `let`'s continuation into each branch of an `if` with a `match` in it (D131's
`if typed then if let some T' := T then …`): split on the scrutinee (`cases T₀`) and run the same tail script twice
(`scratchpad/fixlet.py` did it mechanically). (2) `split at h` on a `match` of a local variable substitutes it everywhere;
use `by_cases` on the equation when the variable must keep its name. (3) Lean's structure-instance fields must start at
or right of the first field's column. (4) Do not rebuild `sweep` while a sweep runs from `.lake/build/bin/sweep`.

### lead53 (2026-11-29): the tables' SHAPE kept by every block function (`Keeps/`, docs/31 D306 to D308)

`machineKeeps : ∀ nf, MachineKeeps nf` (`Keeps/All.lean`, standard axioms): every function of the block keeps `TabOk`
(= `Master.TabInv`: `absTy.size = nextAbs ∧ absDecl.size = nextAbs ∧ ReadingsSorted`) on every successful run, relative
to an ANCHOR (`KeepsIn A x`: from a state with `OnAnchor A s := TablesGrow A s ∧ TabOk s` to one), at every anchor and
argument; `substEnv … true`, `generalizeNeutral`, `generalizeFound` take "the value substituted is not a sort" (the
callers discharge it in the generated steps). Built as `machineGrows`: `Keeps/Core.lean` (the combinators; `get`
re-anchors; the restores need the saved state's shape and the growth from it, `tabOk_merge`), `Keeps/Attr.lean`,
`Keeps/Tactic.lean` (`keeps_go`, `grows_go` with closers for `OnAnchor`, `TabOk`, the anchors' chain `closeGrow`, the side
condition's `Ne`/`False`/`RetK` goals), `Keeps/{Env,Decide,Machine}Leaves.lean` (ported by text; by hand: `freshAbsR`,
`mapState`, `recCheck`, `locatedCore`, `popFrameRaw`), and `Keeps/{IH,Zero,Step*,All}.lean` GENERATED from this lane's
files by `Keeps/gen/keeps.py` (run from `Steps/Machine` after `gen/` regenerates `machineGrows`). Traps: `RetK` must be a
STRUCTURE (as `RetOk`), or `apply ih.joinContRet` unfolds both sides and miscounts arguments; identifiers quoted in the
tactic for lemmas declared after it need `mkIdent` (hygiene); a fuel induction over a leaf that reads the state must
generalise the anchor (`generalizing v A`); some block functions have a parameter `A`: the generated files name the anchor
`S₀`.

### lead54 (2026-11-29): the plan for `MachineClean`'s proof (docs/31 D310, D311; NOT started)

**The statement** is `Master.MachineClean` (`Steps/MachineClean.lean`): 26 fields (28 since lead55, below), the ones the proof line consumes, each in
the form the induction's field takes. The proof generates `MachineCleanAll nf`, one field per function of the block (114,
as `MachineKeeps`) plus the helpers, and projects `MachineClean` from `∀ nf, MachineCleanAll nf` (fuel-indexed fields at
the fuel the consumer names, as `machineKeeps`). Definitions to build on: `CleanDefs.lean` (`ValClean`, `TyClean`,
`RefOk`, `TermClean`, `StClean` over the kernel, `OnAnchorC`, `CleanIn`, `KeepsClean`); combinators already proved in
`MachineClean.lean` (`cleanIn_bind` re-anchoring at the intermediate state, `pure`, `err`, `get_bind`, `ite`) and
`TopKeeps.lean` (`map`, `discard`), monotonicity, `tyClean_of_closed` (a concrete value by `decide`).

**What carries over from `Keeps/gen/keeps.py`**: the text pipeline (IH fields from `machineGrows`' signatures, `Zero`,
`Step*` grouping, `All`'s instances, the hand edits `evalType_succ`/`observe_succ`, heartbeats), the anchoring (a restore
needs the saved state clean and grown-from: `restoreKeep`, `restoreNames`, `exitWorld` as `tabOk_merge`), `get`
re-anchoring, the fuel induction generalising the anchor. NEW: (i) each field has a PRECONDITION on its arguments and a
POSTCONDITION on its result (the shape fact had neither); (ii) `CleanIn` is stated with `Runs`; port it to `runAll` (as
`KeepsIn`) if the tactic needs it, with `CleanIn.of_runAll` bridging.

**The per-function table** (generate it; do not write it by hand): 80 of the 114 take a `Value`/`Term`, 50 return one
(`Keeps/IH.lean` has the parameter lists; `Machine.lean` the result types). Roles: a `Term` parameter: `TermClean
A.absTy.size t`; a computation parameter `k : Value → Value → M Unit`: `KeepsClean k`; a `Value` parameter: `ValClean`,
EXCEPT a type (`T`, `A`, `P`, `G`, `ty`, a hint, a goal, `ps` parameters, a substitution's replacement into types):
`TyClean`, and a substitution's replacement also `isRefV = false`; a `Place`, `Nat`, `String`, `Bool`, `DeclInfo`: none.
Results: `M (Value × Option Value)`: `ValClean v ∧ OptTyClean T?` (+ the deferred record for `eval`); `M Value`: `ValClean`,
EXCEPT functions returning a type (`evalType`, `placeType`, `callType`, `ctorRefinement`, `valType`, …: `TyClean`); `M Nat`
returning an unknown: `σ < size`; `M (Value → Value → M Unit)`: `KeepsClean k → KeepsClean kc`; `M Term`: `TermClean`. The 28
fields of `MachineClean` fix these choices for the functions they name; the generator must reproduce them EXACTLY.

**The side-goal tactic to write first** (`clean_go`, from `keeps_go`): walk by head constant as `keeps_go`; at a call of a
function with a precondition, close the side goal by, in order: a hypothesis (the postconditions `cleanIn_bind`
introduces, the precondition binders), monotonicity along the `OnAnchorC` chain (`ValClean.mono`, `TyClean.mono`,
`TermClean.mono`; keep the chain's `≤` as one `omega`-able hypothesis), a read of the clean state (lemmas: `content`,
`lookup`, a binding's stored type, the goal, a global, a record give clean values), a constructor of clean parts
(`ValClean` of `.succ`, `.abs σ` with `σ < size`, `.ind` WITH the checker's `noBorrowParam`/`typeHasRef` guard in context
for the `&`-sensitive positions), a closed value (`tyClean_of_closed (by decide) (by decide)`). Build it against ten
fields by hand first (`freshAbsR`, `refine`, `natScrutinee`, `accessPath`, `pushTemp`, `popTemp`, `dropTopBind`,
`exitWorld`, `getFlags`, `setFlags`) and measure how many side goals it leaves before generating.

**Leaves in order of doubt** (attack the first three before generating anything):
1. `evalType` and every read into a type position: the access alone returns a loan held in a sealed program
   (`CleanAttack.erasedReadLoan`); find the step that removes it (the private copy's end of the live borrow filling the
   hole?) and state the read's postcondition so; if the type's evaluation can keep a dead loan of a sealed program, the
   field is FALSE (smallest program to the orchestrator).
2. Substitutions into types: `substEnv … true` at every caller, and the codomain at the arguments (`callType`,
   `instParams`): the replacement not a borrow type rests on the surface (no `&T` argument) and `noBorrowParam`.
3. `conv`/`convFnRun`: the generic arguments typed from evaluated domain terms, kept after `restoreNames`.
4. The restores and worlds (`restoreKeep`, `restoreNames`, `exitWorld`): monotone, anchored; mechanical.
5. Constructors under the `&` guards (`typeHasRef` at 4 sites, `noBorrowParam`).

**Budget per life** (the shape fact cost about 300k for one side condition at ~10 sites; this has ~450): life 1 (stop at
550k): `Core`/`Attr`/`Tactic` (`clean_go`), the doubt list 1 to 3 settled on paper and by guards, the Env and Decide leaves;
life 2 (stop at 550k): the Machine leaves, the generated `IH`/`Zero`/`Step*` with the side goals; life 3: the remaining
steps, `All`, the projection to `MachineClean`, then `hlinks_R1` assumes nothing. Write the handoff at 500k in each life;
never start a generated induction after 450k (lead53 overran to 750k inside one).

### lead55 (2026-11-29): fields added to `MachineClean`, and the fields the named call facts will consume (docs/31 D312, D313)

`MachineClean` now has **28 fields** (26 before: the "28" of lead54's paragraph above was a miscount). The two new ones, in the form the induction's field takes (the roles of the table above):

| Field | Function | Precondition | Postcondition | Consumed by |
|---|---|---|---|---|
| `dropValue` | `dropValue n v T` | `ValClean v`, `OptTyClean T` | none | `seq_coreK`, `seq_coreU` (the state before `w`) |
| `argHint` | `argHint n fv fT ws` | `ValClean fv`, `OptTyClean fT`, every `w ∈ ws` `ValClean` | `OptTyClean r` (a clean type) | `CallHeadArgsG`'s eventual proof (each argument's hint) |

`pushTemp` was already a field. The named facts that now state a clean intermediate state, and the fields their eventual
proofs apply (each docstring lists them; the statement is "inversion + `MachineClean`" and nothing more):
- `CallHeadArgsG` (concludes `CallPtClean stc tys`): `eval` (head at hint none, each argument at its hint), `argHint`,
  `pushTemp` (head, each argument); the statement argument's private copy (`stmtArgIf`, a restore, anchored as
  `restoreKeep`); `callTemps` is a read. Needs NO new field beyond `argHint`.
- `CallEnterG` (concludes `CallEntry.clean`, `.hintClean`): `conv` ([Call-type], each argument's type against the domain),
  `evalType` (each domain, the codomain), the private copies of [Call-type] and [Rec] (restores), `pushFrame`/`pushBind`
  (the callee's frame; `pushBind` of a clean value at a clean type is PROVED pure, `Master.StClean.pushBindE`, but as a
  monadic field it is generated like any other), [Lend]'s `setPlace` of a loan (a value), `declCallType` (the computed
  hint, a clean TYPE: a NEW field when the proof is written; postcondition `TyClean`, as `callType`'s role in the table).
The generator must produce `dropValue` and `argHint` with exactly these pre/postconditions.

### mc1 (2026-11-30): `MachineClean` attacked, groundwork, the measurement and the plan (docs/31 D326 to D331; branch `spine-mc1`)

**What this life did** (the machine-clean lane's first; context ~490k at this write). Attacked the most doubtful fields of `Master.MachineClean` before proving any; FIVE were false as stated, four now restated into the definitions, one (and three siblings) false until main's D156. Files: `Steps/Machine/Clean/{Attack,Core,EvalType,Tactic}.lean` (root-imported).

**Fields by status** (the 28 of D311 plus `evalErased`, D328):
- FALSE UNTIL D156 (main's checker test, D327's sentence as ruled: erased-mode test at `accessInside`'s exit when `owned = false` and at `evalCore`'s `.val`; unconditional test at `generalizeNeutral`/`generalizeFound`), each guarded at `MC1Hole`/`MC1Doors`: `evalType`, `eval` (the returned type at `MkDP[a](0)`), `generalizeNeutral` (the `neutrals` record), `evalErased` (new: `EvalErasedFree`). Statements are the post-D156 form.
- RESTATED (by changing the DEFINITIONS, rulings on D329, D330): `substEnv` (side condition: into types a clean non-borrow type; into Ω's values only, `x` is a loan); every field through `ValClean`'s third clause (no loan or mark at a `&`-sensitive position, `Value.sensAny`/`loanMisplaced`; first refuted at `dropValue`) and `StClean`'s alignment (`CounterAligned`, one definition with `TabInv`/`TabOk`; first refuted at `freshAbsR`). Regressions: `stE`, `stD` (old "clean", ending a borrow misplaces `&`), `{ nextAbs := 5 }`.
- PROVED: `evalType` from `eval` + `evalErased` (`MachineClean.evalType_of`, `evalType_step` at its own step); the leaves/brackets `restoreKeep`, `privately`, `inStatement`, `withErased` (point form, `Clean/Core.lean`).
- ATTACKED, STANDING (one guard each, no proof): `conv` (iii), `assignPlace`'s write (vi), `placeType?` at a dependent field (viii), `popBody` with a start environment (x); `freshAbsR` after the alignment (control guard).
- NOT ATTACKED: the other 17 fields (`checkTail`, `joinCont`, `refine`, the accesses, `abstractMatchCheck`, `scrutType`, `ctorRefinement`, `etaInPlace`, `wholeReturned`, `bodyReturns`, `pushTemp`, `popTemp`, `dropTopBind`, `getFlags`, `setFlags`, `trace`, `exitWorld`, `dropValue` after (R-a), `argHint`). Read as state-only or value-passing; the ones a value passes through into a record or a type (`scrutType`, `ctorRefinement`, `etaInPlace`, `argHint`) should be attacked at `MC1Doors`' state before generation.

**The measurement** (this life): reading to the first Lean ~110k; each attack that FOUND something ~25k to 40k (code reading, a probe, guards, the docs/31 entry, the message), each standing attack ~5k to 8k once a probe state exists; the evalType proof with its combinators ~30k for ~270 lines (`Core` 187 + `EvalType` 85); building a definition change into the proof line ~15k to 30k plus one whole build (2.5 min; 12 min when `TabOk` changes, the `Keeps` chain re-elaborates). Lines per field proved by hand at its own step: ~25 (evalType, beyond the shared combinators). `clean_go` closed 2 of the 3 side goals in `evalType_step` (the third is a state write, closed by `OnAnchorC.of_eqs` with `rfl`s, the analogue of `keeps_go`'s `closeAnchor`).

**The plan for the generated induction** (lives 2 and 3; ~114 functions of the block, the shape fact's pipeline `Keeps/gen/keeps.py`):
1. ONE induction, the SECOND CLAUSE carried by the anchor (the choice of D328): `OnAnchorC` becomes a STRUCTURE (fields `grows`, `le`, `anchorClean`, `clean`, and new `erased : s.erasedDepth = A.erasedDepth`); move the ~50 positional projections in the consumers to names first (one commit, mechanical). A value-returning function's postcondition gains `0 < s'.erasedDepth → r.anyAtom loanAtom = false`; a value parameter's precondition `0 < A.erasedDepth → v.anyAtom loanAtom = false`; `MachineClean.evalErased` is then the projection at `eval`.
2. `CleanIn` is over `Runs`, `KeepsIn` over `runAll`: port the combinators to the generator's form (`CleanAt`, the point form, is already there: bind/get/modify/onFail/brackets/restore) and bridge `Runs`/`runAll` once (`runs_of_runAll`, `runs_runAll`).
3. `keeps.py` changes: the per-function pre/postcondition table of `Machine/HANDOFF.md`'s lead54 plan, with roles: `Term` → `TermClean` (now includes the third clause on embedded values); value → `ValClean` (+ the erased clause); type → `TyClean`; computation → `KeepsCleanFrom`; `substEnv`/`refine`/`generalize*` → the side conditions as restated; returns as the table. Generate from parameter NAMES and TYPES (a `T`, `A`, `P`, `G`, `ty`, a hint → type).
4. The side-goal closer: `clean_go` plus the generator's `closeAnchor` (state writes by `OnAnchorC.of_eqs` with `rfl`s) and `closeGrow`.
5. Leaves first in order of doubt: `mapState` (with `substV`'s field: structural induction over values for the third clause and `refMisplaced` under a loan-only substitution), `lendV`, `renormV`, `resolveLoans`, `valType`, `fieldTele`; then the Env/Decide leaves (state-only; mostly `Slice.Keep`).
6. D156 must land before the induction can close (four fields are false without it); prove everything else with `EvalErasedFree` and D156's two leaf facts as named hypotheses meanwhile.

**Estimate** (corrected): the shape fact cost ~300k for one side condition at ~10 sites; this has the table (~450 side goals), the erased clause, the anchor structure, and two definition-level clauses. Life 2 (stop 550k): step 1 (the anchor structure, consumers renamed), step 2, step 3's generator with the steps generated and the side goals counted, the Env/Decide leaves. Life 3 (stop 550k): the Machine leaves (`mapState`/`substV`/`lendV` structural inductions are the risk), the remaining steps, `All`, the projection to `MachineClean`; then `hlinks_R1` assumes `EvalErasedFree`'s D156 leaves only. A fourth life is likely if `substV`'s re-runs of sealed programs (inside `mapState`, through `nfSealed` → `eval`) need the erased clause threaded into the substitution's field.

### mc2 (2026-11-30): the statement is FINAL; main's D156/D155 merged; the doors proved; the corrected plan (docs/31 D332 to D335; branch `spine-mc2`)

**What this life did.** Merged main's D156 (an internal check where a value enters a type or a record) and D155 into the proof line (D332); made the four "false until D156" fields true against D156 AS LANDED, which took two restatements (D333); attacked every field not attacked before, two more restated (D334); wrote THE DOORS in one place (D335). Every one of the 29 fields now has a status; none is unattacked. The statement below will not move unless a leaf's proof finds a counterexample (then: guard, restate minimally, docs/31 entry, as D326 to D334 did).

**The FINAL statement** (`Master.MachineClean`, `Steps/MachineClean.lean`; `A` the anchor, `n := A.absTy.size`; "clean end" = `CleanIn A …`, every successful run from a clean state grown from `A` ends in one; Pre = the field's hypotheses beyond that):

| Field | Pre | Post (on result `r`, end state `s'`) | Status |
|---|---|---|---|
| `checkTail n t k` | `TermClean n t`, `KeepsCleanFrom A k` | — | standing (D334) |
| `eval n typed t hint` | `TermClean n t`, `OptTyClean n hint` | `ValClean r.1`, `OptTyClean r.2`, `callTyLater` clean | standing (D327 doors rejected by D156, D332) |
| `evalType n t` | `TermClean n t` | `TyClean r` | PROVED from `eval` + `evalErased` (`MachineClean.evalType_of`) |
| `joinCont m t k` | — | `∀ B, KeepsCleanFrom B k → KeepsCleanFrom B r` | standing (D334) |
| `substEnv n x r types` | `ValClean r`; `types → TyClean r ∧ ¬isRefV r`; `¬types → x = loan_l` | — | RESTATED (D329) |
| `refine n σ r` | `σ < n`, `TyClean r`, `¬isRefV r` | — | RESTATED (D334: `σ < n`) |
| `freshAbsR n T` | `TyClean T` | `r < s'.absTy.size` | standing (D330, D331) |
| `conv n v w` | `TyClean v`, `TyClean w` | — | standing (D331) |
| `natScrutinee`, `accessPath`, `accessNeutralHead` `n p` | — | — | standing (sweep, D334) |
| `abstractMatchCheck p ty` | — | — | standing (sweep) |
| `generalizeNeutral n p v` | `ValClean v` | `r < s'.absTy.size` | RESTATED (D333: `ValClean v`); door proved |
| `scrutType n p ty` | — | `∀ w ∈ r.2, TyClean w` | standing (D334) |
| `ctorRefinement n d ps c` | `∀ w ∈ ps, TyClean w` | `TyClean r ∧ ¬isRefV r` | standing (D334) |
| `etaInPlace n σ d ps` | `σ < n`, `∀ w ∈ ps, TyClean w` | — | RESTATED (D334: `σ < n`) |
| `wholeReturned v` | — | — | standing (sweep) |
| `bodyReturns n what v T lent lw` | `ValClean v`, `TyClean T` | — | standing (D334) |
| `popBody n start v T site` | `ValClean v`, `OptTyClean T`, start env clean in `A` | `ValClean r` | standing (D331) |
| `pushTemp v T site` | `ValClean v` | — | standing (sweep) |
| `popTemp` | — | `ValClean r` | standing (sweep) |
| `dropTopBind n`, `getFlags`, `setFlags f`, `trace f` | — | — | standing (sweep) |
| `exitWorld w` | `StClean w.saved`, `TablesGrow w.saved A`, `w.saved.absTy.size ≤ n` | — | standing (D334) |
| `dropValue n v T` | `ValClean v`, `OptTyClean T` | — | standing (D331, D334) |
| `argHint n fv fT ws` | `ValClean fv`, `OptTyClean fT`, `∀ w ∈ ws, ValClean w` | `OptTyClean r` | standing (D334: rejected by D156 at the fill) |
| `evalErased : EvalErasedFree` | from a CLEAN start (`StClean s`, `TermClean`, `OptTyClean hint`), `0 < s.erasedDepth` | `r.1.anyAtom loanAtom = false` | RESTATED (D333: the clean start) |

29 fields: 1 proved, 5 restated (then standing), 23 attacked and standing. Guards: `Machine/Clean/Attack.lean` (sections mc1 (i) to (x), `MC2`, `MC2Atk`), `CleanAttack.lean` (the cheap test over every recorded state of 47 blocks and probes).

**What changed in "clean" since lead54's plan** (`CleanDefs.lean`; every change is to a DEFINITION, so the generator's roles keep their names):
- `ValClean n v` = names below `n` ∧ `RefOk v`, `RefOk v` = `refMisplaced v = false ∧ loanMisplaced v = false`, and `loanMisplaced v := v.sensAny L || v.rdAny L` (`L` = holds a loan atom): no loan or mark where a type is held INSIDE a value: a `&`-sensitive position (D329; `Value.sensAny`, one definition shared with the checker's `refMisplaced`) or a recorded capture type (D333; `Value.rdAny`). All atom-walks: sub-values inherit them (`ValClean.follow`), a place's content in a clean state is clean (`StClean.content`), an unknown there is below the counter (`StClean.absContent`).
- `TyClean n T` = `ValClean n T ∧ ∀ l, T.hasLoan l = false` (unchanged; `hasLoan` walks everything, `rd` included).
- `StClean st`: Ω's values `ValClean`; stored types, unknowns' types, the goal, the records (`refs`, `etaRefs`, `neutrals`, each with its unknown below the counter), the globals `TyClean`/`GDefClean`; a deferred type's Π-type `TyClean` and its ARGUMENTS `ValClean` only (D328); and `CounterAligned st` (`absTy.size = nextAbs`, D330, the one definition shared with `TabInv`/`TabOk`).
- `EvalErasedFree` (the run-level second clause) asks a clean start (D333).

**What changed in the anchor: NOTHING YET.** `OnAnchorC A s := TablesGrow A s ∧ A.absTy.size ≤ s.absTy.size ∧ StClean A ∧ StClean s` (a conjunction; 9 files use it, ~60 positional projections `.2.1`, `.2.2.2`). The plan's step (a) makes it a structure with the erased field.

**The doors** are docs/31 D335 (THE DOORS), each with its theorem: `accessInside_exit` (`MovedPlace.lean`), `erasedAccess_loanFree`, `runs_evalCore_val_door`, `runs_generalizeNeutral_door`, `runs_generalizeFound_door` (`Machine/Clean/Door.lean`), all assuming nothing. These are the leaves the second clause takes at the doors.

**The corrected plan for the generated induction** (supersedes lead54's "plan" and mc1's steps 1 to 6 where they differ):
- (a) **The anchor as a structure** (`OnAnchorC` with fields `grows : TablesGrow A s`, `le : A.absTy.size ≤ s.absTy.size`, `anchorClean : StClean A`, `clean : StClean s`, and NEW `erased : s.erasedDepth = A.erasedDepth`). First a mechanical commit renaming every positional projection to the names with the definition unchanged (an `abbrev`-free structure with the same four fields), whole target green; then add `erased`. Every function of the block ends at the erased flag it started from (`withErased`, `inStatement`, `withRuntime`, `privately`, `restoreKeep` restore it; check `exitWorld`: it restores `saved`'s flag, and the saved state is the anchor's ancestor in every use: state it as `exitWorld`'s precondition `w.saved.erasedDepth = A.erasedDepth` if needed, with a guard). `OnAnchorC.of_eqs` gains the flag equation (`rfl` at every state write that does not touch it).
- (b) **The bridge, once**: `CleanIn` is over `Runs`; `KeepsIn` and the generated steps are over `runAll`. Prove `CleanIn.of_runAll`/`CleanIn.runAll` (the `Runs` ↔ `runAll` equation, `Runs` is `runMachineL … = (.ok a s', …)`), and port `Clean/Core.lean`'s point form (`CleanAt`, bind/get/modify/onFail/brackets/restore) so the generated steps read like `keeps_go`'s.
- (c) **The role table, generated** (not written by hand): from `Keeps/IH.lean`'s parameter lists and `Machine.lean`'s result types: a `Term` → `TermClean`; `k : Value → Value → M Unit` → `KeepsCleanFrom A k`; a `Value` → `ValClean`, EXCEPT a type (names `T`, `A`, `P`, `G`, `ty`, `hint`, `expected`, a goal, `ps` parameters, `substEnv`'s replacement into types) → `TyClean` (+ `¬isRefV` for a replacement and a refinement); a `Nat` named `σ` (an unknown: `refine`, `etaInPlace`, `absType`, …) → `σ < n` (NEW, D334); `Place`, `String`, `Bool`, `DeclInfo` → none. Results: `M (Value × Option Value)` → `ValClean ∧ OptTyClean` (+ `callTyLater` for `eval`); `M Value` → `ValClean`, EXCEPT a type returned (`evalType`, `placeType`, `ctorRefinement`, `valType`, `callType`, `declCallType`, …) → `TyClean`; `M Nat` returning an unknown → `< size`; `M (Value → Value → M Unit)` → the continuation's lift; `M Term` → `TermClean`. The table's rows for the 29 functions must reproduce the statement above EXACTLY (a script check: generate, compare to `MachineClean`'s field types, fail on a difference); a row that differs is either a generator bug or a field to restate (docs/31 entry).
- **The second clause** (D328's choice, kept): a value-returning function's postcondition gains `0 < s'.erasedDepth → r.anyAtom loanAtom = false` (via the anchor's `erased`, read at the start). Its PRECONDITION on value parameters is NOT uniform (a caution from this life): a scrutinee read by `matchContent` after `accessNeutralHead` (no `accessInside`) may hold a loan in an erased match (the fill), and `generalizeNeutral` itself tests it; ask the erased precondition only at value parameters that can reach the returned value, and attack the table's choice at the door state (`MC2Doors`' `st2` with the flag raised) before generating. `MachineClean.evalErased` is the projection at `eval`, given the clean start.
- (d) **Leaves in order of doubt, each attacked with one guard before it is proved**: `mapState` (with `substV`'s field: structural induction over values for the third clause, both halves, and `refMisplaced` under a loan-only substitution; `rd` untouched by a loan's fill since a recorded type holds no loan), `substV`, `lendV` (a mark `lent_ℓ` is a loan atom: it must never land at a sensitive position or in a recorded type: `lendV` marks a PLACE's value along a path, which never enters `rd` or a parameter; attack it at a place under a constructor's parameter), `renormV` (re-runs sealed programs inside `mapState` through `nfSealed` → `eval`: the erased clause may need threading into the substitution's field: the risk mc1 named), then `resolveLoans`, `valType`, `fieldTele`, then the Env/Decide leaves (state-only; mostly `Slice.Keep`).
- Then (next life, not before (a) to (d)): the generated `IH`/`Zero`/`Step*` with `clean_go` + `closeAnchor` (`OnAnchorC.of_eqs`) + `closeGrow`; `All`; the projection to `MachineClean`; then `hlinks_R1`, `hlinks_I`, `consistency_of_master` assume nothing from this lane.

**Progress on the plan after this section was first written (same life; docs/31 D336):**
- (a) DONE: `OnAnchorC` is a structure (`grows`, `le`, `anchorClean`, `clean`, `erased`); projections renamed (commit 79d63cb8), the flag added (e8b99d7c). `exitWorld`'s field gained `w.saved.erasedDepth = A.erasedDepth`; `OnAnchorC.of_eqs` takes the flag equation (`rfl`); `cleanAt_restoreKeep` asks the saved flag; `CMono` asks only the counter's growth. Guarded: every run of the sweep ends at its flag.
- (b) DONE: `Machine/Clean/Gen.lean`: `CleanInA` (over `runAll`) ⇔ `CleanIn`, the combinators (re-anchoring and fixed-anchor bind, pure, failures, get, modify, ite/dite, map, discard, `Slice.Keep`, loops). Missing, to add as the generator needs them: `forIn_range`, `mapM` over lists/arrays/options, `anyM`/`allM`, `onFail`, the brackets (`privately`, `withErased`, `withRuntime`, `inStatement`) in the A-form (the point form in `Clean/Core.lean` has `withErased`, `privately`, `inStatement`, `restoreKeep`; port them with `cleanInA_iff`).
- (c) DONE: `Machine/Clean/gen/roles.py` → `roles.md`; 0 mismatches with the 28 function fields. Open in the table: `substV`'s replacement role (the table says `ValClean`; `mapState`'s callers pass `substEnv`'s side condition, which `substV`'s field will need: decide with its proof); the second clause's erased preconditions (not uniform, above); `withRuntime`'s body (runs with the flag 0: the second clause does not apply inside, and its end restores the flag).
- (d) ATTACKED, NOT PROVED: `substV`/`nfSealed` (a re-run's type over a filled hole: D156 rejects the dead mark), [End] at 4,000 borrows, `lendV` at every op and label, `renormV`/`renormAll` at 2,327 refinements: all standing (`Clean/Attack.lean`, `MC2Leaves`). The next agent proves them first, in this order: `lendV` (state kept; the value-level fact: a changed atom is reached only through non-sensitive constructors, fields not parameters, captures not recorded types, a program's text not its types: a mutual fuel induction with `lendT`, three atom-walk clauses); `substV`/`substT` (the same shape, plus `nfSealed`'s re-run, which needs `eval`'s field at a lower fuel: so `substV` belongs INSIDE the generated induction, not before it, unless `nfSealed` is split off as a leaf that assumes `eval` at lower fuel); `mapState` (a loop over positions: `setAt` of a clean value, the stored and deferred types under `withErased`); `renormV` (as `substV`, through `nfSealed` and `canonNeutral`).

**Budget** (measured this life): the merge ~70k (one 20-minute whole build, then repairs at 5 sites); each restatement found and built ~15k to 25k; the doors' proofs ~25k (the mutual induction compiled first time, ~120 lines); the 21-field attack with the sweep ~40k. Whole default build: ~3 minutes when only the Clean files change, ~20 minutes when `Machine.lean` changes. A fresh agent: read this section, docs/31 D326 to D335, `CleanDefs.lean`, `MachineClean.lean`, `Machine/Clean/` by outline; be changing Lean by 100k.

### mc3 (2026-12-05/06): findings F1 to F5, the doors for `&`, the leaves (branch `spine-mc3`, last a9204122 + this; RULING-mc3-1 to -6)

**Status in one line.** The generated induction is NOT started. The semantic leaves are proved (with nothing assumed, or
as steps from their callees' fields at the fuel below); four door clauses and one marked `mapState` hypothesis stand in
for a checker batch (D163 proposed) that a checker agent makes next. Start the generator AFTER that batch lands, so the
clauses are theorems.

**(1) What is proved, file by file** (`Steps/Machine/Clean/`, all root-imported, standard axioms, no `sorry`).
- `Lend.lean`, NOTHING ASSUMED: `cleanInA_lendV` (lendV keeps the state clean and returns a clean value at a clean
  value); the tool `LendStable`/`lendAt` (an atom test false at the atoms `lendV` builds stays false); `ValClean.of_stable`.
- `Atoms.lean`, NOTHING ASSUMED: "clean" constructor by constructor: `valClean_iff` (four atom tests), `anyAtom_exists`,
  `tyClean_iff` (= clean and `NoLoan`), `termClean_iff`, `valsOk_refOk_iff`, the value lemmas `valClean_succ/borrow/gloan/
  tRef/tEq/tInd/ind/clo/tPi/sealed/abs/leaf`, the term lemmas `termClean_val/one/two/three/list/list_one/one_list/
  list_two/list_list/arms`; `SensOk n v` = clean, not a borrow type, no loan (clean where a type is read).
- `Subst.lean`: the fields `FSubstV`, `FSubstT`, `FNfSealed`, `FMkEqM` (the role table's overrides: `SubstOk n x r` = `r`
  clean and (a clean non-borrow TYPE, any `x`) or (`x` a loan); `SubstVPost v w` = `w` clean, and no loan in `v` ⇒ none in
  `w`, and (no loan, not a borrow type) in ⇒ not a borrow type out). STEPS: `substV_step` (from `FSubstV n`, `FSubstT n`,
  `FNfSealed n`, `FMkEqM n`), `substT_step` (from `FSubstV n`, `FSubstT n`). Combinators `cleanInA_mapM_mono`,
  `CleanInA.and_runs`.
- `Neutral.lean`: NOTHING ASSUMED beyond F2's clause of "clean": `expandRefsF_clean`, `cleanInA_canonNeutral`;
  combinators `cleanInA_tryCatch`, `cleanInA_catchStuck`, `cleanInA_fire`. `FEval n` (eval's field at fuel `n`). STEPS:
  `nfSealed_step` (from `FEval n` and the clauses (i) `NfSealedNotRef`, (ii) `NfSealedNoLoan`), `renormV_step` (from
  `FRenormV n`, `FRenormT n`, `FNfSealed n`, `FMkEqM n`), `renormT_step` (from `FRenormV n`, `FRenormT n`).
- `State.lean`, NOTHING ASSUMED: the state writes (`FrClean.setVal/setTemp/setTy/setLazy`, `StClean.modifyFrame/
  valAt_clean/setAtE/frame!/absTy!/setAbsTy/setGoal/pushRef`, `FrClean.bind!`, `OnAnchorC.setAt/modifyFrame/setAbsTy/
  setGoal`), `cleanInA_getAt`, `cleanInA_setAt`, `cleanInA_withErased` (A-form), `cleanInA_forIn_range`,
  `cleanInA_mapState_vals` (types = false), `cleanInA_lendEnv`, `cleanInA_mapStateNoTemps` (types = true, the changed
  checker's walk). STEPS: `substEnv_vals_step` (from `FSubstV n`), `substEnvT_step` (from `FSubstV n` and
  `MapStateNoTemps`), `renormAll_step` (from `FRenormV n` and `MapStateNoTemps`), `refine_step` (from `FSubstEnvT n`,
  `FRenormAll n`; its record clean by `refine`'s precondition, F2).
- Which clause each uses: the misplaced-`&` clause at a re-run's result: only (i); "no loan where a type is read" at a
  re-run's result: only (ii), at EVERY `&`-sensitive position a re-run fills with the erased flag down (Ω's constructor
  parameters, and types re-run outside `withErased`: `evalMatch`'s `expected.mapM (substV …)`, `rewriteGoal`); the
  record expansion: neither.

**(2) The hypotheses standing for checker changes** (each to become a theorem by unfolding once the batch is merged).
- `NfSealedNotRef` (Subst.lean): a successful `nfSealed` run from a clean state returns no borrow type. Test `v.isRefV`
  at `nfSealed`'s `| some v => pure v` (Machine.lean:1229); the stuck branch is `canonNeutral`, not a borrow type by F2.
- `NfSealedNoLoan` (ii, the WALK, kept apart): … of a hole-free text returns no loan or mark. Test `v.hasLoanOrMark` at
  the same line; if the checker agent refuses the walk for cost, this stays a fact about runs to prove (an empty-state
  run of hole-free text: a borrow of the run's own local dies at its drop).
- `MkEqSidesNotRef`: an `Eq` that `mkEqM` returns has no borrow type as its type or a side. Test `A.isRefV || a.isRefV ||
  b.isRefV` at `mkEqM`'s `else pure (.tEq A a b)` (2587); the unfolding is a short fuel induction (the `And` of field
  equations and `succ` recurse).
- `EvalParamsNotRef`: no parameter `evalParams` returns is a borrow type. Test `v.isRefV` in `evalParams` (3267), after
  `let (v, T) ← inStatement (eval fuel' typed a)`; ONE line covers `evalTInd` (3255) and a constructor's given parameters
  (3304), which today test only when typed (`checkParams`' `noBorrowParam`, 3282).
- `MapStateNoTemps` (State.lean), MARKED FALSE OF TODAY'S CHECKER: `Ochr.mapState f types = mapStateNoTemps f types`.
  The batch removes `mapState`'s `if let .temp fi i := p` branch (Env.lean:709-712; the temporaries' stored types are
  read by nothing); then `rfl`.

**(3) The doors table for the checker agent** (D163 proposed; lines at `origin/spine` b4c5073d8's checker). Two surface
mechanisms the core was leaning on (RULING-mc3-4): D48 (2) at `checkDef` (`&` only at the top of a declared type: rejects
`Box(&Nat)` with `[D48]`), AND the parser reading `&X` in a TERM position as a borrow of a place `X` (rejects
`match b { Z => &Nat, … }`, `Eq(Type, &Nat, Nat)`, `F(&Nat)`: "(surface) Nat is not a place").

| Door | File:line | Test (err "internal: …" when true) | Guard | Surface programs tried (all rejected) |
|---|---|---|---|---|
| (i) a re-run's result | `Machine.lean:1229`, `nfSealed`'s `\| some v => pure v` | `v.isRefV` | `CleanAtk.MC3` (F1: `st1`, `T0`) | `def F1 (b : Nat) : Type := match b { Z => &Nat, S _ => Nat }` ("(surface) Nat is not a place"); `F1T(&Nat, n)` as a parameter's type (same) |
| (ii) a re-run's result, the WALK (kept apart) | same line | `v.hasLoanOrMark` | `nfOut` guards (a borrow of the run's local is rejected at its drop) | none (no surface term produces it) |
| `Eq` | `Machine.lean:2587`, `mkEqM`'s `else pure (.tEq A a b)` | `A.isRefV \|\| a.isRefV \|\| b.isRefV` | F3 (`evOut … (.eq (.sort 1) (.ref .nat) .nat)`, `stx`) | `def F3 : Prop := Eq(Type, &Nat, Nat)`, `F3T(&Nat)` with `F3T (T : Type) : Prop := Eq(Type, T, Nat)` ("(surface) Nat is not a place") |
| a data type's / a constructor's given parameters, untyped | `Machine.lean:3267`, `evalParams`, after `let (v, T) ← inStatement (eval fuel' typed a)` (ONE place covers both callers, `evalTInd` 3255 and the constructor's given parameters 3304; today's test is `checkParams`' `noBorrowParam` at 3282, typed only) | `v.isRefV` | F5 (`dB`, `stB`) | `def F5 : Type := Box(&Nat)`, `def F5C (x : &Nat) : Box(&Nat) := MkBox(x)` ([D48]) |
| (not a test) `mapState` leaves the temporaries' stored types alone (RULING-mc3-5) | `Env.lean:709-712`, the `if let .temp fi i := p then … tempTys …` branch: remove it (first confirm "read by nothing" in the checker's code) | none: the branch removed | `MapStateNoTemps` (`Clean/State.lean`, stated against `mapStateNoTemps`, the copy without the branch; then `rfl`) | — |
| (by proof, no test) `ctorRefinement`'s parameters | `Machine.lean:4087` | none: `scrutType` reads them from a clean `D(ps)` | F4 | `def F4 (x : Box(&Nat)) : Nat := match x { MkBox(y) => 0 }` ([D48]) |

Guards: `Clean/Attack.lean`, namespace `CleanAtk.MC3` (F1: `st1`, `T0`; F2: `st2`; F3: `stx` and the empty state; F4:
`dB`; F5: `stB`; (ii)'s probe: `nfOut`). They record the OLD fields' falsity and the doors' behaviour today; when a test
lands, the corresponding guard flips (the run is rejected): update it to the rejection.

**(4) The next pieces, in order.**
1. `mkEqM`'s step: `FMkEqM (n + 1)` from `FMkEqM n`, `conv`'s field at `n` (both values clean types), `fieldTypesOf`'s
   field with an OVERRIDE (returns clean TYPES; the role table says no postcondition), `lookupInd` (a read), `fire`
   (`cleanInA_fire`), and `MkEqSidesNotRef` for the final `Eq` (state the step's postcondition as "`SensOk`, or an `Eq` of
   three clean types", then join the clause with `CleanInA.and_runs`). Its do-block has early `return`s compiled into
   join points: `simp only` inlines them (as in `cleanInA_mapStateNoTemps`).
2. The end of a borrow (`endBorrow`): `findBorrow`, the `Id` type-state check (an `err`), `setAt p ⊥` (`cleanInA_setAt`,
   `⊥` clean), `substEnv … false` of the borrow's content (`substEnv_vals_step`; the content is a sub-value of a clean
   value: `ValClean.follow`/`valClean_borrow`), `lendEnv` (`cleanInA_lendEnv`).
3. The generator: a tactic `cleanA_go` walking `CleanInA` goals as `keeps_go` (`Keeps/Tactic.lean`) walks `KeepsIn`:
   bind by `cleanInA_bind` (re-anchoring), `pure`, `get`, `modify`, `ite`/`dite`, matcher reduction or `split`, the
   induction hypothesis's field named after the function, the hand steps above plugged in BY NAME (`substV_step`,
   `substT_step`, `nfSealed_step`, `renormV_step`, `renormT_step`, `substEnv_vals_step`/`substEnvT_step`, `renormAll_step`,
   `refine_step`, `cleanInA_lendV`, `cleanInA_lendEnv`, `cleanInA_canonNeutral`), side goals by `clean_go`. Fields from
   `Clean/gen/roles.py` (fix: `given` → `OptTyClean`, an override; `substV`/`substT`/`renormV`/`renormT`/`nfSealed`/
   `mkEqM`/`fieldTypesOf` → the fields in `Subst.lean`/`Neutral.lean`). KEEP TWO COUNTS: (a) of the 123 functions, closed
   by the tactic untouched / by a hand edit (which kind) / stuck (why); (b) the functions that BUILD a `&`-sensitive
   position (a borrow type, an inductive type's or a constructor value's parameters, `Eq`) and close the misplaced-`&`
   clause WITHOUT one of the door clauses: each is either a door the audit missed or evidence that it was right: report
   which (RULING-mc3-4 note 2).

**(5) Restated in this life, and why.**
- F2 (a066dd94): `StClean`'s `refs`/`etaRefs` records are also not borrow types (a clean state could record `σ := &Nat`
  and `renormAll` put it under `Box(·)`); 1 mechanical repair, 0 re-proofs.
- F4 (0a781a13): `ctorRefinement` and `etaInPlace` ask, `scrutType` gives, "no parameter is a borrow type" (at `[&Nat]`
  the refinement recorded `&Nat`); 1 mechanical repair (`MasterMatchInd.indRefine_clean`), 0 re-proofs.
- F1, F3, F5 were NOT restated: they go to the checker (the batch above). Until it lands, `MachineClean.substEnv`,
  `.refine` (F1) and `.eval` (F3, F5) remain false of today's checker as stated, and the hypotheses of (2) mark exactly
  where.
- On `&` in place: it rests on my grep audit of constructions, not yet on a proof; the induction is what confirms it.

### mc4 (2026-12-06): main's D163 merged; the door hypotheses gone; F6 (branch `spine-mc4`; RULING-mc4-1)

**The merge** (53a402287: origin/main c5718e29d, a docs-only descendant of 6eba343f5, into spine efdc42140; no textual
conflict; ~60k). Forced: `Conv/RefineEq.lean` (`mkEqOK_step`: `mkEqM`'s last line now carries the door test; the join
points zeta-copied it to every exit and `split` exceeded simp's step bound: generalise the message, the test (named
through the checker's shared matcher `nfSealed.match_3`: `generalize` matches up to instances only) and the whole last
line as a join point `K` right after the unfold; the same trick in `retK_mkEqM`); `Clean/Neutral.lean` (the re-run's two
tests); the guards that pinned the old behaviour (`CleanAtk.MC3` F1/F3/F5, `MC1`'s [End] guards, `CleanAttack.lean`'s
D311 guard) flipped to the INTERNAL errors, each with a RECORD line of main before D163. The generated
`machineGrows`/`machineKeeps` closed the new failing branches untouched (no regeneration). Nothing relied on `mapState`
rewriting a temporary's stored type (every Runs-level use is `types = false`). Default target green, 6344 verdicts, 132
`sorry` warnings. For a future merge: the whole default build is ~10 minutes after a `Machine.lean` change here (warm
cache); `lake exe sweep --evalat --private` ~75 minutes at one core (nohup, poll by pid).

**Task 1** (9776642f8): `MapStateNoTemps` and mc3's copy deleted (`cleanInA_mapState` is on `Ochr.mapState`); the
equation's and the parameters' clauses are theorems of every successful run (`retK_mkEqM`, `retK_evalParams`, RetK
facts, `Clean/Subst.lean`); the re-run's two are proved INSIDE `nfSealed_step` from `FEval n` alone (its stuck branch
expands a record of the state AFTER the run, clean only by `eval`'s field: not a standalone fact by unfolding).

**The doors table for the next checker batch (D164 proposed; lines at 53a402287's checker).**

| Door | File:line | Test (INTERNAL error when true) | Stand-in / guard |
|---|---|---|---|
| an unchecked constructor's INFERRED parameters (F6) | `Machine.lean:3369`, `evalCtor`'s `if !typed then` tail, after `let ps := if pts.isEmpty && sol.all (·.isSome) then sol.toList.filterMap id else evs.toList` (the returned type at 3365 reads the same `sol`) | `pts.isEmpty && ps.any (· matches .tRef _)` | `EvalCtorInferredNotRef` (`Clean/Subst.lean`), `CleanAtk.MC4` (`MkBox(x)`, `x : &Nat`) |
| a constructor value's type, its parameters solved from its fields' value types | `Machine.lean:2145`, `indValType?`'s `pure ((sol.toList.mapM id).map fun ps => .tInd t ps)` (from `valType?` at a value recording no parameters, 1979) | `ps.any (· matches .tRef _)` (a field may hold a borrow) | no clause yet (`valType?` is a leaf not yet proved); `CleanAtk.MC4` (`valType?` of `MkBox(borrow_1 0)` is `Box(&Nat)`) |

A data type's parameters are never solved (`evalTInd` → `evalParams`, D163). `EvalCtorInferredNotRef` is the ONE
named stand-in; the constructor's step and `eval`'s field are to be proved from it.

**Task 2** (3280ecc83, 7eeb1036e): `mkEqM_step` (`Clean/MkEq.lean`: from `FMkEqM n`, `FConv n`, `FFieldTypesOf n`, the
last an OVERRIDE the induction must prove: at clean parameters and fields `fieldTypesOf` returns clean TYPES);
`endBorrow_step` (`Clean/End.lean`: from `FRepackCheck n`, `FSubstEnvF n`). Technique for a do-block's nested join
points: `extract_lets` them into the context, prove each one's `CleanInA` at every anchor above the base, `clear_value`
it, walk the rest (zeta-reducing copies them to every exit: a walk over endBorrow's zeta-reduced form timed out).

**Task 3, the generated induction (RULING-mc4-2: continue on the tail, layers first; not the big functions by hand).**
What exists (`Steps/Machine/Clean/`): `Attr.lean` (`@[cleanA]`, by the computation's head), `Walk.lean` (`clean_walk
[ih]`: join points extracted and unfolded where met; matches reduced or split; the IH's field by name, or weakened to the
goal's postcondition by `CleanInA.post'`; `@[cleanA]` lemmas; a local hypothesis; side goals by `clean_go`, an anchor
closer (`OnAnchorC.of_eqs` for writes "clean" does not read), a `CMono` closer, `contradiction`; leftover postcondition
metavariables set to `True`), `WalkLemmas.lean` (hand `@[cleanA]`: modify, the log, `modifyFrame`, temporaries and
bindings pushed/popped (FrClean lemmas), `notePush`, `pushTemp(At)`, `popTemp`, `onFail`, `withLive`, `privately`,
`inStatement`, `absType`, the loops (fixed anchor, no accumulator invariant yet)), `Leaves.lean` (generated by
`gen/lgen.py`: a role-table lemma per leaf outside the block, `unfold; clean_walk`; the ones that do not close are in
`gen/lgen.drop`, hand work), `IH.lean` (generated: `MachineCleanIH nf`, 120 fields: the 11 hand-proved functions take
their F-definitions (`FSubstV`, `FNfSealed`, `FMkEqM`, `FEval`, `FConv`, `FFieldTypesOf`, `FRepackCheck`, ...), the 17
MachineClean fields their statements (CleanIn → CleanInA, the fuel binder dropped), the rest the role table over
`Keeps/IH.lean`'s binders), `Step*.lean` (generated, ONLY the steps that close: root-imported, the default target green).
REGENERATE AND COUNT (from `ochr/core/lean`): `sh Ochr/Meaning/Steps/Machine/Clean/gen/run.sh` (every step into
`Clean/Try/` (not root-imported, built by name), the count by `gen/count.py` into `gen/closed.txt`, then the closing steps
alone into `Clean/Step*.lean` by `cgen.py --closed`, built). The hand steps are plugged by name in `cgen.py`'s `HAND`.
COUNTS (2026-12-06; `sh Clean/gen/run.sh`): first pass 21; + the leaf layer (`WalkLemmas2.lean`: bindings, frames, a
place's content; read-only leaves by `Slice.Keep`) 25; + the value closers (hypotheses `∀ v, some x = some v → Q v` and
`∀ x ∈ l, P x` instantiated before `clean_go`; the empty frame, `⊥`, a popped binding) 27 → 29 of 120 close: 20 untouched
by the walk (endAll, accessPath, accessNeutralHead, funType, repackAt, expectTy, blockEntry, entryAccess, natScrutinee,
dropTopBind, endLoansOfTopBind, endLoansOfTopTemp, popFrame, placeType, natPlace, projIn, projMatch, projStep, valType,
fieldTypes), 9 by hand steps by name (substV, substT, nfSealed, mkEqM, renormV, renormT, renormAll, refine, endBorrow).
Count (b) (functions that build a `&`-sensitive position and close WITHOUT a door clause): none yet (the closed ones that
build one are the hand steps, which use D163's doors).
WHAT BLOCKS THE 91 (from `Clean/Try/`'s build log, `gen/count.py`'s listing): 27 TIME OUT at 1,000,000 heartbeats (the
big functions, which the walk now enters further: evalCore, evalCtor, callFn, evalCall, runBodyCore, closeCall, evalAt,
evalMatch*, closeBlock, etaPlace, movedPlace, openWrite, readPlace, assignPlace, dropValue, observe, idType, checkTailAt,
checkFix, bindDataFields, evalType, capture, convFnRun, dropAtJoin: by hand, or the walk made cheaper: a successor);
the rest stop at (a) leaves with no lemma or whose lemma has no postcondition the caller needs (`lookupGlobal` → a clean
global `GDefClean`; `fnClass`, `paramFlags`, `typeClass`, `fieldIsLeaf`, `fieldIsProof`, `freshLoan`, `takeCallTemps`,
`callArgPos`, `jdMoves`, `placeDecl`, `isPropV`, `logEffect` with its postcondition, `setPlace` (needs `ValClean.updAt`:
a write along a place's path is at a position that is not `&`-sensitive)); (b) decomposition: a side goal about a
COMPONENT of a value or term whose whole is clean (`TermClean c` from `ty = tPi cs (pi hs ds c) rd` of a clean global;
`ValClean w` of a field): needs a closer that rewrites the hypothesis by the equation the split produced and opens it
with `valClean_tPi`/`termClean_iff`/`valClean_ind`; (c) loop accumulators (`evalParams`' `vs`, `fieldTele`): the loops
apply (`cleanInA_forIn_list`, fixed anchor, no invariant), but a postcondition over the accumulator needs an invariant
form (`RetK.forIn_list`'s shape, `Clean/Subst.lean`, in the CleanInA form: anchor-general body with `I acc` in and out);
(d) continuations (`KeepsCleanFrom`, CleanIn form: bridge to CleanInA in `applyCleanHyp`); (e) post weakenings the walk
tries in the wrong order (`freshAbsR`'s `r < size` to `ValClean (abs r)`).
THE LOOP RULE (RULING-mc4-3, `Clean/Loops.lean`): `cleanInA_forIn_list_inv (hI : CMono I) xs b A (hb : I b A)
(hbody : ∀ a ∈ xs, ∀ acc B, A.absTy.size ≤ B.absTy.size → I acc B → CleanInA B (body a acc) (fun r s => I r.value s)) :
CleanInA A (forIn xs b body) I`: a monotone invariant of the accumulator, true at the anchor, kept by every iteration from
any anchor above. The walk cannot guess `I` (in a bind the loop's postcondition is a fresh metavariable), so it is used in
hand steps: `evalParams_step : FEval n → FEvalParams (n + 1)` (`FEvalParams`: at clean parameter terms the parameters
are clean and none a borrow type (D163's test in the body), their types clean), plugged by name (`cgen.py` HAND). The
role table now asks clean terms of a `List Term` parameter (`TermClean*`). COUNT 30 (evalParams by hand step).
Still stuck on loops: `evalTInd` (its `D(ps)` needs the parameters loan-free too: eval's SECOND clause (an erased run
returns no loan), not in the IH yet), `fieldTele` (a telescope: its `val` continuation and the bindings it pushes).
THE DECOMPOSITION CLOSER (`Clean/Walk.lean`, after `clean_go` and the instantiation fail): a part of a clean term by
`TermClean.of_sub` (`Clean/Loops.lean`: every atom of `u` an atom of the clean `t`, by `simp [Term.anyAtom, …]`); a part
of a clean value by decomposing copies of the hypotheses `ValClean/TyClean/SensOk n (C …)` with the constructor lemmas
(`valClean_ind`, `_tInd`, `_tEq`, `_tRef`, `_succ`, `_borrow`, `_gloan`, `_sealed`, `_clo`, `_tPi`, `sensOk_iff`,
`tyClean_iff`, `noLoan_ind/_tInd`), splitting the conjunctions, instantiating the memberships. COUNT 31 (+ jMotiveAt).
Its limit: it takes the FIRST `TermClean` hypothesis for a term part (no search over the others), and it does not
rewrite by the equations `split` leaves (`heq : g.ty = Value.tPi …`), so a part of a value reached through such an
equation (a global's type from `lookupGlobal`, which also has no postcondition yet) stays open.
Since (count still 31): `lookupGlobal` returns a clean global (`cleanInA_lookupGlobal`: its type a clean type and
`GDefClean`); the closer splits conjunctions first, rewrites copies of the clean hypotheses by the equations `split`
leaves (`heq : g.ty = Value.tPi …`), and tries every `TermClean` hypothesis for a term part; `Functor.map`
(`cleanInA_map`) registered. These moved several steps further without closing one (sealedResultType? now stops at
`evalType`'s postcondition, bindTy? at a `tPi`'s cleanliness from its parts).
Then (count still 31, 5e77b1e8e and after): each walk step runs without error recovery (an alternative whose nested
proof fails is abandoned, not turned into `sorry`: before this, a failed `by` inside an `exact` left an error in the step);
the term-part closer as explicit steps; `gen/count.py` refuses a log with an error upstream of the step files (a failed
walk build once made every step look closed: run.sh now stops there, closed.txt untouched); an anchor read by `get` is
closed for a `set` of it with fields "clean" does not read; a monotone postcondition `Q r s` from `Q r s₁` (CMono);
`noteLoc` and `noteValue` (the editor's note around eval: `cleanInA_noteValue`, `Clean/Loops.lean`).
STILL OPEN AROUND `eval`'s STEP (the walk reaches it): `located` (its `locatedCore`: a `set` of the read state's location
fields, `atLoc`, `noteStateAt`), then `evalAt`'s field. Single-goal stuck steps (from `gen/count.py`'s listing):
bodyReturns, stmtCallee (fnClass), forceHint, staticJoin (jdMoves), funType? (absType's post), popBody (an anchor),
checkTail (locatedTail), convVal, fieldsGeneric (genericValue), endTopLoan (the step's term keeps metavariables).
TRAP (RULING-mc4-6): the count is only as good as the build upstream of the step files: `run.sh` stops at a failure there (`gen/count.py` refuses such a log; a broken walk once made all 120 look closed).
COUNTS since: 32 (35bc04199: weakening a callee's postcondition to the goal's had never elaborated, `refine CleanInA.post'
?_ ?_` cannot name the implicit P: `apply CleanInA.post'`; + funType?), 33 (+ popBody: `OnAnchorC.withEnv`, the
environment replaced by a start environment clean at the anchor, paired by the anchor closer with the hypothesis
`∀ env, start = some env → StClean …`). Single-goal steps left: bodyReturns, stmtCallee and fieldsGeneric (DECIDE
functions: fnClass, genericValue, isPropV, absAt, typeClass, kindOf, sortOf, paramFlags live in Decide.lean's own
mutual block, which this induction does not cover: they need their own (small) induction or Keep facts; absAt allocates
an unknown), forceHint, staticJoin (jdMoves), checkTail and eval (the location wrappers), convVal (blocked by the second
door: `valType?`'s result, `indValType?`), endTopLoan (the step's term keeps metavariables).
THE LOCATION WRAPPERS (tried, not landed): `unfold locatedCore; clean_walk` times out at 200,000 heartbeats even
alone (the walk's anchor closer tries every hypothesis pair on each of locatedCore's `set`s): prove `locatedCore` by
hand (get; `set` of the read state's location fields: `OnAnchorC.of_eqs`; `atLoc` (a tryCatch around the body);
`noteStateAt` (log writes); a restore of the location fields), then `located` and `locatedTail` from it, each with
the body at every anchor above and a CMono postcondition, as `cleanInA_noteValue`.
FINAL STATE OF THIS LIFE (3c561b844 + the last commit): 33 of 120 (23 untouched, 10 by hand steps by name); count
(b) none. FIRST THING FOR THE NEXT AGENT on the hypothesis (RULING-mc4-7): add the erased run's second clause to the
GENERATED hypothesis (`cgen.py`, `FEval`: value-returning fields gain `0 < s'.erasedDepth → NoLoan r`; MachineClean
unchanged, its `evalErased` a projection); evalTInd waits on it. What blocks the rest, by kind: 27 time out (the big
functions); Decide.lean's own block (fnClass, genericValue, isPropV, absAt, typeClass, kindOf, sortOf, paramFlags,
jdMoves) is outside this induction (stmtCallee, fieldsGeneric, staticJoin wait on it); the second door (`valType?` via
`indValType?`: convVal); the location wrappers (located, locatedCore, locatedTail: eval, checkTail; the hand route
above); forceHint (a value inside a clean hint's sealed program: the term-part closer now also proves `ValClean v` from
a clean term holding `.val v`, but the hint's cleanliness reaches it only through `OptTyClean` → `TyClean (sealed …)`:
check the instantiation and decomposition order on it); bodyReturns (a value read in a loop over `lent`); endTopLoan
(its proof term keeps metavariables: an unassigned postcondition inside a binder); the rest from `Clean/Try/`'s log.
RULING-mc4-4/-5 notes. (1) The erased run's SECOND clause (an erased run returns no loan): MachineClean ALREADY states
it, as its own field `evalErased : EvalErasedFree` (mc2, D333; `MachineClean.evalErased`); what is missing is in the
GENERATED hypothesis only: `MachineCleanIH`'s value-returning fields (eval's first) need the conjunct
`0 < s'.erasedDepth → NoLoan r` (the anchor's `erased` field fixes the flag) and the steps must prove it; adding it
changes `cgen.py`/`FEval` and every step that returns a value, NOT MachineClean's statement (its `evalErased` becomes a
projection). `evalTInd` waits on it (a parameter at a sensitive position must hold no loan). (2) A global looked up is
clean by the STATE's own clause (`StClean`: `∀ g ∈ st.globals, GDefClean st.absTy.size g`), read at the state
`lookupGlobal` reads (`cleanInA_lookupGlobal`): no new clause of "clean", no MachineClean field. (3) A write along a
place's path (`setPlace`): `ValClean.updAt` (a place's path goes through a borrow's content, a successor, a constructor
value's fields and marks, never a `&`-sensitive position), `cleanInA_setPlace` (`Clean/Loops.lean`). Count still 31.
NEXT, in order: `located`/`locatedTail`/`atLoc`/`noteStateAt` (as `cleanInA_noteValue`: body at every anchor above,
CMono); the single-goal stuck steps above; `setPlace` with `ValClean.updAt`; then the rest from `Clean/Try/`'s log;
re-run `sh Clean/gen/run.sh` after each. The 27 timeouts last.


### mc5 (2026-12-07): main's D164 merged; the stand-in a theorem; F7; the complete table of borrow-sensitive construction sites (branch `spine-mc5`; RULING-mc5-1)

**The merge** (c4760ce42: origin/main e13bd4053, a docs-only descendant of 51bc56e0e, into spine efb7dbc97; no textual
conflict). Forced: `Steps/MasterCtor.lean` (`ctorTail`, the mirror of evalCtor's tail, gains D164's test verbatim;
`ctorTail_grows` through its exits; `CtorRunG` is a stated fact, so nothing proved became a hypothesis);
`Clean/Attack.lean` (`CleanAtk.MC4` flipped to INTERNAL [Ctor]/[Val-type], RECORD lines). machineGrows/machineKeeps
closed the new branches untouched. Default target green, 787 jobs, 6362 verdicts, 132 `sorry`.
**The stand-in** (d3da71b7c): `retK_evalCtor_inferred` (`Clean/Subst.lean`), by unfolding (a RetK walk: `bind'`, `ite'`,
`split`, `err`/`exhausted` exits; one `pure` reached, closed by `ctorInferredOk_of_find`); `EvalCtorInferredNotRef` deleted.
**FINDING F7** (78e0aa542, guards `CleanAtk.MC5`): `MachineClean.eval` FALSE where a borrow type is built over a borrow
type (`valType?`'s borrow arm; the unchecked `&p`). RULING-mc5-1: repaired BY CONSTRUCTION (one monadic constructor for a
borrow type at every site), and the doors listed BY ENUMERATION, the table below.

**THE TABLE: every construction site of a borrow-type-sensitive position** (RULING-mc5-1 (B); read-only audit of main
51bc56e0e's checker; LINES AS ON MAIN: on the proof line, `Machine.lean` lines after 2652 are +1).
The positions, FROM THE PREDICATES (`CleanDefs.lean`): `Value.refMisplaced` (= `sensAny isRefV`, read by `RefOk`, hence
`ValClean`, `TyClean`, `TermClean`'s embedded values, every clause of `StClean`): the content of `.tRef A`; the parameters
of `.tInd n ps`; the recorded parameters of `.ind t c h ps fs`; the three parts of `.tEq A a b`; anywhere inside a value.
`StClean`'s records: a refinement `(σ, r) ∈ refs` and an η record `(σ, r) ∈ etaRefs` have `r.isRefV = false`. (`rdAny`
and `loanMisplaced` are about loans, not borrow types; Term formers `.ref`/`.tind`/`.ctor`/`.eq` are syntax, not a
position of "clean": their evaluation is the site.)
THE GREP (closed under it; re-run from `ochr/core/lean`): `python3 Ochr/Meaning/Steps/Machine/Clean/gen/sites.py`
(every occurrence of `.tRef`/`.tInd`/`.tEq`/`.ind` or `Value.tRef`/`…` in `Ochr/*.lean`, comments and strings out, match
arms before `=>`, `matches`, `let`-patterns out; and every `refs :=`/`etaRefs :=`), cross-checked by the raw
`grep -n "tRef\|tInd\|tEq\|\.ind\b\|refs\b\|etaRefs" Ochr/{Machine,Basic,Env,Obs,Decide,Catch,Run,Located,Loc}.lean`.
Excluded as not a Value former: `Decide.lean` 390/582/624/805 (`DeclInfo.ind`/`.ref`), `Surface.lean` 727 (an `IndDecl`),
`Check.lean` 232 (a declaration). Not checker code: `StabilityFootprint.lean` 242–248 (theorem probes), `Stability.lean`
112 / `StabilityFootprint.lean` 153 / `Obs.lean` 277 / `Check.lean` 661, 665 / `Syntax.lean` 119 / `Basic.lean` 623 /
`Machine.lean` 1051, 1235, 1281, 1391, 2021, 2150, 2606, 3292, 3382, 4196, 4417, 4648, 4815, 4841, 5314, 5326 (patterns
and tests: they read, they build nothing); 4151 (an error message); 4934–5022 (`observe`'s local `refs`, not the state's).

| Former | File:line (main) | Expression | Status |
|---|---|---|---|
| `&` | Machine 1978 | `valType?`: `.borrow _ w => (← valType? w).map .tRef` | **DOOR** (F7c: `borrow_1 σ0`, `σ0 : &Nat`; F7a through `eval` of `.val (borrow_2 (borrow_1 0))`) |
| `&` | Machine 2808, 2810 | `eval` `&p`: `pushTemp b (T.map .tRef)`, `pure (…, T.map .tRef)`, `T := placeType(?) p` | TESTED (user's error `T.typeHasRef`, 2799) in CHECKED runs only; **DOOR** unchecked (F7b: `x : &Nat` holding `σ0`) |
| `&` | Machine 3016 | type former `&A`: `pure (.tRef A', …)` | TESTED at the site, every run (user's error `A'.typeHasRef`, 3012) |
| `&` | Machine 4872 | `closeBlock`: `rd.push (DeclInfo.ref dq, Value.tRef T)` at a by-reference capture, `T := placeType q` | **DOOR** (not exhibited; see the capture modes below) |
| `&` | Machine 4890 | `closeBlock`: `doms.push (.tRef T)` at a by-reference capture | **DOOR** (same place, same cases) |
| `&` | Machine 1150 | `substV`: `.tRef A => .tRef (← substV x r A)` | PURE REBUILD: `substV_step` (`FSubstV`: `SubstOk` gives `r.isRefV = false` into types; a loan, the other case, never sits at a sensitive position) |
| `&` | Machine 4035 | `renormV`: `.tRef A => .tRef (← renormV A)` | PURE REBUILD: `renormV_step` (proved, hand step) |
| `D(ps)` | Machine 319 | `unsizedCheck`: `some (Value.tInd t ps)` from a value's `ps` | SAFE: read only (a test, 322–324), never stored; and `ps` a clean value's recorded parameters |
| `D(ps)` | Machine 1979 | `valType?`: `.ind t c _ ps fs` (ps ≠ []) `=> some (.tInd t ps)` | SAFE BY A LOCAL FACT: `ps` are a clean value's recorded parameters (a sensitive position of `v`): `valClean_ind`, proved |
| `D(ps)` | Machine 2138 | `indValType?`: `some (.tInd t [])` | SAFE: no parameter |
| `D(ps)` | Machine 2152 | `indValType?`: `.tInd t ps`, `ps` solved | TESTED (D164 INTERNAL [Val-type], every run) |
| `D(ps)` | Machine 3277 | `evalTInd`: `.tInd n vs.toList`, `vs` from `evalParams` | TESTED (D163 INTERNAL [Param], every run): `retK_evalParams`, proved |
| `D(ps)` | Machine 3371 | `evalCtor` unchecked `T := … Value.tInd ty (sol.filterMap id)` | TESTED: D164 [Ctor] when none written (`retK_evalCtor_inferred`, proved); when written `sol = evs.map some`, never updated (the loop updates only if some is `none`): D163 [Param] |
| `D(ps)` | Machine 3398 | `evalCtor` checked `.tInd ty ps.toList` | TESTED (user's error `noBorrowParam` per parameter, checked runs; it is the checked branch) |
| `D(ps)` | Machine 3100, 3109 | `some (.tInd "False" [])` | SAFE: no parameter |
| `D(ps)` | Machine 1149 | `substV`: `.tInd n as => .tInd n (← as.mapM (substV x r))` | PURE REBUILD: `substV_step` |
| `D(ps)` | Machine 4034 | `renormV`: `.tInd n as` | PURE REBUILD: `renormV_step` |
| `D(ps)` | Basic 20, 21, 56 | `vTrue`, `vFalse`, `andList [] = True` | SAFE: no parameter |
| `D(ps)` | Basic 30 | `mkAnd p q = .tInd "And" [p, q]` (and `unitTop` 34, `andList` 58) | SAFE BY A LOCAL FACT: every caller passes `mkEqM`'s results (Machine 2601, 5030; `mkEqM`'s exits are `True`, `False`, an `Eq`, an `And` of those), never a borrow type. NOT PROVED on the lane: `retK_mkEqM` gives `EqSidesOk`, to be strengthened by `isRefV = false` of the result (one line per exit) |
| `C(ps; fs)` | Machine 3384 | `evalCtor` unchecked `.ind ty c h ps ws` | TESTED (D164 [Ctor] none written: proved; D163 [Param] written) |
| `C(ps; fs)` | Machine 3397 | `evalCtor` checked `.ind ty c h ps.toList ws` | TESTED (`noBorrowParam`, user's error, checked runs) |
| `C(ps; fs)` | Machine 4121 | `ctorRefinement`: `.ind d.name c ⟨cn⟩ ps fs` | SAFE BY A LOCAL FACT (a precondition every caller visibly meets): every caller's `ps` are the parameters of a clean data type `D(ps)` read from a type (`scrutType` 4287, 5240; `oneCtor (absType σ)` 4364; `.tInd n ps` from a place's or unknown's type 4405, 5128), so not borrow types. NOT PROVED: the role table gives `ctorRefinement`/`etaInPlace`/`scrutType` only `TyClean*` on `ps`; it must add `isRefV = false` (the IH field, not a checker change) |
| `C(ps; fs)` | Machine 241, 506, 1004, 1320 | `expandRefsF`, `lendV`, `resolveLoans`, `lentUnknown`: `.ind t c h ps (← fs.mapM …)` | PURE REBUILD, `ps` KEPT (only the fields, not a sensitive position, change) |
| `C(ps; fs)` | Machine 1151 | `substV`: `.ind t c h (← ps.mapM (substV …)) …` | PURE REBUILD: `substV_step` |
| `C(ps; fs)` | Machine 4032 | `renormV`: `.ind ty c h (← ps.mapM renormV) …` | PURE REBUILD: `renormV_step` |
| `C(ps; fs)` | Obs 119, 123 | `Value.updAt`: `.ind t c h ps (fs.set i v')` | PURE REBUILD, `ps` KEPT: `ValClean.updAt` (proved) |
| `Eq` | Machine 2608 | `mkEqM`: `pure (.tEq A a b)` | TESTED (D163 INTERNAL [Eq], every run): `retK_mkEqM`, proved. (No other `.tEq` application exists: `substV`/`renormV` rebuild an equation through `mkEqM`) |
| refinement record | Machine 3917 | `refine`: `refs := (σ, r) :: s.refs` | SAFE BY A LOCAL FACT: every caller's `r` is `0`, `S σ'` (5120, 5125, 5181, 5186), a `ctorRefinement` result or an η record (`.ind …`: 4099, 4329, 5134, 5252): never a borrow type at its top. On the lane `refine`'s field assumes it (`TyClean+notRef`); callers' steps not closed |
| η record | Machine 4327 | `etaInPlace`: `etaRefs := (σ, r) :: s.etaRefs`, `r ← ctorRefinement …` | SAFE BY A LOCAL FACT: `r` is `.ind …` (as 4121) |
| records | Env 359; Check 201 | a restore copies a clean state's `etaRefs`; a reset to `[]` | SAFE (copy / empty) |

**The capture modes (the orchestrator's question).** `blockCaptures` (4620; the modes at 4644–4653), called by `closeBlock` (4746), captures a whole BORROW-TYPED variable
(`isBorrowVar`: its value a borrow or its stored type `&…`) by MOVE (mode 2) only where the arm READS or ASSIGNS it
(`k == .read || k == .assign`), or where it is moved; where an arm BORROWS it (`k == .borrow`, the term `&x`) the mode is
1, BY REFERENCE: so 4872 records `&T` with `T = &…` and 4890 pushes the domain `&(&…)`. So the move-in at 4648/4815/4841
is NOT every case: the borrow of a whole borrow-typed variable is the exception. A checked arm rejects that `&x` itself
(2799, the user's error) before `closeBlock` reaches 4866–4890 (the arms run at 4767–4784, recording `ends`); an UNCHECKED arm passes it (F7b), so the
door is reached exactly by an unchecked stuck match whose arm borrows a whole borrow-typed variable (not exhibited: my
probe's unchecked stuck match `match b { T => &x, F => &x }` at `b ↦ σ0 : B2`, `x ↦ σ1 : &Nat` ended in the stuck outcome
before closing off, outside a closing context). A NON-whole place captured by reference is a field (never a borrow,
D152) or a dereference `*r` (`r : &T` clean, so `T` is no borrow type): safe by those facts. Every binding has a stored
type (D82; `observe`'s INTERNAL at 5019), so `isBorrowVar` sees every borrow-typed variable.
**Summary**: DOORS: 1978, 2808/2810 (unchecked), 4872, 4890 (the orchestrator's five, confirmed; 3016 is tested at its
site in every run). No other door. Two lane obligations the table exposes (not checker changes): `mkEqM` returns no
borrow type (strengthen `retK_mkEqM`); `ctorRefinement`'s/`etaInPlace`'s/`scrutType`'s parameters not borrow types (the
role table's `TyClean*` on `ps` gains `isRefV = false`).


**The merge of D165 and D166** (RULING-mc5-2; origin/main 95116c589, a docs commit over 510a91b9a, into spine 656377933;
no textual conflict). Forced, outside this lane: `Steps/Machine/BorrowInv.lean` (`runs_withLive_invalidated_nil`: at a
place with no field step `Decide.invalidated` lists nothing and `withLive` restores the scope; `runs_refTy_inv`;
`runs_openWrite_var` through the new loop; `borrowNumInv` through `refTy` at `Nat`), `Steps/Machine/AssignDerefInv.lean`
(`runs_openWrite_deref`, as `_var`), `Steps/Machine/FragEnds.lean` (the lent borrow's inversion through `refTy`), the
leaves `growsIn_refTy`/`keepsIn_refTy` (`MachineLeaves.lean`, `Keeps/MachineLeaves.lean`) and `growsIn_invalidated`/
`keepsIn_invalidated` (`DecideLeaves.lean`, `Keeps/DecideLeaves.lean`), `Conv/RefineEq.lean` (the checker's shared
matcher for `v matches .tRef _` is now `refTy.match_1`, `refTy` being the first definition with it; `nfSealed.match_3` is
gone). In this lane: `Clean/Subst.lean`, `Clean/MkEq.lean` (the matcher's name), `Clean/Attack.lean` (`CleanAtk.MC5` now
INTERNAL `[Ref-type]`, RECORD line of main before D166). The generated machineGrows/machineKeeps closed every new branch
with the two leaves registered (no regeneration). Default target green, 787 jobs, 6406 verdicts, 132 `sorry`.


**FINDING F8 and the doors for the next checker batch (RULING-mc5-4/-5; proposed D167; lines on main 95116c589).**
F8 (eea009d1c): `valType?`'s closure arm returns `.tPi cs (.pi hs ds c) rd` from the closure's own captures and code, and
"clean" did not ask them loan-free: `MachineClean.eval` FALSE at the clean embedded closure `clo [loan_1] (fix f (x : Nat) :
Nat := x) []` (its type holds `loan_1`). Repair (ruled): a clause of "clean", a closure's or Π-type's TYPE PART (captures,
parameter types, codomain, recorded types; not the body) holds no loan and no mark; and ONE checker assertion where that
type part is built, since two builders were false (392d89f27): (F8a) `capture` lets a DEAD loan or mark (borrow not in Ω)
into the captures (it tests a borrow and `⊥` at the top only; `readPlace` asserts D111, `capture` does not); (F8b) an
untyped `fix`/`pi` copies its code unevaluated, so a loan embedded in a domain lands in the type.

| Door | File:line (main) | The type part there | Test (INTERNAL error when true) | Stand-in / guard |
|---|---|---|---|---|
| the Π-type former (`evalCore`'s `.pi` arm) | `Machine.lean:2951–2952`: `let (cs, t', rd, _) ← inStatement (capture fuel' t)`; `let T := Value.tPi cs t' rd` | all of `T`: the captures `cs`, the code `t'` (`.pi hs ds c` relocated: the parameter types and the codomain), the recorded types `rd` | after 2952, before `if !typed then return`: `T.hasLoanOrMark` | `FixPiTypePartOk` (`Clean/Subst.lean`); guard F8b's `pi` form not built (F8b is at `fix`) |
| the closure former (`evalCore`'s `.fix` arm) | `Machine.lean:2966` `capture`; 2969 `let v := Value.clo cs t' rd`; 2970–2972 `let T := match t' with \| .fix _ _ ds' c' _ _ => Value.tPi cs (.pi hs ds' c') rd \| _ => Value.tPi cs (.pi hs ds c) rd` | `T`: the captures, the parameter types `ds'` and codomain `c'` of the captured code, the recorded types (the body excluded: it is in `v`, not in `T`) | after 2972, before `if typed then checkFix`: `T.hasLoanOrMark` | `FixPiTypePartOk`; guards F8a (`x ↦ loan_5`, `x ↦ lent_5 0`), F8b (`fix f (y : ⌜loan_1⌝) : Nat := 0`) |

THE PREDICATE, in the checker's own functions: `Value.hasLoanOrMark` (`Basic.lean:523`, D156's: `anyAtom` of `.loan _ |
.gloan _ _`). On `T = .tPi cs t rd` it walks the captures as VALUES (`Value.anyAtomList`), the domain and codomain CODE of
the untyped copy as TERMS (`Term.anyAtom` over `.pi _ ds c`: every embedded `.val`, `Term.anyAtomList` over `ds`), the
recorded types (`Value.anyAtomRd`); marks included (`.gloan`), and inside every sealed program, closure and Π-type nested
in them. After the change F8a and F8b (built through the arms) see INTERNAL [Capture], typed and untyped (in a typed run it
fires before `checkFix`'s D111 [Read] / D156 [Val], which they hit today). F8 itself (an EMBEDDED closure, not built by the
arms) is excluded by the clause of "clean" (its value is no longer clean), not by the test.

**F8 adopted (RULING-mc5-7, wording (b); 7c9608e27).** "Clean" now says a closure or Π-type holds no loan and no mark
ANYWHERE (captures, code with the body, recorded types): `Value.closAny`, `closAtom` (CleanDefs), `loanMisplaced`'s third
disjunct. The builders are the evaluator's fix and pi arms, carried by the ONE stand-in `FixPiNoLoan` (Clean/Subst.lean;
proposed D167: `v.hasLoanOrMark` after the fix arm's `let T`, `T.hasLoanOrMark` after the pi arm's; a theorem by unfolding
when they land; not yet used: the arms are evalCore's, job 3). Re-proved: `EmbOk.refOk` (`Value.anyAtom_bind`, an atom of an
atom is an atom), lending (`lendAt_loan`, `lendAt_clos`: `closAtom` is not LendStable; `ValClean.of_stable` takes the
non-stable atom as a hypothesis, discharged at `cleanInA_lendV`), `valClean_clo`/`_tPi` (statements gain captures' and
code's loan-freeness), `substV_step`/`renormV_step` closure cases. Sweep.lean's mirror extended.
**Job 1 done.** `retK_evalCtor_inferred` (the stand-in for D164 deleted), `retK_refTy`, `cleanInA_refTy` (@[cleanA]),
`retK_mkEqM` → `EqOk` (no borrow type), `tyClean_cloType`, `tyClean_indType`, `valTypeQ_step` (hand, Clean/Loops.lean;
HAND in cgen: its arms by hand where the walk loses a postcondition: a borrow's content type through `refTy`, a global's
type, a live loan's content (`valClean_takeBorrow`); the rest by the walk); `convVal` then closes by the walk. The roles
give `valType?`, `indValType?`, `sealedType?` the post `OptTyClean`. The table's "safe by a local fact" rows: proved, or
stated as fields (ctorRefinement/etaInPlace/scrutType's `ps`, refine's `r`), discharged when those steps close.
**Job 2 done.** `FEval` carries the erased run's second clause (`0 < A.erasedDepth → r.1` loan-free);
`cleanInA_inStatement'`; `FEvalParams` gives loan-free parameters; `evalTInd_step` (hand). The clause is on eval's field
only: add it to other value-returning fields when eval's step needs them (job 3), not before.
**Shop rule (RULING-mc5-7):** before a build that compiles the generated whole-checker modules (Keeps/StepCall and the
like: a merge, a change under `Ochr/*.lean`, a rebase), `free -g` must show 20 GB or more available; else wait. Narrow
`Clean/` targets are not concerned.
**NEXT (in order):** `indValType?`'s step (the loop with an early `return none`; a lemma that `unifyParams` fills only
`T` itself or parameters of a `.tInd` inside `T`, so every entry is TyClean; D164's test gives not-a-borrow), then
`sealedType?`'s; then job 3: evalCore by hand, arm by arm (its fix and pi arms from `FixPiNoLoan`), evalCtor, callFn.

**THE TABLE OF TYPE SOURCES (RULING-mc5-10; "a type holds no loan and no mark"; lines on main 95116c589).** Produced by
`python3 Clean/gen/typesources.py` (from `Steps/Machine`: the generated hypothesis's fields whose postcondition is about a
type, closed/stuck, and the checker's lines that store a type in the state; proof-line numbers, main = proof-line − 1
after 2652) and the exits of each stuck function (`return`/`pure` lines in its range). Sources, by kind: ERASED = evaluated
in an erased position (`evalType`, `inStatement`: D156's tests and eval's second clause, `FEval`); STORED = a stored type
read back (`StClean`: bindings' types, `absTy`, goal, globals' types `GDefClean`); BUILT = built from values; TEXT = read off
a term's text; CONST = a constant type.
CLOSED (checked by their proofs): valType? (and `indValType?`, proved, `indValTypeQ_step`, to plug in), valType, evalTInd,
evalParams, mkEqM (`FMkEqM`: TyClean sides → `SensOk` result), substV, substT, nfSealed, renormV, renormT, renormAll,
placeType, funType?, fieldTypes, convVal, jMotiveAt.
| Function (stuck) | Exit (main) | The type | Source → why no loan |
|---|---|---|---|
| evalCore `.place`/`&p` | 2797–2818 | `placeType(?) p`; `refTy T` | STORED (binding's type) / D166 over it |
| evalCore `.const` | 2926 | `g.ty` | STORED (`GDefClean`) |
| evalCore `.val` | 2939–2945 | the hint; `valType?`/`valType` of the value | precondition / BUILT: valType? (closed; its sealed arm is F9) |
| evalCore `.pi`, `.fix` | 2952–2974 | the Π-type built from captures and code | BUILT: F8's clause, the stand-in `FixPiNoLoan` (D167) |
| evalCore constants, `.ref`, `.eq`, `.id`, `.sort`, `.succ` | 2946–3025 | `Nat`, `()`, universes, `vTrue` | CONST |
| evalCore `.cong`, `symm`, `trans` | 3004–3121 | `mkEqM` of the sides | BUILT by mkEqM (FMkEqM: TyClean sides). symm/trans: sides of the proofs' types (TyClean). cong: `f` applied to the sides: to check in the arm (job 3) |
| evalCore `rewrite`/goal, `absOf G`, ascriptions | 3133–3202 | the goal; `evalType A` | STORED (goal) / ERASED |
| evalCore J | 3052–3099 | the motive at `b` (`jMotiveAt`, closed) | ERASED |
| sealedType? | 2022 | `T` of a cell `(u : T)` in the text | **TEXT: DOOR (F9)** |
| sealedType? | 2023, 2026, 2028, 2035 | valType? of a bound value; the head's codomain (`sealedResultType?`: `evalType`, 4003/4014); the typed run's type | BUILT (valType?) / ERASED / eval's field |
| fieldTypeAt, fieldTypesOf, depFieldType | 2124; 1773 | a declared field type at the parameters and earlier fields | ERASED (`evalType`) — depFieldType's role post is ValClean only: strengthen to TyClean (hypothesis side) |
| placeType? | 1743–1775 | content of a stored `&T`; `Nat`; a field's type | STORED / CONST / ERASED |
| argHint, funType? | 3493–3515 | a domain of the head's Π-type at earlier args; `fT`; a global's type; a closure's Π-type | ERASED / given / STORED / F8 |
| evalCall, callFn, callType, declCallType | 3437, 3742–3830 | the codomain at the arguments | ERASED (declCallType evaluates it) |
| evalMatch*, splitThenClose, splitArmsThenClose, joinDrop, joinEnds, closeBlock | 4105–4939 | the given type; an arm's type; the block's | precondition / an arm's eval (field) |
| scrutType, ctorRefinement, etaInPlace | 4163; 4120 | a stored type's parameters; fresh unknowns | STORED / fresh |
| evalCtor | 3392, 3406 | `D(ps)`, `ps` solved from field types | BUILT from eval's types (TyClean) + D164/noBorrowParam |
STORES: a binding's type (2071, 2133: evaluated declared types, ERASED; 2417/2518/5321: the content `T` of an evaluated
`&T` domain, ERASED), lazy types and the deferred call (2892, 3701, 3756: `(piTy, ws)`), refinements (3926), η records
(4336), generalisation records (3986, 5094), the goal (5154, 5368: rewriteGoal; the codomain, ERASED), unknowns' types
(`absAt`/`freshAbsR`: domains of evaluated types, `Nat`, field types: ERASED or CONST).
**DOORS (for the checker brief):** ONE: `sealedType?`'s read-off-text branch, Machine.lean:2022,
`| some (.ascribe (.val _) (.val T)) => return some T`: INTERNAL when `T.hasLoanOrMark` (F9; D156's principle at the
builder). No other door found.
**NOT DOORS, but the hypothesis or the statement must say it (for the successor):** (a) the deferred call `(piTy, ws)`
(3756): `MachineClean.eval` asks `TyClean` of each `w ∈ ws` (callTyLater), while `StClean` asks only `ValClean` of a lazy
type's `ws` (they are argument VALUES; a value may hold a loan at a non-sensitive position): either the field is too
strong (weaken to ValClean, as StClean) or an argument read is loan-free by access (to show): NOT exhibited, check first;
(b) generalisation records `(n, σ)` (3986, 5094): `StClean` asks `TyClean n` but `generalizeNeutral`'s precondition asks
only `ValClean n` of the neutral: its loan-freeness must come from the access before the match (D111/[Access]); not
exhibited; (c) `depFieldType`'s role post ValClean → TyClean; (d) cong's sides (`f` applied) must be TyClean for FMkEqM.

**FINAL STATE OF mc5 (for the agent that takes job 3).**
ATTACK BEFORE PROVING (RULING-mc5-12; the type-source table's items, each settled before the steps that use it):
(a) the deferred call's arguments `(piTy, ws)` (Machine.lean 3756 main): `MachineClean.eval`'s callTyLater clause asks
TyClean of argument VALUES while StClean's lazy-type clause asks ValClean: is the field too strong (a possible FALSE
field: an argument holding a loan at a non-sensitive position), or are argument reads loan-free by the access? (b) the
generalisation records `(n, σ)` (3986, 5094): StClean asks TyClean n, generalizeNeutral's precondition only ValClean of
the neutral: where does its loan-freedom come from (a possible FALSE field)? (c) `depFieldType`'s role post ValClean →
TyClean (a role to strengthen). (d) evalCore's cong arm: the sides (`f` applied) must be TyClean for FMkEqM.
COUNT: 37 of 120 close (`sh Clean/gen/run.sh`), `indValType?` among them (`indValTypeQ_step`, Clean/Loops.lean,
from valType?'s field, plugged in cgen's HAND). What blocks the rest, by kind: the large functions the walk times out on (evalCore, evalCtor, callFn,
evalCall, runBodyCore, closeCall, evalAt, evalMatch*, closeBlock, observe, evalType, ...: by hand); Decide.lean's own
block (fnClass, genericValue, isPropV, absAt, typeClass, kindOf, sortOf, paramFlags, jdMoves; Keep facts exist in
Slice/DecideKeep for some: stmtCallee, fieldsGeneric, staticJoin wait on them); the location wrappers (located,
locatedCore, locatedTail: eval, checkTail); single-goal steps (forceHint, bodyReturns, endTopLoan); loops with
accumulators (the rule `cleanInA_forIn_list_inv`, as in evalParams_step, indValTypeQ_step).
FIRST SMALL PIECE: `sealedType?`'s step. It is blocked by F9 until the checker batch D167 lands; carry it meanwhile by ONE
named stand-in in the checker's terms, as `FixPiNoLoan` (Clean/Subst.lean): "a successful run of `sealedType?`'s
read-off-text branch returns a type holding no loan and no mark" (the test `if T.hasLoanOrMark then err …` at
Machine.lean:2022 on main 95116c589). With it the step is: privately; the text-with-a-loan branch (letChain; the
ascription: the stand-in; a bound value: valType?'s field; the head's codomain: sealedResultType?'s field, evalType,
erased); else eval's field at the cleared state (env := #[{}], goal := none).
THE CHECKER BATCH D167 (proposed; the orchestrator dispatches it): (1) the fix arm: `if v.hasLoanOrMark then err …` after
`let T := …` (Machine.lean 2972, main); (2) the pi arm: `if T.hasLoanOrMark then err …` after `let T := Value.tPi cs t'
rd` (2952); (3) sealedType?'s read-off-text branch (2022): `T.hasLoanOrMark`. When it lands, `FixPiNoLoan` and the
sealedType? stand-in become theorems by unfolding (as `retK_evalCtor_inferred` did for D164), and F8a/F8b/F9's guards in
`CleanAtk.MC5` flip to the INTERNAL errors with RECORD lines (as MC4 at D164).
evalCore BY HAND, THE ORDER OF ARMS (likeliest false first): (1) `.val` (the embedded value and its type: three findings
came from here: F7, F8, F9); (2) `.fix`/`.pi` (FixPiNoLoan); (3) `&p` and `.assign` (refTy; places written; D165's
invalidation); (4) the proof formers cong/symm/trans (cong's sides must be TyClean for FMkEqM: check); (5) J and rewrite
(the goal; jMotiveAt); (6) `.call` → evalCall → callFn (the deferred call `(piTy, ws)`: item (a) of the type-source
table: eval's callTyLater clause asks TyClean of argument VALUES, StClean asks ValClean: settle it first); (7) the
matches (evalMatch*, closeBlock); (8) the constants. TECHNIQUE for a do-block's join points: `extract_lets` them, prove
each one's CleanInA at every anchor above the base, `clear_value`, then walk (zeta-reducing copies them to every exit);
for a match on the evaluated term: `split` and handle each arm as its own goal with named closers (see `valTypeQ_step`:
arms where the walk loses a postcondition by hand, the rest by `clean_walk` and a `first` of named closers; never a
nested `by` inside an `exact` in a `first`: its failure escapes; `set_option maxHeartbeats 1000000`). eval's step needs
the ERASED RUN'S SECOND CLAUSE (`0 < A.erasedDepth → r.1` loan-free, now on FEval only) from the fields it returns
values from: evalAt, evalCore, evalCall, callFn, evalCtor, evalMatch*, closeBlock, joinDrop, joinEnds, popBody (add the
conjunct to their roles in cgen when eval's step is attempted, and prove it in each: D156's tests at the doors). The
location wrappers: `locatedCore` by hand first (get; a `set` of the read state's location fields: OnAnchorC.of_eqs;
`atLoc` a tryCatch around the body; `noteStateAt` log writes; a restore), then `located`, `locatedTail` from it, each
with the body at every anchor above and a CMono postcondition (as `cleanInA_noteValue`).
TRAPS: the count is only as good as the build upstream of the step files (`run.sh` stops at a failure there;
`gen/count.py` refuses such a log); `run.sh` pins cores 0-7; MEMORY: before a build that compiles the generated
whole-checker modules (Keeps/StepCall and the like: a merge, a change under `Ochr/*.lean`, a rebase), `free -g` must
show 20 GB or more available, else wait (the box's OOM guard killed a 10 GB Lean process when two such builds coincided);
narrow `Clean/` targets are fine. A docstring containing `/-` (e.g. "mc5-5/-7") opens a nested comment.

### mc6 (2026-12-08): main's D167/D168 merged; `fixPiNoLoan` and `sealedType?`'s step theorems; F10; the evaluator's core begun (branch `spine-mc6`; RULING-mc6-1 to -3)

**The merge** (0863156bf: origin/main 581061a28 into spine 3e81c5fcb; no textual conflict; whole check EXIT 0, "no violation at
a gated run"). Forced: `Clean/Attack.lean` only (F8a, F8b now also the pi form, F9 flipped to INTERNAL [Capture] /
[Sealed-type], RECORD lines). machineGrows/machineKeeps and fieldIsLeaf's sim/fwd/fuel lemmas closed the new code by their
tactics. `fixPiNoLoan : FixPiNoLoan` (`Clean/D167.lean`) by RetK walks of evalCore's two arms; `retK_capture_fix`:
`capture` of a `fix` returns a `fix` (the loop skipped by `RetK.bind'`), so the fix arm's fallback type is dead.
**sealedType?'s step** (`sealedTypeQ_step`, D167.lean, HAND in cgen): no stand-in (D167 landed first).
**Job 1** (RULING-mc6-1): (a) FALSE, the field asked clean TYPES of the deferred call's argument VALUES: restated to
ValClean (MachineClean.eval, FEval, EvalType; outside the lane LetLazyPushG, StClean.setLazyTop, MasterLet.eval_clean;
all mechanical); (b) TRUE by D156's tests at both neutral-record sites; (c) TRUE, roles raised (depFieldType TyClean,
fieldTypeAt OptTyClean with `sol` OptValClean*); (d) cong's sides: the arm runs erased except as a call's HEAD (pre-pass
skipped) or under a handed-down non-proof reading: proposed `withErased do` at the four proof formers' arms (D169's
batch; until merged the head case is a named stand-in when the cong arm is reached). Guards CleanAtk.MC6.
**F10** (RULING-mc6-2): a global's value holding a loan (`g := S(loan_1)`) made `Eq(Nat, g, σ0)` a type holding it (the
`.const` arm has no D156 test). Clause of "clean": GDefClean asks the value loan/mark-free and a function global's term
(`fn?`) a clean term holding none (before: nothing of the term). Stand-in at the top level: `CheckDefRecordsClean`
(`Clean/TopDoor.lean`, D169's assertion where `checkDef` records a global). Repairs mechanical (one outside the lane:
TopRLinks, R's record).
**THE GENERATOR BUG** (fixed, roles.py `sigs`): `def valType?` was read as `valType` (the `\b` after `?`), so
valType/placeType/funType took their `?` forms' result roles (none): their "closed" steps were vacuous. Fixed, with
roles OptTyClean for placeType?, funType?, forceHint, sealedResultType?; funType in TYPE_RESULT; `given` and `E` type
roles (TYPE_NAMES: D157's given type, a match's E); capture's role `CaptureOk` = `(IsFixT t → IsFixT r.2.1) ∧` captures
clean values, code a clean term, recorded types clean TYPES. lgen.drop gains `content?`. COUNT: see the commit.
**The evaluator's core** (`Clean/EvalCore.lean`, `Clean/EvalCore2.lean`; `ECArm nf t` = evalCore's field at `nf + 1` at
one term): CLOSED, nothing assumed beyond the IH: (1) `.val` (`ecArm_val`), (2) `.pi` (`ecArm_pi`), `.fix`
(`ecArm_fix`), (3) `.place` (`ecArm_place`), `.borrow` (`ecArm_borrow`). NOT YET: `.assign` (the walk times out even at
6,000,000 heartbeats: its early return from `lentProofAssign` duplicates the rest; use the join-point technique:
`extract_lets`, or split the arm at `if typed then if let some r ← lentProofAssign …` by hand and walk each half), then
the briefed order: cong/symm/trans (the cong head case: a named stand-in until D169's `withErased`), J and rewrite, the
call, the matches, the constants (`.const`: F10's clause gives the value loan-free), the rest (letIn, seq, succ, eq,
ref, id, tind, ctor, prims, ascribe), then the step `evalCore_step` by `cases t` over the arm lemmas (plug into cgen's
HAND as for valType?).
THE TECHNIQUE (per arm): `intro typed hint given A ht hh hg; unfold Ochr.evalCore; simp only [Term.placeOperand?,
err_bind_eq, map_eq_pure_bind, bind_assoc, pure_bind]; clean_walk ih; ec_close`, with `attribute [local cleanA]
cleanInA_ite_dep in` (an `if` keeps its condition in context: D167's tests are read that way). Facts the walk cannot
carry are joined in by `cleanInA_of_retK` (a CleanInA with a conditional post plus a RetK: how the loan-freedom of the
built closure or Π-type enters). The walk prefers the IH field over a local @[cleanA] lemma for the same head, so a
callee fact the field lacks must be IN THE ROLE (as capture's IsFixT clause), or reached through a head the IH has no
field for (`inStatement`: `cleanInA_inStatement_capture`). `ec_close` opens read-only leaves (sortOf, isPropV,
borrowParamCheck; `keep_isBorrowable` for the borrow) to their posts, then `clean_go` and the optional-type lemmas.
TRAPS: `‹pattern›` and `by …` inside `first` alternatives: their elaboration errors ESCAPE `first` (use `refine … ?_`
then a tactic; `open_cap` is an elab that opens capture's post without that); a `macro` resolves its identifiers where it
is DEFINED (define closers after their lemmas); `Slice.keep_go` is not a name: the tactic is `keep_go`; each EvalCore
file takes 2-4 minutes to elaborate (iterate per file). A docstring `/-` opens a nested comment ("RULING-mc6-1/-2").

### mc7 (2026-12-08, FINAL): D169 merged; `checkDefRecordsClean` a theorem; ten arms of evalCore with the erased clause; the temporaries family and the third whole-checker fact (branch `spine-mc7`; RULING-mc7-1 to -5)

**The merge** (93b5f76b9: origin/main c30c20eba into spine ff0f0d332; no textual conflict; 798 jobs, 6,567 verdicts, 132
`sorry`). The four proof-former arms (`withErased do`) forced nothing: machineGrows/machineKeeps closed them by their
tactics. `Check.checkDef`'s three tests forced every proof that unfolds `checkDef`. WHY: Lean's `do` compiles
`if c then err …` FOLLOWED BY MORE STATEMENTS as `if c then (err …; rest) else rest`, copying the tail into both arms (no
join point survives `unfold`): the constant branch's tail is now there four times, the function branch's twice. Each
proof needs one step past each test, and a `simp` over both branches at once (to pick the branch) timed out at whnf on
the larger term. The fixes: the branch picked by `rw [if_pos …]`/`rw [if_neg …]`, not `simp`; a test passed by the
tactic `pass_err_test h` (`Machine/CheckItem.lean`: `split at h`, the error arm fails) or by `by_cases` on the condition
where `split` runs out of simp steps (the function branch), or by `rfl` facts at a concrete definition (`Nat`, `S(Z)`).
Files: ConstRunJ, CheckItem, NamesSpec (machine lane); TopOne, TopTtCheck, TopRCheck, TopICheck, TopSCheck, TopLCheck
(lead lane). `CheckDefRecordsClean` (mc6's stand-in) is the theorem `checkDefRecordsClean` (`Clean/TopDoor.lean`,
`runs_checkDef_noLoan`: one global appended, its value, type and term loan- and mark-free). Guards `CleanAtk.MC7` (RECORD).
**THE SAME COPYING blew up the evaluator's arms**: unfolded, the assignment arm held 640 copies of `assignPlace` and 64 of
`eval` (384,056 nodes); every `let x ← if …`, `if c then act` and early `return` doubles what follows. THE REJOIN
TECHNIQUE (`Clean/EvalCore3.lean`): `simp only [ite_bind_rejoin, ite_bind_rejoin', ite_bind_rejoin_none, ite_bind_rejoin2,
ite_bind_rejoin3, ite_bind_rejoin4, ite_pure_rejoin]` after `simp only [Term.placeOperand?]` and BEFORE `pure_bind` (which
instantiates the copies differently): monad equations `(if c then a >>= f else b >>= f) = (if c then a else b) >>= f` and
its shapes; the arm became 6,315 nodes with one `eval`, walked in under a minute. Then `clean_walk! ih` (Walk.lean, a
flag): a rejoined `if` under a bind has an unknown postcondition, fixed by the branch the walk meets first (a callee's
field); where a branch is a bare `pure v` the postcondition becomes `True` instead of whatever hypothesis `assumption` met
(plain `clean_walk` unifies `?P v s` with any hypothesis: it once made a postcondition `typed = true`). A value that needs
a fact past such a join must get it from the first branch (`some <$> x`: `cleanInA_some_map`, local).
**Closed** (IH only, standard axioms): `.assign` (`ecArm_assign`, EvalCore3), `cong`, `symm`, `trans` (`ecArm_cong`,
`ecArm_symm`, `ecArm_trans`, EvalCore4). No falsity found. Callee facts ADDED TO THE HYPOTHESIS (roles.py; each to be
proved in that function's own step): `lentProofAssign` returns `some r` only at a clean pair (role `OptRet`; the arm returns
it at once); `fieldDeclType` returns a clean TYPE (TYPE_RESULT: its exits are placeType's and depFieldType's; expectTy reads
it as one); `callFn` under the erased flag returns a value holding no loan and no mark (role `ValClean×OptTyClean+erased`,
FEval's second clause: cong's two calls run erased since D169, so `f(a)`, `f(b)` are clean TYPES for mkEqM: the head case).
Read-only leaves the walk could not open now have `@[cleanA]` lemmas (`Clean/LeafKeeps.lean`, imported by the IH's
module: fieldIsLeaf, fieldIsProof, fuelLeft, readsHint, strongUpdate, declOf). Count unchanged: 38 of 120 (evalCore is one
step, closed at `evalCore_step`). TRAPS: in a closer, no `‹…›` and no nested `by` where the outer term can unify and the
inner fail: the error is LOGGED, not thrown, and escapes `try` as well as `first` (pf_close uses `apply … ; assumption`);
`refine` fails on unassigned implicit arguments (use `apply`); a `{ s with erasedDepth := … }` anchor (inside `withErased`)
hides `absTy`/`erasedDepth` from `omega` until `simp only at *` (pf_close, `erased_pos`).
**THE ERASED RUN'S CLAUSE (RULING-mc7-2, -3)**: `ECArm` and evalCore's field now carry FEval's second clause
(`0 < A.erasedDepth → r.1.anyAtom loanAtom = false`); re-closed: val (D156's [Val] test, kept by `cleanInA_ite_dep`;
`err_bind_eq` so the failing branch's tail is not walked), pi, fix (D167's tests), place (readPlace's and evalMatchInd's
clauses), assign, cong, symm, trans (`()`, `⋆`; lentProofAssign's result). Closers: `ec_erased` (EvalCore.lean),
`erased_pos` (the anchors' flags by `OnAnchorC.erased`; `{ s with erasedDepth := … }` anchors need `simp only at *`).
ATTACKED FIRST (scratchpad mc7/A1.lean, flag raised, hand-built clean states; `&p` and `.place` in eleven shapes): TRUE
on every probe, by D156's test at accessInside's exit. `&p`'s clause is OPEN, NAMED: `BorrowErased` (EvalCore2.lean;
`ecArm_borrow` assumes it, `ecArm_borrow2` is the two-clause arm): its value returns through the temporaries
(`pushTemp b; openWrite p; popTemp`) and nothing ties the popped value to the pushed one; a role on popTemp would be
FALSE (a clean state's temporary may hold a loan pushed outside the erased region). THE TEMPORARIES FAMILY (nine exits,
lines on main): evalCore `&p` 2825 and `let` 2910; evalCtor's arguments (popTemps 3398, 3426); joinDrop 4509, joinCont
4525, joinEnds 4563; observe 5011; checkTailAt 5196; convFnRun 2551. The orchestrator rules (a test at the pop, measured;
or a whole-checker fact keeping the temporaries' loan-freedom, relative to entry).
**ADDED TO THE HYPOTHESIS, each owed by its own step** (roles.py; the arm that needs each): `lentProofAssign` returns `some r`
only at a clean value and type, holding no loan and no mark (role OptRet: the assignment arm, which returns it);
`fieldDeclType` returns a clean TYPE (TYPE_RESULT: the assignment arm, expectTy reads it); `callFn` under the raised flag
returns no loan and no mark (cong's two calls); `readPlace` likewise (role ValClean+erased: the read of a place);
`evalMatchInd` likewise (the projection prefix of place, borrow and assignment); `evalCore` likewise (its own field).
**CLOSED ARMS (ECArm with the erased clause, IH only, standard axioms)**: `.val`, `.pi`, `.fix` (EvalCore.lean), `.place`
(EvalCore2), `.assign` (EvalCore3), `cong`, `symm`, `trans` (EvalCore4), `rewrite`, `rewriteR` (EvalCore5: the goal
rewritten is a clean TYPE by rewriteGoal's role, added to TYPE_RESULT, `RewriteGoalCleanG`'s statement). `&p`: the two
clauses (`ecArm_borrow2`) and the erased one assumed (`BorrowErased`). Tactic per arm: `unfold Ochr.evalCore; simp only
[Term.placeOperand?]; try simp only [rejoin lemmas]; try simp only [err_bind_eq, bind_assoc, pure_bind]; clean_walk! ih;
ec_close; pf_close; ec_erased` (pf_close is EvalCore4's).
**`J` IS NOT CLOSED** (attempted: EvalCore5, walk leaves 35 goals). What it needs: (1) jErased has no leaf lemma (it is in
lgen.drop: a Keep through `withLive (declOf …)`, as `cleanInA_declOf` in LeafKeeps); (2) FEval's FOUR-clause post at
`inStatement (eval …)`: the endpoints `av`, `bv` are clean TYPES for mkEqM by FEval's erased clause at the statement's
raised flag (a closer like `tyClean_of_erased` for four conjuncts); (3) joinDrop's and closeBlock's erased clauses
(roles; joinDrop's returns through a temporary: the family below); (4) THE REAL QUESTION, the typed path's two motive
calls `P(a)`, `P(b)` (`callFn` with the caller's flag, not raised): their results are used as TYPES (the hint of `t`,
`expectTy`, closeBlock's type, the arm's own `some Pb`), so the arm needs them loan-free. D169 read them as a motive's
calls whose body runs erased by its class (fnClass 1, `runBodyCore`'s `withErasedIf`), but the typed path does not check
that `P` is a motive, and callFn's class is read off the head VALUE's own type (`funType? fv`), not a parameter, so no
role of callFn states it. The untyped path computes the same `P(a)` through `jMotiveAt`, which runs it in a statement.
Not shown false. Routes: the class as a callee fact (callFn: "a head whose own codomain is a sort returns no loan"), or
the typed path's motive calls run as jMotiveAt's (CLAUDE.md's D169 standard: an arm building a type from calls raises
the flag itself): ask the orchestrator before either.
**THE TEMPORARIES FAMILY (RULING-mc7-3, -4)**: a value held in the temporaries (D115) and popped later has nothing in the
hypothesis tying it to what was pushed; a role on popTemp would be FALSE. Nine exits (lines on main c30c20eba): evalCore
`&p` 2825 and `let` 2910; evalCtor's arguments (popTemps 3398, 3426); joinDrop 4509, joinCont 4525, joinEnds 4563;
observe 5011; checkTailAt 5196; convFnRun 2551 (assignPlace 1635 pops a non-result). The checker test at the pop (A) was
MEASURED AND REFUSED (it fires nowhere on the suite; +0.23% Quicksort, +0.22% HashMapTests, +0.11% ArrayBench). THE
ROUTE: A THIRD WHOLE-CHECKER FACT in the shape of machineGrows/machineKeeps, two halves: (H) THE STACK: every function
leaves, in every frame present at entry, the number of temporaries its role says (unchanged for most; stated for the call
family); (L) THE CONTENT: a temporary present at entry with no loan and no mark holds none at exit where it remains.
Reading for (L): the leaves that write into a temporary all keep it: `setAt` at a temporary from endBorrow (the ended
borrow taken out), unknownLent (a borrow's content replaced by a fresh unknown), closeCall (`⊥` into the argument
temporaries); mapState over every position: substV (a loan-free refinement, or a fill only where `loan_l` already is),
renormV (re-runs under D163's test), lendV (acts only on a value already holding `loan_l`, `lent_l` or `borrow_l`; a
`borrow_l` is relabelled, not made a loan); pushTempAt pushes on a non-top frame; takeCallTemps removes. Generated work.
Reading for (H): machineKeeps proves only the tables' shape (TabOk: the counter of unknowns and its readings), NOTHING of
frames or temporaries: no base. The call consumes its caller's head and argument temporaries (takeCallTemps in
runBodyCore, closeCall, endBorrowArgs: n+1 off frame f0, not always the top), pushTempAt adds to a non-top frame, frames
are pushed and popped around bodies. Hand roles for about six: evalCall → callFn → runBodyCore / closeCall /
endBorrowArgs, the arms that push a call's temporaries before callFn (cong, J), observe's and evalCtor's popTemps; one
uniform generated role ("unchanged") for the rest. THE ROW (Sweep.lean, testRun; report first, keys EH0/EL0 for an
evaluation, TH0/TL0 for a tail check; helpers tempsCountViols, tempsLoanViols): (H0) every frame present at entry keeps
its number of temporaries; (L0) a loan-free temporary present at entry stays loan-free. Its numbers: the orchestrator's
(whole check of 487cad77d). From the third fact each push…pop exit gets "the popped value is the pushed one under
loan-free-preserving rewrites"; `BorrowErased` and its siblings (`let`, the constructor's arguments, the joins) are
named stand-ins under it.
**ADDED TO THE HYPOTHESIS (complete list)**: lentProofAssign OptRet (assign); fieldDeclType TyClean (assign); callFn
erased (cong); readPlace erased (place); evalMatchInd erased (the projection prefix: place, `&p`, assign); evalCore
erased (its own field); rewriteGoal TyClean (rewrite). Each owed by its own step.
**THE ROW'S NUMBERS (whole check of 487cad77d, EXIT 0, "no violation at a gated run")**: EH0 (evaluations: every entry
frame's count of temporaries kept) 0 of 1,327,924; EL0 (evaluations: loan- and mark-freedom kept) 0 of 1,327,924; TL0
(tail checks, the same) 0 of 12,610; TH0 (tail checks: count kept) 8,077 of 12,610, every example "frame 1 gone" (in
the row, `tempsCountViols` says "frame f gone" when the exit has no frame f): NOT a falsity but the tail check's ROLE: its
exit is the leaf where its continuation runs, after the body's frame was popped; the role to state for a tail check is
"the frames below the body's are kept, the body's own frame may be gone". Excluded modes: ~EH0, ~EL0 0 of 197,451. So
the uniform role for an evaluation ((H) "unchanged", (L)) is what the suite shows.
**J (RULING-mc7-6: route (b))**: the typed path's two push-push-callFn groups (the motive at `a`, at `b`) go under
`withErased do` (D169's standard; tried on main by the orchestrator: every verdict and reason identical), queued as
D170. Until it is merged the proof carries J's two motive calls as ONE named stand-in, `JMotiveCallsErased` ("J's two
motive calls return values holding no loan and no mark", to be proved by unfolding at D170, as CheckDefRecordsClean was
at D169); route (a) (the class as a role) is NOT taken: the class is read off the head value, not a parameter.
**NEXT (the successor's)**: FIRST THE THIRD FACT (its statement from the row: (H) per role, an evaluation's count
unchanged, a tail check's frames below the body's kept, the call family's consumption stated by hand; (L) loan-freedom of
entry temporaries; then its generated induction, leaves as read above); THEN the call, `.call` → evalCall → callFn, its deferred hint FIRST from a
hand-built state (the deferred call's arguments' family: a sealed hint carrying argument values; expect a restatement to
clean VALUES, measured on a side branch), then its consumption of the caller's temporaries (the heart of (H)); then `J`
(above); the matches (joinDrop, joinEnds: the family); the constants (`.const`: GDefClean gives the value loan-free);
the rest (letIn: the family; seq, succ, eq, ref, id, tind, ctor, prims, ascribe); `evalCore_step` by cases over the
arm lemmas (plug into cgen's HAND); the third fact's generated induction.

### mc8 (2026-12-08): the third whole-checker fact, the temporaries (`Temps/`; branch `spine-mc8`; RULING-mc8-1, -2)

**THE STATEMENT** (`Temps/Defs.lean`). `prof s` lists each frame's number of temporaries. The anchor `(s₀, F, P)`:
`Anc s₀ F P s := prof s = P ∧ PLe F P ∧ RelBelow F s₀ s ∧ RefsLF s` (the floor `F` within the profile; below the floor
every temporary of `s₀` is at `s`, same frame and index, rewritten only by `TStep`s; the refinements' records hold no
loan). `TIn s₀ F P F' P' x`: every successful run from the anchor `(s₀,F,P)` ends at `(s₀,F',P')`. Uniform role:
`∀ s₀ F P, TIn s₀ F P F P x`; its relational form `TempsKept s s'` (corollary (ii), `TKeeps.kept_runs`, needs `RefsLF s`).
`TStep` (RULING-mc8-2: the content half IN THE RELATIONAL FORM, one NAMED constructor per rewrite, with its
parameters, so that the other lane can case on them): `subst nf x r` (a run of substV; side condition: the target is a
loan or r is loan-free), `lend nf op`, `renorm nf`, `remainder l` (takeBorrow's remainder), `content nf l T σ`
(setBorrowContent with a run of absOf). `TSteps` its closure. WHAT IT GIVES THE OTHER LANE AND WHAT NOT: the
POSITIONAL half outright (across a later sub-run the waiting values are still there, same frames, same indices) and
the SHAPE of what may have happened to each (only these rewrites); NOT the meaning: the rewrites' parameters are
existential ("which refinement" is the model's assignment's business, the other lane's own, its general statement
carrying the waiting values' meanings sub-run by sub-run). The loan-free half is a COROLLARY (to write: one value-level
lemma per constructor; substV needs r loan-free, which the side condition carries).
**WHO WRITES A TEMPORARY'S POSITION** (reading, then the proof): `setAt` at a temporary in endBorrow (remainder),
takeArgBorrow (remainder: a FOURTH site, found by the port), unknownLent (content), closeCall (⊥ into its own argument
temporaries, ABOVE the floor: excluded by `tin_callArgPos_bind`); `mapState` (substEnv, lendEnv, renormAll); whole-Ω
restores (restoreKeep, exitWorld, popBody's start, checkFix's restore) put back a saved Ω (no rewrite). setPlace and
observe's setAt write bindings (a place's position is a binding: `retK_varPos`). An access that would end a waiting
temporary's borrow is REJECTED by the checker's [Access] test ("ends a borrow that a value in flight holds", attacked in
scratchpad mc8/H1.lean): the reason the content half need not exclude that case.
**THE ROLES** (generated into `Temps/IH.lean` by `Temps/gen/genih.py` from Keeps/IH): uniform for all but: callFn,
closeCall, endBorrowArgs: subTop (n+1); runBody(Core): subTop (ws.size+1); assignPlace: subTop 1 (the value assigned, the
caller's top temporary: a role the first statement missed, found by the generated walk); popFrame: dropLast; popBody:
dropLast, from `start`'s Ω when given, which must be at the SAME anchor (`AncEnv`: the body between ran uniformly);
checkTail, checkTailAt: NO field (their continuation pops the body's frame, TH0's "frame gone"; their one caller checkFix
restores the whole state); substEnv: side condition `(∃ l, x = .loan l) ∨ r loan-free`. Attacks on every hand role from
hand-built clean states: all HOLD (scratchpad mc8/H1.lean; report mc8.md).
**THE ONE STAND-IN** `RefineLoanFree` (Hand.lean): a successful run of `refine σ r` has r loan-free, in the checker's
terms; RULING-mc8-1: the checker's test in `refine` (D156's principle for the record `refs`), being measured by the
orchestrator; a theorem by unfolding when it lands. Why needed: ctorRefinement's params are read off a stored type.
**THE PROOF**: Core (profile algebra: bumpTop/subTop/subAt cancellations; Anc.of_eqs/clear/of_env/of_eqs'/push_ref;
combinators with pre/post anchors; TFrom for restores; privately/inStatement uniform WHATEVER they run), Tactic
(`tin_go ih`: keeps_go's walk; closers closeAnc (backtracking over the Anc hypotheses), ple_close, prof_close, the
side condition, TSteps (a write above the floor: omega), AncEnv; `TIn.post_eq` fallback for a profile-moving callee in
tail position; `tin_go! ih`: at a read of the state try the TFrom walk to its restore (checkFix); `tin_go ih with l…`:
lemmas tried first (counting loops, tin_pure_bind)), Moves (the moving leaves, mapState, getAt of a temporary), the
leaves ported from Keeps/ (`scratchpad/mc8/port.py`), Refs (recordedNeutral's value loan-free from RefsLF; TInR, the
anchored return), the steps and base generated by `Temps/gen/temps.py` (all close but the hand list
`Temps/gen/hand.txt`), Hand.lean: refine, checkFix, endBorrow, unknownLent, popBody (+ the lemmas callArgPos,
callTemps, start, setAt, absOf), HC_*.lean: runBody, closeCall, runBodyCore CLOSED by the walk with those lemmas;
callFn, evalCall, evalCtor OPEN (RULING-mc8-4: two fixes, then hand over). callFn: at 64M heartbeats the walk gets
through and leaves only the role's side condition at its exits (`PLe F (subTop ((fv, ws).snd.size + 1) P)`, and the
same under `subTop 1 ∘ bumpTop 1`): fixed by a `ple_close` alternative `simp only [subTop_bumpTop, subTop_succ_bumpTop,
*]` (callTemps' `ws.size = n` and the role's `PLe F (subTop (n+1) P)` in context); its rebuild ran at hand-over
(scratchpad mc8/HC_callFn2.log). evalCall, evalCtor (`HC_*.lean`, `tin_go ih with tin_forIn_list_bump'
tin_mapM_array_size_bind`): built, with leftover goals of NEW shapes: (1) `bumpTop 1 Q = Q`: the counting-loop lemma,
tried first, hijacks the functions' OTHER (uniform) loops (no backtracking in the walk): give the walk a loop lemma
with the per-iteration move as a unified function (`mv`, `id` for a uniform body, iterate `mv` over the length) or
apply the counting lemma only at the push loop by hand; (2) `P = subTop as.length (bumpTop (min as.length fields.length)
P)` (evalCtor) and `subTop (as.length + 1) (bumpTop (1 + as.length) P) = …` (evalCall): the loop's length against the
count taken: the arity test (`fields.length != as.length` → err) and mapM's size (`argDecls.size = as.length`) must reach
the closer (`List.length_zipIdx`, `List.length_zip`, `Nat.min_self`), and `simp_all`'s `bumpTop_bumpTop` merges
`1 + n` against `n + 1` (state the cancellation for both orders).
**TRAPS**: (1) `‹…›` in a closer alternative: its failure is LOGGED, not thrown, escaping `first` (mc7's trap again):
use apply/assumption with helper lemmas taking the equations explicitly. (2) `intro` followed by a newline `|` parses as
`intro | pat => …`: write `(intro)`. (3) Lean's do duplicates the tail into both branches of `if c then …` and pushes a
`let x ← if b then pure (some (← get).env) else pure none` continuation into the branches: values reach the
continuation only through `pure a >>= k`, which `tin_bind` forgets: `tin_pure_bind` keeps them but, registered
globally, made callFn's walk time out (term growth): give it with `with` where needed. (4) an `err` in a bind's first
place leaves the middle anchor unassigned: the err/exhausted/throw/stuck BIND lemmas. (5) Names F/P collide with
function parameters (callDecl's F, jErased's P): the ported leaves use F₀ P₀. (6) `prof_simp` must not merge bumps
(simprocs fold 1+1 to 2): cancellations only (subTop_bumpTop, subTop_succ_bumpTop). (7) every build of a step file with
a big function can exceed the tool's 600 s: one theorem per file (HC_*), nohup for callFn.
**NEXT**: callFn, evalCall, evalCtor (above); Temps/All.lean (machineTemps from RefineLoanFree, as Keeps/All.lean:
`retK_joinCont`'s analogue for joinContRet); the loan-free corollary (value lemmas per TStep constructor: substV/substT
by fuel induction with nfSealed's D163 test, mkEqM, lendV, renormV, absOf, takeBorrow/setBorrowContent); then
`BorrowErased` and its siblings as theorems (corollary (i)); merge origin/spine when told.

### mc9 (2026-12-08): the third whole-checker fact PROVED; corollary (i); `BorrowErased` a theorem; the records loan-free in "clean" (branch `spine-mc9`; RULING-mc9-1 to -6)

**INTEGRATION** (D170, D171 from main; spine twice): `RefineLoanFree` is the theorem `refineLoanFree` (Temps/Hand.lean,
D171's test). `JMotiveCallsErased` never existed in Lean: with D170 the J arm's two motive calls run under `withErased`,
so `callFn`'s erased clause (already in the hypothesis, as for cong) gives them WHEN THE J ARM IS DONE. Outside this
lane the merge forced `Steps/SplitAsm.lean` (refine's test dismissed by `split at h` + `runs_err_false`).
**THE THIRD FACT, PROVED**: `machineTemps : MachineTempsAll` (Temps/All.lean, generated by `Temps/gen/all.py` from
IH's field order), nothing assumed, IMPORTED FROM THE ROOT (a proved fact outside the default target rots: Zero.lean's
popBody base had gone stale since mc8). The lead lane's interface (accepted, RULING-mc9-3): Temps/Kept.lean,
`MachineTempsAll` as ONE named hypothesis, `KeepsTemps x := ∀ s b a s', RefsLF s → Runs x s b a s' → TempsKept s s' ∧
RefsLF s'`, `keepsTemps_eval/_evalAt/_evalCore`. The last steps: evalCall, evalCtor by `tin_forIn_list_mv` (ANY list
loop, its per-iteration profile move `mv` unified from the body: the counting lemma no longer hijacks uniform loops),
`tin_atLoc_gen` (atLoc at any anchors), `tin_ite_dep` (an if whose branches see the condition: evalCtor's arity test),
the closer `len_close` (Temps/Loops.lean); evalCore's Temps step needs 16M heartbeats after D170 (`HB_OVER` in
temps.py); HC_callFn 2064 s, peak RSS 8.9 GB (not split; it still holds an inert `all_goals (trace_state; sorry)` line
that no goal reaches: drop it the next time the module must rebuild anyway).
**THE WITNESSES (RULING-mc9-4 (a))**: `TStep.subst` and `TStep.renorm` carry `RetLF` (a run from a state whose records
hold no loan and no mark): both reach `canonNeutral`'s `expandRefs` (renormV directly, substV through nfSealed's stuck
branch). mapState's lemma takes `RetKR`; the walk closes `RetKR` goals (Tactic.lean). THE ENUMERATION of state-readers in
the value-level rewrites: exactly two whose output enters a rewritten value: `expandRefs` (covered by the anchor) and
mkEqM's [Eq-inj] field types (`fieldTypesOf` → `fieldTele` → `evalType`: the DOOR, (b)).
**COROLLARY (i)** (Temps/LoanFree.lean): `KeepsTemps.lf` (a temporary with no loan and no mark keeps none across a
uniform run), from `TStep.lf`/`TSteps.lf`: `lf_lend`, `lf_takeBorrow`, `lf_setBorrowContent`, `retK_absOf_lf`
(state-free), `lf_subst`, `lf_renorm` (fuel inductions by the `lfr_step` walk, the callees' roles carrying RefsLF),
`lf_nfSealed` (D163's test; the stuck branch from the records restoreKeep puts back), `lf_canonNeutral`.
`push_run_pop_lf`: the value popped after `pushTemp v; x; popTemp` (x uniform) is the pushed value rewritten.
**THE ONE NAMED STAND-IN, `MkEqMLoanFree`** (Temps/LoanFree.lean; RULING-mc9-4 (b)): `∀ nf A a b, RetK (mkEqM nf A a b)
LF`. FALSE OF TODAY'S CHECKER: from the empty state `mkEqM nf Nat loan_1 loan_2` returns `Eq(Nat, loan_1, loan_2)`
(scratchpad mc9/P1.lean); at loan-free arguments only from a state whose inductive declaration's field type evaluates to
a type holding a loan ([Eq-inj]'s untested field types), which no checked program reaches. It becomes a theorem by fuel
induction (vFalse, vTrue, the recursive calls, andList of tested equations, the tested `.tEq`: every return path) when
D173 (D156's loan-or-mark test at mkEqM's final `.tEq A a b`, measured by the orchestrator: no verdict or reason
changed, +0.008% to +0.035%) is merged from main. THE THEOREMS THAT CARRY IT AS A HYPOTHESIS: `TStep.lf`, `TSteps.lf`,
`KeepsTemps.lf`, `lf_subst`, `lf_renorm`, `push_run_pop_lf` (Temps/LoanFree.lean); `cleanInA_push_run_pop`,
`cleanInA_push_openWrite_pop`, `borrowErased`, `ecArm_borrow_of` (Clean/Erased.lean). Nothing else.
**THE RECORDS IN "CLEAN"** (RULING-mc9-3, -6): StClean's refs clause gains `r.hasLoanOrMark = false` (measured on a side
branch: 2 mechanical, 1 real: refine_step reads D171's test); every writer of `refs` tested or a restore (refine;
checkDef's reset; restoreKeep, restoreNames, exitWorld; the stuck block's arm-end `set e`); the generalisations write
`neutrals`, not `refs`. The conjunct implies TyClean's loan half (left in place, docstring says so).
**`BorrowErased` A THEOREM**: `borrowErased` (Clean/Erased.lean): the walk with `cleanInA_push_openWrite_pop` as a local
`cleanA` lemma (tried first at the push…pop bind), closers ec_close, ec_erased, `erased_of_imp`. The borrow's own
loan-freedom: ADDED TO THE HYPOTHESIS, `borrowPlace` ValClean+erased (roles.py; owed by borrowPlace's own step:
D156's test at `accessInside`'s exit, `accessInside_exit` in Steps/MovedPlace.lean, and clean for the recorded types).
THE SIBLINGS (the other exits returning a value through the temporaries, mc7's list): `let` (2910), joinDrop, joinCont,
joinEnds, observe, checkTailAt, convFnRun: single push…pop around a uniform run: `cleanInA_push_run_pop` when each arm
is done (its run's TKeeps from machineTemps). evalCtor's arguments (`popTemps n` after n pushes interleaved with
evaluations) needs a multi-push form (push_run_pop_lf's argument at each pushed index: RelBelow covers every index
below the floor at once).
**COUNT** (`sh Clean/gen/run.sh`, after this section's changes): 38 of 120 close (82 stuck), unchanged.
**THE DEFERRED HINT, ATTACKED** (RULING-mc9-7; scratchpad mc9/H2.lean, hand-built clean states, `fails s = []`):
runBodyCore hands an untyped body whose tail reads a hint `hintLater piTy ws` (D124: `.sealed (⋄hint piTy ws)`, the
argument VALUES embedded), whenever no argument is a borrow; StClean asks only ValClean of the temporaries, so an
argument may hold a dead loan or mark, and the hint is then NOT a clean TYPE: eval's field (`OptTyClean hint`) does not
apply at runBodyCore. The checker never lets that loan into a type: every reader FORCES the hint (`forceHint` →
`declCallType` → `evalType`, erased: D156's [Access] test errs on the dead loan; attack `F(S(loan_7))` with
`F (n) : Box(n) := MkBox(0)`, `want := false`: INTERNAL [Access]) or hands it unforced only as a tail match's `expected`
to `closeBlock`, whose D167 test on the block's function (`.val B` in its code) rejects it. Controls (`F(S 0)`,
`G(S 0, σ0)`, `F2(dead)`) run; `G(dead, σ0)` closes off at the call (the loan inside the sealed call: a value). VERDICT:
NOT false of the checker; THE FIELD MUST BE RESTATED to clean VALUES: eval's (evalAt's, evalCore's) hint and the
matches' `expected` (evalMatch, evalMatchInd, evalMatchByType, splitThenClose, splitArmsThenClose, closeBlock) take
`HintClean n h := OptTyClean n h ∨ ∃ P ws, h = some (hintLater P ws) ∧ TyClean n P ∧ ∀ w ∈ ws, ValClean n w`;
`forceHint` turns HintClean into OptTyClean (declCallType's role at clean values); closeBlock gets TyClean B from its
D167 test. NOT YET MEASURED (mechanical: Or.inl at every caller passing a TyClean hint; real: forceHint's role, the arms
that force (.val, rewrite: ecArm_val, ecArm_rewrite), closeBlock's (open) step). A by-product: an INTERNAL [Access]
error is reachable from a clean state whose argument holds a dead loan (a completeness question for the checker lane,
not the proof's).
**THE CALL CONSUMES THE CALLER'S TEMPORARIES** (what the arm's proof leans on next): evalCall pushes the head and the
`n` arguments (bumpTop (n+1)); `callFn`'s role (Temps/IH.lean, hand roles) is `subTop (n+1)` with the side condition
`PLe F (subTop (n+1) P)` (the floor below the call's temporaries); inside, `runBodyCore`'s `takeCallTemps f0 n` takes
them off the caller's frame as the callee's frame binds them, `closeCall` (a stuck body or a neutral head) puts `⊥`
into its own argument temporaries above the floor then pops them, `endBorrowArgs` (a proof call, cls 2) pops them:
each `subTop (n+1)`. Anything the caller held BELOW them is untouched (TempsKept below the floor; KeepsTemps.lf).
**THE HINTCLEAN RESTATEMENT, MEASURED** (RULING-mc9-8; branch `mc9-hintclean`, commit 0356a7504, pushed; its worktree
removed): `HintClean` (CleanDefs: a clean TYPE, or `some (hintLater P ws)` with `P` a clean TYPE and `ws` clean
VALUES; `.of_optTyClean`, `.none`, `.ite`, `.mono`) at eval's / evalAt's / evalCore's hint (MachineClean.eval, FEval,
EvalField, EvalErasedFree, ECArm, ECArm2, BorrowErased), the matches' `expected` down to closeBlock (roles.py, 9 IH
positions), forceHint's input, and `EvalClean.hintC` (ONE predicate for both lanes); not `given`. Whole default target
green (842 jobs) with ONE marked measurement `sorry`. MACHINE LANE: 0 real; mechanical: EvalType (2), Neutral (1),
Loops (1), D167 (1) (`HintClean.none` for a run at no hint) and six closer alternatives in Clean/Tactic's `clean_go`
(which carried ecArm_val, ecArm_rewrite and every closed generated step). LEAD LANE: mechanical in MasterTail, MasterLet,
MasterSeq, MasterUntyped, MasterSucc, MasterCtor, MasterAssign, MasterMatchOneStep, MasterMatchSevStep,
ProofMatchDerive, CallRanSim, TopOne, TopTtHlinks (EvalClean built from an OptTyClean proof or none); REAL (1): TopConst
(the definition's body run at hint = given = some goal read the GIVEN's clean TYPE off `EvalClean.hintC`; it must come
from the goal's own source: checkDef's evalType of the declared type, or the state's goal clause). Not compile errors
but the lead lane's map: `CallRanSim.CallEntry.hintClean : OptTyClean` (the body's hint at a call) is FALSE at a clean
state whose argument holds a dead loan (its docstring's "clean values that are no borrows" is not loan-free): it becomes
`HintClean` where the call's entry is proved; `hintM` already reads a deferred hint (`deferredHint?` → the codomain's
meaning at the arguments). No use site needed more of a deferred hint than clean values. forceHint's own step (open)
needs declCallType's role at clean values.
**NEXT (the successor's)**: FIRST, adopt or not the HintClean restatement on the orchestrator's ruling (merge
`mc9-hintclean`, then TopConst's real re-proof, its marked `sorry` removed); THEN the call's arm (`.call` → evalCall →
callFn), leaning on the third fact's hand roles for the temporaries (the paragraph above); then J, the matches, the
constants, the rest, `evalCore_step`. Then J (mc7's three mechanical gaps; its
motive calls now under withErased), the matches, the constants, the rest, `evalCore_step` by cases over the arm lemmas.

### mc10 (2026-12-08): main's D172/D173 merged; `MkEqMLoanFree` a THEOREM (branch `spine-mc10`)

**THE MERGE** (main 47f0deca3 into spine 3bff06918; no textual conflict). The generated whole-checker inductions (grows,
keeps, temps) closed every new branch UNREGENERATED (no new function in the mutual block: `borrowDisagrees`,
`hiddenBorrowWhy` sit before it; IH fields unchanged). Forced, by file:
- `Steps/Machine/MachineLeaves.lean`: `keep_borrowDisagrees` (new leaf); `keep_readingAgrees` BY HAND: D172's fifth test
  made `keep_go` time out (it zeta-copies each `do` join point into every branch before it, and the copies doubled). The
  fix, reusable for any test-heavy leaf: `extract_lets` lifts ALL the join points to local definitions at once; prove
  `∀ c, Keep (jp c)` for each innermost-first (`simp only [jp]` then the small walk `keep_jp_walk`, which closes a
  join point's use by `apply_assumption`), `clear_value` it, then walk the body. Under 2 s.
- `Conv/RefineEq.lean` (lead lane): the checker's shared matcher for `v matches .tRef _` is now `borrowDisagrees.match_1`
  (`refTy.match_1` is gone: the first definition with that pattern names it); `mkEqOK_step`'s generalised last line gains
  D173's test (its message `msg2`, one more `split at h1` in `fin`).
- In this lane: `Clean/Subst.lean` (`retK_mkEqM` re-walked: each `if` by a dependent-if step `retK_ite_dep` whose exit
  sees the condition, the final exit closed by `eqOk_tEq_of ‹_›`, NO text-matched generalisation), `Clean/MkEq.lean`
  (`mkEqM_step`'s generalised last line gains D173's test), `Clean/Attack.lean` (`CleanAtk.MC6`'s `stG` guard RECORDED:
  `Eq(Nat, S(loan_1), σ0)` before D173, INTERNAL `[Eq]` since).
Default target green: EXIT 0, 132 `sorry`, `expectedTotal` 6754.
**`MkEqMLoanFree` A THEOREM**: `mkEqMLoanFree` (Temps/LoanFree.lean), fuel induction over every return path (`vFalse`,
`vTrue`, the recursive call at `S`, `andList` of the recursive calls, D173's tested `.tEq`; `lf_mkAnd`, `lf_andList`,
`lf_tEq_of`). The hypothesis is GONE from `lf_subst`, `lf_renorm`, `TStep.lf`, `TSteps.lf`, `KeepsTemps.lf`,
`push_run_pop_lf`, `cleanInA_push_run_pop`, `cleanInA_push_openWrite_pop`, `borrowErased`, `ecArm_borrow_of`. All on
the standard axioms; nothing outside this lane used it.

**THE LINE MOVED, merged** (RULING-mc10-1): origin/spine c09b60953 (lead87's landing) merged (682313c1e; no overlap);
the whole check on it passed (sweep EXIT 0; the map 8.3% proved, 18.4% cleanly derived).
**`forceHint`'s step** (3228bbec6, Clean/Hint.lean, registered in cgen.py's HAND table; IH imports Clean.Hint): HintClean
in, a clean TYPE out, from declCallType's role at the clean values the deferred hint embeds. Count 39 of 120.
**main's D174 merged** (aceed361b, main f81ed0543: `nfSealed`'s start state also clears the reading modes and the
one-shots): it forced NOTHING (the four inductions closed nfSealed's step unregenerated; no guard moved).
**`RerunMode.lean`** (this lane, root-imported): `rerunStart s` (D174's start record), `rerunMode` (its modes: what
`EvalAt` asks at entry, by `rfl`), `runs_catchStuck_inv`, and `runs_nfSealed_rerun` (a run of `nfSealed (n+1) t` on a
text with no hole runs its `catchStuck` block from `rerunStart s`; a value it returns came from a run of
`eval n false t` from `rerunStart s`). The lead lane's `RerunModeG` (on `spine-lead87-temps`) is stated about the CALLER's
state, which D174 leaves free: restated about `rerunStart st` it is `rerunMode`.
**A REUSABLE TECHNIQUE FOR THE NEXT MERGE THAT ADDS A TEST** (RULING-mc10-1): when a walk (`keep_go`, `clean_walk`, …)
times out after a checker test is added, the cause is Lean's `do` join points being zeta-copied into every branch
before them (each test doubles what follows). `extract_lets` lifts ALL the join points to local definitions at once;
prove the walk's fact for each, innermost first (`simp only [jp]` / `simp (config := {zeta := false}) only [jp]`, then
the walk), `clear_value` it, then walk the body with the facts as hypotheses (`apply_assumption`). `keep_readingAgrees`
(MachineLeaves.lean) is the template; evalCall's clean step (job 1) walks in 43 s this way where `clean_walk` alone
timed out.
**FINDING (job 1, reported to the orchestrator)**: the [Rec] stack's function is not in "clean". `recHead` (D162)
returns `ctx.fn` from `recStack` as a call's head; StClean (CleanDefs) says nothing of `recStack` (the Bool mirror
`CleanAttack.fails` does: `valC n r.fn`). Probe (scratchpad mc10/recprobe.lean): from a state StClean holds of
(`fails` = ["recStack"] only), `x()` with `x`'s binding marked for [Rec] (mark 0) and `recStack = [{fn :=
fix g : Nat := σ7, uid := 0}]`, absTy empty, evaluates untyped to `⌈(fix g : Nat := σ7)()⌉`: not a clean value.
Smallest repair: the mirror's clause in StClean (`∀ r ∈ recStack, ValClean n r.fn`), owed by checkFix's push (the
function under check) and kept by the restores (fn unchanged). The other fields the mirror checks and StClean does
not: `tempTys` (never read by the checker), `callTyLater` (overwritten by evalAt before any read), `convStack` (a
membership test only): no door.

**FOR THE LEAD LANE (RULING-mc10-4: passed on by the orchestrator; with the file names)**: (1) `RerunModeG`
(`Ochr/Meaning/Steps/UnderCheck.lean` on `origin/spine-lead87-temps`) is stated about the CALLER's state `st` of
`nfSealed`, which D174 leaves free: it stays FALSE; restated about the eval run's start state it is
`Steps/Machine/RerunMode.lean`'s `rerunMode (st)`, the run from `runs_nfSealed_rerun`. (2) `nestedRun_sim`
(`Steps/Call.lean`) and `nestedStart` (`Steps/CallAsm.lean`) still write the pre-D174 start record
`{ st with env := #[{}], obsFrame := none, depth := st.depth + 1 }`: when they are connected to `nfSealed`, they take
D174's record, `rerunStart st`.
**THE [Rec] STACK IN "CLEAN", ADOPTED** (RULING-mc10-4; side branch `mc10-recstack` a5d9b0962, measured: 3 REAL, 4
MECHANICAL over the whole default target): StClean's last conjunct `∀ r ∈ recStack, ValClean n r.fn ∧ entries < n`;
real: `StClean.of_merge` (+ e₉, the exit's entries are the saved state's up to `cands`; `cleanAt_restoreKeep` supplies
it), `sealedTypeQ_step` (D135's tests-off map, Clean/D167.lean), `stClean_st0R` (Steps/TopRLinks.lean, lead lane);
mechanical: `OnAnchorC.of_eqs` (+ `s'.recStack = s.recStack`, one more `rfl` at its callers), `stClean_M`
(Regress/JoinSites.lean), TopOne's start state (Steps/TopOne.lean). The writers and their keepers: checkFix's push
(Machine.lean:5485: OWED by checkFix's step), recCheck's filter (:779, `cands` only; leaf not written), sealedType?'s
map (:2102, proved), restoreKeep/exitWorld (`keepCands`, restoreKeep proved; exitWorld's leaf not written),
checkDef's reset (Check.lean:201). THE MIRRORS NOW LIST STClean's FIELDS: `CleanAttack.fails` drops `temp.ty`,
`callTyLater`, `convStack` (each with why it reaches no value); the sweep's `stCleanViols` gains "a [Rec] entry".
**THE CALL: `evalCall`'s STEP CLOSED** (Clean/Call.lean `evalCall_step`, registered in cgen's HAND table; every
generated Step file now imports Clean.Call): the role gains callFn's erased clause (roles.py `('evalCall', '→')`) and a
hypothesis on `given` (`GivenCod`: `∀ B, givenCod given = some B → ValClean n B`, Clean/Hint.lean's `givenCod`, the
checker's `resTy` expression; OWED by closeBlock's step, its only caller with a `given`: its D167-tested `B`). The proof:
`extract_lets` lifts the join points (the result reading `jpR`, the head-in-place `jpU`); each walked once by explicit
`cleanInA_bind` steps (the walk alone left ~10 goals, then timed out); the arguments' loop by
`cleanInA_forIn_list_inv` (invariant: the values evaluated so far are clean; membership from `List.fst_mem_of_mem_zipIdx`);
`callFn` at the end via `cleanInA_atLoc`. New leaves (Clean/Hint.lean, `@[cleanA]`): argTakesHint, callRecUid,
noteEnders, enderLoc, the declared readings' mapM, wanted, topIdx, callTemps, atLoc, stmtArgIf (on its copy or in
place), and `cleanInA_recHead` (D162; from the [Rec] clause). **THE ARM**: `ecArm_call` (Clean/EvalCore6.lean): the
standard arm tactic plus `termClean_call_args`. Twelve arms of evalCore closed (329d6712f's message says thirteen: a
miscount). Count: 40 of 120 (forceHint,
evalCall by hand; the stuck steps not re-run).

**`callFn`'s OWN STEP: ATTEMPTED, NOT CLOSED (no falsity found)** (RULING-mc10-5). The partial proof is
`scratchpad/mc10/callFn_partial.lean` (the session's scratchpad; copy it before it is cleaned). What is in Lean:
- ROLES (roles.py, IH regenerated): `runBody`'s and `closeCall`'s results gain the erased clause (callFn returns their
  values; owed by runBody's step through runBodyCore's, and by closeCall's: [Close]'s C8, its inputs asserted
  loan-free and whole).
- LEAVES (Clean/Call.lean): `cleanInA_callTemps_vals` (the head and arguments read off the frame are clean values of a
  clean state), `keep_kindOf'`, `keep_declKind'`, `cleanInA_declKind`.
- THE PARTIAL PROOF'S METHOD (as evalCall's): `extract_lets` at each level, a fact `∀ args C, C.erasedDepth =
  S₀.erasedDepth → (size ≥ the level's) → … → CleanInA C (jp args) Q` per join point, explicit `cleanInA_bind` steps.
  DONE in the partial file: the proof exit (`fv == ⋆`: funType, callType/declCallType, the jp `jpB`: endBorrowArgs,
  setFlags, `(⋆, B)`), the [Call] ⊥ test, `funType`, the `later` deferral and the B computation (`jpL`), the B jp
  (`jpB2`: setLater, the typed run's trace and `recCheck`), funType?, declKind, the class's match (`jpC`).
  TRAP: `extract_lets` lifts EVERY let that no binder captures, in an order you must read off (`extract_lets` with no
  names, then `trace_state`, read the `name✝ : T :=` lines, then name them all in that order): at the class point it
  lifts `kind'`, `lent`, the class jp, not the jp you expect.
- WHAT IS LEFT (the class jp's body): `wholeBorrowArgs` (leaf to write, a read), the `cls == 2` exit (as the proof
  exit), `lent`, `freshLoan` (in lgen.drop: leaf to write; it advances `nextLoan`: TablesGrow), `fire`, the `lendEnv` loop
  over `lent` (`cleanInA_lendEnv` exists), `callTemps` again (`cleanInA_callTemps_vals`), `underCheck` (a read of the
  [Rec] stack: leaf to write), `closeCall` (role, with its new erased clause) or `fixOf` (leaf to write: its `cs`, `t`,
  `rd` clean from `fv`'s ValClean or the global's GDefClean) + `catchStuck (runBody …)` (`cleanInA_catchStuck`, role
  with the erased clause), the lend through the temporaries `pushTemp r; lendEnv (.into k g | .ended g []); popTemp`
  (`cleanInA_push_run_pop`, Clean/Erased.lean: needs `machineTemps` as `hT`: import Temps.All into Clean.Call, or take
  `hT` as an argument registered in cgen's HAND body), `setFlags`, `setLater`, `etaUnit res r` (ValClean and loan-free
  of `.unit` or `r`). AND `recCheck`'s leaf `cleanInA_recCheck` (in the partial file as a `sorry`): it `set`s the state
  read at its start with `recStack := frames`, where the loop keeps each entry's `fn` and `entries` (only `cands`
  filtered): StClean's [Rec] clause by that invariant (the loop body is a Keep: `filterM` over `expandRefs`,
  `keep_expandRefs`, MachineLeaves.lean).
- callFn's step then registers like evalCall's (cgen HAND `'callFn': (None, 'callFn_step ih')`, closed.txt).
**THE SUCCESSOR'S FIRST JOB AFTER callFn: THE SEVEN SINGLE PUSH…POP EXITS AND THE CONSTRUCTOR** (each an arm or step that
returns a value through the temporaries): the `let` (Machine.lean ~2910), `joinDrop`, `joinCont`, `joinEnds`,
`observe`, `checkTailAt`, `convFnRun`: each `pushTemp v; x; popTemp` around a uniform run, served by
`cleanInA_push_run_pop` (Clean/Erased.lean; `x`'s `TKeeps` from `machineTemps`); `evalCtor`'s arguments (`popTemps n`
after n pushes interleaved with evaluations) need a MULTI-PUSH form of it (`push_run_pop_lf`'s argument at each pushed
index: `RelBelow` covers every index below the floor at once).
**`J`'s THREE GAPS** (mc7, unchanged; D170 merged: its two motive calls run erased, covered by callFn's erased clause once
callFn's step is closed): (1) `jErased` has no leaf (lgen.drop: a Keep through `withLive (declOf …)`, as
`cleanInA_declOf`); (2) FEval's four-clause post at `inStatement (eval …)`: the endpoints `av`, `bv` are clean TYPES for
mkEqM by the erased clause at the raised flag (a closer like `tyClean_of_erased` for four conjuncts); (3) joinDrop's and
closeBlock's erased clauses (roles; joinDrop's returns through a temporary: the family above).
**WHAT EACH OPEN STEP WAITS FOR** (the large ones): `callFn` (above); `runBody` → `runBodyCore` (the frame binding the
call's temporaries, `takeCallTemps`, the hint `hintLater` of clean VALUES (HintClean), the body's run, its erased
clause by `withErasedIf`); `closeCall` (C8's assertions, the erased clause); `closeBlock` (its D167 test gives the
block's type B a clean TYPE; it now also OWES `evalCall`'s `GivenCod` at the call it makes: `givenCod (some (.tPi [] (.pi
hints domTs (.val B)) rd, doms)) = some B`, so `ValClean n B` from B's TyClean); the matches (`evalMatch*`,
`splitThenClose`, `splitArmsThenClose`: their `expected` is HintClean); the constants; `evalCore_step` by cases over the
arm lemmas (TWELVE closed with `.call`: `.val`, `.pi`, `.fix`, `.place`, `&p`, assign, cong, symm, trans, rewrite,
rewriteR, `.call`; J open. CORRECTION: 329d6712f's message and this section's call paragraph said thirteen: a miscount).

### mc11 (2026-12-09): the ten quiet operations PROVED (`Temps/Quiet/`); `EvalRetLFG` FALSE; (R) parked (branch `spine-mc11`; RULING-mc11-1)

**THE TEN, PROVED** (nothing assumed, standard axioms): `Temps/Quiet/Discharge.lean` proves the lead lane's ten
`Quiet…G` (`Steps/TempsUniform.lean`) as theorems of exactly those statements (`quietDropValueG`, …, `quietEndBorrowArgsG`),
from `machineQuiet` (`Temps/Quiet/All.lean`): a FOURTH ROLE TABLE over the CLOSURE only, the 32 functions of the block the
ten reach outside a private copy (`gen/closure.py`, from the block's call graph; cut points: `privately`/`inStatement`,
and `let saved ← get` … `restoreKeep/restoreNames saved`), each with its temps role and the relation `KE` ("kept or
ended": a value with no loan, no mark and no borrow below its root is the same, or held a borrow and is `⊥`) in place of
`TSteps`. The three writes below the floor are the leaves with content (`Quiet/Values.lean`): the remainder
(`KE.remainder`), the fill (`retK_substV_ke`), the lend other than `.into` (`retK_lendV_ke`). The machinery is the temps
lane's, renamed (`gen/rename.py`; patches listed in `Quiet/Defs.lean`'s doc). Root-imported. Builds in seconds (the whole
Step module 8 s). The attack table (hand-built states; premises dropped one at a time fail exactly there) is in
`reports/mc11.md` and scratchpad `mc11/K1.lean`.
**THE MERGE** (bb90cbf6b: main b9984fa42, D175 + D176; spine 4e09772c2): forced `Steps/MovedPlace.lean` (LEAD LANE:
`accessInside_exit`'s copy of the access's exit code), `Temps/LoanFree.lean` (`lf_of_not_lmb`), `Clean/Neutral.lean`
(`lom_of_lmb`), `Machine/NoStuck.lean`, `Clean/Attack.lean` (seven guards RE-RECORDED, each with its RECORD line;
`byD156` reads D175's message too). The four inductions and `machineQuiet` closed the changed steps unregenerated.
**(E) `EvalRetLFG`, TWO HALVES.**
- THE LOAN-FREE HALF (this section's last commit): main's D175 runs D156's two tests in every position, so the erased
  clause lost its flag: every '+erased' role (`cgen.py` POST: evalCore, evalAt (new: eval's value passes through it),
  evalMatchInd, readPlace, borrowPlace, callFn, evalCall, runBody, closeCall) now concludes `r.1.anyAtom loanAtom = false`
  unconditionally; `FEval` (Clean/Neutral.lean) likewise; `MachineClean`'s field `evalErased : EvalErasedFree` is now
  `evalRetLF : EvalRetLFree` (MachineClean.lean: the first conjunct of the lead lane's `EvalRetLFG`, `LF` as
  `anyAtom loanAtom` by `hasLoanOrMark_eq`; `EvalRetLFree.erased` gives the old form). `accessInside_exit`'s last
  conjunct is unconditional (`v.loans = []`; LEAD-LANE FILE MovedPlace.lean), Door's two doors lost their flag premise.
  Hand proofs updated: Erased (push…pop lemmas), EvalCore (ECArm, `erased_of_conj2/3`, `ec_erased`), EvalCore2 (`&p`),
  EvalCore4 (`tyClean_of_erased`), Call (evalCall_step), Loops. Count UNCHANGED, 40 of 120 (run.sh); default target 132.
  GIVEN BY (proved from the hypothesis): evalCall's step; the twelve hand arms of evalCore (`.val`: D175's embedded test;
  `.place` and `&p` from readPlace's and borrowPlace's ROLES; `.fix`, `.pi`: D167; cong, symm, trans, rewrite,
  rewriteR: mkEqM, D173; assign; `.call` from evalCall). OWED BY OPEN STEPS (CORRECTION of my message to the
  orchestrator: readPlace and borrowPlace are OPEN, not closed: their walks time out / stop at `logEffect`; their
  content is Door's `erasedAccess_loanFree`, now flagless): readPlace, borrowPlace, callFn and runBody(Core) (the body's
  value, relabelled by lendEnv: `.into`/`.ended` keep a loan-free value loan-free, `lf_lend`), closeCall (built from the
  argument temporaries: its role must receive "the arguments hold no loan and no mark" from evalCall/callFn, the pushed
  eval results kept by `KeepsTemps.lf`), evalMatchInd and the matches (arm values), evalAt, eval, and evalCore_step
  (the let/seq bodies, the constructor's fields, J, constants: GDefClean). It closes as the table closes.
- THE NO-BORROW-BELOW-ROOT HALF: FALSE at clean states even with D175/D176 (scratchpad `mc11/E2.lean`: a binding
  `x := S(borrow_1 0)` read returns it, `&x` returns `borrow_5 S(borrow_1 0)`, an embedded `S(borrow_1 0)` returned).
  RULING-mc11-3: NOT a read test; D111 AS AN INVARIANT OF "CLEAN" (b): every value of Ω (bindings, temporaries),
  every embedded value of a clean term, every global's value holds no borrow below its root; the records hold no
  borrow; a clean TYPE holds no borrow value (its own clause, measured apart). THE ROW BEFORE THE STATEMENT: five
  REPORT rows in Sweep.lean (`…12d D111 invariant: …`, mirror only), riding the whole check of bb90cbf6b
  (scratchpad `mc11/land_sweep.txt`; the orchestrator sends the table).
**(R) PARKED** ("no borrow below the root is kept by the five rewrites"): FALSE of `TStep` as defined (`S(σ0)` ↦
`S(borrow_1 0)` by a subst at σ0 := `borrow_1 0`). With D176 a re-run's value holds no borrow. With (b)'s invariant in
"clean", (R) needs NO change to the third fact: a waiting temporary's root-only shape comes from every clean state.
The other two facts: THE RECORDS HOLD NO BORROW (a clause of "clean", kept by refine's test or callers) and REFINE'S VALUE
HOLDS NO BORROW (callers hand 0, Sσ', C(p̄; σ̄) with p̄ from stored types or η-records: needs "a clean TYPE holds no
borrow value", or a test in refine: D171's `hasLoanOrMark` widened to D176's `hasLoanMarkOrBorrow`, the same walk).
**FOR THE SUCCESSOR, IN THIS ORDER.**
(1) THE INVARIANT'S MEASUREMENT (RULING-mc11-3 (4)), once the orchestrator's row table is clean: the clauses in
`CleanDefs` (StClean: Ω's values `borrowBelowRoot = false`; TermClean: embedded values; GDefClean: the value and the
function's term; the records `hasBorrow = false`; TyClean: `hasBorrow = false`, its own clause) and in the mirrors
(`CleanAttack.fails`, `stCleanViols`), MEASURED on a side branch over the default target (mechanical against real; stop
above five real). THE DOORS (each a construction site that could put a borrow below a root from clean inputs; say what
refuses it; a door with nothing refusing it is a FINDING to the orchestrator with its state; a ROOT test is what they
try): the constructor's fields (typed: the field's returned type at the tail; UNTYPED, e.g. a re-run's text: ?),
`S(_)`'s argument, a borrow's content at `&p` (D48 at the root only), a closure's captures, a fill (a borrow's content
holds no borrow: by the clause), `refine`'s value, a generalisation (σ), the stored types.
(2) `callFn`'s own step (mc10's partial proof, `scratchpad/keep/mc10_callFn_partial.lean`; HANDOFF "mc10").

### mc12 (2026-12-09/10): D177 merged; the call family's three quiet facts and LemmaCallRunG's checker half PROVED; the invariant MEASURED, design (α) ruled and NOT done; the four join facts proved before the merge (branch `spine-mc12`; RULING-mc12-1 to -4)

**PROVED (standard axioms only, nothing assumed).**
- `quietCloseCallG`, `quietLendMarkG`, `quietLendEndedG` (`Temps/Quiet/Discharge.lean`, bb9c6b783): `closeCall` is an
  eleventh ROOT of the quiet closure (`gen/closure.py`; it brought no other function in, 33 functions); one leaf ported,
  `qin_callArgPos_bind` (`Quiet/Hand.lean`: `closeCall`'s `setAt (callArgPos …) .bot` are at the call's own arguments,
  above the floor); the two lends are the leaf `qin_lendEnv` (every op but `.into`). `quiet.py` reads `HC_closeCall`'s
  heartbeats.
- `eval_erased_temps` (`Temps/CallFacts.lean`, 6f2589c6f): an evaluation whose classification ends erased
  (`st'.lastErased = true`) puts every temporary back: LemmaCallRunG's new conjunct (LC01), its checker half. Underneath:
  `evalAt_erased_env`/`eval_erased_env` (Ω equal, every term). The lead lane's link: the table's reading → the checker's
  flag (the same link as its `v = .proof`). THE TECHNIQUE (reusable for any "the last lines of a big do-block" fact):
  `unfold`; one `simp only [bind_assoc, runs_get_bind, runs_modify_bind, runs_pure_bind', pure_bind]` for the leading
  reads; then `repeat'` of: top-level-only `simp only [runs_modify_bind, runs_setFlags_bind, runs_pure_bind']`,
  `with_reducible replace h := Runs.ite_inv h; rcases …`, `split at h`, `with_reducible replace h := Runs.bind_inv h;
  obtain …`; close at `runs_pure_inv`. TRAPS met: `peel` (simp with `bind_assoc` over the whole term) times out on
  `evalAt`; `rcases Runs.ite_inv h` on a mismatched term ELABORATES TO `sorry` instead of failing (so a `first` loop
  runs on junk): use `with_reducible replace`; closers tried first in a loop cost a `whnf` per step.

**THE DOORS of "no borrow inside data" (RULING-mc12-1): ONE FAMILY, landed as main's D177.** Probe scratchpad
`mc12/D1.lean`, enumeration `mc12/doors_enum.txt` (grep of every Value constructor applied to a computed part and every
place writer). An unchecked run put an evaluation's result that is a borrow below a new root at: `S`'s argument, a
constructor's fields, a written parameter, an equation's side, an assignment below a root, a closure's code (all six now
tested by D177: root tests where data is built, the walks of D173/D167 widened); G (a [Rec] entry's function as
[Close]'s head) and H (a deferred hint's arguments) are clauses of "clean", NOT checker tests.

**THE MERGE (b715d5030: spine b6c0cdf3c + main 8862d5b89, D177): 867 jobs, 132, green.** Forced: leaves for D177's
`borrowWrittenErr`/`borrowFieldErr` in the four tables; evalCtor's generated step at 4,000,000 (Grows and Keeps,
`gen/regen.py`); `StepInv.succInvR` and the LEAD LANE's `MasterDepth.succInvD` (the `.succ` test, `runs_door_inv`);
`AssignDerefInv` (the assignment test); `Clean/MkEq`, CONV LANE `Conv/RefineEq` (mkEqM's third message);
`Temps/LoanFree` (`lf_tEq_of_lmb`); `Clean/D167` (`lom_of_not_lmb`), `Clean/EvalCore` (`noLoan_of_not_lmb`);
`Clean/Loops` (`cleanInA_borrowWrittenErr`); LEAD LANE `MasterSucc` (pin re-recorded: the untyped `S(&x)` FAILS now).
Whole check: pid 3395676, sibling `../ochre-mc12-check` (remove it once the orchestrator has the result), scratchpad
`mc12/land.log`.

**THE INVARIANT: THE SUCCESSOR'S FIRST JOB, DESIGN (α) (RULING-mc12-4).** `ValClean` and the atom library UNCHANGED.
Atom-shaped clauses: `TyClean` gains `T.hasBorrow = false` (types and, through `TyClean`, the records), G (`StClean`'s
[Rec] clause: `r.fn.hasBorrow = false`), H (`HintClean`'s deferred `ws`: `w.hasBorrow = false`; count the lead lane's
sites: 19 lines in MasterLet, MasterMatchOneStep, MasterMatchSevStep, MasterSeq, MasterUntyped, ProofMatchDerive,
TempsUniform, TopConst). The ROOT-SENSITIVE clause on its own: `StClean` (Ω's temporaries and bindings' values:
`borrowBelowRoot = false`), `GDefClean` (the global's value), `TermClean` (a third conjunct: `t.valsOk
(·.borrowBelowRoot = false)`); and a GENERATED post-clause `r.borrowBelowRoot = false` on the eval role and every
value-returning role, as mc11 did the loan clause (roles.py / cgen.py POST). `EvalRetLFG`'s second half is then that
clause at `eval`, a projection of `MachineClean` beside `evalRetLF`. Mirrors (`CleanAttack.valC/tyC/fails`, Sweep's
`valCleanE/tyCleanE/stCleanViols`; the script `scratchpad/keep/mc12_inv_edit.py` edits them for design (1): adapt). MEASURE
first on a side branch.
WHAT THE MEASUREMENT OF DESIGN (1) FOUND (side branch `mc12-inv` df3afd4f0, pushed, NOT for merge; NBR put inside
`RefOk`): MECHANICAL (11): CleanDefs `EmbOk.refOk` (+ `bbr_of_noBorrow`), `HintClean.mono`; Master.lean
`StClean.typesClean` (LEAD); MachineClean `tyClean_of_closed` (`badAtom` gains `.borrow`); Clean/Core (the merge's [Rec]
conjunct); MasterMatch `tyClean_zero/nat/succAbs` (LEAD); TopRLinks (LEAD); Regress/JoinSites `tyClean_T` (LEAD);
Clean/Tactic `ValClean.abs'`; Clean/Door `loanFree_of_loans`; TopKeeps `tyClean_bot` (LEAD). REAL-LIGHT: MachineClean
`ValClean.follow` needs `bbr_follow` (a path into a value with no borrow below its root reaches one with none: into a
borrow it enters the content, borrow-free; elsewhere a part of a borrow-free value; proof on the side branch, 20 lines).
REAL (3): (1) Clean/EvalType: an evaluated TYPE must hold no borrow AT ITS ROOT; typed runs refuse it ("is not a
type", probe `mc12/D2.lean`) but `evalType`'s `| none => pure v` passes whatever has no type: the orchestrator is trying
a ROOT test in `evalType` on main (with D171's walk widened to a borrow), so (α)'s proof leans on that test; (2)
Clean/Lend `ValClean.of_stable`: a lend keeps a root borrow at the root: TRUE by reading (`lendV`: `.into` renames a
root borrow in place, marks wrap only loans and marks, `.ended`'s `lentTo` unwraps a mark whose content is borrow-free
by the premise) but a NEW LEMMA about `lendV`; (3) Clean/Atoms: `valClean_iff` and the constructor `↔` lemmas are
FALSE once ValClean is root-sensitive (72 uses): the reason for (α). WHERE (α)'s GENERATED POST-CLAUSE HAS REAL PROOFS:
`evalType` (the test), the lends (lemma (2)), the assignment (D177's root test below a root + Ω's clause), the reads (a
part of a clean value: `bbr_follow`), and every builder D177 tests (`.succ`, the constructor's two tails, the written
parameters, mkEqM, fix/pi/closeBlock: the test's branch hypothesis, `cleanInA_ite_dep`). Remove nothing from
`mc12-inv`: its stubs mark the real ones.

**THE FOUR JOIN FACTS (lead91: `QuietMarkReservedG`, `QuietLendResultG`, `MarkKeepsG`, `LendKeepsG`): PROVED BEFORE THE
MERGE**, against verbatim copies of `Steps/JoinSegs.lean`'s two definitions (scratchpad `keep/mc12_js_scratch.lean`,
standard axioms). LAND: `scratchpad/keep/mc12_JoinDischarge.lean` (the copies dropped, imports `Steps/MatchLend.lean`) as
`Temps/Quiet/JoinDischarge.lean` after merging `origin/spine` once lead91 (e56d09464) is on it; root-import it; check
names do not clash (`EnvNL`, `NLK`, `nlk_*`, `keep_lend`, `cleanInA_freshLoan`, `markReserved_clean`). Method: quiet by
`qin_go`; keeps by `NLK` (runs that change only Ω and the loan counter, walked by `nlk_go`; `keep_lend`: `lendV`/`lendT`
keep the state, induction on fuel with the local walk `kp_go`, since the Slice `keep_go` macro did not fire on them
from another namespace); clean by the clean walk plus `cleanInA_freshLoan`.

**THE CALL SEGMENTS (A) AND `CallUnderCheckG`'s CLAUSE (RULING-mc12-3, -4): NOT STARTED; the plan.**
- Segments as definitions whose bodies are the checker's own lines (as lead91's JoinSegs), in a file importing only
  `Ochr.Machine`, each tied to `callFn`/`runBodyCore` by a `rfl`-checked equation where it can be (the segment IS that
  sub-term): the FRONT (callTemps … the marks loop … callTemps again), the closed-off TAIL (the `g?`/`r` match with
  `pushTemp`, `lendEnv (.into k g)` or `(.ended g [])`, `popTemp`; `setFlags`, `setLater`, `etaUnit`), and
  `runBodyCore`'s PREFIX to the body (pushFrame, pushCaps, takeCallTemps, pushSelf, the parameters' loop, paramTypes and
  declCallType on private copies, `tailNext := true`).
- Quiet walks need: `funType`, `funType?`, `callType`, `declCallType` as closure ROOTS (`gen/closure.py`; callType's and
  declCallType's bodies are cut at `privately <|`), and ONE NEW LEAF for the tail's `.into k g`: with the premise "no
  vouched waiting value holds `k`" it keeps every vouched value EXACTLY (`lendV`'s first test returns `w` unchanged when
  no atom of `w` carries `k`: `w` holds no loan or mark, no borrow below its root, and its root label is not `k`).
  LabelsOwned gives every waiting label `< stc.nextLoan`; `k` is closeCall's fresh label, `≥ stc.nextLoan` (TablesGrow).
- `CallUnderCheckG`'s composition must reach `closesOff = true`: walk the FRONT at floor `subTop n` (the head below the
  floor; `.gfn g` holds no label, so KE keeps it exactly), and carry the [Rec] stack's functions (only `restoreKeep`
  and `recCheck` write the stack in the front, and both keep every `fn`: an `NLK`-like relation on `recStack.map (·.fn)`
  or a short inversion); then `closeCall` (`quietCloseCallG`) at `subTop (n+1)` (shrink the floor: QAnc at a smaller
  floor), then the tail leaf.

**THEN (the orchestrator's queue):** `EtaReaccessG` (the lead lane's new checker fact: after `etaInPlace` the match's
access ends at a constructor value; lead91's notes in `scratchpad/mc10_notes.md`: not short by unfolding, one place's
content through `refine`'s walk, `renormAll`'s re-runs and the two access functions); then `callFn`'s own step
(`scratchpad/keep/mc10_callFn_partial.lean`; section "mc10").

### mc13 (2026-12-09/10): "no borrow inside data" IN by design (α); every closed step re-proved; `EvalRetLFG` a theorem from `MachineClean` (branch `spine-mc13`; RULING-mc13-1)

**THE COMMIT: 268ccdd3b (spine-mc13, pushed): `lake build` 867 jobs, 132 sorry warnings (unchanged), `lake build sweep`
green; 40 of 120 closed steps, ALL re-proved under the new clauses (closed.txt unchanged).** Whole check: scratchpad
`mc13/land.sh` (mc12's, paths changed), pid 3566870, log `mc13/land.log`. No step was FALSE at a clean state. NOT merged
with the line: the lead lane is landing D177 and the four join facts on `spine` meanwhile (see the queue).

**THE CLAUSES AS ADOPTED (RULING-mc12-4, design (α); `ValClean`, `RefOk` and the value atom library UNCHANGED).**
- `TyClean` (CleanDefs): a third conjunct `T.hasBorrow = false` (types; the records, which are clean types). `tyClean_iff`
  (Clean/Atoms): `ValClean ∧ NoLoan ∧ hasBorrow = false`; `TyClean.side`, `TyClean.bbr` (CleanDefs: they are in
  `clean_go`, and a macro resolves names where it is DEFINED: Tactic imports CleanDefs, not Atoms; a closer whose lemma
  lives in Atoms silently fails).
- `StClean`'s frame clause = `FrClean` (CleanDefs): a temporary `ValClean v ∧ v.borrowBelowRoot = false`; a binding
  `(ValClean b.val ∧ b.val.borrowBelowRoot = false) ∧ (ty) ∧ (lazy)`, a deferred type's arguments `ValClean w ∧
  w.borrowBelowRoot = false` (they are a call's arguments, which `mapState` substitutes into: `callFn`'s `setLater` does
  not filter borrows); the [Rec] clause `ValClean r.fn ∧ r.fn.hasBorrow = false ∧ entries` (door G). Readers:
  `StClean.valAt'`, `valAt_root`, `cleanInA_getAt'` (Clean/State), `StClean.content'`/`contentRoot` (MachineClean,
  `bbr_follow`). Writers ask it: `FrClean.setVal/setTemp/pushTemp/pushBind/setLazy`, `StClean.setAtE`, `cleanInA_setAt`,
  `cleanInA_pushTemp(At)`, `cleanInA_pushBind`, `cleanInA_setPlace` (its pre: `new` holds no borrow, or the place is a
  variable and `new` has the root clause: D177 (E); `bbr_updAt`, `nb_updAt` in Clean/Loops).
- `GDefClean`: `g.val.borrowBelowRoot = false` after the loan conjunct (so the term clause moved to `.2.2.2.2.2`).
- `TermClean` (CleanDefs): third conjunct `t.anyAtom Value.borrowBelowRoot = false`, an ATOM WALK, the same as the
  per-value root clause (`anyAtom_bbr_iff`: a part below the root of a value with no borrow below its root holds no
  borrow). Why: the term atom library (`termClean_iff`, now six atoms; `termClean_one`…`termClean_arms`) and the walk's
  sub-term step (`TermClean.of_sub`, also in Walk.lean's `trySub`) carry it as one more atom. `termClean_val`:
  `ValClean v ∧ v.borrowBelowRoot = false`. `TermCleanA` (Atoms) = the old two-conjunct form, what a closure's / Π-type's
  / sealed program's `ValClean` asks of its code (`valClean_clo/tPi/sealed`); `termClean_split`, `TermClean.atoms`.
  Lead lane's terms: `EvalClean.bbr`, `embOk_bbr` (CleanDefs, from D385's `EmbOk.noBorrow`).
- `HintClean`: the deferred `ws` `ValClean w ∧ w.hasBorrow = false` (door H); `hintClean_forced` gives it in both cases.
- Beyond the list, FORCED: (a) `KeepsClean`/`KeepsCleanFrom` (CleanDefs): the continuation's value has the root clause
  (fixCont and letTailCont push it); (b) `SideClean` (CleanDefs): `ValClean ∧ (∀ l, hasLoan l = false) ∧
  borrowBelowRoot = false`, for an equation's sides and compared values: `FMkEqM` (T a clean TYPE, the sides SideClean)
  and `FConv` (both SideClean; `MachineClean.conv` unchanged, still TyClean). A side may be a borrow at its root (cong's
  call returning one): mkEqM's D177 (D) walk refuses it, so it is not asked to be a clean TYPE.
- Mirrors: `CleanAttack.fails` (`rootC` at Ω's values and deferred arguments, `tyC` with no borrow, the global's value,
  the [Rec] function), Sweep's `tyCleanE`, `stCleanViols` (same fields).

**THE ROLES (Clean/gen/roles.py, cgen.py; regenerate with `python3 Clean/gen/cgen.py --closed`).** POST: the '+erased'
roles (a value an evaluation returns: evalCore, evalAt, evalMatchInd, readPlace, borrowPlace, callFn, evalCall, runBody,
closeCall) and `OptRet` gain `r.borrowBelowRoot = false`; `FEval` (Clean/Neutral) and `MachineClean.eval` likewise (and
`callTyLater`'s arguments the root clause). PRE: `ValClean+root` (`ValClean x → x.borrowBelowRoot = false`) at valType?'s
v, valType's v, convVal's v, jMotiveAt's av, popBody's v, pushTemp's v; `ValClean*+root` at indValType?'s fs;
`TermClean+nb` at sealedType?'s t (its only caller reads a sealed VALUE's text, which holds no borrow). roles.py parses
`x.borrowBelowRoot = false` hypotheses as '+root'. MachineClean fields changed: `eval` (post), `popBody`/`pushTemp` (pre),
`popTemp` (post `ValClean ∧ root`), `substEnv` (third premise `(∃ l, x = loan l) ∧ r.hasBorrow = false`: a loan's fill
is a borrow's content). roles.py's three MISMATCH rows (eval, ctorRefinement, etaInPlace) are the old ones.

**THE REAL PROOFS (where).** Lends: `lendAt_borrow` (copy of `lendAt_loan`), `cleanInA_lendV_bbr` (Clean/Lend).
Substitution family (Clean/Subst, Neutral): `SubstOk` (+ `r.anyAtom borrowAtom = false`), `SubstVPost` (+ root clause,
borrow-freeness kept), FSubstV/FRenormV ask the root clause, FSubstT/FRenormT/FNfSealed keep borrow-freeness (nfSealed:
D176's test, `nb_of_lmb`), `retK_mkEqM_nb` (D177 (D)), `cleanInA_canonNeutral` keeps it, `expandRefsF_clean`. [End]:
`takeBorrow_root` (Clean/End). evalCall: `cleanInA_recHead'` (G), the arguments by eval's post (Clean/Call). Formers:
`LoanFreeOut` carries D177 (F)'s no-borrow (`nb_of_not_lmb`, `nb_tPi_of_clo`; Clean/D167, EvalCore). valType?:
`tyClean_cloType`/`tyClean_indType` take the value's no-borrow (Clean/Loops). Proof formers (EvalCore4):
`sideClean_of_erased`, `tyClean_of_sensOkNB`, `nb_unitTop`. Tactic: `clean_go` gained `rfl`, `(apply And.right;
assumption)`, `exact Or.inl rfl`, the TyClean.bbr/side closers; the walk asks a `SideClean` goal as a clean TYPE first
(every step closed before proved one); `ec_erased` gained conj4/conj5 projections. TRAP MET: `exact f (by assumption)`
inside a `first` LOGS the inner failure and "succeeds" — use `(apply f; assumption)`.

**THE STAND-IN `EvalTypeNotBorrowG` (Clean/EvalType.lean)**: `∀ n t s b v s', Runs (Ochr.evalType n t) s b v s' → ∀ l w,
v ≠ .borrow l w`. `evalType_step`/`evalType_field`/`MachineClean.evalType_of` take it (hR). WHEN D178 (the root test in
`evalType`: "a type is not a borrow", every run) LANDS: prove `evalType_notBorrow : EvalTypeNotBorrowG` by unfolding
`evalType` (`evalType_succ'` is the rfl equation to restate with the test) and inverting the run at the test's branch
(`Runs.ite_inv`/`Runs.bind_inv`, mc12's technique for "the last lines of a do-block"; fuel 0 is `exhausted`); or,
simpler, put the test's branch hypothesis into `evalType_body`'s post (`cleanInA_ite_dep`-style) and DROP hR from
`evalType_step` — then `hasBorrow_of_root` closes `TyClean` there and the stand-in is deleted.

**`evalRetLFG_of_machineClean (hcl : MachineClean) : EvalRetLFG`** (Temps/Quiet/Discharge.lean, imports MachineClean):
the loan half is `evalRetLF`, the root half `eval`'s post. The lead lane replaces its hypothesis by this where it holds
`MachineClean`. GIVEN BY closed steps: evalCall, mkEqM, nfSealed, substV/T, renormV/T, and the hand arms (val, pi, fix,
cong, symm, trans, rewrite, call). OWED BY open steps (each supplier in Lean): evalCore's own step (let/seq bodies:
eval's post; constructor fields; J; constants: GDefClean's root clause); evalAt, eval (FEval); readPlace (`content'`);
borrowPlace (D48's root test + `content'`); callFn, runBody, runBodyCore, closeCall (the body's value relabelled by
lendEnv: `cleanInA_lendV_bbr`); evalMatchInd and the matches.

**THE FOURTEEN LEAD-LANE FILES (the merge's conflicts, by rule).** Kinds: (1) `TyClean` literals gained `, by simp
[Value.hasBorrow, Value.anyAtom]` / `rfl`, `.2 l` → `.2.1 l`: Master (`StClean.typesClean`), MasterMatch
(`tyClean_zero/nat/succAbs`), TopKeeps (`tyClean_bot`), Regress/JoinSites (`tyClean_T`). (2) A binding's value in a
literal frame became `⟨hv, rfl⟩` (root clause of a constant): TopRLinks, TopIFix, TopSFix, TopLHlinks, JoinSites
(`stClean_M`); TopRLinks also the [Rec] entry (`⟨hg.1, rfl, …⟩`), the global (`…, rfl, rfl, fun f hf => …`) and the
fix's TermClean (simp set + `Term.anyAtom, Term.anyAtomList`). (3) A TermClean built from D385's terms gained the third
component `embOk_bbr <the term's EmbOk>`: MasterLet, MasterSeq, MasterUntyped (`⟨…, hec.refOk.1, embOk_bbr hec.vals.1⟩`),
MasterMatch (`natArm_clean`), MasterMatchInd (`indArm_clean`), MasterCtor, MasterMatchSevStep. (4) eval's root clause
threaded: MasterLet `eval_clean` (fifth conjunct `v₀.borrowBelowRoot = false`; callTyLater's arguments the root clause),
`StClean.pushBindE` (+ `hvr`); MasterUntyped (`obtain ⟨…, hvr₀⟩`, `pushBindE … hvr₀`, `StClean.setLazyTop`'s `hz` with
the root clause, `(fun w hw => ((hcz _ _ hrec).2 w hw).1)` where a lemma wants ValClean only); MasterCtor
(`StClean.withTempT` + `hvr`, `eval_clean`'s fifth). (5) TopKeeps: `keepsCleanFix`/`keepsCleanFixFrom`/`letTailContClean`
intro the continuation's `hvr` and pass it to `hcl.popBody`/`hcl.pushTemp`; `hcl.popTemp`'s post is a pair. RULE at a
conflict: take the line's new code, then re-apply the kind above (each is local and mechanical).

**THE PROBE OWED AT `joinEnds`' MARKING.** `joinEnds` (Machine.lean ~4709): for a block whose declared type is a borrow,
each capture `(q, 1)` (taken by `&`) gets `setPlace q (lentTo [k] w)` with `w ← content? q`. If `w` is a borrow,
`lentTo [k] w = lent_k(borrow …)`: a borrow below a root (Ω's clause FALSE). Tried (scratchpad `mc13/J1.lean`, real runs):
(i) `r := borrow_1 0` declared Nat, an arm `r := 0` untaken: blockEntry's `openWrite` ended r's borrow (r := ⊥); (ii) an
arm `r := &w` taken (n = S 0), r declared Nat: no mark appeared (the match on a concrete scrutinee does not reach the
marking: `declOf` / caps not as assumed). What would reach it: a stuck match (an unknown scrutinee) whose declared type
reads `ref`, a mode-1 capture q whose content is a borrow at the join (q declared non-borrow, so (b) of `blockCaptures`
does not make it mode 2), the arm run leaving the borrow there. If reachable: the smallest repair is a checker test at the
marking (a borrow content is the mode-2 path), or `setPlace`'s pre showing `w` holds no borrow from `blockEntry`.

**THE QUEUE FOR THE SUCCESSOR, IN ORDER.**
1. THE MERGE: `origin/spine` (the lead lane's D177 + join-facts landings) and `main` into `spine-mc13`; the fourteen
   files by the rule above; land the four join facts (`scratchpad/keep/mc12_JoinDischarge.lean` →
   `Temps/Quiet/JoinDischarge.lean`, section "mc12"); `free -g` ≥ 20 before; whole check under nohup.
2. The call's segment lemmas and `CallUnderCheckG`'s clause (section "mc12", the plan).
3. `EtaReaccessG` (section "mc12", THEN).
4. `callFn`'s own step (`scratchpad/keep/mc10_callFn_partial.lean`; section "mc10").
5. The open steps that owe `EvalRetLFG` (list above), and the stand-in's discharge once D178 is on main.

### mc14 (2026-12-10): D180 found (joinEnds' marking); the merge (D178, D179, the line); EvalRetLFG discharged; the call's front quiet; job 5's survey (branch `spine-mc14`; RULING-mc14-1 to -3)

**THE ATTACK (job 1): joinEnds' mode-1 marking is FALSE at a clean state AND from the surface (a CHECKER fault; RULING-mc14-1:
main's D180, the marking THROUGH a borrow).** blockCaptures K1(b) moves (mode 2) a borrow variable used whole only when READ
or ASSIGNED; BORROWED whole (`&q`, which D48 refuses wherever it runs, so only in an arm not taken) it is mode 1, and the
marking writes `q := lent_k (borrow_j c)`. Pinned as today in `Clean/Attack.lean` section "mc14" (states (A), (B); the
surface `F1` accepted with `lent_2 (borrow_0 0)`, `F5` stopped by the checker's own D111 assertion, the controls `&*q`):
the merge of D180 FLIPS those guards (update them to the new marking). Until then `joinEnds`' step carries ONE stand-in,
`JoinMarkCleanG` (`Clean/JoinMark.lean`: `markLent`, today's loop verbatim; the loop keeps "clean"); at D180's merge
`markLent` takes the new branch and the stand-in is proved (`cleanInA_setPlace`: a mark inside a borrow's content); the
four join facts proved against the loop's text (`quietLendResultG`, `lendKeepsG` in `Temps/Quiet/JoinDischarge.lean`, the
segment `lendResult` in `Steps/JoinSegs.lean`) take the new branch too.

**THE MERGE (job 2): f57fc1043** (spine-lead93 7eeb87110 + main 900da8327; 875 jobs, 132). D178: `evalType_succ` (StepTypes)
and `evalType_succ'` (Clean/EvalType) restated; `refine`'s widened test in `refineLoanFree` (Temps/Hand), `refine_step`
(Clean/State), `refine_step_asm` (SplitAsm, lead lane's: forced). D179: nothing forced (`ValInvG` is assumed in the lead
lane's `.val` proofs). `EvalRetLFG` REPLACED by `evalRetLFG_of_machineClean hcl` in all nine theorems holding it beside
`MachineClean` (MasterMatchSevStep, MasterMatchLendStep, MasterMatchLendDone, MasterCtor): no theorem assumes it now.
**`EvalTypeNotBorrowG` was FALSE even after D178** (D178 tests only the no-type branch; `x : sort 0 := borrow_1 0` is clean
and `evalType (place x)` returns it; scratchpad `mc14/J6main.lean`). RULING-mc14-2: the root test at EVERY successful return
of `evalType` (after the match). NARROWED stand-in `EvalTypeSortNotBorrowG` (the sort branch: a typed evaluation in a
statement that types its term at a sort returns no borrow), consumed only by `evalType_body`'s sort branch; the no-type
branch by D178's own test. When the test lands in the sort branch: restate `evalType_succ`/`evalType_succ'`, close the sort
branch as the no-type one is closed, DELETE the stand-in (it cannot become a theorem: the repair is in evalType, not eval).

**JOB 3 (the call's segments, `CallUnderCheckG`'s clause KO12), batch 1 DONE, the rest a WORKED PLAN (RULING-mc14-3).**
DONE: `funType`, `funType?`, `callType`, `declCallType` roots of the quiet closure; their steps CLOSE by the generated walk.
`Temps/CallSegs.lean`: `callFrontA`, `callMarks`, `callTail`, `callSetLater`, `callFnSeg` (callFn re-assembled), NOT tied:
`callFn (m+1) … = callFnSeg m …` is not `rfl` (join points differ) and `unfold; simp only [bind_assoc, pure_bind]` does not
close it (callFn's side zeta-expands to ~100 times callFnSeg's; the tuple's `match` stays unreduced on the other). OWED:
1. A run inversion of `callFn` that re-folds each segment. Use mc10's idiom for join points (`extract_lets jp`,
   `dsimp (config := {zeta := false}) only`, `clear_value jp`; `scratchpad/keep/mc10_callFn_partial.lean`), NOT `simp only at h`
   on the whole body (the explosion above).
2. The [Rec] stack's functions through the front (so the second `underCheck` reads true and the in-place path is out):
   recCheck rebuilds the stack with the same functions (its loop: frames.push ctx or {ctx with cands}); callType's and
   declCallType's private copies end in `restoreKeep`, whose stack is `saved.recStack.map keepCands` (same fns); funType at
   `.gfn g` is `lookupGlobal` (reads); the rest reads or writes other fields (`lendEnv` is `NLK`, JoinDischarge). The head
   kept EXACTLY: walk the front at floor `subTop n` (the head below it; `.gfn g` holds no label, so `KE` keeps it).
3. The `.into k g` leaf: `lendV (.into k g) w = w` when no atom of `w` carries `k` (lendV's first test); `k` is closeCall's
   fresh label (`≥ stc.nextLoan`), every waiting label `< stc.nextLoan` (LabelsOwned).
4. The composition: front at `subTop n`, `closeCall` at `subTop (n+1)` (`quietCloseCallG`'s walk), the tail; then
   `keptOrEnded_of_qin`-style to `TempsSame`.

**JOB 4 (`EtaReaccessG`): read TRUE; my tables do not give it** (none tracks a place's content). The fact: a constructor
ROOT at a direct place survives every Ω-write of {refine's substEnv, renormAll, accessPath (endTopLoan, endBorrow),
accessNeutralHead, abstractMatchCheck}: each is a map by a root-preserving function (substV, renormV, lendV, the fill) or a
write at a position holding a borrow, a loan, a sealed program or a neutral; base: `substV (abs σ) r (abs σ) = r` with r
etaInPlace's `C(…)`. Plan: a Quiet-style generated walk with the relation "a constructor root at p stays one".

**JOB 5 (i)/(ii) (RULING-mc14-3): the survey of every write of the open large functions found NOTHING new** (table:
scratchpad `reports/mc14.md`); five attacks (`mc14/J7.lean`) clean. Mark-writing sites: (1) joinEnds' `lentTo [k] w` (D180);
(2) `.mark l g` around `loan l`; (3) around a mark; (4) `.ended` re-marking what was under a mark; (5) `.into` relabelling.
(iii) ROLE GAPS of design (α) found in the stuck list (values pushed into Ω or read as a type without the root clause in
their role): `funType?`/`funType` fv, `obsResult` r (+ `σw?`: a new role kind `Below?`) ADDED; `funType?` and `obsResult`
CLOSED by hand (`Clean/Call.lean`: `funTypeQ_step`, `obsResult_step`, the generated walk and one closing line; HAND entries
in cgen.py); `stmtCallee`'s fv +root (evalCall_step passes the head's root clause) CLOSES it; leaves added
(`Clean/LeafKeeps.lean`: `cleanInA_fnClass`, `cleanInA_capReadings`, `cleanInA_telescope`, `cleanInA_paramFlags`): COUNT
43 of 120 (was 40); default target 876 jobs, 132. `argHint` is a MachineClean FIELD (its statement in MachineClean.lean,
not a role): its head's root clause is owed there (its step reads funType at fv). Still owed: `runBodyCore`'s post
`ValClean+erased` (runBody's role needs it: popBody's v via Quiet's `popFrame` KE and popTemp), the borrow contents of
`lentUnknown`/`unknownLent` (`takeBorrow_root`), runBodyCore's `etaUnit pd w` (takeCallTemps' root clause).

## Non-total constructs in the checker (read-only census, 2026-11-21, at the merge with spine 1e226c6a)

Reachable from `checkProgram`: `Loc.termAddr` (`opaque`/`implemented_by`, the standard's one allowed
exception); well-founded recursion, total but not kernel-reducible: `Machine.firstLiveLoanOnPath`
(Machine.lean:76), `Obs.owners` (Obs.lean:175), `Loc.Locs.relocate` (Loc.lean:113). None blocks this
lane's proofs (the tactic treats pure functions as values); they block only kernel evaluation of
concrete runs (`decide +kernel` counterexamples through an access or an end). No `while`/`repeat`
remains (`blockCaptures`' loop is fuel-bounded since D104). Not reachable from `checkProgram`: the
`ochr` command's elaborator (`Notation.lean`: nine `partial def`s, `evalBlock` `unsafe`/
`implemented_by`/`opaque`), `RuleGuard.lean` (three `partial def`s, build-time tooling), `Run.lean`'s
`exportsWith`/`libWith` (WF; they assemble a block's library before it is checked, outside `checkProgram`), `Consistency.holeIn` (WF; the statement side).

## The tactic (`Tactic.lean`) and its idioms

`grows_go` / `grows_go ih` walks a `GrowsIn` goal by the head constant of each sub-computation, never
by unfolding: `@[grows]` lemmas indexed by head (`Attr.lean`; the last registered is tried first), the
field of `ih` named after the function, a local hypothesis (binders, `have`s and `∧` opened), a match
on a constructor reduced (`reduceMatcher?`: the fuel's `n + 1`) or else `split` (then `fuelCleanup`),
`∀ a ∈ [..]/map/[]` elementwise, a projection of a constructor reduced, a refuted case of a functional
induction closed (`growsAbsurd`), `bind` of a function returning a computation through the `…Ret`
field (`growsIn_bind_ret`). It never fails; open goals are left for the caller.

Traps: `grows_go ih` takes the identifier on the same line only (`colGt`). `lean_run_code` (the MCP)
runs in ANOTHER worktree: test in a scratch module here with `lake env lean`. Value-recursive
functions: `f.mutual_induct` (or `f.induct`). `while` loops are `repeatM` (opaque: unprovable); the
checker's one `while` is gone (D104's fuel-bounded loop in `blockCaptures`).

## Regenerating after a checker change

The scripts are in `gen/`; run them from an empty scratch directory, in order: `python3 gen.py &&
python3 gen2.py && python3 regen.py`. `gen.py` (reads `Machine.lean`'s mutual block, found as the
`mutual` after line 700 and the last column-0 `end`; writes `sigs.json`), `gen2.py` (writes `fields.lean`, the IH's
fields, and `stubs.json`, each step's and base's text; `HYP` lists the hypotheses of functions taking
a computation), `regen.py` (writes the `Step*` files grouped as listed, `Zero.lean`, `All.lean`'s two
instances, re-applying the hand edits). Then paste `fields.lean` into `IH.lean`'s structure. If the
scripts are lost: each step is `intro …; unfold Ochr.f; grows_go ih`, each base `unfold Ochr.f; grows_go`.

## The queue (the lead's, 2026-11-21 afternoon): the column's facts first

TARGET: `Steps.Form.ColumnC.column_C_ff` (on `spine-lead7`, merged here at f3e86f763) assumes ten facts
about the checker alone, as `Prop`s in `Steps/FormMachine.lean` (`EvalInv`, `ZeroInv`, `SuccInv`,
`VarNumInv`, `LetInv`, `DropNoopInv`, `InvCore`) and `ColumnC.lean` (`DecBack`), plus
`DecideFuelAgree` (PROVED: `decide_fuel_agree'`) and `GrowsM` of the body's `eval` (PROVED:
`machineGrows`), plus `AssignNumInv` for the field-write column. Proofs go in
`Steps/Machine/FormFacts.lean` (downstream of `FormMachine`, which imports `MachineMono` through
`StrictSim`; the root `Ochr/Meaning.lean` must import it: the lead's line).

Judged against `Machine.lean` (reported to the lead 2026-11-21):
- PROVED: `ZeroInv` (`FormFacts.zeroInv`: the run computed by `rfl` at `bh = k + 1`).
- TRUE, not yet proved: `DropNoopInv` (`dropTopBind`: `borrowBelowRoot` false on success, not a borrow,
  `endLoansOfTopBind` finds no live loan since `loans = []`, then the pop). Two attempts failed the same
  way: in `endLoansOfTopBind (j+1)`, rewritten by `Ochr.endLoansOfTopBind.eq_1` (the per-case equation
  for `fuel'.succ`; `unfold` leaves the fuel's match), peeling `get` with `Runs.bind_inv` +
  `runs_get_inv` leaves a hypothesis that still prints as `do let __do_lift ← get; match …` and
  `rw [hb]`/`split` find nothing. Diagnose first with `set_option pp.explicit true in trace_state`
  right after the first `Runs.bind_inv` (is the remainder a β-redex, or does the do-elaboration of
  `let some b := (← get).… | pure ()` put a second bind or a `have __do_jp` join point in front?).
  `dropTopBind` itself peels fine (`topIdx`, `get`, then the binding's match, which `rw [hb']` and
  `split` handle; its branches are `have __do_jp := …` join points: `simp only [] at h` or
  `intro`-style zeta before `Runs.bind_inv`).
- TRUE: `DecBack` (`∀ D st st', DecTab D st' → TablesGrow st st' → DecTab D st`). Plan: a ONE-WAY
  simulation `Fwd R x` (every success from `s₁` is one from `s₂`, same value, fuel, log; `R` after),
  closure lemmas as `FuelDefs.lean`'s, the seventeen-function induction as `DecideFuel.lean`'s. The
  relation: tables (`globals`, `inds` equal; `absDecl` a prefix, read only by `absReading`, which fails
  past the end), `liveScope` equal, and the frames' readings equal WHEN `liveScope` is true (only
  `placeDecl`'s `.var` case reads the frame, through `liveDecl`, and only then). The `copy` field runs
  `declCopy` at the two raw states (frames differ): `declCopy` reads no frame before `fieldDecl`'s
  `withLive false`, so prove it under the tables-only relation with a lemma `withLive false` lifting it.
- FALSE as written, with fixes (the lead decides whether `FormMachine` is restated):
  - `SuccInv`, `LetInv`, `AssignNumInv` conclude `st₀.tailNext = false` but nothing in those `evalCore`
    cases clears it (`evalAt` does, before): add `st.tailNext = false`.
  - `EvalInv`: where `st.tailDecl = some d` the pre-pass classifies by `d`, not by `D.flags` at the
    term's own reading: add `st.tailDecl = none ∨ st.tailDecl = some (D.declOf (topReadings st) t)`. At a
    `let`'s tail the handed reading is the tail's own (`declOf`'s `.letIn` reads `w` in scope
    `du :: sc` = the live frame after the push): a lemma to prove for the column.
  - `VarNumInv`, `AssignNumInv`: a lazily typed binding's type is computed privately and the copy's exit
    (`restoreKeep`) keeps fresh names and η/generalisation records: add `b.ty.isSome`.
  - `AssignNumInv`: the write's [Access] ends `x`'s borrowers (not quiet) where `x` is lent: assume
    nothing lends `x` at `st₁`, or conclude with the access run.
  - `InvCore` as stated is the whole checker's well-formedness preservation (the largest machine item;
    `borrow_wf` suspected false): restrict to the column's forms with sub-run hypotheses.
  - `SuccInv`, `LetInv` need "a typed `eval` returns `some` type" (a machine lemma).
- Suggested tool for the inversions: a `runs_inv` tactic, the dual of `grows_go`: on a hypothesis
  `h : Runs x st b a st'` it dispatches on `x`'s head constant: `bind` (`Runs.bind_inv`, naming the
  intermediate state and value), `get` (`runs_get_inv`, substituting), `pure` (`runs_pure_inv`),
  `modify` (`FormFacts.runs_modify_inv`), `err`/`exhausted` (contradiction), `ite`/`match` (`split at h`,
  or rewriting a known discriminant first), a `have __do_jp` join point (zeta), a function with an
  inversion lemma (a table like `@[grows]`'s: `runs_topIdx_inv`, `runs_varPos_inv`,
  `runs_content?_inv`, `runs_setPlace_inv`, …), and leaves a sub-run of an unknown computation as a
  named hypothesis. Rewrite a function at `n + 1` with its `f.eq_1` (the per-case equation; `unfold`
  leaves the fuel's match). Each inversion statement is then: run `runs_inv`, close the leftovers.
- The entry facts the corrected inversions need: `st.tailNext = false` at `evalCore`'s entry (from
  `EvalInv`, since `evalAt` clears it); the handed reading at a `let`'s tail is the tail's own
  (`declOf`'s `.letIn` case: `w` in scope `du :: sc`, which is the live frame after `pushBind` with
  `du' = refineDecl du = du`); a typed `eval` returns `some` type; a typed run's bindings have a stored
  type (`ty.isSome`, `lazyTy = none`: `deferCallTy` only when `!typed`); `Mode` is kept by every
  sub-run of these forms (none touches `headEval` after `evalAt`, `copying`, `inPlace`, `erasedDepth`).

- (8b) PROBED 2026-11-21: FALSE as stated (reported to the lead). Accepted by the checker:
  `def H4 : Nat := (let z = 0; match z { Z => 0, S n => NoSuchNameD })` and, with
  `inductive P (f : Π(x : Nat). Nat) := MkP`, `inductive Q4 := MkQ4(p : P(λ(y : Nat) : Nat => (let z =
  0; match z { Z => 0, S n => NoSuchNameE })))`: a match on a known constructor runs only its arm, so
  the other arm's constants are never looked up. Rejected ("unknown constant", `lookupGlobal`): an
  undeclared name in a λ's body anywhere else (a λ is checked when formed, an unknown scrutinee split
  into every arm). The checker change proposed (the lead's decision): [Ind-decl] and [Def] check
  syntactically that every constant a declaration's terms mention is declared; (8b) is then its
  postcondition.

The earlier queue (still owed, after the column):
   - (M-a) data writes have no live loan or mark on their path. Not a property of one function: a
     trace property of `setPlace`'s call sites. Proposed form: each split lemma of a writing rule
     (`assign_split` and the like, which expose the state before the write) gains a conjunct
     `firstLiveLoanOnPath st₁.env (valAt st₁.env pos) ss = none` at that state, proved from
     `accessPath`'s postcondition (it loops until that is `none`: easy) plus "nothing between the
     access and the write puts a live loan on the path" (per site; the risky part). Exclude the
     join's mark write by name. The data writes (at the merge with spine 1e226c6a): `openWrite`
     (`setPlace fp .bot`), `readPlace` (two moves), `borrowPlace` (`setPlace p (.loan l)`),
     `assignPlace`, `capture` (a move into a closure), `dropAtJoin`; the mark write is `joinEnds`'
     `setPlace q (lentTo [k] w)`. MEDIUM, per site.
   - (M-b) CORRECTED (holds only outside private copies: `endTopLoan`'s D106 check is skipped at
     `privateDepth > 0`): `Runs (accessPath fuel p) st b () st' → st.privateDepth = 0 →
     findBorrow st.env l = some (.temp f i) → findBorrow st'.env l = some (.temp f i)`, the same for
     `accessInside` and `accessNeutralHead` (an access pushes and pops no temporary and does not
     change `privateDepth`). Needs "`endBorrow` of one label leaves every other borrow where it is"
     (`setAt` of the holder, `substEnv` of the loan, `lendEnv` of marks; `substEnv` re-normalises
     sealed programs, which hold no borrows). MEDIUM.
   - (M-c) `endBorrow` succeeds on `l` only if the content is whole and repacked: `Runs (endBorrow
     (fuel+1) l) st b () st' → findBorrow st.env l = some p → (valAt st.env p).takeBorrow l = some (c,
     rest) → c.hasHole = false ∧ (st.typing → valAt is a borrow → tyAt p = some (.tRef A) → ∃ run of
     repackCheck fuel "a borrow of it ends" c A from st)`. EASY (inversion of one body; `hasHole` is
     "has `⊥`").
   - (8a) CORRECTED (as worded it is too weak: a decision about `.const n` reads `n`'s stored type, a
     value that can mention other globals (`gfn m`, through `valueDecl`/`closedTypeDecl`), and a term
     can hold unknowns (`Term.val`) read by their frozen readings). Form the chain needs: `st₂`
     extends `st₁` (equal `inds`; `st₁.globals` a prefix of `st₂.globals`, or `find?` equal at every
     name `st₁` has; `st₁.absDecl` a prefix of `st₂.absDecl`), and every global name `t` mentions is
     one of `st₁` (an unknown name reads `.any` at `st₁` but may resolve at `st₂`); then for every
     scope and field, `chainDecisions fuel st₁` and `chainDecisions fuel st₂` agree on `t` and on its
     subterms. The closure under the globals' stored types then comes for free (a global of `st₁`
     was checked at `st₁`, so its type's names are `st₁`'s; that is a separate machine fact about
     `checkItem`, the same shape as (8b)). Proof: the one-way simulation of `DecTab.back` with this
     relation, then `decide_fuel_agree'` to move from fixed fuels to the table. HARD.
   - (8b) `checkItem (.ind d)` ok ⇒ every global name in `d`'s parameter and field-type terms is a
     global: DOUBTFUL. It holds only if the checker looks up every such name. `checkInd` runs
     `telescope … true` over the parameters and `typePos … true` over every field type, but Decide's
     readers answer `.any` for an unknown constant (`declOf`'s `.const` case: "an unknown name is the
     machine's error, reported where it is met"), so only evaluation finds one. It evaluates the
     parameter types and the field types at generic values, and a Π-type's codomain is evaluated too
     (`piSort` runs `evalType c` at generic arguments); but evaluation need not reach every subterm
     (an arm a match on a known constructor does not take, a λ's body), so a name there may never be
     looked up. Measurement first (sweep, report clause): at every accepted `ind` item, every
     constant of its parameter and field-type terms is a global of the state; and a probe that hides
     an unknown name where evaluation does not reach it, e.g. inside a λ passed as a value parameter
     of a type former in a field type (`D(λy. NoSuchName)`, `D` with a function-typed parameter: the
     λ is captured, its body not run). If the probe is accepted, (8b) is false and the checker
     change I would propose is a syntactic check in [Ind-decl] (and [Def]): every constant a
     declaration's parameter and field-type terms mention is declared (a scan of the terms against
     `globals`, read from syntax, so it is a decision of the kind the checker's standard allows);
     then (8b) is that check's postcondition. HARD only if the measurement fails and the change is
     refused.
4. The rest of `Meaning/OPEN.md`'s machine-only section (an access losing no unknown; the resolution
   facts; the well-formedness preservation statements, `borrow_wf` suspected false).

## Build state

2026-11-21, `spine-machine8` (machine8): `OchrMeaning` green after merging main 9c6ebe88; the new files
(`CallJLeaves`, `CallJEval`, `NoStuck`, `CallJBody`, `ConstRunJ`, `ColumnJFree`) build in the default build
(root imports `ColumnJFree`), standard axioms; `fund_all`, `column_C_free`, `column_B_free`, `frag_run_free` no assumed
fact; `column_I_def` 3 facts as before; `column_J_def4` 4 facts. The stray `example … sorry` in `Inv.lean` is removed.

2026-11-21, `spine-machine7` (machine7; from `spine-machine6` 117a755e6): `OchrMeaning` green; `frag_run_free`,
`fragOpen_ff`, `fragRun`, `fragRunF`: standard axioms (no fact assumed).

2026-11-21, `spine-machine5` (machine5; `spine` aa410844 merged): `OchrMeaning` green; `column_C_free`,
`column_B_free`, `frag_run_ff` and the nine fragment facts proved so far: standard axioms.

2026-11-21 night, `spine-machine4` (machine4; `spine` 847f05ab and `spine-machine3` 761d0ce9 merged):
`OchrMeaning` green; `varEndInv`, `assignDerefInv`, `dropNoopInvM`, `column_B_free`, `column_C_free`
standard axioms.

2026-11-21 night, `spine-machine3` (machine3; `spine-lead9` f6c88026 merged): `OchrMeaning` green;
`invSteps`, `placeLocal_ff`, `column_C_free` (built explicitly until the root imports it), `seqInvR`
proved, standard axioms.

2026-11-21 night, `spine-machine2` (machine2; `spine` 63ca5e66 and `spine-lead8` 73ce48c3 merged): `OchrMeaning`
green; `DecTab.back`, `DropNoopInv`, `EvalInvR`, `SuccInvR`, `LetInvR`, `VarNumInv`, `BorrowNumInv`, `runs_expectTy_of_beq` proved
(`FormFacts` prints their axioms).

2026-11-21 evening, `spine-machine` 6ad1cd32e (after merging `spine` c0c95fb6 and `spine-lead7`; the root
imports `Steps/Machine/FormFacts`): `OchrMeaning` green. Since the merge with `spine` 1e226c6a the whole lane builds; `machineGrows` has NO
`sorry` (`#print axioms`: the three standard), all 118 steps proved on the merged checker (main's D102
to D114, the fuel-bounded loop and D103's `restoreNames` included); `decide_fuel_agree'` proved. What the
merge broke (repaired): five new block functions and ten changed signatures (regenerated), `pushTemp`'s
type and site (`notePush`), `located`'s split (`locatedCore`, `noteStateAt`), new leaves (`underProof`,
`neutralLookup`, `ctorNeedsCtx`, `inferFrom`, `inferablePos`, `fieldIsLeaf`, `restoreNames`, `lentInFields`),
a name clash (`paramDecls`), `evalCore`'s step now needs 4M heartbeats. D115 (to come on main) changes
`evalCall`, `callFn`, `runBodyCore`, `closeCall`, `evalCtor`, `joinEnds`: re-run the generator then.

### The orchestrator, 2026-12-22: the state of `Clean/` (the fifth induction, `MachineClean`'s proof): PARKED AND NOT BUILDING

Found while landing a change to the value invariant: the 44 modules under `Steps/Machine/Clean/` are imported by nothing
in the default target (`Ochr.Meaning` does not reach them), so NO acceptance run has built them. `MachineClean` is taken
as a hypothesis wherever it is used (`evalRetLFG_of_machineClean (hcl : MachineClean)`), so nothing checked rests on them.
Built on their own at the line's tip f2732ba62 (`lake build` of every module of the directory): 372 of 395 jobs reached;
FOUR modules fail and 23 jobs behind them are not built; 33 `sorry` declarations in what built. The failures:
- `Clean/JoinMark.lean`: imports `Ochr.Meaning.Steps.JoinSegs`, a file deleted on 2026-12-15 (e9e0cd103, the merge's
  deletions for D183);
- `Clean/Loops.lean` (386): `Ochr.sealedType?` no longer exists (D182 made it `sealedType`); two errors follow at 431;
- `Clean/EvalType.lean` (56): two timeouts at the default heartbeats; (100) unknown constant `evalType_succ'`;
- `Clean/Attack.lean` (943, 948, 973): three pinned expressions no longer evaluate to `true`; (960) a program now
  rejected ("a borrow of a borrow-typed place").
So this work has not built since the merge of 15 December at the latest; it was not broken by the changes of 19 to 22
December alone. Nobody is working on it. Whoever resumes it: rebuild the directory first and repair these four before
anything else; and put its top module under a target that an acceptance run builds, so that it cannot rot unseen again.
