# The merge of main's D180 to D186 into the proof line (merge1; branch `spine-merge1`, worktree `../ochre-merge1`)

Delete this file when the work it lists is done. A successor continues from this file alone.

## What the merge is

The proof line (`origin/spine` 53d75f3c4, built against main's checker of 9 December) merged with main up to 5f983e56a: D180, D178's amendment, D181, D182 (a sealed program's type read off its text), D183 (a non-tail match is its block's call on every path), D184 (a computing `J` is its block's call), D186 (`Id`'s observation detached from the frames below). D185 (the self-checking mode) was merged by mistake first, then WITHDRAWN on main (5284c6ac6 reverts it); this branch was re-made on cf776adeb (main just before D185) and then merged main's tip, so the checker here is main's 5f983e56a byte for byte.

The rules (the orchestrator's brief, as amended 2026-12-14): (R1) a statement about a function the checker no longer has is DELETED with what exists only for it; (R2) a proof that merely broke becomes `sorry` under `-- MERGE(D18x): <what changed>`; (R3) the four generated inductions are regenerated; (R4 as replaced) `MachineClean` STAYS the lead lane's named hypothesis, its induction `Steps/Machine/Clean/**` is PARKED; (R5) CANCELLED, `EntryC` untouched; (R6) three new named facts; (R7) the model untouched; (R8) the sweep compiles, `OPEN.md` marks deleted rows, `Scratch/map81.py` runs. And (2026-12-15): anything in the lead lane about a non-tail several-constructor match, a stuck block or `closeBlock`'s typed path is NOT repaired but `sorry` at once under `-- MERGE(D183/D187): the block's design is still moving` (D187 is coming: a typed block's arms checked as the block's renamed body in its frame; the reference will follow).

## WHERE THE BUILD STANDS (2026-12-15, merge1's stop)

- **`origin/spine` = `spine-merge1` = 03dc559ea** (the merge accepted by the orchestrator, then `matchValInv_gen` re-proved). The checker in it is main 5f983e56a's (up to D186). NOT yet merged: main a4d6c98e7 (D187: the checker is ab154d505's; the last commit is documents).
- **THE DEFAULT TARGET IS GREEN** (`lake build` in `ochr/core/lean`: 823 jobs, exit 0): the checker, `OchrExamples` (every verdict asserted), `OchrMeaning` (the whole proof line, `Clean/` parked out of it). `lake build sweep` green.
- **The whole check PASSED** on b9ba4857e (`…/scratchpad/merge1/land.sh`, log `land.log`, the orchestrator's reading): "EXIT build 0 sweep 0", "evalat: no violation at a gated run"; the only rows violated at gated runs are E15 and T15 with the same counts as on the old line (165/132, 57/51). The map (`land_map.txt`): proved 8.5% (11,422 of 134,403 covered runs), no untested or false fact 23.3%, strict 0.7%; the match on an inductive derived at 2,075 of 6,062 runs (was 5,799 of 5,867: the several-constructor non-tail runs lost their derived steps with D183).
- **The four whole-checker inductions are PROVED on the checker up to D186** (regenerated, no `sorry` in any of their modules): `machineGrows` (`Steps/Machine/All`), `machineKeeps` (`Keeps/All`), `machineTemps` (`Temps/All`), `machineQuiet` (`Temps/Quiet/All`).
- **`sorry` count** (declarations, the build's warnings "declaration uses `sorry`"): **130 now, 132 before** (the landing build of 53d75f3c4's line). By lane: lead lane 127 (before 130), machine lane 1 (before 0: `matchValInv_sev`, stated with no consumer), the checker's own 2 (`Ochr/Consistency.lean`, `Ochr/StabilitySig.lean`, unchanged). The difference: `EqJAsm` 18 → 15 (`J_split`, `J_entry`, `J_arm` deleted with `J`'s in-place path; `J_step_asm`, counted before for its inner `sorry`s, is now a whole `sorry`), `Machine/MatchOneInv` 0 → 1. The deleted files held no `sorry`. `#print axioms` (the standard three only): `stepMatchOne_val`, `stepMatchOne_unk`, `matchOneInvD`, `matchValInv_gen`.

## WHAT THE NEXT AGENT DOES: MERGE D187 (main a4d6c98e7)

D187 (read its entry in `ochr/core/DECISIONS.md` on main and the diff of `Machine.lean` at cb2a3d06c by declaration): in a type-checking run a block's arms are checked as the block's renamed body in the block's own frame: `closeBlock` now evaluates the arguments, pushes the block's frame, binds the parameters, runs `markCapRec`, checks each arm there, makes the frame's return and pops. `closeBlock`, `splitArmsThenClose`, `blockCall` change. The orchestrator's rules stand: R1, R2, R8 as in this merge; anything in the lead lane about a block (a non-tail several-constructor match, a stuck block, `closeBlock`'s typed path): `sorry` at once under `-- MERGE(D183/D187): the block's design is still moving`, no repair. Another agent (`lead96`, `../ochre-lead96`, branch `spine-lead96`, cores 9-14) re-founds the reference's `runT` and adds the block to the reference: do not touch `Run.lean` or the model modules outside `Steps/`; keep builds to cores 0-8 and 15-19.

1. A worktree by hand off `origin/spine` (`git worktree add ../ochre-<name> -b spine-<name> origin/spine`), its `.lake` seeded from `../ochre-merge1/ochr/core/lean/.lake` (`cp --reflink=always -r`: same toolchain, everything built at 03dc559ea), then `git merge origin/main` (expect conflicts in documents only), then `lake build Ochr Ochr:shared` (about one minute for `Machine.lean`; six with everything below it).
2. Regenerate the four inductions (the scripts below), then build in this ORDER, heavy modules ONE AT A TIME (each wants up to 10 GB; `free -g` "available" 20 or more before each), the whole chain under `nohup`: merge1's chain `…/scratchpad/merge1/phase2a.sh` is the template (stages: the checker; Grows' light steps together; `Machine.StepCall` alone; `Machine.All`; Keeps' and Temps' light steps and `Temps.Quiet.All` together; `Keeps.StepEval`; `Keeps.StepCall`; `Keeps.All`; `Temps.StepEval`; `Temps.HC_callFn`; `Temps.All`; then the eleven machine modules that import the lead lane one at a time: `DecideFuel StaticJoinKeep FragEnds CallJEval CheckItem CheckIndSpec NoStuck NoVal TailOther Temps.CallFacts Temps.LoanFree`; then the default target). Times measured here: Grows' StepCall 10 min, Keeps' StepCall 9-10 min, Temps' StepEval 4 min, Temps' HC_callFn 37-39 min, Grows' light steps 2 min, every other stage under 3 min; the default target after them about 2 min. Change the script's `cd` and paths to your worktree and scratch folder.
3. Then the lead lane by its build errors, in layers (fix a layer, build the named modules of the next; `…/scratchpad/merge1/b.sh <modules>` prints the errors and the result: change its `cd`). In this merge the breaks were few and shallow: signature changes (a new argument with a default is invisible to statements, a changed return type is not), regress and probe pins of verdicts the decision changed, trace guards. The places a block change will touch, from this merge: `Steps/MachineMono.lean` (`grows_closeBlock`, `grows_closeBlock_of`: `closeBlock`'s arguments), `Steps/Machine/MatchOneInv.lean` (`matchValInv_sev`'s statement spells the several-constructor path), `Steps/MergeFacts.lean` (`BlockCallMeansMatchG`: a `CoreSimK`, no block function named: probably untouched), `Statements.closeBlock_step_stmt` and its users (the stuck block's step), `EqJAsm.J_stuck_bridge`, the sweep's rows on blocks, `SweepProbes` and the regress files with stuck blocks (`Regress/*Block*`, `UnrunArmPlace`, `EntryCheck`).
4. The whole check: `…/scratchpad/merge1/land.sh` (change its `cd` and `S`): build, `lake build sweep`, `lake exe sweep --evalat --private` (about an hour and a half here), `Scratch/map81.py`; read "evalat:" (no violation at a gated run) and the rows violated at gated runs (E15 and T15 at 165/132 and 57/51 are the old line's, not new). Push your branch; the orchestrator rebuilds; then fast-forward `spine` (`git push origin <sha>:spine`, refused if not a fast-forward).

## The generators (R3) and what they learned

`Steps/Machine/gen/` (`gen.py`, `gen2.py`, `regen.py`, updated in the repo by this merge; their hard-wired paths are an old worktree's, `ochre-machine`: run copies with your worktree's paths, e.g. `sed "s#ochre-machine#ochre-<yours>#g"` into a scratch folder; merge1's copies, with `ochre-merge1`'s paths, are `…/scratchpad/merge1/gen/`, with the block's signatures before and after this merge in `old.txt`/`new.txt`: `diff` a fresh `gen.py` run against `new.txt` to see what D187 changed), then, from `Steps/Machine`: `python3 Keeps/gen/keeps.py`; `python3 Temps/gen/genih.py && python3 Temps/gen/temps.py && python3 Temps/gen/all.py`; `python3 Temps/Quiet/gen/closure.py && python3 Temps/Quiet/gen/quiet.py`; and paste `fields.lean` into `IH.lean`'s structure. Then build each induction's light steps together and its heavy step modules ONE AT A TIME (the memory rule). New at this merge:
- the block lost `sealedType?`, `sealedResultType?` (D182), `joinEnds`, `blockEntry` (D183, D184); gained `sealedType` (D182) and `blockCall` (D183; its arms' hypothesis as `splitArmsThenClose`'s, `gen2.py`'s `HYP`); `evalCall`, `callFn`, `runBody`, `runBodyCore` take `blockRun`; `closeBlock` takes `unchecked`; `splitArmsThenClose`/`splitThenClose` take an optional unknown. D186 changed no signature (the generators reproduce every file); `Obs.detachEnv` is a pure function outside the block; `idType`'s private copy with Ω replaced needs nothing new (`tin_privately`, `qin_privately` take no hypothesis; Grows and Keeps walk inside, the detachment a `modify` of Ω).
- `sealedType`'s unfolding times out at both fuels: `regen.py` writes `sealedType_succ` (an `rfl` equation, as `evalType_succ`) and the zero's `rfl` to `privately (unlocated (exhausted …))`; `keeps.py` drops the reused equation; `temps.py`'s `ZOPEN` opens the zero with a `show`; `quiet.py` opens step and zero with `exact qin_privately` (the quiet modules do not import `Machine/StepTypes`).
- Temps' hand roles `HC_callFn`, `HC_evalCall`, `HC_runBody`, `HC_runBodyCore`: statements restated to the generated fields (one more binder, `blockRun`), proofs unchanged.
- The quiet closure: `sealedType?` → `sealedType`; nothing else in or out (37 fields).

## Deletions (R1)

| file | declaration(s) | decision |
|---|---|---|
| `Steps/MasterMatchSevStep.lean` (whole) | `stepMatchSev_val`, `sevVal_coreK`, `EntryKeepsG` (row 181), `NoLendAt`, `matchEntry_lend_id`, `grows_joinAfter`, `runT_matchSev_none` | D183 (the arm in place inside `joinEnds`) |
| `Steps/MasterMatchLendStep.lean` (whole) | `stepMatchSev_lend` (row 196) and its lemmas | D183 (`joinEnds`' lending) |
| `Steps/MasterMatchLendDone.lean` (whole) | `stepMatchSev_lend8` | D183 |
| `Steps/MatchLend.lean` (whole) | `JoinMarkG` (65), `ReservedKeptG` (66), `JoinLendG` (67), `QuietMarkReservedG` (192), `QuietLendResultG` (193), `MarkKeepsG` (194), `LendKeepsG` (195), `Reserved`, `MarksAre`, `EvalAtWhen`, `KnownNonTail`, `MatchKnownDerivation`, the model lemmas of the entry's lending used only there (`sgood_entryLend`, `rel_setLent`, `rel_entryLend`, `mem_entryLend_lent`) | D183 (`joinEnds`' marking and lending, the reserved label) |
| `Steps/JoinSegs.lean` (whole) | `markReserved`, `lendResult` (copies of `joinEnds`' segments) | D183 |
| `Steps/Machine/MatchSevInv.lean` (whole) | `runs_joinEnds_inv`, `runs_joinDrop_inv`, `runs_pushDropsNil` (used only by the deleted steps) | D183 |
| `Steps/Machine/Temps/Quiet/JoinDischarge.lean` (whole) | `quietMarkReservedG`, `quietLendResultG`, `markKeepsG`, `lendKeepsG` (the proofs of rows 192-195) | D183 |
| `Steps/Machine/Temps/CallSegs.lean` (whole) | mc14's untied segments of the old `callFn` (`callFrontA`, `callMarks`, `callTail`, `callSetLater`, `callFnSeg`); imported by nothing but the root | D183 (`callFn`'s text changed; the segments were never tied) |
| `Regress/JoinFacts.lean` (whole) | the join facts satisfied at `W1` | D183 |
| `Regress/JoinSites.lean` (whole) | `W1`'s sites clause inside `joinEnds`' reserved-label region, the old lend | D183 |
| `Steps/MasterMatch.lean` | `MatchEntryG` (row 179: [Entry] at a known constructor, `blockEntry` against `matchEntry`); the note on `JoinLendG` | D183 |
| `Steps/MachineMono.lean` | `grows_blockEntry` (and its line in the `grows` closer) | D183, D184 |
| `Steps/EqJAsm.lean` | `jArm`, `grows_jArm`, `J_split` (already `sorry`), `J_entry`, `J_arm`: `J`'s in-place computing path | D184 |
| `Regress/EntryCheck.lean` | `ckEntry` and its guard (the scrutinee's access then `blockEntry`) | D183 |
| `Regress/DanglingMark.lean` | the guard on `joinEnds`' rule-2 marks at `V1`'s arm (the call's guard stays) | D183 |
| `Steps/DataBoxGuards.lean` | the guard on the in-place join's line "[Join] o dropped" at `DataProbeKnown.UseO` | D183 |
| `Ochr/Meaning.lean` | the imports of `Steps/Machine/Clean/**` (PARKED, not deleted: "to be regenerated and finished once the checker's text is stable; 43 of 120 steps were closed against the old checker") | R4 as replaced |

`Regress/JoinOrder.lean` imported `MatchLend` for its imports only: now `MasterMatch` and `FrameMatch`.

**Verdicts D183 changed, re-recorded** (a note at each; no proof touched): `Regress/PartialMoveDep.JK`, `Regress/JoinProbes.IdRefill` (re-initialising a moved place / a dependent field's index moved under the block's capture rule, D183's class 2), `Regress/ReRootExists.NotLentRead` (D90's gap EK, as main's `JoinPlaces.NotLentRead`): `def` → `reject def`.

## Tagged `sorry`s and restatements (R2)

| file | declaration | tag | class |
|---|---|---|---|
| `Steps/Machine/MatchOneInv.lean` | `matchValInv_sev` (NEW, stated: at several constructors the arm inside `joinDrop` in tail position, else the block's call; no consumer) | `MERGE(D183/D187)` | NEEDS DESIGN (the block still moves, D187). Its sibling `matchValInv_gen` was RESTATED to expose the arm's run only at one constructor (`d.ctors.length = 1 → Runs …`) and is PROVED again (the old unfolding proof, unchanged but its last step at each typing case), so `matchOneInvD`, `stepMatchOne_val`, `stepMatchOne_unk` rest on the standard axioms only |
| `Steps/EqJAsm.lean` | `J_step_asm` | `MERGE(D184)` | NEEDS DESIGN: a computing `J` is its block's call; the step becomes the block call's (the [Call] case, as `BlockCallMeansMatchG` for a match), after D187 |

Restated minimally (a binder or a component added; no new `sorry`): `Statements.runBody_step_stmt` (`MERGE(D183)`: `runBody` takes `blockRun` and returns the body's type; its proof `CallAsm.runBody_step_asm` passes them through unchanged), `CallAsm.runBody_front` (already `sorry`; `MERGE(D183)`), `CallAsm.callFn_front` (already `sorry`; the run in place's result `(w, wT)`, `MERGE(D183)`; `callFn_step_asm` calls the runBody step at `blockRun = none`), `Call.callOf_inPlace_rel` (already `sorry`), `DeepFitChecker.ParamRootFitG` (a stated fact, no consumer), `Regress/CloseCallStmt` (the old statement's run binds `(v, T?)`). One-line repairs: `MachineMono.grows_closeBlock_of` (`unchecked := none`), `TempsUniform.profM_callFn` (`machineTemps`' `callFn` field at `blockRun = none`).

## New named facts (R6), `Steps/MergeFacts.lean` (OPEN.md rows 211-213, "stated (merge1)")

- `BlockCallMeansMatchG` (D183): a non-tail match on several constructors (or on a number) simulates the reference's match, as a `CoreSimK` at its class; the induction hypothesis a premise. To be replaced by a change of the reference (lead95's study; the orchestrator's ruling in principle, 2026-12-15: the reference makes the block's call too, so that the fact becomes an instance of the call step), not proved as stated.
- `SealedTypeReadG` (D182): the type `sealedType` reads means the reference's `valT` of the sealed value. `ValAgreeG`'s and `ValRefG`'s statements are unchanged (they quantify over kinds); their sealed case is to be derived from this fact and the embedded value's arm's inversion (NEEDS A LEMMA: `.val (.sealed t)`'s typed run returns `sealedType`'s read).
- `UncheckedCloseArgsG` (D182's debt): a call closed off in a run that is not type-checking has its arguments members along the callee's type (`ArgsMember`), in `closeCall_step_stmt`'s form.

## The sweep and the map (R8)

- `Sweep.lean`, rows DELETED with the functions they test (D183): EN01, EN02, EN01b (`MatchEntryG`'s checker side and `EntryKeepsG` at `blockEntry`), EN03 (`MatchEntryG`'s captures), JM00, JM01 (`MarkKeepsG`), JM02 (`QuietMarkReservedG`), JM03 (`JoinMarkG`), JL01 (`LendKeepsG`), JL02 (`QuietLendResultG`); the map's case probe no longer runs `blockEntry`.
- `Sweep.lean`, rows RE-POINTED, not rebuilt (`MERGE(D182)`): every row that asked a sealed program's own typing (`sealedType?`) reads the type read off its text through the shim `sealedTypeQ` (VK01's sealed case, V09, V09b, HO02, `meansKind`); `RecCtx`'s comparison drops the deleted `tests` field.
- `SweepProbes.lean`: `MarkProbe.V3`, `LoanJ`, `LoanJ2`, `EtaE`, `SealE` re-recorded as `reject def` (D183); their closed calls `RunLoanJ`, `RunLoanJ2`, `RunEtaE`, `RunSealE` deleted.
- `OPEN.md`: rows 65, 66, 67, 179, 181, 182, 192, 193, 194, 195, 196 DELETED (D183); 204 DELETED (D182, replaced by row 211); rows 211-213 the new facts. D186 names no row (the pieces it makes unnecessary, resolved determination at call sites, the injectivity of backward functions, `Id`'s exclusion from the frame property, live in the paper and docs/18, not as named facts here).
- `Scratch/map81.py`: the derivations `stepMatchSev_val` and `stepMatchSev_lend8` removed from its table; it runs.

## Lessons not written elsewhere

- Two `lake build`s in one worktree at once race on the same modules: while a background chain builds, edit only files it will not reach (compute its import closure; the four inductions reach only `Statements` and `Slice/DecideKeep` of the lead lane), and build nothing.
- `pkill -f <script>` from a shell whose own command line names the script kills that shell too (exit 144): kill by pid.
- The generated walk (`grows_go` and its three siblings) needs an `rfl` equation for any function whose generated `unfold` times out (a big `do` block with local `let` functions, here `sealedType`); a function that is `privately …` at every fuel is opened by the private-copy lemma directly in the temporaries' and quiet tables.
- A default argument added to a checker function (`blockRun := none`, `unchecked := none`) leaves every statement that names the function unchanged; a changed RETURN type (`runBody`'s pair) breaks every statement about the function's run: restate with one more binder and the run at the pair.
- Program pins (`def`/`reject def` in regress files and `SweepProbes.lean`) break where the decision changed verdicts: re-record them with a note naming the decision's class (its DECISIONS entry lists the classes), and delete the closed calls of a definition now rejected.

## Corrections to the brief

- `stepMatchOne_val` and `stepMatchOne_unk` are NOT dead: the one-constructor match still runs its one arm in place on today's checker (D93), no block and no join. Kept; they build.

## Notes for the model (R7: not changed)

- The reference semantics (`Run.lean`: `matchEntry`, `entryLend`, `entrySnapshot`; `BlockCaps.lean`) still models a non-tail match on a known constructor by the old rule 2 (the arm in place, its entry, the lending at a reserved label). Ruled in principle (2026-12-15): the reference makes the block's call too; lead95 studies it. Until then `BlockCallMeansMatchG` stays as stated.
