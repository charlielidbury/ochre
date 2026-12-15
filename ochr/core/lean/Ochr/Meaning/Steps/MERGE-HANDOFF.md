# The merge of main's D180 to D187 into the proof line (merge1, then merge2 for D187; branch `spine-merge1`, worktree `../ochre-merge1`)

Delete this file when the work it lists is done. A successor continues from this file alone.

## What the merge is

The proof line (`origin/spine` 53d75f3c4, built against main's checker of 9 December) merged with main up to 5f983e56a: D180, D178's amendment, D181, D182 (a sealed program's type read off its text), D183 (a non-tail match is its block's call on every path), D184 (a computing `J` is its block's call), D186 (`Id`'s observation detached from the frames below). D185 (the self-checking mode) was merged by mistake first, then WITHDRAWN on main (5284c6ac6 reverts it); this branch was re-made on cf776adeb (main just before D185) and then merged main's tip, so the checker here is main's 5f983e56a byte for byte.

The rules (the orchestrator's brief, as amended 2026-12-14): (R1) a statement about a function the checker no longer has is DELETED with what exists only for it; (R2) a proof that merely broke becomes `sorry` under `-- MERGE(D18x): <what changed>`; (R3) the four generated inductions are regenerated; (R4 as replaced) `MachineClean` STAYS the lead lane's named hypothesis, its induction `Steps/Machine/Clean/**` is PARKED; (R5) CANCELLED, `EntryC` untouched; (R6) three new named facts; (R7) the model untouched; (R8) the sweep compiles, `OPEN.md` marks deleted rows, `Scratch/map81.py` runs. And (2026-12-15): anything in the lead lane about a non-tail several-constructor match, a stuck block or `closeBlock`'s typed path is NOT repaired but `sorry` at once under `-- MERGE(D183/D187): the block's design is still moving` (D187 is coming: a typed block's arms checked as the block's renamed body in its frame; the reference will follow).

## WHERE THE BUILD STANDS (2026-12-15, merge2's stop)

- **`spine-merge1`, its tip** (pushed; `origin/spine` is still D440's 53c007565 until the orchestrator fast-forwards it). The checker in it is main 1adeac5ed's (D187 and the refactor of the block's body into `Obs.lean`'s `blockSel`/`blockBody`) byte for byte, but the spine's own dev-tooling hook (`recordEvals`, lead77, in `Env.lean`, `Located.lean` and one line of `eval`), as at every merge. `spine-decouple` (lead97) is merged too: the four inductions' import closure holds no model module.
- **THE DEFAULT TARGET IS GREEN** (`lake build` in `ochr/core/lean`: 827 jobs, exit 0): the checker, `OchrExamples` (6,917 verdicts asserted), `OchrMeaning` (`Clean/` parked out of it). `lake build sweep SweepProbes` green.
- **The four whole-checker inductions are PROVED on D187's checker** (regenerated; no `sorry` in any of their modules; built one heavy module at a time by `…/scratchpad/merge2/phase2.sh`, log `phase2.log`: Grows' StepCall 10 min, Keeps' StepCall 8, Temps' StepEval 4, Temps' HC_callFn 36; `Temps.Quiet.All` is built inside the "keepsLight" stage).
- **`sorry` count** (declarations, the default target's warnings "declaration uses `sorry`", replayed ones included): **130, as before** (D440's 130), the same files and the same count per file (`…/scratchpad/merge2/sorry_files.txt`): lead lane 127, machine lane 1 (`matchValInv_sev`), the checker's own 2 (`Ochr/Consistency.lean`, `Ochr/StabilitySig.lean`). D187's merge added no `sorry`; it switched off six guards (below).
- **The whole check** (`…/scratchpad/merge2/land.sh`, log `land.log`): PASSED on 029395d9c (18:46): "EXIT build 0 sweep 0", "evalat: no violation at a gated run"; the only rows violated at gated runs are E15 and T15 with the old line's counts (165/132, 57/51). The map (`land_map.txt`, 136,433 covered runs): proved 8.4% (11,412), no untested or false fact 23.2% (31,692), strict 0.7% (999). The orchestrator's own rebuild of 029395d9c: 827 jobs green, 130 `sorry`, 6,917 verdicts. ACCEPTED; `spine` fast-forwarded to this line.

## WHAT THE NEXT AGENT DOES: THE NEXT MERGE (D188, in trial on main: a block's arm checked by `checkTail` in the block's frame; `BlockArm.check` goes)

1. Work in this worktree (its `.lake` is complete at the tip: `lead97` seeds its cache from it; do not delete it) or a fresh one seeded from it (`cp --reflink=always -r`). `git merge origin/main`; take main's checker byte for byte; build the checker and the examples.
2. Regenerate (the scripts below). Expect `closeBlock`'s arms hypothesis to change once more (`BlockArm` loses `check`: restate `HYP['closeBlock']` in `gen2.py` and the replacement in `keeps.py`; Temps and Quiet derive theirs) and `checkTail`/`checkTailAt` to be called from `closeBlock` (Temps gives those two NO claim, `genih.py`: if `closeBlock` now reaches them outside `inWorld`, its uniform temps role may need a hand proof; inside `inWorld` it needs nothing, `tin_inWorld` takes no hypothesis). THE HEAVY MODULES (Grows' and Keeps' `StepCall`, Temps' `StepEval`, `HC_callFn`) PEAK AT 18 GB: ASK THE ORCHESTRATOR BEFORE A CHAIN OF THEM; every build goes through `…/scratchpad/build.sh` (one build at a time across agents; exit 75 = not started, retry).
3. The lead lane by layers: in this merge only `MachineMono.grows_closeBlock_of` (the arms hypothesis), `MatchOneInv.matchValInv_sev` (`blockCall`'s arguments), regress guards on in-place arm states, and trace/text pins of blocks broke. RE-RECORD the six guards switched off below once the block settles (each is a comment under `MERGE(D183/D187)` with its old expectation).
4. The whole check (`…/scratchpad/merge2/land.sh`: its lake builds through the wrapper; the sweep binary run directly), then this file, `OPEN.md`, docs/31.

## D187's merge (merge2, 2026-12-15)

D187 (`DECISIONS.md` on main; the checker's code cb2a3d06c, the refactor 1adeac5ed): in a type-checking run a block's arms are checked as the block's renamed body in the block's own frame. `closeBlock` builds the parameters and arguments once, then per arm (in its world) evaluates the arguments as `evalCall` does, pushes the frame as `runBodyCore` does (`pushSelf`, `readingAgrees`, `pushBind`, `markCapRec`), makes the arm's world there (`BlockArm.setup` on the renamed body), checks the arm's term (`BlockArm.check`, `BlockArm.term` picks it out), makes the frame's return (D87 at the by-value parameters, `repackCheck` at the borrow parameters' contents and the result, `popBody`). Gone: the in-place arm runs, `bodyReturns` at each arm's end, D87 on the outer places, `armMoves` on the outer frame, the scrutinee place argument of `splitArmsThenClose` and `blockCall`. New K1 clauses (g'), (h), (i). The merge of `origin/main` made no conflict (twice: D187, then the refactor), nor did `spine-decouple`.

- **The generators:** `closeBlock`'s arms hypothesis restated (Grows: `(harms : ∀ a ∈ arms, (∀ b, GrowsIn tb (a.setup b)) ∧ ∀ t r, GrowsIn tb (a.check t r))`, `gen2.py`'s `HYP`; Keeps: `keeps.py`'s replacement; Temps and Quiet derive theirs from Keeps' text); `splitArmsThenClose`, `blockCall` lose `p` (read off the checker by `gen.py`). `splitArmsThenClose` builds its arms from `arms.zipIdx`, so the arm's builder is in `arms` only through `List.fst_mem_of_mem_zipIdx`: the four walk tactics (`Tactic.lean` of Grows, Keeps, Temps, Quiet) try it after `assumption` at a membership goal. The new arm loop needed nothing by hand (Grows and Keeps walk it; Temps and Quiet skip it, `inWorld` restoring the state). The quiet closure is unchanged (37 functions; `closeBlock` is not in it). The refactor and the decoupling reproduced every generated file.
- **The lead lane** broke in two layers, all at blocks: `MachineMono.grows_closeBlock_of` (restated, proved: a projection of `machineGrows`), `MatchOneInv.matchValInv_sev` (its statement drops `blockCall`'s `p`; still `sorry`), `Regress/ReRootExists` (four guards deleted, R1, below), `Steps/BlockGuards` and `Steps/RecDescAttack` (six guards switched off, below). Nothing else: no statement in `Statements.lean`, `EqJAsm`, `MergeFacts`, the sweep or `SweepProbes` names what D187 changed.

| file | guard(s) switched off under `MERGE(D183/D187): the block's design is still moving` (old expectation kept as a comment) | what D187 changed |
|---|---|---|
| `Steps/BlockGuards.lean` | `linesOfQ { derivation := true, trace := true }` (Q's derivation trace) | the arms' [Return] lines are made in the block's frame |
| `Steps/BlockGuards.lean` | `linesOfDef bodyWx`, `linesOfDef bodyWy` (W's stuck-block line), `(derivOfDef bodyWx).contains …` (W's fill) | a borrow parameter is named after its place, marked `&` (the block's text) |
| `Steps/RecDescAttack.lean` | `holes "TBB"`'s `x`, `holes "NU"`'s `r` (a sealed block's text) | the same naming |

## The generators (R3) and what they learned

`Steps/Machine/gen/` (`gen.py`, `gen2.py`, `regen.py`, updated in the repo by this merge; their hard-wired paths are an old worktree's, `ochre-machine`: run copies with your worktree's paths, e.g. `sed "s#ochre-machine#ochre-<yours>#g"` into a scratch folder; merge1's copies, with `ochre-merge1`'s paths, are `…/scratchpad/merge1/gen/`, with the block's signatures before and after this merge in `old.txt`/`new.txt`: `diff` a fresh `gen.py` run against `new.txt` to see what D187 changed), then, from `Steps/Machine`: `python3 Keeps/gen/keeps.py`; `python3 Temps/gen/genih.py && python3 Temps/gen/temps.py && python3 Temps/gen/all.py`; `python3 Temps/Quiet/gen/closure.py && python3 Temps/Quiet/gen/quiet.py`; and paste `fields.lean` into `IH.lean`'s structure. Then build each induction's light steps together and its heavy step modules ONE AT A TIME (the memory rule). New at D187 (merge2): see "D187's merge" above (the arms hypothesis, `fst_mem_of_mem_zipIdx` in the walks). New at merge1's merge:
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
| `Regress/ReRootExists.lean` | its four guards on the checker's state at the end of `LentAt`'s first arm RUN IN PLACE (`movedPlace((c.0).0)` there) and the defs only they used (`valOf`, `lentWhole`, `armSt`, `cIdx`, `c0`, `c00`, `after`); the program pins stand (merge2) | D187 (no arm runs in place) |
| `Regress/DanglingMark.lean` | the guard on `joinEnds`' rule-2 marks at `V1`'s arm (the call's guard stays) | D183 |
| `Steps/DataBoxGuards.lean` | the guard on the in-place join's line "[Join] o dropped" at `DataProbeKnown.UseO` | D183 |
| `Ochr/Meaning.lean` | the imports of `Steps/Machine/Clean/**` (PARKED, not deleted: "to be regenerated and finished once the checker's text is stable; 43 of 120 steps were closed against the old checker") | R4 as replaced |

`Regress/JoinOrder.lean` imported `MatchLend` for its imports only: now `MasterMatch` and `FrameMatch`.

**Verdicts D183 changed, re-recorded** (a note at each; no proof touched): `Regress/PartialMoveDep.JK`, `Regress/JoinProbes.IdRefill` (re-initialising a moved place / a dependent field's index moved under the block's capture rule, D183's class 2), `Regress/ReRootExists.NotLentRead` (D90's gap EK, as main's `JoinPlaces.NotLentRead`): `def` → `reject def`.

## Tagged `sorry`s and restatements (R2)

| file | declaration | tag | class |
|---|---|---|---|
| `Steps/Machine/MatchOneInv.lean` | `matchValInv_sev` (merge2: `blockCall` without `p`, D187; NEW at merge1, stated: at several constructors the arm inside `joinDrop` in tail position, else the block's call; no consumer) | `MERGE(D183/D187)` | NEEDS DESIGN (the block still moves, D187). Its sibling `matchValInv_gen` was RESTATED to expose the arm's run only at one constructor (`d.ctors.length = 1 → Runs …`) and is PROVED again (the old unfolding proof, unchanged but its last step at each typing case), so `matchOneInvD`, `stepMatchOne_val`, `stepMatchOne_unk` rest on the standard axioms only |
| `Steps/EqJAsm.lean` | `J_step_asm` | `MERGE(D184)` | NEEDS DESIGN: a computing `J` is its block's call; the step becomes the block call's (the [Call] case, as `BlockCallMeansMatchG` for a match), after D187 |

Restated minimally (a binder or a component added; no new `sorry`): `Statements.runBody_step_stmt` (`MERGE(D183)`: `runBody` takes `blockRun` and returns the body's type; its proof `CallAsm.runBody_step_asm` passes them through unchanged), `CallAsm.runBody_front` (already `sorry`; `MERGE(D183)`), `CallAsm.callFn_front` (already `sorry`; the run in place's result `(w, wT)`, `MERGE(D183)`; `callFn_step_asm` calls the runBody step at `blockRun = none`), `Call.callOf_inPlace_rel` (already `sorry`), `DeepFitChecker.ParamRootFitG` (a stated fact, no consumer), `Regress/CloseCallStmt` (the old statement's run binds `(v, T?)`). One-line repairs: `MachineMono.grows_closeBlock_of` (`unchecked := none`; merge2, D187: its arms hypothesis at the new `BlockArm`, `setup` at every body, `check` at every term), `TempsUniform.profM_callFn` (`machineTemps`' `callFn` field at `blockRun = none`).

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
