# The merge of main's D180 to D186 into the proof line (merge1; branch `spine-merge1`, worktree `../ochre-merge1`)

Delete this file when the work it lists is done. A successor continues from this file alone.

## What the merge is

The proof line (`origin/spine` 53d75f3c4, built against main's checker of 9 December) merged with main up to 5f983e56a: D180, D178's amendment, D181, D182 (a sealed program's type read off its text), D183 (a non-tail match is its block's call on every path), D184 (a computing `J` is its block's call), D186 (`Id`'s observation detached from the frames below). D185 (the self-checking mode) was merged by mistake first, then WITHDRAWN on main (5284c6ac6 reverts it); this branch was re-made on cf776adeb (main just before D185) and then merged main's tip, so the checker here is main's 5f983e56a byte for byte.

The rules (the orchestrator's brief, as amended 2026-12-14): (R1) a statement about a function the checker no longer has is DELETED with what exists only for it; (R2) a proof that merely broke becomes `sorry` under `-- MERGE(D18x): <what changed>`; (R3) the four generated inductions are regenerated; (R4 as replaced) `MachineClean` STAYS the lead lane's named hypothesis, its induction `Steps/Machine/Clean/**` is PARKED; (R5) CANCELLED, `EntryC` untouched; (R6) three new named facts; (R7) the model untouched; (R8) the sweep compiles, `OPEN.md` marks deleted rows, `Scratch/map81.py` runs. And (2026-12-15): anything in the lead lane about a non-tail several-constructor match, a stuck block or `closeBlock`'s typed path is NOT repaired but `sorry` at once under `-- MERGE(D183/D187): the block's design is still moving` (D187 is coming: a typed block's arms checked as the block's renamed body in its frame; the reference will follow).

## WHERE THE BUILD STANDS (2026-12-15)

- **THE DEFAULT TARGET IS GREEN** (`lake build` in `ochr/core/lean`: 823 jobs, exit 0): the checker, `OchrExamples` (every verdict asserted), `OchrMeaning` (the whole proof line, `Clean/` parked out of it).
- **The four whole-checker inductions are PROVED on today's checker** (regenerated, no `sorry` in any of their modules): `machineGrows` (`Steps/Machine/All`), `machineKeeps` (`Keeps/All`), `machineTemps` (`Temps/All`), `machineQuiet` (`Temps/Quiet/All`). Build times here: Grows/StepCall 10 min, Keeps/StepCall 9-10 min, Temps/StepEval 4 min, Temps/HC_callFn 37-39 min; the lead-lane-importing heavy modules (CallJEval, CheckItem, CheckIndSpec, NoStuck, NoVal, FragEnds, TailOther 2.5 min, Temps/CallFacts 2.5 min, Temps/LoanFree) each under 3 min.
- **`lake build sweep` is GREEN** (Sweep.lean and SweepProbes.lean).
- The whole check (`…/scratchpad/merge1/land.sh`: build, sweep build, `lake exe sweep --evalat --private`, the map) was started under nohup at the end of merge1's life; its log is `…/scratchpad/merge1/land.log` ("EXIT build B sweep W" at the end), the sweep's output `land_sweep.txt`, the map `land_map.txt`. Read them first: a sweep row that now fires is the first thing to look at.
- **`sorry` count** (declarations, the build's warnings "declaration uses `sorry`"): **130 now, 132 before** (the landing build of 53d75f3c4's line, mc14/lead94). By lane: lead lane 127 (before 130), machine lane 1 (before 0), the checker's own 2 (`Ochr/Consistency.lean`, `Ochr/StabilitySig.lean`, unchanged). The difference: `EqJAsm` 18 → 15 (`J_split`, `J_entry`, `J_arm` deleted with `J`'s in-place path; `J_step_asm`, counted before for its inner `sorry`s, is now a whole `sorry`), `Machine/MatchOneInv` 0 → 1 (`matchValInv_gen`). The deleted files held no `sorry` (their steps were derived from named facts taken as hypotheses).

## WHAT THE NEXT AGENT DOES FIRST

1. Read `land.log` (the whole check's result). If the sweep or the map fails to run, that is R8 work (the sweep rows re-pointed by the shim `sealedTypeQ` are the likeliest place).
2. When D187 lands on main: merge it; regenerate the four inductions with the scripts (below; expect `closeBlock`, `splitArmsThenClose`, `blockCall` to change); then the lead lane by its build errors, every break about a block `sorry` under `MERGE(D183/D187)`.
3. The work this merge leaves OWED (the tagged `sorry`s and the new facts, below), in the orchestrator's order.

## The generators (R3) and what they learned

`Steps/Machine/gen/` (`gen.py`, `gen2.py`, `regen.py`: their hard-wired paths are the old worktree's, `ochre-machine`; run copies with your worktree's paths, as merge1 did in `…/scratchpad/merge1/gen/`), then, from `Steps/Machine`: `python3 Keeps/gen/keeps.py`; `python3 Temps/gen/genih.py && python3 Temps/gen/temps.py && python3 Temps/gen/all.py`; `python3 Temps/Quiet/gen/closure.py && python3 Temps/Quiet/gen/quiet.py`; and paste `fields.lean` into `IH.lean`'s structure. Then build each induction's light steps together and its heavy step modules ONE AT A TIME (the memory rule). New at this merge:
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
| `Steps/Machine/MatchOneInv.lean` | `matchValInv_gen` (statement RESTATED: the several-constructor branch is `joinDrop` at tail, else `scrutType` then `blockCall`; proof `sorry`) | `MERGE(D183/D187)` | NEEDS DESIGN for the several-constructor branch (the block still moves, D187); its one-constructor branch, all that `matchOneInvD` (PROVED before, now resting on this `sorry`) uses, is unchanged and MECHANICAL (the old unfolding proof, re-walked through the new `if tail … else …`) |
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

## Corrections to the brief

- `stepMatchOne_val` and `stepMatchOne_unk` are NOT dead: the one-constructor match still runs its one arm in place on today's checker (D93), no block and no join. Kept; they build.

## Notes for the model (R7: not changed)

- The reference semantics (`Run.lean`: `matchEntry`, `entryLend`, `entrySnapshot`; `BlockCaps.lean`) still models a non-tail match on a known constructor by the old rule 2 (the arm in place, its entry, the lending at a reserved label). Ruled in principle (2026-12-15): the reference makes the block's call too; lead95 studies it. Until then `BlockCallMeansMatchG` stays as stated.
