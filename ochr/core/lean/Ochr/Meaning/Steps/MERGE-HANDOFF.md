# The merge of main's D180 to D184 into the proof line (merge1; branch `spine-merge1`, worktree `../ochre-merge1`)

Delete this file when the work it lists is done. A successor continues from this file alone.

## What the merge is

The proof line (`origin/spine` 53d75f3c4, built against main's checker of 9 December) merged with main cf776adeb (D180, D178's amendment, D181, D182, D183, D184; the self-checking mode D185 was WITHDRAWN, main 5284c6ac6 reverts it, and main 5e58cf957 is merged too: the checker's code is cf776adeb's byte for byte). Rules (the orchestrator's brief, as amended 2026-12-14): (R1) a statement about a function the checker no longer has is DELETED with what exists only for it; (R2) a proof that merely broke becomes `sorry` under a tag `-- MERGE(D18x): <what changed>`; (R3) the four generated inductions are regenerated; (R4 as replaced) `MachineClean` STAYS the lead lane's named hypothesis, its induction `Steps/Machine/Clean/**` is PARKED (not built, not deleted); (R5) CANCELLED: `EntryC` untouched; (R6) three new named facts; (R7) the model untouched; (R8) the sweep compiles, `OPEN.md` marks deleted rows.

## Where the build stands (keep this section current)

- PHASE 1 DONE (commit "PHASE 1 done"): on cf776adeb's checker the four inductions `machineGrows`, `machineKeeps`, `machineTemps`, `machineQuiet` regenerated and built green, no `sorry` in their modules (times: Keeps/StepCall 9 min, Temps/StepEval 4 min, Temps/HC_callFn 37 min).
- Then main 5f983e56a merged (D186: `Obs.detachEnv`, a pure function outside the block; `idType` runs the footprint and both observations on a private copy whose Ω is detached). No signature of the block changed (the generators reproduce every file byte for byte); `idType`'s step is in `StepTail` of each induction; a `privately` needs no hypothesis in the temporaries' and quiet tables (`tin_privately`, `qin_privately`) and is walked inside in the other two (the detachment is a `modify` of Ω, which touches no table).
- The rebuild after D186 runs as `…/scratchpad/merge1/phase2a.sh` (log `phase2a.log`, one line per stage, per-stage logs `p2_*.log`): the checker, the four inductions (heavy modules one at a time), the heavy machine modules that import the lead lane, one at a time, then the whole default target.
- Lead lane: R1 deletions made (below); its first build is the chain's last stage.

## The generators (R3) and what they learned

`Steps/Machine/gen/` (`gen.py`, `gen2.py`, `regen.py`: paths are the old worktree's, `ochre-machine`; run copies with this worktree's paths, e.g. `…/scratchpad/merge1/gen/`), then `python3 Keeps/gen/keeps.py`, `python3 Temps/gen/genih.py && python3 Temps/gen/temps.py && python3 Temps/gen/all.py`, `python3 Temps/Quiet/gen/closure.py && python3 Temps/Quiet/gen/quiet.py` (all from `Steps/Machine`), then paste `fields.lean` into `IH.lean`'s structure. New at this merge:
- the block lost `sealedType?`, `sealedResultType?` (D182), `joinEnds`, `blockEntry` (D183, D184); gained `sealedType` (D182), `blockCall` (D183; its arms' hypothesis as `splitArmsThenClose`'s, `gen2.py`'s `HYP`); `evalCall`, `callFn`, `runBody`, `runBodyCore` take `blockRun`; `closeBlock` takes `unchecked`; `splitArmsThenClose`/`splitThenClose` take an optional unknown.
- `sealedType`'s unfolding times out at both fuels (its do-block with local `bad`/`call`/`fill`): `regen.py` writes `sealedType_succ` (an `rfl` equation, as `evalType_succ`) and the zero's `rfl` to `privately (unlocated (exhausted …))`; `keeps.py` drops the reused equation; `temps.py`'s and `quiet.py`'s `ZOPEN` open the zero with a `show` of the same.
- Temps' hand roles `HC_callFn`, `HC_evalCall`, `HC_runBody`, `HC_runBodyCore`: statements restated to the generated fields (one more binder, `blockRun`), proofs unchanged.
- The quiet closure: `sealedType?` → `sealedType`; nothing else in or out (37 fields).

## Deletions (R1)

| file | declaration(s) | decision |
|---|---|---|
| `Steps/MasterMatchSevStep.lean` (whole file) | `stepMatchSev_val`, `sevVal_coreK`, `EntryKeepsG` (row 181), `NoLendAt`, `matchEntry_lend_id`, `grows_joinAfter`, `runT_matchSev_none` | D183 (the arm in place inside `joinEnds`) |
| `Steps/MasterMatchLendStep.lean` (whole file) | `stepMatchSev_lend` (row 196) and its lemmas | D183 (`joinEnds`' lending) |
| `Steps/MasterMatchLendDone.lean` (whole file) | `stepMatchSev_lend8` | D183 |
| `Steps/MatchLend.lean` (whole file) | `JoinMarkG` (65), `ReservedKeptG` (66), `JoinLendG` (67), `QuietMarkReservedG` (192), `QuietLendResultG` (193), `MarkKeepsG` (194), `LendKeepsG` (195), `Reserved`, `MarksAre`, `EvalAtWhen`, `KnownNonTail`, `MatchKnownDerivation`, the model lemmas of the entry's lending used only there (`sgood_entryLend`, `rel_setLent`, `rel_entryLend`, `mem_entryLend_lent`) | D183 (`joinEnds`' marking and lending, the reserved label) |
| `Steps/JoinSegs.lean` (whole file) | `markReserved`, `lendResult` (verbatim copies of `joinEnds`' segments) | D183 |
| `Steps/Machine/MatchSevInv.lean` (whole file) | `runs_joinEnds_inv`, `runs_joinDrop_inv`, `runs_pushDropsNil` (used only by the deleted steps) | D183 |
| `Steps/Machine/Temps/Quiet/JoinDischarge.lean` (whole file) | `quietMarkReservedG`, `quietLendResultG`, `markKeepsG`, `lendKeepsG` (proofs of rows 192-195) | D183 |
| `Regress/JoinFacts.lean` (whole file) | the join facts satisfied at `W1` | D183 |
| `Steps/MasterMatch.lean` | `MatchEntryG` (row 179: [Entry] at a known constructor, `blockEntry` against `matchEntry`); the note on `JoinLendG` | D183 |
| `Steps/MachineMono.lean` | `grows_blockEntry` (and its line in the `grows` closer) | D183, D184 |
| `Steps/EqJAsm.lean` | `jArm`, `grows_jArm`, `J_split` (already `sorry`), `J_entry`, `J_arm`: `J`'s in-place computing path | D184 |
| `Regress/EntryCheck.lean` | `ckEntry` and its guard (the scrutinee's access then `blockEntry`) | D183 |
| `Ochr/Meaning.lean` | the imports of `Steps/Machine/Clean/**` (PARKED, not deleted) | R4 as replaced |

`Regress/JoinOrder.lean` imported `MatchLend` for its imports only: now `MasterMatch` and `FrameMatch`.

## Tagged `sorry`s (R2)

| file | declaration | tag | kind |
|---|---|---|---|
| `Steps/Machine/MatchOneInv.lean` | `matchValInv_gen` (statement restated: the several-constructor branch is `joinDrop` at tail, else `scrutType` then `blockCall`) | `MERGE(D183)` | MECHANICAL: the one-constructor branch is unchanged; the unfolding proof needs its several-constructor case re-walked through the new `if tail … else …` |
| `Steps/EqJAsm.lean` | `J_step_asm` | `MERGE(D184)` | NEEDS DESIGN: a computing `J` is its block's call; the step is now `closeBlock`'s call (the [Call] case), as `BlockCallMeansMatchG` for a match |

## New named facts (R6), `Steps/MergeFacts.lean`

- `BlockCallMeansMatchG` (D183): a non-tail match on several constructors (or on a number) simulates the reference's match, as a `CoreSimK` at its class; the induction hypothesis a premise. To be replaced by a change of the reference (lead95's study), not proved as stated.
- `SealedTypeReadG` (D182): the type `sealedType` reads means the reference's `valT` of the sealed value.
- `UncheckedCloseArgsG` (D182's debt): a call closed off in a run that is not type-checking has its arguments members along the callee's type (`ArgsMember`), in `closeCall_step_stmt`'s form.

## Corrections to the brief

- `stepMatchOne_val` and `stepMatchOne_unk` are NOT dead: the one-constructor match still runs its arm in place on cf776adeb (D93), no block, no join.

## Notes for the model (R7: not changed)

- The reference semantics (`Run.lean`: `matchEntry`, `entryLend`, `entrySnapshot`; `BlockCaps.lean`) still models a non-tail match on a known constructor by the old rule 2 (the arm in place, its entry, the lending at a reserved label), which the checker no longer has (D183). RULED IN PRINCIPLE by the orchestrator (2026-12-15): the reference should make the block's call too, so that `BlockCallMeansMatchG` becomes an instance of the call step; lead95 studies it on paper. Until then the fact stays as stated.
