# The merge of main's D180 to D188 into the proof line (merge1; merge2 for D187, D188 and its fix; branch `spine-merge1`, worktree `../ochre-merge1`)

Delete this file when the work it lists is done. A successor continues from this file alone.

## What the merge is

The proof line (`origin/spine` 53d75f3c4, built against main's checker of 9 December) merged with main up to 5f983e56a: D180, D178's amendment, D181, D182 (a sealed program's type read off its text), D183 (a non-tail match is its block's call on every path), D184 (a computing `J` is its block's call), D186 (`Id`'s observation detached from the frames below). D185 (the self-checking mode) was merged by mistake first, then WITHDRAWN on main (5284c6ac6 reverts it); this branch was re-made on cf776adeb (main just before D185) and then merged main's tip, so the checker here is main's 5f983e56a byte for byte.

The rules (the orchestrator's brief, as amended 2026-12-14): (R1) a statement about a function the checker no longer has is DELETED with what exists only for it; (R2) a proof that merely broke becomes `sorry` under `-- MERGE(D18x): <what changed>`; (R3) the four generated inductions are regenerated; (R4 as replaced) `MachineClean` STAYS the lead lane's named hypothesis, its induction `Steps/Machine/Clean/**` is PARKED; (R5) CANCELLED, `EntryC` untouched; (R6) three new named facts; (R7) the model untouched; (R8) the sweep compiles, `OPEN.md` marks deleted rows, `Scratch/map81.py` runs. And (2026-12-15): anything in the lead lane about a non-tail several-constructor match, a stuck block or `closeBlock`'s typed path is NOT repaired but `sorry` at once under `-- MERGE(D183/D187): the block's design is still moving` (D187 is coming: a typed block's arms checked as the block's renamed body in its frame; the reference will follow).

## WHERE THE BUILD STANDS (2026-12-15 ~22:00, merge2's stop)

- **`spine-merge1` = 48b68d033 and after (documents only)**, pushed. The checker in it is main 1833aa3b4's (D188 and its fix 0df02db62; the last commit is documents) byte for byte but the spine's dev-tooling hook (`recordEvals`, lead77). `origin/spine` is D187's c0bba3da2 until the orchestrator's word to fast-forward.
- **THE DEFAULT TARGET IS GREEN ON THE REAL MODULES** (`lake build`: 827 jobs, exit 0; the checker, `OchrExamples` with 7,027 verdicts asserted, `OchrMeaning` with `Clean/` parked). `lake build sweep SweepProbes` green.
- **The four whole-checker inductions are PROVED on D188's fixed checker** (regenerated; no `sorry` in any of their modules): `…/scratchpad/merge2/phase3.sh` (every stage through the wrapper), log `phase3.log`, 21:52: Grows' StepCall 10 min, Keeps' StepCall 8, Temps' StepEval 4, Temps' HC_callFn 36, then the default target 5 min.
- **`sorry` count** (declarations, the default target's warnings, replayed ones included): **130**, the same files and per-file counts as D187's line and D440's (`…/scratchpad/merge2/sorry_files.txt`): lead lane 127, machine lane 1 (`matchValInv_sev`), the checker's own 2. D188's merge added none (`tailOtherInv`, stubbed for a while, is proved again).
- **The whole check** (`…/scratchpad/merge2/land.sh`, log `land.log`; it now also builds `SweepProbes` and counts INTERNAL there): RUNNING on 48b68d033 (started ~22:00); its result goes here. D187's whole check (029395d9c) PASSED; its logs are `d187_land*.txt`.

## WHAT THE NEXT AGENT DOES

Nothing of this merge, once the whole check passes and `spine` is fast-forwarded (the orchestrator's word); then delete this file or keep only its lessons. THE NEXT MERGE of a checker change: as here (R1-R8 below; the generators; the heavy chain only on the orchestrator's word, through `…/scratchpad/build.sh`); and BEFORE the change lands on main, RUN THE PROOF LINE'S CHECKER PROGRAMS AGAINST IT (the section below; the orchestrator's rule since D188's regression).

## D188's merge (merge2, 2026-12-15 evening)

**The regression and its fix.** D188's checker raised `INTERNAL [D84] an arm of a stuck match moves p.0, which the static join misses` on `SweepProbes.lean`'s `JoinDropAttacks87.EtaT` (an annotated non-tail match of PROPOSITION type whose arm's `let` prefix reads a place), a program of the proof line's corpus that the checker's own suite did not hold. Fixed on main as 0df02db62 (`closeBlock`: the match's declared reading read before the arms; a block of the erased class has each arm checked as a lemma's body is, `withErasedIf proofBlock <| checkTail …`; D84's per-path assertion `unless proofBlock`; the suite's `ReturnedBorrows.EtaClass`, 22 rows: 7,027). Merged here BEFORE it landed and the corpus run against it with the heavy modules' stand-ins: EtaT accepted again, nothing else moved, no INTERNAL. The generators reproduced every file on the fix (the walk needed nothing for `withErasedIf` or the moved read). Hence the rule: a checker change runs against the corpus below before it lands.


D188 (`DECISIONS.md` on main; code af47a97d0; `…/scratchpad/reports/checker39.md`, "For whoever merges D188"): inside a block tail position is the block's: each arm is checked by `checkTail` in the block's frame at the block's goal (`closeBlock`'s new `goal?`), the frame's return in `checkTail`'s continuation; `checkTail`/`checkTailAt` return each path's type and proof flag (`M (List (Value × Bool))`; `checkFix` discards it); `BlockArm` is `term`, `setup : Term → M Unit`; `blockHint` beside `blockRun` through `evalCall`, `callFn`, `runBody`, `runBodyCore`; an untyped match off tail hands its block its hint; the one-constructor match's arm takes the hint at tail only.

- **The generators:** `closeBlock`'s arms hypothesis `(harms : ∀ a ∈ arms, ∀ b, GrowsIn tb (a.setup b))` (`gen2.py`, `keeps.py`); `goal?`, `blockHint` read off the checker; Temps' hand roles `HC_callFn`, `HC_evalCall`, `HC_runBody`, `HC_runBodyCore` restated (one more binder, proofs unchanged). One real fix: `locatedTail` is generic in its result now, so the four walks' `locatedTail` lemmas (`growsIn_`, `keepsIn_`, `tin_`, `qin_locatedTail`) take `M α`. `checkTail` inside `closeBlock` needed nothing else (Grows and Keeps walk it with its continuation; Temps and Quiet skip the arm loop, `inWorld`).
- **The lead lane** (no new `sorry`):
  - every statement about a `checkTail` run takes the list (`…/scratchpad/merge2/ctail.py`: an implicit `{pt_h}` before a hypothesis, `∀ {pt}` before an implication, a `pt` in an existential): `FormTail.TailSim`, `Statements.generic_good_stmt`, `checkTail_step_stmt`, `TailMatchNatInv`, `TailMatchIndInv`, `TailOtherInv`, `FixRunP`, `FixRunR`, `FixCheckAt`/`FixNCheckAt` (an `∃ pt`), the `R`/`Idn`/`Sn`/`L` check inversions (and `checkFix`'s `discard`, `runs_discard_inv`); their users' intro lists and patterns take one more slot;
  - `Machine/TailOther.tailOtherInv` re-proved (the leaf reads the flags, runs `k`, returns its list);
  - `TempsUniform.profM_callFn` (`blockHint := none`), `DeepFitChecker.ParamRootFitG` (takes `blockHint`; stated, no consumer), `MachineMono.grows_closeBlock_of` (setup only, any `goal?`);
  - the one-constructor match: `runs_evalCore_matchInd` (untyped, the match is handed its hint), `matchValInv_gen`/`matchValInv_sev` and `MasterMatchOne`'s arm (`if typed || !tail then none else E`), `matchOneVal_mi`.
- **Deleted (FALSE since D188, no consumer):** `HintSites.UntypedMatchNatArmNoHint`, `UntypedMatchIndArmNoHint` and their proofs (`Machine/HintFacts`: `rml_untyped_matchNat`, `rml_untyped_matchInd`, `untypedMatchNatArmNoHint`, `untypedMatchIndArmNoHint`). WHAT REPLACES THEM under D188's goal rule (an untyped non-tail match hands its block the hint its context hands it), NOT STATED: (i) at a match that is a block (several constructors, or a number): `evalCore (n + 1) false (.matchNat p z u) hint` runs `blockCall n false (.matchNat p z u) … hint`, i.e. `closeBlock … (unchecked := some (want, hint))`, whose call runs the block's body at `hint` (`runBodyCore`'s `blockRun`), and the same for `.matchInd` at several constructors; (ii) at one constructor (no block) the old fact's conclusion should still hold: the arm runs at `if typed || !tail then none else E`, so an untyped run off tail runs its arm at no hint whatever it is handed (by reading; NOT proved, and the iff may fail at the budget: on an unknown scrutinee D93's path runs `expected.mapM (substV …)` on the hint before recursing). Consumer of (i): the untyped step of a non-tail block match (none derived since D183; `BlockCallMeansMatchG`'s class, row 212) and, on the reference's side, the re-founded `runT`'s block call (lead97), which must run the block's body at the same hint (the goal in a typed run, the context's hint in an untyped one). Consumer of (ii): the one-constructor match's untyped step (`stepMatchOne_val`/`_unk` go through `matchValInv_gen` instead, so none today).
- **Pins re-recorded:** `HintSites`' two `tMatchNatN` pins (flipped back: `N` records `Nat`); `ProofMatchAttack.LE4`'s reason (D45: its proof match is at the tail of a block's arm); the six block-output guards switched off at D187 (`BlockGuards` 4, `RecDescAttack` 2) re-recorded against D188's checker and switched ON (the block's checker side is settled with D188).

## THE PROOF LINE'S CHECKER PROGRAMS (run them against EVERY checker change; the checker lane measured D188 without them, which is how `EtaT`'s fault reached main)

Each `ochr <Name> … { … }` block asserts its verdicts at elaboration (`def` accepted, `reject def` rejected, a pinned reason where given), and many files add `#guard`s that run the checker on hand-built terms and states (traces, values, sealed texts, reasons). Counted 2026-12-15 (`…/scratchpad/merge2/probe_files.txt`, a regex over the source; approximate): **116 files, 204 `ochr` blocks, about 2,030 declarations (about 517 `reject`)**:

| where | files | blocks | declarations (reject) |
|---|---|---|---|
| `SweepProbes.lean` (lib `SweepProbes`, NOT in the default target: `lake build SweepProbes`) | 1 | 29 | 594 (80) |
| `Ochr/Meaning/Steps/*.lean` (attack and guard files: `*Attack`, `*Guards`, `Top*`, `HintSites`, `ProofMatch*`, …) | 55 | 89 | 701 (227) |
| `Ochr/Meaning/Steps/Machine/*.lean` (`FitProofCE`, `NamesCE`, `StoredTypeCE`) | 3 | 4 | 12 (5) |
| `Ochr/Meaning/Regress/*.lean` | 38 | 46 | 268 (85) |
| `Ochr/Meaning/Conv/*.lean` (`Attack*`) | 6 | 12 | 220 (66) |
| `Ochr/Meaning/DataModel/*.lean`, `DataModel/Exists/*.lean` (`Probes`, `*CE`, `HintShapes`, …) | 13 | 24 | 235 (54) |

To run them all: `lake build` (the default target holds all but four of them) and `lake build SweepProbes`. FOUR FILES ARE IN NO TARGET (imported by nothing; never run): `DataModel/Exists/ConsistencyCE.lean`, `DataModel/Exists/Positivity.lean`, `DataModel/Exists/Probes.lean`, `Regress/DataOfChoice_189132fd.lean` (build them by name). Built by name on D188's checker (merge2, 2026-12-15): `ConsistencyCE` passes; `Exists/Probes` fails one reason pin (`DMXBoundary.D1`: the checker now gives D140's message, "a function heading a field's type is declared to return Prop or Type": drift from D140, long before D188); `Exists/Positivity` fails (`T2` now rejected: "the argument at the value parameter a of G2 reads t, whose declared type T2 mentions T2 …", a positivity rule, not a block); `Regress/DataOfChoice_189132fd` does not compile (a stale copy against an old `DataModel` API). None of the four is D188's. `Sweep.lean` (`lake exe sweep`) runs the checker over the suite and these programs' recorded states, not programs of its own.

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

`Steps/Machine/gen/` (`gen.py`, `gen2.py`, `regen.py`, updated in the repo by this merge; their hard-wired paths are an old worktree's, `ochre-machine`: run copies with your worktree's paths, e.g. `sed "s#ochre-machine#ochre-<yours>#g"` into a scratch folder; merge1's copies, with `ochre-merge1`'s paths, are `…/scratchpad/merge1/gen/`, with the block's signatures before and after this merge in `old.txt`/`new.txt`: `diff` a fresh `gen.py` run against `new.txt` to see what D187 changed), then, from `Steps/Machine`: `python3 Keeps/gen/keeps.py`; `python3 Temps/gen/genih.py && python3 Temps/gen/temps.py && python3 Temps/gen/all.py`; `python3 Temps/Quiet/gen/closure.py && python3 Temps/Quiet/gen/quiet.py`; and paste `fields.lean` into `IH.lean`'s structure. Then build each induction's light steps together and its heavy step modules ONE AT A TIME (the memory rule). New at D188 (merge2): see "D188's merge" above (the arms hypothesis `∀ b, GrowsIn tb (a.setup b)`; `goal?`, `blockHint`; Temps' four hand roles restated; the four walks' `locatedTail` lemmas generic in the result). New at D187 (merge2): see "D187's merge" above (the arms hypothesis, `fst_mem_of_mem_zipIdx` in the walks). New at merge1's merge:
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
| `Steps/HintSites.lean` | `UntypedMatchNatArmNoHint`, `UntypedMatchIndArmNoHint` (FALSE since D188; what replaces them: "D188's merge" above) | D188 (merge2) |
| `Steps/Machine/HintFacts.lean` | `rml_untyped_matchNat`, `rml_untyped_matchInd`, `untypedMatchNatArmNoHint`, `untypedMatchIndArmNoHint` (their proofs) | D188 (merge2) |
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

- STAND-INS (merge2, D188): to fix the lead lane while the heavy chain waits, `…/scratchpad/merge2/stub.sh on` replaces the proofs of the four heavy modules (Grows' and Keeps' `StepCall`, Temps' `StepEval`, `HC_callFn`) by `sorry`, keeping the real files in `…/merge2/real/`; light builds then reach the whole lead lane in minutes. `stub.sh off` and VERIFY (`git status`, the bare `  sorry` marker count 0, the backup folder empty) before any chain, generator run (`regen.py` writes `StepCall.lean`) or commit; while they are on, commit by explicit path. A count or "green" against them is not the line's.
- A changed result type of a checker function (here `checkTail`'s `Unit` → a list) breaks every statement about its runs: `…/scratchpad/merge2/ctail.py` restates them mechanically (an implicit binder before a hypothesis keeps every call site; intro lists, `obtain` patterns and anonymous constructors then take one more slot, fixed by build errors).
- A probe for a pin's new value: an `#eval IO.println (repr …)` line beside the guard (marked, removed after), the module built through the wrapper, the value read off the log's `info:`.

## Corrections to the brief

- `stepMatchOne_val` and `stepMatchOne_unk` are NOT dead: the one-constructor match still runs its one arm in place on today's checker (D93), no block and no join. Kept; they build.

## Notes for the model (R7: not changed)

- The reference semantics (`Run.lean`: `matchEntry`, `entryLend`, `entrySnapshot`; `BlockCaps.lean`) still models a non-tail match on a known constructor by the old rule 2 (the arm in place, its entry, the lending at a reserved label). Ruled in principle (2026-12-15): the reference makes the block's call too; lead95 studies it. Until then `BlockCallMeansMatchG` stays as stated.
