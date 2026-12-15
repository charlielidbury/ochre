# The block in the reference (D183, D184, D187, D188): the one inventory

Branch `spine-block` (lead100), on `spine-refound` 89b643ff3 with lead96's block commits (6d53d13bc, 32351071b, 2c5b911d8, 586659c81, bdd226bc3) cherry-picked. This file alone tells a successor where the reference's block stands.

State at the last commit: the default target green (829 jobs), `lake build SweepProbes` green (0 `INTERNAL`), the four whole-checker inductions up to date (`--no-build`), 154 `sorry` declarations (130 on the base; the 24 new ones below, every new `sorry` tagged `BLOCK(D187)`).

## What the reference does now (`Run.lean`)

- **The re-foundation.** `runT`'s mutual block is well-founded on `2 * wt t + (if tl then 0 else 1)` (`RunWeight.lean`). A place weighs 1, a match at least 4, an argument term at most 3 (`wt_blockArg_le`); the body weighs no more than its match (`wt_blockBody_le`, `wt_blockBodyOf_le`). Nothing unfolds `runT` by `rfl`: use its equations (recipes below).
- **One construction, the checker's.** A non-tail match on a known tag (`.matchNat`; `.matchInd` not on a proof and not on a one-constructor type) and a computing `J` (every position, D184) are `SM.blockCall`:
  1. [Entry] (`EntryAccessOk`, `entryAccess` at `blockCapsOf`, the table's captures `Decisions.blockCaps`);
  2. the arguments, each capture's `blockArg` run by `runT false` (by move `.place q`, by `&` `.borrow q`, in place `inplace q`);
  3. the sites [Lend] reads (every site of every borrow argument's label, as fills, when the declared reading is `&`);
  4. the frame pushed on the current state (`pushBlockFrame`: `unitSlot`, then the parameters at `blockDecls`);
  5. the body `blockBodyOf` run by `runT true` at the block's goal;
  6. the pop (`popBlockFrame`: each binding dropped as a `let`'s drop; every live borrow made since the push or held in the frame ends, but the kept result's; the frame removed, the kept borrow re-parked below);
  7. [Lend] (`lendSites`).
- **The body is the checker's text** (lead100, job 1c i): `blockBodyOf` is `Ochr.blockBody` (`Obs.lean`: `blockSel`, then `Term.mapFreePlace` of `blockRen`), the function `closeBlock` runs. The reference's copies of `blockRen` and `blockBody` are deleted, and `Run.lean` no longer imports `Ochr.Machine`.
- **The split** (job 1c ii): the reference's split is DERIVED FROM THE CAPTURES (`Run.blockSplitOf`: every strict prefix of a capture, split by its declaration's only constructor, `some 0`). Statically only a place of a one-constructor type is split (the grain), the captures are an antichain, and `blockSel` reads the split only at the scrutinees of the block's matches, so this selects the arms `blockCaptures`' own split selects: the step's named fact `BlockSplitSelectsG`. lead96's table field `Decisions.blockSplit` (left at its default `[]`, under which lead98's `S1` failed at `n = 0`) is DELETED. Why not a table field: wiring a split into `chainDecisions` changes, under `Steps/Machine/` (`JoinLocal`, `RepLocal`, `CapsLocal`), lemmas about `checkerDecisionsFF st _` that are instantiated at `chainDecisions` by unification; the brief forbids touching `Steps/Machine/`. The static loop's own split is kept for stating the agreement: `BlockCaps.splitLoopS`, `staticBlockSplit`, and `staticBlockCaps_split_one` (PROVED: the captures and the split are the two outputs of one worklist), with `Steps/Statements.ckBlockSplit` (the checker's split, `blockCaptures`' second component).
- **K1(g')** (D187: the block's own scrutinee is never split): added to the static captures (`staticBlockCaps`, `staticBlockSplit`: the own scrutinee, `mt.scrutOf`, is listed as a whole use that is not a scrutinee, which `splitLoop` moves whole; the checker's test comes just before that one and has the same effect).
- **The goal rule** (job 1c iii, D188): a match's block body runs at the HINT THE MATCH IS HANDED (`runT true hint (blockBodyOf …)`), at tail reach. That hint is the block's goal exactly as `closeBlock` is handed it: in a type-checking run only an ascription hands a non-tail match one (`evalCore`'s `.ascribe` → `evalMatch … (some A')`), and the unchecked run hands its block the hint it is given (`evalMatch … (if typed then none else hint)`, D188's "an untyped match off tail hands its block the hint it is given"); in the reference the ascription's clause hands the match its annotation's meaning. `J`'s body runs at `P(a)` (unchanged, D188's `jGoal`). A sealed block's body runs at its codomain's meaning (unchanged; D188's named shortcut). Before: the body ran at no hint.
- **The sealed block.** A sealed block's call (`.call` at `blockHead?`: a closure of no captures, no `by`, readings recorded for its parameters) is `SM.blockCall` at its arguments (`runArgs`), its body at its codomain's meaning, never through the closure's meaning.
- **Deleted (lead96):** `matchEntry`, `MatchEntryOk`, `entryLend`, `entrySnapshot` and every lemma about them in the base modules. **Kept:** `entryAccess`, `EntryAccessOk`, `joinDrop`, `JoinDropOk`, `absorbedBy`.

## What job 1 deleted, restated and tagged above the base modules

**R1, deleted** (statements about the deleted definitions, with what existed only for them):
- `Knot/Congr`: `matchEntry_R`, `MatchEntryOk_R`; `Knot/CongrN`: `matchEntry_N`, `MatchEntryOk_N`.
- `Regress/EntryCheck`: `ref_no_entry_tail` (a tail match has no entry by construction now).
- `Steps/EqJAsm`: `runT_J_some` (the old `J` clause; unused since `J_step_asm` is open, MERGE(D184)).
- `Steps/ColumnQMean`: `entryQ`.
- `Steps/FrameMatch`: `capSites`, `entryLend_eq`, `entryLend_dead`, `capSites_corr`, `mem_capSites`, `entrySnapshot_rel`, `capSites_pos`, `lend_frameInv`, `snapshot_pos`.

**R4, restated** (false as stated once the reference changed; each restatement proved unless it says otherwise):
- `Strict/Match`: `sgood_matchEntry` → `sgood_entryAccess` (the entry at the captures `bc`).
- `Steps/FrameMatch`: `entry_frameInv` → `entryAccess_frameInv`; `joinLend_frameInv` → `join_frameInv` (no lending); `matchArm_agree`, `matchIndArm_agree` to tail position (no entry, no lending; their `hK` premise dropped).
- `Steps/MasterMatchOneStep`: `runT_matchSev_val` to tail position (out of it the match is the block's call).
- `Knot/HintFree`: `hintFreeB` counts a match hint-reading (the goal rule: a non-tail match's block body reads the match's hint; `match k { Z => Nil, S _ => Nil }` reads it).
- `Regress/CodeRuns` `run_call`, `Regress/CE4_flipped` `run_call_KF`: a head that is not a sealed block (`blockHead? f = none`); their uses name the head (`(f := …) (hb := rfl)`).

**Mechanical:** `blockHead?` added to the simp sets that unfold a call at a known head (`RunLemmas`, `Attack/CloseCall*`, `ColumnJ`, `CallJ2`, `CallJ2Step`, `ColumnRRun`, `ColumnQMean`, `LemmaCallRef`, `CloSmallRef`, `CloSmallRefB`); the identity-entry helpers `hme`/`hent` removed from the tail-position computations (`ColumnPRun`, `ColumnRRun`, `DataBoxRun`, `DataNotRun`, `MasterMatch`, `MasterMatchInd`, `MasterMatchOne`, `ProofMatchDerive`, `TopRRet`, `Strict/Witness`), the branch `if true = false` reduced instead; `Ochr.Meaning` imports `BlockPop` (now in the default target).

## The tagged holes, by file

Classes: MECHANICAL / NEEDS A LEMMA / NEEDS DESIGN / MAY BE FALSE. "Declarations" is what the build's `sorry` count counts; "cases" are the `sorry` tokens, each the block's case only.

| file | declarations (cases) | what is owed | class |
|---|---|---|---|
| `RunPresInd` | 1: `runT_rinv` (4: number, inductive, sealed call, `J`) | the invariant through `SM.blockCall`: [Entry] (`entryAccess_props`), a fold over `SM.blockArgs`, the push (`pushFrame`, `pushBindShaped_rinv`), the body (IH, the measure is in place), the pop (`dropBinds` = `letDrop_rinv`; the ends establish `hno`: `not_live_after_pop`'s counting with "an end removes only its own label's holder"; then `BlockPop.dropBlockFrame_rinv`, PROVED), [Lend] (`lendSites_eq`, `lend_post`) | NEEDS A LEMMA (the ends' `hno`); the rest MECHANICAL |
| `RunCongr`, `AssignCongr`, `UcCongr` | 1 each (4 each) | congruence through the block's call: move the induction to the measure (`RunPresInd`'s recipe), the captures and body read no future (`blockCapsOf_congr`, `blockBodyOf_congr`), `entryAccessOk_congr`, the push/pop/[Lend] read the future only in `EndOk`/`LetLendersOk` at the drops | NEEDS A LEMMA |
| `RunSubst`, `RunSubstAbs` | 2 each (4 each) | substitution: the captures by `DecInvariant`'s `blockCaps` clause (the split now derives from them: no new clause), the body commutes with the substitution (`substLoan`/`substAbs` against `mapFreePlace (blockRen …)` and `selectArms`: syntactic) | NEEDS A LEMMA |
| `DataModel/Exists/FrameLocal/Run` | 1 (4) | frame locality: `SM.blockCall` commutes with `qset` (the block's frame lies above every outer position) | NEEDS A LEMMA (new content) |
| `HintM` | 1: `runT_hintM` (2) | the statement at the block's body (the goal rule hands it the hint): the measure | MECHANICAL |
| `HintIndep` | 1: `runT_hintIndep` (2) | the block's call at two hints up to `resVS`: the body's (the measure) and `SM.blockCall`'s `resVS`-congruence (the pop and [Lend] read the result's label) | NEEDS A LEMMA |
| `Knot/Congr`, `Knot/CongrN` | 1 each (4 each: number, inductive, sealed call, `J`) | the model congruences through `SM.blockCall` (no record read by the push, pop, [Lend]); the measure | MECHANICAL |
| `Regress/ShapeAgree` | 1: `call_cod` (1) | a sealed block's call returns its BODY's type (run at the codomain's meaning), not the callee's codomain code at the arguments | MAY BE FALSE |
| `Strict/Clauses` | 1: `fund_call` (1) | `Fund` through a sealed block's call: the push and pop keep `SGood`, the body's `Fund` (the measure), the result a member of the codomain's meaning | NEEDS A LEMMA |
| `Strict/Clauses2` | 3: `fund_matchNat`, `fund_matchInd`, `fund_J` (1 each) | `Fund` through the block's call: [Entry] (`sgood_entryAccess`), the arguments and the body (`Fund` at `blockArg`/`blockBodyOf`: the measure), push/pop keep `SGood`, [Lend] (`sgood_setLent`) | NEEDS A LEMMA |
| `Steps/ColumnQMean` | 2: `runMatchQ`, `runT_sealQ` (1 each) | `runMatchQ`: the non-tail match is a block call now; the state after the pop against `dropN K s` (the moved argument's parked temporary); `runT_sealQ`: `anonQ` is a sealed block's head, so the reference calls it as a block, not through `callOf` | `runMatchQ` MAY BE FALSE as stated; `runT_sealQ` MECHANICAL (likely true) |
| `Steps/FrameMatch` | 2: `runFrameI_matchNat`, `runFrameI_matchInd` (1 each) | the frame property through `SM.blockCall`: the first clause that pushes a frame ON THE CURRENT STATE, above the relation's callee frame `s₀` (`FrameInv` relates the callee's frame at a fixed top index) | NEEDS DESIGN |
| `Steps/FrameSimple` | 1: `runFrameI_J` (1) | as `FrameMatch` (D184) | NEEDS DESIGN |
| `Steps/FrameCallInv` | 1: `runFrameI_call` (1) | a sealed block's call, as `FrameMatch` | NEEDS DESIGN |

The 24 new declarations: `AssignCongr` 1, `FrameLocal/Run` 1, `Knot/Congr` 1, `Knot/CongrN` 1, `HintIndep` 1, `HintM` 1, `ShapeAgree` 1, `RunCongr` 1, `RunPresInd` 1, `RunSubstAbs` 2, `RunSubst` 2, `ColumnQMean` 2, `FrameCallInv` 1, `FrameMatch` 2, `FrameSimple` 1, `Clauses2` 3, `Clauses` 1, `UcCongr` 1.

## Named facts added or changed

- `Decisions.blockSplit`: DELETED (above).
- `DecAligned`: unchanged (its `blockCaps` clause covers the split, which derives from the captures).
- `Steps/Statements.ckBlockSplit`: the checker's split where a block forms, for the step's `BlockSplitSelectsG`.
- The step's facts are stated in `Steps/MasterBlock.lean` (job 2) and listed in `OPEN.md`.

## Read, not built (job 1c iv)

- **K1(g')**: a REAL difference before this branch, now repaired in the reference. A match block's own scrutinee has several constructors or is a number, which the static loop never splits either; but a computing `J` whose transported term is itself a one-constructor match on `q` (`J(…, refl, match q { Mk(a, b) => a })`, an arm moving `q`'s non-copy field `a`) is captured `q.f0` by move with `q` split in the static loop, and `q` whole by move in the checker (K1(g')): the outer frame kept `q.f1` in the reference where the checker moved all of `q`.
- **K1(h)**: no difference for the step: the checker refuses a capture by `&` of a borrow-typed place in every run (D48's message), so an accepted run never forms such a block; the reference would borrow a borrow there.
- **lead98's E1, the order of captures under a positional projection: a REAL difference, by reading.** `def P81 (q : Nat × Nat) : Nat := (let a = match q.0 { Z => q.1, S _ => 0 }; a)`. The checker's D81 [Proj] (`evalMatch`: `projIn`, `projStep`) runs it as `match q { Mk(..) => match q.f0 { Z => q.1, S _ => 0 } }`: the one-constructor match on `q` in place, then the block of `.matchNat (q.f0) …` whose captures `q.f0` (a field step, code `[2,0,0]`) and `q.1` (a positional step, code `[1,1,0]`) `blockCapOrder` sorts `(q.1, q.f0)`. The reference forms the block on `.matchNat (q.0) …` with the table's captures `(q.0, q.1)` (both positional). The two blocks' parameters are numbered in opposite orders and their bodies differ in their de Bruijn indices (the same computation up to that permutation), and the decisions are asked at different terms (`DecAligned.blockCaps` is stated at one term). Either the checker's `Step.code` sorts `.proj i` as the field `⟨_, 0, i, _⟩` that `stepEq` already equates it with (then the orders agree, and only the scrutinee's spelling differs, renamed away), or the reference runs D81's rewrite. Not fixed (the brief: report only).

## What the step needs

`Steps/MasterBlock.lean` (job 2) states the block's step at a known constructor in a run that is not type-checking and the facts it rests on.

## Repair recipes (from the re-foundation; still the ones that apply)

- `runT`'s mutual block is irreducible: unfold by its equations, `rw [runT]` / `rw [meanV, meanV]` / `simp only [f]`, never `rfl` on an unapplied clause.
- `runFields` at a variable `rh`: `rw [runFields.eq_def]` once per side, then `simp only`.
- The codomain's form: `.pi`'s and `.fix`'s `out` and `codOf` are `⟨c.isRefTy, … c.refBody …⟩`: add `Term.refBody, Term.isRefTy` to the simp set, close by `rfl`; `Term.refBody_of_ne`/`Term.isRefTy_of_ne` where `c` is not `&U`.
- A call at a known head: `blockHead?` in the simp set (`.const`, `.place`, `.val` of a closure with captures or no readings: `none`).
- A match in tail position: the clause is `if tl = false then <block> else <in place>`; `simp only [Bool.true_eq_false, ↓reduceIte]` at `tl = true`; for `.matchInd`, `false_and` too.
- Moving a structural induction over the term to the measure (done for `runT_rinv` and its 5 siblings, `RunPresInd`): one `termination_by tl t … => 2 * wt t + (if tl then 0 else 1)` per theorem (`2 * wtL ts + 1` for a list, `2 * wtA arms + flag + 1` for arms) and one shared `decreasing_by all_goals (simp only [wt, wtL, wtA, wtV, wtVL, wtRd]; first | omega | (split <;> omega))`; a block case calls the IH at `blockArg qk` / `blockBodyOf K φ s mt` with `wt_blockArg_le` / `wt_blockBodyOf_le` in context.
