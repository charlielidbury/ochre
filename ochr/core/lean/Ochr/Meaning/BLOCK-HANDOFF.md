# The block in the reference (D183, D184, D187): handoff

Branch `spine-lead96` (lead96). This file alone tells a successor where the reference's block stands.

## What the reference does now (`Run.lean`)

- **The re-foundation.** `runT`'s mutual block is well-founded on `2 * wt t + (if tl then 0 else 1)` (`RunWeight.lean`).
  - A place weighs 1, a match at least 4, and an argument term at most 3 (`wt_blockArg_le`).
  - The renaming keeps the weight (`wt_mapFreePlace`) and the arm selection does not raise it (`wt_selectArms_le`), so `wt_blockBody_le` holds.
  - Every proof in the model unfolds the block by its equations (`rw [runT]`, `rw [meanV, meanV]`, `simp only [f]`), never by `rfl`.
- **One construction, the checker's.** A non-tail match on a known tag (`.matchNat`; `.matchInd` not on a proof and not on a one-constructor type) and a computing `J` (every position, D184) are `SM.blockCall`:
  1. [Entry] (`entryAccess` at `blockCapsOf`);
  2. the arguments, each capture's `blockArg` run by `runT` (by move `.place q`, by `&` `.borrow q`, in place `inplace`);
  3. the sites [Lend] reads (every site of every borrow argument's label, as fills, when the declared reading is `&`);
  4. the frame pushed on the current state (`pushBlockFrame`: `unitSlot`, then the parameters at `blockDecls`);
  5. the body `blockBodyOf` (`blockBody` = `selectArms` then `mapFreePlace (blockRen caps)`, `closeBlock`'s text) run by `runT true`;
  6. the pop (`popBlockFrame`): each binding dropped as a `let`'s drop (`dropBinds`); then every live borrow made since the push or held in the frame ends, except the result's kept one (`blockKeep`: kept only when the block returns a borrow and the label is live, as `.fix`'s `keep`); then the frame goes, the kept borrow re-parked below (`dropBlockFrame`);
  7. [Lend] (`lendSites`).
- **Hints.** The body of a match's block runs at no hint, so its arm has none, as the TYPED checker checks a non-tail match's arm (D119) and as the reference ran it before D183. `J`'s runs at `P(a)`.
- **The sealed block.** A sealed block's call (`.call` at `blockHead?`: a closure of no captures, no `by`, readings recorded for its parameters) is `SM.blockCall` at its arguments (`runArgs`). Its body runs at its codomain's meaning, never through the closure's meaning (lead95's finding 2).
- **Deleted:** `matchEntry`, `MatchEntryOk`, `entryLend`, `entrySnapshot` and every lemma about them.
- **Kept:** `entryAccess`, `EntryAccessOk`, `joinDrop`, `JoinDropOk`, and `absorbedBy` (read by `lendSites`).
- **New table field:** `Decisions.blockSplit` (K1(g)'s split), with the default `[]`.
- **New import:** `Run.lean` imports `Ochr.Machine` for `placePrefix`/`placeEq` (the renaming's own code).

## The model (the 35 Run-dependent modules buildable without Steps): green

There are 28 `sorry`s, each marked `-- BLOCK(D187): …`: 4 per file (the number match's block, the inductive match's block, `J`'s block, the sealed block's call) in `RunPresInd`, `RunCongr`, `AssignCongr`, `UcCongr`, `RunSubst`, `RunSubstAbs` and `DataModel/Exists/FrameLocal/Run`.

All the in-place (tail, proof, one-constructor) branches are repaired and proved as before. `HintIndep`'s block branches are PROVED (`rfl`: the body runs at no hint).

## Rows

Classes: MECHANICAL / NEEDS A LEMMA / NEEDS DESIGN / MAY BE FALSE.

| # | what is owed | where | class |
|---|---|---|---|
| 1 | DONE for `runT_rinv` and its 5 siblings (`RunPresInd`): explicit `termination_by` on the measure, one `decreasing_by` for all, every existing case unchanged, green. TODO for the rest. Move each structural induction over the term that mirrors `runT` to the measure. The block's IH is at `blockArg qk` and `blockBodyOf …`, neither a subterm. Use `termination_by … => 2 * wt t + flag` with `run_decreasing` and the `wt_blockArg_le`/`wt_blockBodyOf_le` facts, or `runT.induct`. The existing clauses' recursive calls stay as they are. | `runT_rinv`, `runT_congrE`, `runT_congrA`, `runT_congrU`, `runT_substSame`, `runT_substAbsSame`, `runT_qset` and their mutual siblings | MECHANICAL |
| 2 | The invariant through the block's call (`RInv`, `EnvLe`, `OrdKeep`). [Entry] is `entryAccess_props`. The arguments need a fold lemma over `SM.blockArgs`. [Lend] is `lendSites_eq` with `lend_post`. NEW: `pushBlockFrame` and `popBlockFrame` keep `RInv` (the reference's first in-place frame: a frame pushed on a run's state, `scopeOf` reading it, the result's holder re-parked below). ATTACKED FIRST (lead96; the hardest new case: the reference's first in-place frame), with this finding. The pop as first written (drop the bindings, remove the frame) made the lemma FALSE. A borrow the body leaves parked in the frame (a labelled argument at a non-borrow parameter keeps its holder, `callOfL`; e.g. an arm `f(&x)` with `f : Nat → Nat`, ill-typed, but `RInv` is stated for every run) lost its holder at the removal, while the place lent to it still read it (`Inv1`: every position factors through `L` and the LIVE labels). The pop now ends every live borrow made since the push or held in the frame, except the kept result's, as `.fix`'s body pop does; and it re-parks the result only if its label is live. What the proof needs: `pushFrame` keeps `RInv` (no position changes); `pushBind unitSlot` and `pushBindShaped` (existing); `dropTop` is the `let` drop (`letDrop_rinv`); after the ends, no live label but `keep` has a holder or a site in the top frame, so removing it keeps `Inv1`/`Inv2`/`ShapeAt` (new: needs `endLabel`'s `relend` to move the sites at a dropped `&` parameter to its lender). | `RunPresInd` | NEEDS A LEMMA (new content; the design corrected, no counterexample left that I know of) |
| 3 | Congruence in the future. Same parts: `blockCapsOf_congr`/`blockBodyOf_congr` (PROVED), `entryAccessOk_congr`; the frame's push and pop and `lendSites` read the future nowhere but in `EndOk`/`LetLendersOk` at the drops. | `RunCongr`, `AssignCongr`, `UcCongr` | NEEDS A LEMMA |
| 4 | Substitution. The block's captures and split are invariant under `substLoan`/`substAbs`; `DecInvariant` covers `blockCaps` but does NOT yet cover `blockSplit` (add the clause). The body commutes with the substitution: `substLoan` (on `.val` loans) commutes with `mapFreePlace` and `selectArms` (on places), a syntactic lemma. | `RunSubst`, `RunSubstAbs`, `SubstDefs`, `SubstAbs` | NEEDS A LEMMA |
| 5 | Frame locality: `SM.blockCall` commutes with `qset` (positions `Q` the term avoids). The new frame lies above every outer position. | `FrameLocal/Run` | NEEDS A LEMMA (new content) |
| 6 | `Decisions.blockSplit`'s instance. Today it is the default `[]` in every instance (`DecisionsInst`, `DecisionsFF`), so a split capture's matches are NOT selected. Needed: `BlockCaps.staticBlockSplit` (the split `splitLoop` already computes), its alignment with `blockCaptures`' second component (as `blockCaps_aligned_stmt`), and the [Frame]/subst invariance clauses. | `BlockCaps`, `DecisionsInst`, `DecisionsFF`, `Steps/Statements` | NEEDS DESIGN (small) |
| 7 | `blockRen` is a copy of the function inline in `Machine.closeBlock`. Ask the checker to name it (and move `stepEq`/`placePrefix`/`placeEq` to `Basic.lean`), so that the reference calls the checker's own function and `Run.lean` need not import `Ochr.Machine` (which now makes every checker edit rebuild the model). | `Run.lean`, `Machine.lean` | NEEDS DESIGN (checker refactor, no behaviour change) |
| 8 | Hint at the step. The unchecked checker hands a block's body the match's `expected` (`blockRun`), while the reference hands none, so the step owes a hint-independence fact, as before D183 (`HintIndep`/`HintM`). | Steps | NEEDS A LEMMA |
| 9 | An in-place capture (mode 0) of a borrow variable would carry `borrow_l v` in the checker but no label in the reference (`readPlace … true`), and [Lend] would miss its sites. By K1(b) (`blockCaptures`' doc: "a borrow variable read or assigned whole is moved") a whole borrow variable is never captured in place; a read of `*r` captures `*r`, whose value is the content in both. Owed: that fact of the table (`blockCaps`), for the step. | `Run.SM.blockCall`, `BlockCaps` | NEEDS A LEMMA (likely true) |
| 10 | A sealed block with no captures (`rd = []`) is not recognised by `blockHead?` and goes through `callOf` (the closure meaning). Its body is closed and parameterless, so the two likely agree. | `Run.blockHead?` | NEEDS A LEMMA |
| 11 | `Lead95Block.lean` (lead95's prototype, nothing imports it) keeps its own `wt`. Delete it, or keep it only for `closureL_err_of_fail`. | | MECHANICAL |
| 12 | The 109 model modules above Steps and the Steps files: about 300 sites of job 0's three kinds, plus the deleted `matchEntry*` facts (`Knot/Congr`, `Knot/CongrN`, `Strict/Clauses2`, `Strict/Match`, `Strict/Witness`) and the block's cases. Not built (the brief forbids Steps). | | MECHANICAL + the rows above |
