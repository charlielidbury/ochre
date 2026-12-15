# The block in the reference (D183, D184, D187): handoff

## The re-foundation's repairs (commits 0eae5bf2c, e89d6d6ad: no change of meaning; separable from the block)

`runT`'s mutual block (`runT`, `runArm`, `runBinds`, `runParams`, `runFields`, `runArgs`, `meanV`, `meanFields`, `meanParams`, `capsVals`, `capsTys`) is well-founded, so it is irreducible.

- **Unchanged:** the equation lemmas (35 for `runT`, one per clause, numbering as before; `meanV` 20; `runFields` 3), `rw [runT]`, `simp [runT, meanV]`, `simp only [runArgs]` at a cons, and `rw [f.eq_def]`.
- **Breaks:** exactly three kinds.

### Kind 1: definitional unfolding through the block

This covers `rfl`, `show`, an IH used up to unfolding, and `cases v <;> rfl`. The repair is to unfold by the equations first: `rw [runT]` / `rw [meanV]` at one side; `rw [meanV, meanV]` when both sides have the function at different arguments (a different hint, φ, K, ρ); `simp only [meanV]` at a leaf, where both sides then close; a list function's base case `by simp only [f]` (add the term-level function, e.g. `Term.substLoanList`, when the argument is not literally `[]`).

Before (`RunCongr.meanV_congrE`):
```lean
  | .borrow _ w, hint, hv => by
    show meanV K ρ φ hint w = meanV K ρ φ' hint w
    exact meanV_congrE hK w hint fun l h => …
  | .zero, _, _ => rfl
```
After:
```lean
  | .borrow _ w, hint, hv => by
    rw [meanV, meanV]
    show meanV K ρ φ hint w = meanV K ρ φ' hint w
    exact meanV_congrE hK w hint fun l h => …
  | .zero, _, _ => by simp only [meanV]
```
Before/after (`RunPresInd.run_val_eq`): `cases v <;> exact ⟨_, rfl, rfl⟩` becomes `rw [runT]; cases v <;> exact ⟨_, rfl, rfl⟩`.

Where the argument is not a constructor, rewrite the term-level function first. `RunSubst.meanV_substSame`'s `succ u` case: `rw [Value.substLoan, meanV, meanV]` before its `show`.

### Kind 2: `runFields` unfolded at a variable `rh`

`runFields`' equations are split on its inner `match rh`; they were split under structural recursion too, but smart unfolding got past that. The repair is `rw [runFields.eq_def]` (once per side), then `simp only`.

Before (`RunCongr.runFields_congrE`, the cons case):
```lean
  | a :: as, i, rh, sol, earlier, s, L, hφ, ht, hi => by
    simp only [runFields]
```
After:
```lean
  | a :: as, i, rh, sol, earlier, s, L, hφ, ht, hi => by
    rw [runFields.eq_def, runFields.eq_def]; simp only
```
With other lemmas in the same `simp only`, keep them and drop `runFields` from the list (`RunSubst.runFields_substSame`).

### Kind 3: the codomain's form

`.pi`'s and `.fix`'s `out`, and `codOf`, are now `⟨c.isRefTy, … c.refBody …⟩`, no longer a `match c` with a run in each arm. Proofs that case on `c` add `Term.refBody, Term.isRefTy` to their simp set and close by `rfl` (`<;> rfl`, since simp may already close some cases). Where `c` is known not to be `&U`, use `Term.refBody_of_ne`/`Term.isRefTy_of_ne`.

Before (`RunCongr`, the `.pi` case):
```lean
    cases c with
    | ref U => … simp only [hU]
    | _ => simp only [hc]
```
After:
```lean
    cases c with
    | ref U => … simp only [Term.refBody, Term.isRefTy, hU] <;> rfl
    | _ => simp only [Term.refBody, Term.isRefTy, hc] <;> rfl
```
Before (`RunSubst.codOf_data`): `unfold codOf; split; · exact absurd rfl (h _); · rfl`. After: `unfold codOf; rw [Term.isRefTy_of_ne h, Term.refBody_of_ne h]; rfl`.

### Not a break: the structural inductions over the term mirroring `runT`

`runT_rinv`, `runT_congrE`, `runT_substSame` and the rest rewrite by the same equations and recurse on subterms. They need nothing until the block's clause, whose IH is at a non-subterm.

**The price of moving one to the measure**, measured on `runT_rinv` and its 5 mutual siblings (`RunPresInd`, commit 2c5b911d8):
- one `termination_by` per theorem (`tl t … => 2 * wt t + (if tl then 0 else 1)` for the term; `2 * wtL ts + 1` for a list; `2 * wtA arms + flag + 1` for arms);
- one shared `decreasing_by all_goals (simp only [wt, wtL, wtA, wtV, wtVL, wtRd]; first | omega | (split <;> omega))`;
- that is 12 lines added, no existing case touched, and the module builds green in seconds;
- a block case then calls the IH at `blockArg qk` / `blockBodyOf K φ s mt` with `have := wt_blockArg_le qk` / `wt_blockBodyOf_le K φ s mt` in context.

### Which `Steps` module first blocks each of the 109 Run-dependent model modules outside `Steps/`

The frontier of each module: the `Steps`/`Regress` modules reached through non-`Steps` imports only.
- 107 of the 109 are blocked by `Steps.Statements` (2,861 lines). The other two, `DataModel.CtorMem` and `DataModel.ParamSolve`, are blocked by `Regress.CodeRuns` alone.
- The other frontier modules, by how many of the 109 they block:

  | modules blocked | frontier module |
  |---|---|
  | 18 | `Steps.Form` |
  | 17 | `Steps.Machine.CheckItem` |
  | 16 each | `CheckIndSpec`, `NamesSpec` |
  | 13 each | `FixKnot`, `Knot`, `CapsLocal`, `NoVal`, `RepLocal`, `Tail`, `Regress.DataCodes` |
  | 11 each | `DropOne`, `StepInv` |
  | 10 | `DropRuns` |
  | 6 each | `Regress.CodeRuns`, `FrameFrag` |
  | 4 each | `MasterCall`, `ProofMatchDerive`, `TopLeafConv` |
  | 1 each | `CleanAttack`, `Invalidate` |

```
ApplyMem <- Steps.Statements
Attack.CloseCall <- Steps.Statements
Attack.CloseCallBack <- Steps.Statements
Attack.CloseCallFwd <- Steps.Statements
Attack.RunEqs <- Steps.Statements
Closure <- Steps.Statements
ClosureCE <- Steps.Statements
ClosureRef <- Steps.Statements
ClosureStage <- Steps.Statements
Consistency <- Steps.FixKnot, Steps.Knot, Steps.Machine.CapsLocal, Steps.Machine.CheckIndSpec, Steps.Machine.CheckItem, Steps.Machine.NamesSpec, Steps.Machine.NoVal, Steps.Machine.RepLocal, Steps.Statements, Steps.Tail
Conv.AccConvAt <- Steps.DropOne, Steps.DropRuns, Steps.Form, Steps.Machine.StepInv, Steps.MasterCall, Steps.ProofMatchDerive, Steps.Statements, Steps.TopLeafConv
Conv.ClassQ <- Steps.CleanAttack, Steps.DropOne, Steps.DropRuns, Steps.Form, Steps.Machine.StepInv, Steps.MasterCall, Steps.ProofMatchDerive, Steps.Statements, Steps.TopLeafConv
Conv.CodeAt <- Steps.DropOne, Steps.DropRuns, Steps.Form, Steps.Machine.StepInv, Steps.MasterCall, Steps.ProofMatchDerive, Steps.Statements, Steps.TopLeafConv
Conv.Compose <- Steps.DropOne, Steps.DropRuns, Steps.Form, Steps.Machine.StepInv, Steps.Statements
Conv.ComposeFO <- Steps.DropOne, Steps.DropRuns, Steps.Form, Steps.Machine.StepInv, Steps.Statements
Conv.ConvAt <- Steps.DropOne, Steps.DropRuns, Steps.Form, Steps.Machine.StepInv, Steps.MasterCall, Steps.ProofMatchDerive, Steps.Statements, Steps.TopLeafConv
Conv.Ctor <- Steps.Form, Steps.Statements
Conv.CtorEq <- Steps.DropOne, Steps.DropRuns, Steps.Form, Steps.Machine.StepInv, Steps.Statements
Conv.FieldIdx <- Steps.Form, Steps.Statements
Conv.FieldLen <- Steps.DropOne, Steps.DropRuns, Steps.Form, Steps.Machine.StepInv, Steps.Statements
Conv.Hyps <- Steps.Form, Steps.Statements
Conv.Lib <- Steps.Form, Steps.Statements
Conv.Refine <- Steps.DropOne, Steps.Form, Steps.Machine.StepInv, Steps.Statements
Conv.RefineEq <- Steps.DropOne, Steps.DropRuns, Steps.Form, Steps.Machine.StepInv, Steps.Statements
Conv.Sound <- Steps.Form, Steps.Statements
Conv.SoundEq <- Steps.DropOne, Steps.DropRuns, Steps.Form, Steps.Machine.StepInv, Steps.Statements
Conv.Statement <- Steps.Form, Steps.Statements
Conv.Unit <- Steps.Form, Steps.Statements
DataModel.CtorMem <- Regress.CodeRuns
DataModel.Degenerate <- Steps.FixKnot, Steps.Knot, Steps.Machine.CapsLocal, Steps.Machine.CheckIndSpec, Steps.Machine.CheckItem, Steps.Machine.NamesSpec, Steps.Machine.NoVal, Steps.Machine.RepLocal, Steps.Statements, Steps.Tail
DataModel.Exists.Assembly <- Steps.Machine.CheckIndSpec, Steps.Machine.CheckItem, Steps.Machine.NamesSpec, Steps.Statements
DataModel.Exists.CrossSortCE <- Steps.FixKnot, Steps.Knot, Steps.Machine.CapsLocal, Steps.Machine.CheckIndSpec, Steps.Machine.CheckItem, Steps.Machine.NamesSpec, Steps.Machine.NoVal, Steps.Machine.RepLocal, Steps.Statements, Steps.Tail
DataModel.Exists.DecStableCE <- Steps.Statements
DataModel.Exists.DeclStep <- Steps.Statements
DataModel.Exists.Decomposition <- Steps.FixKnot, Steps.Knot, Steps.Machine.CapsLocal, Steps.Machine.CheckIndSpec, Steps.Machine.CheckItem, Steps.Machine.NamesSpec, Steps.Machine.NoVal, Steps.Machine.RepLocal, Steps.Statements, Steps.Tail
DataModel.Exists.Defs <- Steps.Statements
DataModel.Exists.FactsCE <- Steps.Machine.CheckIndSpec, Steps.Machine.CheckItem, Steps.Machine.NamesSpec, Steps.Statements
DataModel.Exists.FieldLevel <- Steps.Statements
DataModel.Exists.FrameLocal.DecAt <- Steps.FixKnot, Steps.Invalidate, Steps.Knot, Steps.Machine.CapsLocal, Steps.Machine.CheckIndSpec, Steps.Machine.CheckItem, Steps.Machine.NamesSpec, Steps.Machine.NoVal, Steps.Machine.RepLocal, Steps.Statements, Steps.Tail
DataModel.Exists.FrameLocalCE <- Regress.DataCodes, Steps.FrameFrag, Steps.Statements
DataModel.Exists.General <- Steps.FixKnot, Steps.Knot, Steps.Machine.CapsLocal, Steps.Machine.CheckIndSpec, Steps.Machine.CheckItem, Steps.Machine.NamesSpec, Steps.Machine.NoVal, Steps.Machine.RepLocal, Steps.Statements, Steps.Tail
DataModel.Exists.GlobalCalls <- Steps.Machine.CheckItem, Steps.Statements
DataModel.Exists.GlobalCallsHard <- Steps.Machine.CheckIndSpec, Steps.Machine.CheckItem, Steps.Machine.NamesSpec, Steps.Statements
DataModel.Exists.HintShapes <- Steps.Statements
DataModel.Exists.Knot.Agree <- Steps.Statements
DataModel.Exists.Knot.Checks <- Steps.Statements
DataModel.Exists.Knot.Congr <- Steps.Statements
DataModel.Exists.Knot.CongrN <- Steps.Statements
DataModel.Exists.Knot.Exists <- Steps.Statements
DataModel.Exists.Knot.FromChecker <- Steps.Statements
DataModel.Exists.Knot.FromChecks <- Steps.Statements
DataModel.Exists.Knot.Grammar <- Steps.Statements
DataModel.Exists.Knot.Guard <- Steps.Statements
DataModel.Exists.Knot.Interp <- Steps.Statements
DataModel.Exists.Knot.NestLoop <- Steps.Statements
DataModel.Exists.Knot.Steady <- Steps.Statements
DataModel.Exists.Knot.Swap <- Steps.Statements
DataModel.Exists.Knot.TruthAgree <- Steps.Statements
DataModel.Exists.Knot.TruthExists <- Steps.Statements
DataModel.Exists.Knot.TruthInterp <- Steps.Statements
DataModel.Exists.Knot.TruthMono <- Steps.Statements
DataModel.Exists.KnotCE <- Regress.DataCodes, Steps.FixKnot, Steps.FrameFrag, Steps.Knot, Steps.Machine.CapsLocal, Steps.Machine.CheckIndSpec, Steps.Machine.CheckItem, Steps.Machine.NamesSpec, Steps.Machine.NoVal, Steps.Machine.RepLocal, Steps.Statements, Steps.Tail
DataModel.Exists.LeafOk <- Steps.Statements
DataModel.Exists.Names <- Steps.Statements
DataModel.Exists.Params <- Steps.Statements
DataModel.Exists.Piece3 <- Steps.Statements
DataModel.Exists.PreludeModel <- Steps.FixKnot, Steps.Knot, Steps.Machine.CapsLocal, Steps.Machine.CheckIndSpec, Steps.Machine.CheckItem, Steps.Machine.NamesSpec, Steps.Machine.NoVal, Steps.Machine.RepLocal, Steps.Statements, Steps.Tail
DataModel.Exists.PropMono <- Steps.Statements
DataModel.Exists.Records <- Steps.Statements
DataModel.Exists.RecordsCE <- Steps.FixKnot, Steps.Knot, Steps.Machine.CapsLocal, Steps.Machine.CheckIndSpec, Steps.Machine.CheckItem, Steps.Machine.NamesSpec, Steps.Machine.NoVal, Steps.Machine.RepLocal, Steps.Statements, Steps.Tail
DataModel.Exists.RunLemmas <- Steps.Statements
DataModel.Exists.ScopeCE <- Regress.CodeRuns, Regress.DataCodes, Steps.FixKnot, Steps.FrameFrag, Steps.Knot, Steps.Machine.CapsLocal, Steps.Machine.CheckIndSpec, Steps.Machine.CheckItem, Steps.Machine.NamesSpec, Steps.Machine.NoVal, Steps.Machine.RepLocal, Steps.Statements, Steps.Tail
DataModel.Exists.Step2 <- Steps.FixKnot, Steps.Knot, Steps.Machine.CapsLocal, Steps.Machine.CheckIndSpec, Steps.Machine.CheckItem, Steps.Machine.NamesSpec, Steps.Machine.NoVal, Steps.Machine.RepLocal, Steps.Statements, Steps.Tail
DataModel.Exists.TeleFrameGuard <- Steps.FixKnot, Steps.Knot, Steps.Machine.CapsLocal, Steps.Machine.CheckIndSpec, Steps.Machine.CheckItem, Steps.Machine.NamesSpec, Steps.Machine.NoVal, Steps.Machine.RepLocal, Steps.Statements, Steps.Tail
DataModel.Exists.Truth <- Steps.Statements
DataModel.Exists.TruthCE <- Regress.DataCodes, Steps.FixKnot, Steps.FrameFrag, Steps.Knot, Steps.Machine.CapsLocal, Steps.Machine.CheckIndSpec, Steps.Machine.CheckItem, Steps.Machine.NamesSpec, Steps.Machine.NoVal, Steps.Machine.RepLocal, Steps.Statements, Steps.Tail
DataModel.ParamSolve <- Regress.CodeRuns
DecisionsFF <- Steps.Statements
FrameProp <- Steps.Statements
KeyBridge <- Steps.Statements
PosLib <- Steps.Statements
RunLib <- Steps.Statements
SitesFollow <- Steps.Statements
Strict.Call <- Steps.Statements
Strict.Clauses <- Steps.Statements
Strict.Clauses2 <- Steps.Statements
Strict.Comb <- Steps.Statements
Strict.FieldWriteCE <- Steps.Statements
Strict.FrameCE <- Regress.DataCodes, Steps.Statements
Strict.FrameCellCE <- Regress.DataCodes, Steps.FrameFrag, Steps.Statements
Strict.FrameLocCE <- Regress.DataCodes, Steps.FrameFrag, Steps.Statements
Strict.Fund <- Steps.Statements
Strict.Good <- Steps.Statements
Strict.Match <- Steps.Statements
Strict.MemReadsCE <- Steps.Statements
Strict.OpenFutureCE <- Regress.DataCodes, Steps.Statements
Strict.Ops <- Steps.Statements
Strict.OpsCall <- Steps.Statements
Strict.OpsPlace <- Steps.Statements
Strict.ReadProto <- Regress.DataCodes, Steps.Statements
Strict.Runs <- Regress.CodeRuns, Steps.Statements
Strict.Simple <- Steps.Statements
Strict.Struct <- Steps.Statements
Strict.Typed <- Steps.Statements
Strict.Witness <- Regress.DataCodes, Steps.Statements
Strict.WitnessFix <- Regress.CodeRuns, Regress.DataCodes, Steps.Statements
Strict.WitnessHint <- Regress.CodeRuns, Regress.DataCodes, Steps.Statements
Strict.WitnessLet <- Regress.DataCodes, Steps.Statements
Strict.WriteMoved <- Steps.Statements
```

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
