# The named facts of the consistency spine (the lane's list; lead79, 2026-12-02)

A NAMED FACT is a `Prop` that a step's derivation, a bundle of such facts, or the top theorem (`Top.consistency_of_master`) takes as a hypothesis, and that is not a theorem. This list replaces the per-lead log kept here until `spine-lead78` (2b9f13cc6; read it there and in docs/31 for each fact's history).

Columns:
- **kind**: CHECKER (about the checker alone; "(table)" = about the decision procedure `Decide`, also checker code), MODEL (about the model alone), MIXED.
- **consumer**: the derivation that takes it.
- **status today**: PROVED (a theorem, no unproved hypothesis) / DERIVED from the rows named (not counted as open) / swept (a sweep over the recorded checker states: rows and runs) / satisfied at programs (instantiated or guarded at real programs) / read true / unread / none (stated, never read or tested).
- **swept?**: the `lake exe sweep --evalat` row that tests it (or its checker-side consequence), filled as the rows land; "model alone: for instantiation" where nothing is runnable.

**D404 (RULING-79-B1):** the top theorem asked the steps at EVERY context; the seven table facts are now stated at the decision procedure's tables (`OfTables`), and the top's hypothesis on steps takes the premise `TableOf D K` (the table is the procedure's at some state), PROVED at every context the top builds.

**lead85 (D427), the general statement's eleventh change, the reference's hint an argument:** rows 76 (`SuccHintUG`) and 172 (`AssignHintUC`) DELETED, their classes derived; rows 153 (`CtorHintG`, FALSE as restated by D419 at an unchecked `⊥` field, by reading) and 167 (`AssignHintG`) restated to their natural form; row 150 (`ValKindsG`) states the open case with the closed at each assumed kind; rows 173 (`StepCtorO`, `StepPrimO`: the open halves of two stated steps) and 174 (`argTakesHint_open`, PROVED) added.

**lead82 (D422), the constructor's rows counted, 161 rows:** rows 151 to 158 are 2 swept by a gating row (F1 `CtorRunG`, F7 `EvalExitFlagsG`), 5 satisfied at programs with a gating row of their checker side (F2 to F5, F9 `EvalKeepsTempsG`, new, restated), 1 read true (F6 `CtorFieldKindT`, whose row no successful run can reach); `CtorOldTyKeptM` folded into `OldTyKeptM` (row 14). The rest as below.

**Counts (lead81, (e3), (e5), the map's five and the constructor's seven, 160 rows):** PROVED 10 (`OccursLiveG` PROVED from the invariant, D413; `EvalInvDT`, `BorrowReadWhole` were proved and never listed, D417); DERIVED from other rows 8; FALSE (deleted, or false in general awaiting a decision) 5 (`EvalKindW` DELETED by R3, D412; `EvalKindT` narrowed to its type half `EvalTypedTyG`, swept); swept by a gating row of `lake exe sweep --evalat --private` 47 (`DeclOfIndDeclaredG` new, D415; plus 2 by `--typed-deep`/`--fields`); satisfied at programs only 26 (`PlaceInvD` added); the constructor's six (D418) counted apart until its whole check: 2 checker (swept), 4 mixed (satisfied at DepFields.One1 by reading, each with a gating row of its checker side); read true only 18; none or unread 37 (`CallFnG`, `ValKindsG` added: stated bundles). lead80's end: PROVED 7, swept 47. lead79's end: PROVED 6, FALSE 5 (`ProofBindShapeG` now PROVED; `ProofReadSelfFreeG` DELETED, counted with the deleted). At the inventory (D400) they were: PROVED 5, DERIVED 7, swept 4, at programs 35, read true 42, none or unread 51.

### 1. The type formers' push

| # | fact | file | kind | consumer | status today | swept? | note |
|---|---|---|---|---|---|---|---|
| 1 | `InvPushType` | MasterType.lean | CHECKER | stepNat, stepUnit (DERIVED) | none | F01: 33,650 runs, 0 at gated runs | X08 at `.nat`/`.unit` is its checker content |

### 2. The `let` and `;` cores (stepLetIn_typed/_unerasedAll/_untypedCall, stepSeq_typed/_unerased)

| # | fact | file | kind | consumer | status today | swept? | note |
|---|---|---|---|---|---|---|---|
| 2 | `LetTailDecl` → `LetTailDeclG` (at the procedure's tables, D404) | MasterLet.lean | CHECKER (table) | (none since lead82) | DELETED (lead82, RULING-82-READS, D423): FALSE where the right-hand side's own reading fails (D405); the `let` cores take `DeclOfScopeG` (row 159) through `letTailDeclStart_of` and `readsAt_letBody`, both PROVED from it | F08: 18,349 runs, 0 at gated runs (the old form's shadow; kept) | the table's `.letIn` reading |
| 3 | `SeqTailDecl` → `SeqTailDeclG` (at the procedure's tables, D404) | MasterSeq.lean | CHECKER (table) | `;` cores | PROVED (`seqTailDecl_tables`, D405) | F09: 4,470 runs, 0 at gated runs | the table's `.seq` reading |
| 159 | `DeclOfScopeG` | EvalReads.lean | CHECKER (the decision procedure alone) | the `let` cores (`letTailDeclStart_of`, `readsAt_letBody`) | stated (lead81 in TableFacts.lean; RESTATED by lead82 over any names list, D423); the induction over the procedure's block read case by case, not proved (a relational simulation of the size of `decideSim`'s: the docstring says how far it got) | Q13: gating, 0 in 8,667 on five blocks (whole check: D423) | the procedure reads the frame only at `placeDecl`'s `.var` and its `withLive false` blocks start from fresh scopes |
| 160 | `LetTailDeclStartG` | EvalReads.lean | CHECKER (table) | the `let` cores | DERIVED (`letTailDeclStart_of`, PROVED from `DeclOfScopeG`, lead82, D423) | | replaces `LetTailDeclG` |
| 4 | `EvalKindW` (DELETED, lead80, D412) | MasterLet.lean | CHECKER | — | DELETED: FALSE in general (machine12's `gb`); what it gave the `let` cores is now `EvalAt`'s conclusion (R3, the general statement's ninth change) | F02 (now R3's mirror at every run's exit) |  |
| 5 | `LaterPiG` | MasterUntyped.lean | CHECKER | untyped let of a call | unread | F03: 3,030 runs, 0 at gated runs | lead80 (D411): its global case leans on the clause (e4) `GlobalsOk.written` (a global holding a function value has a type written as a Π), now in the context |
| 6 | `EvalFitsT` | MasterLet.lean | CHECKER | typed let | unread | F07: 6,285 runs, 0 at gated runs |  |
| 7 | `LetPushG` | MasterLet.lean | MIXED | let cores | read true | F04: 18,349 runs, 0 at gated runs | old form PROVED FALSE (D310), restated |
| 8 | `LetLazyPushG` | MasterUntyped.lean | MIXED | untyped let of a call | none | F04: 18,349 runs, 0 at gated runs | stated |
| 9 | `LetDropG` | MasterLet.lean | MIXED | let cores | read true | F05: 10,336 runs, 0 at gated runs |  |
| 10 | `DropValueG` | MasterSeq.lean | MIXED | `;` cores | read true | F06: 4,470 runs, 0 at gated runs |  |
| 11 | `MachineClean` | MachineClean.lean | CHECKER | every composite step | being proved (machine lane, `Steps/Machine/Clean/`) | X11: 1,320,028 runs, 0 at gated runs | CleanAttack ~60k states |
| 12 | `ValsCongrA` | MasterLet.lean | MODEL | lets, `;`, matches | PROVED (`valsCongrA`) | |  |
| 13 | `TypedKeptG` | Master.lean | MIXED | every composite step | DERIVED (`typedKeptG_of`) from the 4 rows below | |  |
| 14 | `OldTyKeptM` | Master.lean | CHECKER | TypedKeptG; ctorLoop_sim and ctor_coreG (its two constructor clauses, F8) | swept (`--typed-deep`, 568,255 runs, D391); its two constructor clauses (lead81's `CtorOldTyKeptM`, folded in at the landing, D422) by Q08, Q09 | Q08: 0 in 5,102; Q09: 0 in 4,422; gating (whole check lead82, D422) |  |
| 15 | `KeepsTyped(eval)` | Master.lean | MIXED | TypedKeptG | read true; (i)-(iii) swept 0 at 129,575 runs | F10: 1,516,576 runs, 0 at gated runs | D391 |
| 16 | `KeepsTyped(generalizeNeutral)` | Master.lean | MIXED | TypedKeptG | read true; (iii) swept 0 at 17,043 | M04b: 162 runs, 0 at gated runs | D391 |
| 17 | `KeepsTyped(etaInPlace)` | Master.lean | MIXED | TypedKeptG | read true; (iii) swept 0 at 18,145 | M13b: 535 runs, 0 at gated runs | D391 |
| 18 | `DeepFitG` | MasterUntyped.lean | MIXED | untyped let | DERIVED from its 5 fields | | D397 |
| 19 | `PlaceDeclRootG` → `PlaceDeclRootTablesG` (at the procedure's tables, D404) | MasterUntyped.lean | CHECKER (table) | DeepFitG (T1) | DERIVED from `PlaceDeclRootRunG` (a computation, unproved; D405) | F11: 62,086 runs, 0 at gated runs |  |
| 20 | `CopyProofG` | MasterUntyped.lean | CHECKER (table) | DeepFitG (T2) | PROVED at checkerDecisions | |  |
| 21 | `MemShapeBelowG` | MasterUntyped.lean | MODEL | DeepFitG (M) | read true (consequence swept: E05) | |  |
| 22 | `TableSoundBelowG` | MasterUntyped.lean | MIXED | DeepFitG (L4) | swept (`--fields`, 162,354 states) | |  |
| 23 | `UncheckedRootReadG` (premise `ProgTable K`, D404; still leans on the table's declarations being the run's) | MasterUntyped.lean | CHECKER (table) | DeepFitG (R) | read true; attacked | F12: 872,830 runs, 0 at gated runs | lead81 (D415): its first clause is DERIVED (`rootReadInd_of`, TableFacts.lean) from the table's alignment at the run's start (derivable), the procedure's reading succeeding at the start's scope (the pre-pass inversion, F12p, not stated), row 23a, and `ScopeDeclared` at the start's readings (a candidate clause of the invariant, F12s); the consumer is not re-pointed yet |
| 23a | `DeclOfIndDeclaredG` (lead81, D415) | TableFacts.lean | CHECKER (table) | rootReadInd_of | attempted by unfolding (each `.ind` producer checked; the induction over the procedure's block not done); FALSE without its scope premise (guard in TableFacts.lean) | F12d: 290,196 readings, 0 at gated runs (F12s, its premise at the state: 1,518,278, 0) |  |
| 24 | `ParamRootFitG` | DeepFitChecker.lean | CHECKER | none yet (in-place call's frame start) | swept (V06, 817,224 unchecked entries) | V06p: 39,697 runs, 0 at gated runs | 648 in private type computations |

### 3. The match on a number at a body's end (tStepMatchNat_of, DERIVED; 12 own + shared)

| # | fact | file | kind | consumer | status today | swept? | note |
|---|---|---|---|---|---|---|---|
| 25 | `TailMatchNatInv` | MasterMatch.lean | CHECKER | tStepMatchNat_of | satisfied at programs (guarded) | |  |
| 26 | `JoinContInv` | MasterMatch.lean | CHECKER | both tail matches | read true (its KeepsTab part PROVED) | M03: 2,900 runs, 0 at gated runs |  |
| 27 | `MatchFlagsT` → `MatchFlagsTG` (at the procedure's tables, D404) | MasterMatch.lean | CHECKER (table) | tStepMatchNat_of | read true | M05: 9,746 runs, 0 at gated runs |  |
| 28 | `ProofJoinG` → `ProofJoinTablesG` (at the procedure's tables, D404) | MasterMatch.lean | CHECKER | tStepMatchNat_of | read true | M06: 116 runs, 0 at gated runs | restated after a falsity |
| 29 | `MatchTagG` | MasterMatch.lean | MIXED | tStepMatchNat_of | none | M01: 697 runs, 0 at gated runs |  |
| 30 | `WorldRefineG` | MasterMatch.lean | MIXED | tStepMatchNat_of | read true; old-entry part swept (D391, 44,535 world starts) | M02, M02b: 2,372 runs, 0 at gated runs | restated after D306 |
| 31 | `JoinContG` | MasterMatch.lean | MIXED | both tail matches | read true | J01: 1,807 runs, 0 at gated runs | restated |
| 32 | `GenTailG` | MasterMatch.lean | MIXED | both tail matches | none | M04: 162 runs, 0 at gated runs |  |
| 33 | `MatchReaccessM` | MasterMatch.lean | MODEL | tStepMatchNat_of | PROVED | |  |
| 34 | `MatchReaccessE` | MasterMatch.lean | MODEL | tStepMatchNat_of | PROVED | |  |
| 35 | `ProofArmM` | MasterMatch.lean | MODEL | tStepMatchNat_of | none | |  |
| 36 | `TailProjNatG` | MasterMatch.lean | MIXED | tStepMatchNat_of | unread | |  |

### 4. The match on a data type at a body's end (tStepMatchInd_of, DERIVED; 15)

| # | fact | file | kind | consumer | status today | swept? | note |
|---|---|---|---|---|---|---|---|
| 37 | `TailMatchIndInv` | MasterMatchInd.lean | CHECKER | tStepMatchInd_of | satisfied at programs (attacked) | |  |
| 38 | `MatchIndFlagsT` → `MatchIndFlagsTG` (at the procedure's tables, D404) | MasterMatchInd.lean | CHECKER (table) | tStepMatchInd_of | read true | M15: 160,306 runs, 0 at gated runs |  |
| 39 | `ProofJoinIndG` → `ProofJoinIndTablesG` (at the procedure's tables, D404) | MasterMatchInd.lean | CHECKER | tStepMatchInd_of | none | M16: 1,237 runs, 0 at gated runs |  |
| 40 | `MatchIndTagG` | MasterMatchInd.lean | MIXED | tStepMatchInd_of; the match not at tail (lead86) | none | M11: 2,218 runs, 0 at gated runs; M11e (checker side at a match not at tail, lead86): dev run 0 in 100 |  |
| 41 | `ScrutTypeG` | MasterMatchInd.lean | MIXED | tStepMatchInd_of; the match not at tail (lead86) | none | M12: 2,071 runs, 0 at gated runs; M12e (checker side at a match not at tail, lead86): dev run 0 in 100 |  |
| 42 | `WorldRefineIndG` | MasterMatchInd.lean | MIXED | tStepMatchInd_of | read true; old-entry part swept (D391, 180,906) | M14, M14b: 2,724 runs, 0 at gated runs |  |
| 43 | `EtaTailG` | MasterMatchInd.lean | MIXED | tStepMatchInd_of | none | M13: 535 runs, 0 at gated runs |  |
| 44 | `ProofArmIndM` | MasterMatchInd.lean | MODEL | tStepMatchInd_of | none | |  |
| 45 | `ProofMatchTailG` | MasterMatchInd.lean | MIXED | tStepMatchInd_of | none | |  |
| 46 | `TailProjIndG` | MasterMatchInd.lean | MIXED | tStepMatchInd_of | unread | |  |

### 5. The call of a global (stepCallG_unerased, DERIVED) and through a place (stepCallPlace_unerased)

| # | fact | file | kind | consumer | status today | swept? | note |
|---|---|---|---|---|---|---|---|
| 47 | `EvalInvDCall` | MasterCall.lean | CHECKER | both call steps | none | |  |
| 48 | `CallHeadArgsG` | MasterCall.lean | MIXED | stepCallG_unerased | none | |  |
| 49 | `CallUnderCheckG` | UnderCheck.lean | MIXED | callFnGW_of_facts | none | |  |
| 50 | `GlobalFixG` | CallStep.lean | MIXED | callFnGW_of_facts | none | |  |
| 51 | `OccursLiveG` → `occursLiveG_holds` (lead81, D413) | CallStep.lean | CHECKER | callFnGW_of_facts (hypothesis removed) | PROVED from `Pre`'s invariant: a loan by (L′), a borrow by (WF1) (a borrow is a position's whole value, so `findBorrow` finds it); the clause (e3) was already in `Inv` | O01: 1,391,111 runs, 0 at gated runs (kept as a check of the mirrors) |  |
| 52 | `CallEnterG` | CallRanSim.lean | MIXED | callRanSimG_of (run in place: the frame's start) | read true; satisfied at programs | C01: 39,693 runs, 0 at gated runs |  |
| 53 | `CallExitG` | CallRanSim.lean | MIXED | callRanSimG_of (the frame's end) | read true | Y05: 26,239 runs, 0 at gated runs |  |
| 54 | `HintNoneG` | CallRanSim.lean | MODEL | callRanSimG_of | read true | |  |
| 55 | `HintDeferredG` | CallRanSim.lean | MODEL | callRanSimG_of | read true | |  |
| 56 | `HintComputedG` | CallRanSim.lean | MIXED | callRanSimG_of | none | |  |
| 57 | `CallOfOkG` | CallRanSim.lean | MODEL | callRanSimG_of | read true | |  |
| 58 | `CallPtLocalG` | CallStep.lean | MIXED | callRanSimG_of | read true | |  |
| 59 | `BorrowDomsCanonG` | ArgsHeldU.lean | MODEL | callRanSimG_of | read true | |  |
| 60 | `CallPopG` | CallInPlaceFrame.lean | MODEL | callRanSimG_of | none | |  |
| 61 | `CallHeadArgsPlaceG` | MasterCallPlace.lean | MIXED | stepCallPlace_unerased | satisfied at A, B2 (guarded) | |  |
| 62 | `CallFnVG` | MasterCallPlace.lean | MIXED | stepCallPlace_unerased | none | F02 (at the call's exit) | R3 (D412): its conclusion GAINS `v.KindOf T?` |
| 63 | `CallStartCloG` | MasterCallPlace.lean | MODEL | call through a place | none | |  |
| 64 | `CallInPlaceCloG` | MasterCallPlace.lean | MODEL | call through a place | none | |  |

### 6. A borrow-returning match's join (`Steps/MatchLend.lean`; StepMatchNat at a known constructor: STATED)

| # | fact | file | kind | consumer | status today | swept? | note |
|---|---|---|---|---|---|---|---|
| 65 | `JoinMarkG` | MatchLend.lean | MIXED | MatchKnownDerivation | satisfied at W1 | |  |
| 66 | `ReservedKeptG` | MatchLend.lean | CHECKER | MatchKnownDerivation | read true; satisfied at W1 | B01: 241 runs, 0 at gated runs |  |
| 67 | `JoinLendG` | MatchLend.lean | MIXED | MatchKnownDerivation | model half PROVED; satisfied at W1 | Y05: 6,663 runs, 0 at gated runs |  |
| 68 | `StaticJoinStableG` (DELETED, FALSE as a list: D402) | MatchLend.lean | CHECKER | MatchKnownDerivation | FALSE (order differs after an arm) | |  |
| 69 | `JoinDropG` | MasterMatch.lean | MIXED | MatchKnownDerivation; `stepMatchSev_val` (lead86) | RESTATED (lead86, RULING-86-5, D429) to the POPPED value: it runs the checker's own lines after the arm (`joinAfter`/`joinTail`) and takes the type agreement as the hypothesis concludes it (`AgreeOwed`); 0 real re-proofs (`Regress/JoinFacts.joinDrop_W1` states its instance concretely, not through the Prop). SPLITS: CHECKER half (the pop returns the pushed value rewritten only by the checker's own rewrites: the machine lane's whole-checker fact on waiting values, to be a theorem) and MODEL half (each rewrite keeps the meaning: the content). Its content (a drop REWRITES the waiting value) has NO covered instance yet (B03d 0 in the dev runs): the attack is owed | B03 (restated: Inv with the popped value; dev 0 in 296); B03d (report: popped ≠ pushed) | |
| 70 | `MatchKnownDerivation` | MatchLend.lean | MIXED | StepMatchNat (known, not at the end) | stated | | the derivation itself, not proved |

### 7. The other derived steps' facts

(The read of a proof variable, `stepPlace_proofVar`, assumes 5 facts since lead80 (D409): E1 `ErasedVarInvG` (satisfied at programs, F16), `InvPushProofG`, `ProofBindG`, `RefReadProofG`, `ErasedVarLazyG`; E2 is PROVED from the invariant (row 82a). No fact it rests on is false in general any more.)

| # | fact | file | kind | consumer | status today | swept? | note |
|---|---|---|---|---|---|---|---|
| 71 | `SuccStrictG` | MasterSucc.lean | MIXED | stepSucc | none | |  |
| 72 | `SuccMeanG` | MasterSucc.lean | MODEL | stepSucc | none | |  |
| 73 | `SuccFlightG` | MasterSucc.lean | MIXED | stepSucc | none | G01: 12,770 runs, 0 at gated runs | restated |
| 74 | `SuccArgNoBorrowT` | MasterSucc.lean | CHECKER | stepSucc | DERIVED (`succArgNoBorrowT_of`) from `EvalTypedTyG` + ExpectRefNat, the argument's kind now a hypothesis given by `EvalAt`'s conclusion (R3, D412) (PROVED) | |  |
| 75 | `EvalKindT` → `EvalTypedTyG` (lead80, D412) | MasterKind.lean | CHECKER | SuccArgNoBorrowT | swept (its type half only: "a typed run returns a type"; the borrow half is `EvalAt`'s conclusion, R3; `EvalKindT` was FALSE in general at `gb`) | F13: gating, 0 in 623,551 (whole check, lead82, D422) | not false at `gb` (`callGB` returns `Nat`) |
| 76 | `SuccHintUG` | MasterSucc.lean | MIXED | stepSucc | DELETED (lead85, D427, the general statement's eleventh change): an untyped argument form handed no hint is open (`succArg_hintO`, from `argTakesHint_open`, PROVED) and `succ_coreG` runs it at the induction hypothesis's open case at `Nat`; its class (unchecked `S` of an argument form handed no hint) met at no covered run (HO00) | HO05 at `S`'s argument | |
| 77 | `PlaceTypeG` | MasterPlace.lean | MIXED | stepPlace_direct | read true | | restated; R3 (D412): its conclusion GAINS "every value the read then returns has the type part's kind" ((K) at the binding read, (WF1) below a borrow) |
| 78 | `ReadInvD` | MasterPlace.lean | CHECKER | stepPlace_direct | none | F18: 422,110 runs, 0 at gated runs |  |
| 79 | `AccessG` | MasterPlace.lean | MIXED | stepPlace_direct, the borrow's derivation | read true; attacked | AG1 (its checker side at a borrow: the access ends every borrow reached at the place, by `dataHit`, and leaves none reached): gating, 0 in 6,417, at all 40 runs where it ends one (whole check, lead83) |  |
| 80 | `ReadOutG` | MasterPlace.lean | MIXED | stepPlace_direct | none | | restated |
| 81 | `ErasedVarInvG` | ErasedWrap.lean | CHECKER | stepPlace_proofVar | satisfied at programs (guarded); lead80 (D409): one more conjunct, the binding read is not `⊥` (the `⊥` half of the deleted `ProofReadSelfFreeG`) | F16 (tests the `≠ ⊥` too): 38 runs on four blocks, 0 at gated runs (whole check: D409) |  |
| 82 | `ProofBindValG` (DELETED, FALSE as stated: D401) | ErasedWrap.lean | CHECKER | stepPlace_proofVar | FALSE (own-name slot of a recursive lemma) | |  |
| 82a | `ProofBindShapeG` → `Erased.proofBindShape` (lead80, D409) | ErasedWrap.lean | CHECKER | stepPlace_proofVar | PROVED (from the invariant's clause (P⋆), `ShapeFacts.proofBinds`, "a binding read as a proof holds `⋆` or `⊥`", added by lead80; the named fact deleted; true with no exception since main's D162) | F15r and every `Inv` row ((P⋆) in the mirror): 0 | before: FALSE in general (D401, D403) |
| 82b | `ProofReadSelfFreeG` (DELETED, lead80, D409) | ErasedWrap.lean | CHECKER | — | DELETED: its global half follows from (P⋆) (row 82a); its `⊥` half ("a read of a binding holding `⊥` does not succeed", a fact about the read: `readPlace` raises "was moved out", leaf `Machine.noRun_readPlace_bot` proved) is now a conjunct of E1 (row 81), whose inversion of `eval` down to that leaf is not proved | F15c (kept: a plain read of a proof variable returns `⋆`), F16 | before: FALSE in general (D401, D406) |
| 83 | `ProofBindG` | ErasedWrap.lean | MIXED | stepPlace_proofVar, ProofVarTrueG | read true | |  |
| 84 | `RefReadProofG` | ErasedWrap.lean | MODEL | stepPlace_proofVar | read true; guarded | |  |
| 85 | `InvPushProofG` | ErasedWrap.lean | CHECKER | stepPlace_proofVar | read true | F14: 21,805 runs, 0 at gated runs |  |
| 86 | `ErasedVarLazyG` | ErasedWrap.lean | MIXED | stepPlace_proofVar | read true | |  |
| 87 | `ProofMatchRunG` | ProofMatchDerive.lean | MIXED | proofMatchStepG_of | none (checker clauses guarded at the exit) | K01: 18 runs, 0 at gated runs (3 outside: rejected definitions' private copies, OpenAttacks.T1-T3) |  |
| 88 | `AscribeProofMatchRunG` | ProofMatchDerive.lean | MIXED | ascribeProofMatchStepG_of | none | |  |
| 89 | `ArmFieldTyG` | ProofMatchArm.lean | MIXED | both proof-match routes | none | |  |
| 90 | `ArmPrefixInvG` | ProofMatchArm.lean | CHECKER | both proof-match routes | satisfied at 12 arm bodies (guarded); RESTATED (lead82, RULING-82-READS, D423): it hands the arm's body a reading (through the arm's lets) and now also concludes that reading SUCCEEDS at the body's start scope (`ReadsAt`): a fact that hands a reading down must say the reading is a successful one, since `EvalAt` asks it of a handed-down reading | Q12 (every run handed a reading, the arm's body included): gating, 0 in 162 on five blocks (whole check: D423) | the arm's lets read the body at the extended scope as the procedure does |
| 91 | `ArmPushPreG` | ProofMatchDerive.lean | MIXED | both proof-match routes | read true | |  |
| 92 | `ArmConvG` | ProofMatchDerive.lean | MIXED | both proof-match routes | read true (open at code) | |  |
| 93 | `ErasedResTrueG` | ProofMatchDerive.lean | MODEL | both proof-match routes | read true | |  |
| 94 | `AgreeBelowG` | ProofMatchDerive.lean | MIXED | both proof-match routes | read true | |  |
| 95 | `LemmaCallRunG` | LemmaCallStep.lean | MIXED | lemmaCallStep_of | none | K02: 2,596 runs, 0 at gated runs |  |
| 96 | `LemmaHeadG` | LemmaCallStep.lean | MIXED | lemmaCallStep_of | none | K03: 2,596 runs, 0 at gated runs |  |
| 97 | `LemmaCallTypeG` | LemmaCallStep.lean | MIXED | lemmaCallStep_of | none | |  |
| 98 | `ValInvG` | StepValDerive.lean | CHECKER | stepVal_of | swept (V07/V08, every successful `.val`) | V07, V08: 79,260 runs, 0 at gated runs |  |
| 99 | `ValKind(constructor)` |  | MIXED | stepVal_of | V09/V10 shadow only | | 7,286 gated |
| 100 | `ValKind(type value)` |  | MIXED | stepVal_of | via SortLevelG | | 3,795 gated |
| 101 | `SortLevelG` | StepValFacts.lean | MIXED | ValKind(type value) | shadow swept (V11) | |  |
| 102 | `ValKind(sealed)` |  | MIXED | stepVal_of | none | | 2,655 gated |
| 103 | `ValKind(token)` |  | MIXED | stepVal_of | V10 0 (gated) | | 1,966 gated |
| 104 | `ValKind(closure)` |  | MIXED | stepVal_of | none | | 14 gated |
| 105 | `ValKind(global)` |  | MIXED | stepVal_of | none | | 3 gated |
| 106 | `ValKind(rest: S of no numeral, ⊥)` |  | MIXED | stepVal_of | 0 runs | |  |

### 8. Facts of steps stated only

| # | fact | file | kind | consumer | status today | swept? | note |
|---|---|---|---|---|---|---|---|
| 107 | `SealRerunG` | UnderCheck.lean | MIXED | the match's refine case | satisfied at two re-run texts (valsOk PROVED) | |  |
| 108 | `RewriteRuleG` | RewriteRule.lean | MIXED | rewrite | read true; attacked; doubted at a parameterless constructor | |  |
| 109 | `RewriteStepG` | RewriteRule.lean | MIXED | rewrite (the step) | stated | |  |
| 110 | `RewriteGoalCleanG` | MachineClean.lean | CHECKER | rewrite | read true; guarded | R01: 158 runs, 0 at gated runs |  |
| 111 | `KernelEmbOkG` | EmbVal.lean | CHECKER | not consumed (EmbOk at sub-runs, not derived) | stated; DEFERRED (RULING-81-E2, D414): the clause as first ruled (in `StClean`) would make `MachineClean` false at a closure whose code embeds a loan (`ValClean` tests only the `&`-sensitive positions); the restatement to make when the discharge of `EmbOk` at sub-runs is derived is in D414 | F17: 1,391,111 runs, 0 at gated runs |  |
| 112 | `ErasedCallG` | MasterCall.lean | MIXED | the erased call | stated | |  |

### 9. The top (TopAssembly: consistency_of_master)

| # | fact | file | kind | consumer | status today | swept? | note |
|---|---|---|---|---|---|---|---|
| 113 | `ResolveG` | TopAssembly.lean | CHECKER | consistency_of_master | resolution half PROVED at `one`; acceptance unread | |  |
| 114 | `FalseConstG` | TopAssembly.lean | MIXED | consistency_of_master | satisfied at `one`, `tt` | |  |
| 115 | `DataFacts` | DataModel/Exists/Assembly.lean | CHECKER | exists_dataModel | none | |  |
| 116 | `GlobGrowG` | TopAssembly.lean | MIXED | TopLinks | satisfied at R, L | W01 (the clause (e4) at every state) | lead80 (D411): now also owes (e4) `GlobalsOk.written` for the new global (a function: `checkDef`'s own `fnEntry`; a constant holding a function value: its goal a Π written as one) |
| 117 | `ConstCheckAt` | TopConst.lean | CHECKER | ConstG | satisfied at one, tt | |  |
| 118 | `ConstStartAt` | TopConst.lean | MIXED | ConstG | satisfied at one, tt | its new clause (the goal a clean TYPE, lead87): E16 (`OptTyClean given` at the body's evaluation, whose given is the goal) | lead87 (RULING-mc9-8): gains `OptTyClean w.st₁.absTy.size (some w.goal)`, no longer read off `EvalClean.hintC` (now `HintClean`); `StClean`'s goal clause cannot give it (`checkDef` resets `goal := none`) |
| 119 | `ConstLeafAt` | TopConst.lean | MIXED | ConstG | satisfied at one, tt | |  |
| 120 | `ConstMeanAt` | TopConst.lean | MODEL | ConstG | satisfied at one, tt | |  |
| 121 | `FixCheckAt` | TopFix.lean | CHECKER | FixG | satisfied at R | |  |
| 122 | `FixStartAt` | TopFix.lean | MIXED | FixG | satisfied at R | |  |
| 123 | `FixLeafAt` | TopFix.lean | MIXED | FixG | DERIVED at data codomains (fixLeafAt_of) | |  |
| 124 | `FixFitsAt` | TopFix.lean | MIXED | FixG, FixNG | satisfied at R, I | |  |
| 125 | `FixFlagAt` | TopFix.lean | MIXED | FixG, FixNG | satisfied at I | |  |
| 126 | `FixPartsAt` | TopFix.lean | MIXED | FixG, FixNG | satisfied at I | |  |
| 127 | `FixClosedAt` | TopFix.lean | MODEL | FixG, FixNG | satisfied at R | |  |
| 128 | `BodyCongrAt` | TopFix.lean | MODEL | FixG | satisfied at R | |  |
| 129 | `FixNCheckAt` | TopFixN.lean | CHECKER | FixNG | read true; satisfied at I, S, L | |  |
| 130 | `FixNStartAt` | TopFixN.lean | MIXED | FixNG | satisfied at I, L | |  |
| 131 | `FixNLeafAt` | TopFixN.lean | MIXED | FixNG | DERIVED (fixNLeaf_ofE) from LeafReturnG, LeafConvG | |  |
| 132 | `FixNCongrAt` | TopFixN.lean | MODEL | FixNG | satisfied at I | |  |
| 133 | `FixNStableAt` | TopFixN.lean | MODEL | FixNG | satisfied at I | |  |
| 134 | `LeafReturnG` | TopLeaf.lean | MIXED | FixNLeafAt | read true | | restated |
| 135 | `LeafConvG` | TopLeaf.lean | MIXED | FixNLeafAt | DERIVED (leafConvG_of) from LeafGoalPopG, LeafSideG, N3 | |  |
| 136 | `LeafGoalPopG` | TopLeafConv.lean | CHECKER | LeafConvG | DERIVED from BodyReturnsKeepsGoal, PopFrameKeepsGoal | |  |
| 137 | `BodyReturnsKeepsGoal` | TopLeafPop.lean | CHECKER | LeafGoalPopG | read true; attacked | P01: 4,751 runs, 0 at gated runs |  |
| 138 | `PopFrameKeepsGoal` | TopLeafPop.lean | CHECKER | LeafGoalPopG | read true; attacked | P02: 4,683 runs, 0 at gated runs |  |
| 139 | `LeafSideG` | TopLeafConv.lean | MIXED | LeafConvG | read true; unread at the level | |  |
| 140 | `LeafPopG` | TopLeaf.lean | MIXED | top's leaf | read true; attacked on 9 programs | |  |
| 141 | `GoalLG` | TopLGoal.lean | CHECKER | hlinks_L | satisfied at L (guarded) | |  |
| 142 | `FixEqG` | Statements.lean | MODEL | GlobalsOk | PROVED at uc (`fixEqG_uc`); general stated | |  |
| 143 | `RecDescG` | UnderCheck.lean | MODEL | FixEqG | stated | |  |
| 144 | `RetKindG` | Statements.lean | MODEL | GlobalsOk | restated at formG; PROVED at R | |  |
| 145 | `GenRunG` | Conv/ConvAt.lean | CHECKER | leafConvAt_of | read true | |  |

### 10. Found outside the inventory by the map (lead81, docs/31 D417; RULING-81-MAP)

| # | fact | file | kind | consumer | status today | swept? | note |
|---|---|---|---|---|---|---|---|
| 146 | `EvalInvDT` | MasterPlace.lean | CHECKER | stepPlace_direct | PROVED (`Machine.evalInvDT`, Machine/EvalInvT.lean, machine10: `evalInvD` with the typing flag at `evalCore`'s entry) | | was never listed; the map counted it as uninventoried |
| 147 | `PlaceInvD` | MasterPlace.lean | CHECKER | stepPlace_direct | satisfied at programs (guarded in MasterPlace.lean): `evalCore` of a direct place read is the type part then `readPlace` | | |
| 148 | `BorrowReadWhole` | MasterPlace.lean | CHECKER | stepPlace_direct (readPlace_sim) | PROVED (`Machine.borrowReadWhole`, Machine/BorrowRead.lean, since main's D127) | | |
| 149 | `CallFnG` | MasterCall.lean | MIXED | stepCallG_unerased | stated as a whole: a bundle of three branches (`CallFnGFrom`): the body run in place (`CallRanG`), closed off (`CallClosedG`), a proof value or proof-class callee (`CallProofG`); the in-place branch at a frame-free callee is DERIVED (`callFnGW_of_facts`, 12 facts since D413 made `OccursLiveG` a theorem) | | gains the kind conjunct (R3, D412) |
| 150 | `ValKindsG` | StepValDerive.lean | MIXED | stepVal_of | stated: the embedded-value step ASSUMED kind by kind (`ValKindG P` = `EvalAt` at every `.val w` with `P w`; since lead85, D427, `EvalAt ∧ EvalAtO`: the OPEN case, an unchecked run handed no hint at any reference hint, is ASSUMED with it at each assumed kind, its content at the token `⋆` and at a sealed program, where the reference tests by the hint: swept by HO01 (the reference's test at the hint: `⋆` at a proposition; a returned type agrees where the reference types by the hint) and HO02 (report: a sealed program's own type against the hint) at every unchecked sub-run handed no hint where the parent's reference hands a type, the call's arguments mirrored by `argHint`; the model half unproved. PROVED at a numeral, `()`, an unknown (`EvalAtO.of_hintEq`: the reference reads no hint there) and a label), at six kinds: a constructor value (7,286 gated runs at D399), a type value (3,795), a sealed program (2,655), the token `⋆` (1,966), a closure (14) or a global function (3), and the kinds met at no gated run (`S` of a non-numeral, `⊥`). PROVED kinds, not in the bundle: a numeral, `()`, an unknown, a label | | per kind, D399 |

### 11. The constructor application, unerased (lead81, task 3; lead82: DERIVED, no `sorry` beneath it; `Steps/MasterCtor.lean`, docs/31 D418 to D422)

| # | fact | file | kind | consumer | status today | swept? | note (what its truth leans on that its hypotheses do not say) |
|---|---|---|---|---|---|---|---|
| 151 | `CtorRunG` (F1) | MasterCtor.lean | CHECKER | stepCtor_unerased | swept (the inversion of `evalCtor` at its seams; to prove by unfolding) | Q01: gating, 0 in 5,115 (whole check lead82 (D422)) | nothing: the checker's own code |
| 152 | `CtorHeadG` (F2) | MasterCtor.lean | MIXED | stepCtor_unerased | satisfied at DepFields.One1 and Functions.HLemFieldP (read); its `CtorAlign` conclusion restated (the loans clause over every loan a meaning reads, D422) | Q01's prefix clause (0 in 5,115), Q10 after the prefix (0 in 5,102), E05 at the first field's entry: gating (whole check lead82 (D422)) | the reference's `Γ.find?` finds the checker's declaration (the prefix of declarations); the table reading the constructor as no proof makes its declaration no proposition; the hint's record is what its parameters mean |
| 153 | `CtorHintG` (F3) | MasterCtor.lean | MIXED | ctorLoop_sim | satisfied at DepFields.One1 and at the unchecked Functions.HLemFieldP (read); FALSE as first stated at an untyped run whose field is an embedded `⋆` or sealed program handed no hint: RESTATED to exclude that case (D419); FALSE AGAIN as so restated (lead85, by reading): at an unchecked field `.val ⊥` handed no hint where the reference hands the field's type, the reference types `⊥` by the hint, so its runs at the two hints differ in the result's type (no covered run: no `⊥` in HO00); RESTATED (lead85, D427) to its natural form: the equation asked everywhere but at the OPEN case (an unchecked field handed no hint at a form the reference hints, `Term.hintOpen`), which the induction hypothesis's open case covers; D419's excluded class DERIVED (`stepCtor_unerased` no longer restricted) | Q02: gating, 0 in 842; Q09c 0 in 4,422 (whole check lead82 (D422)); HO05 (the checker side of the restated guard: the checker hands none where the reference hands a type only at an open form): gating | the field type computed with the earlier fields bound WITHOUT their reading is the data model's field type (`DeclsFaithful`); where the checker hands no hint at a form that is not open, the reference hands none (the parameters its type reads unsolved on both sides) |
| 154 | `CtorSolG` (F4) | MasterCtor.lean | MIXED | ctorLoop_sim | satisfied at DepFields.One1 (read; no parameter there) | Q05 (its lean): gating, 0 in 287; Q10 after a field, 0 in 4,422 (whole check lead82 (D422)) | a wanted field run returns its type where the reference's result solves a parameter; `inferFrom`/`unifyParams` solve what `unifyTyS` solves (D105) |
| 155 | `CtorTailG` (F5) | MasterCtor.lean | MIXED | ctor_coreG | satisfied at DepFields.One1 (read); since D422 instantiated at the fields AS THE STACK HOLDS THEM | Q03 (0 in 5,115), Q01's value clause (against the stack), X08 at the constructor's exit: gating, 0 at gated runs (whole check lead82 (D422)) | at a typed run, the checker's field checks (`expectTy` at the declared types) give the reference's membership (conversion soundness) |
| 156 | `CtorFieldKindT` (F6) | MasterCtor.lean | CHECKER | ctor_coreG (typed) | read true (lead82, D422: the tail's check is `expectTy`, i.e. `conv`, whose clauses relate a borrow type `&A` only to a borrow type; the declared field type is not written `&A` (a field declared a borrow type is rejected at its declaration, `TempsAttacks.RB`), the parameters are no borrows (`noBorrowParam` at each, in the tail), and no type computes to a borrow type unless written so (`BorrowTypes.F` rejected; (WF8))); its row can be reached by no successful run | Q04, reached by no successful run (its row; the whole check of the eighty-second lead) | a field term not written `&A` never evaluates to a borrow type (D48); a field declared a borrow type is rejected at its declaration (`TempsAttacks.RB`) |
| 157 | `EvalExitFlagsG` (F7) | MasterCtor.lean | CHECKER | ctorLoop_sim (the flags at each field's entry) | swept | Q07: gating, 0 in 1,518,361 (whole check lead82 (D422); lead81's whole run: 0 in 1,518,278) | nothing: `evalAt` clears both flags on entry, and each sub-run that sets one consumes it |
| 158 | `EvalKeepsTempsG` (F9) | MasterCtor.lean | MIXED | ctorLoop_sim (the earlier fields on the stack across a field's run) | satisfied at TempsAttacks.G1 (instantiated, D421); FALSE as first stated (equality up to `refs`/`etaRefs` records: a [Split] on a neutral GENERALISES it through Ω, record in `neutrals`): RESTATED (RULING-82-F9) | Q11 (its checker shadow: the count exact, each temporary equal or rewritten only by a recorded substitution, the label the same): gating, 0 in 4,448; Q11b: 2 rewritten, both TempsAttacks (whole check lead82 (D422)) | the assignment's clauses for the records (`TypedAssignment.neutral`/`.refs`/`.eta`); at a sealed program, the result's type being the generalised unknown's; the borrow case by the checker's rejections (`TempsAttacks.B1` to `B4`, D106) |

(F8 is `OldTyKeptM`'s two constructor clauses, row 14. The step also assumes `EvalTypedTyG` (row 75), `TypedKeptG` (row 13; the step uses its `eval` clause, row 15) and `MachineClean` (row 11), and the context's goodness (`Strict.FundCtx`, a premise of the top's hypothesis on steps). lead82, D422: `stepCtor_unerased` has NO `sorry` beneath it (`#print axioms`: propext, Classical.choice, Quot.sound); the 5,112 covered unerased runs are derived from these 12 named facts. The erased 1,904 are not a wrapper at a checked run (D422): open.)

### 12. The borrow `&p` and D112's invalidation (lead83; `Steps/Invalidate.lean`, `Meaning/Invalidated.lean`; RULING-83-1)

The table had no invalidation (`Decisions.invalidated` at its default `[]` in the chain's decisions), so the borrow step was FALSE at `DependentFields.LentIndexEnded` (lead83's finding). Since RULING-83-1 the table reads the decision `invalidatedM` (`DecTab.invalidated`), main's D165 to make it the checker's own. **The borrow of a direct place is DERIVED** (`stepBorrow_direct`, `Machine.stepBorrow_direct6`; no `sorry` beneath; docs/31 D424) from rows 162 to 165 with `PlaceTypeG` (row 77), `AccessG` (row 79) and `EvalInvDT` (PROVED); the 221 covered borrows through a positional projection are left stated.

| # | fact | file | kind | consumer | status today | swept? | note (what its truth leans on that its hypotheses do not say) |
|---|---|---|---|---|---|---|---|
| 161 | `OpenWriteFoldG` → `openWriteFoldG` | Steps/Invalidate.lean | CHECKER | the open step at a borrow, a write, [Entry]'s `&` capture | PROVED by unfolding (`openWriteFoldG`, since main's D165 made `openWrite` the loop over `Ochr.invalidated`; RULING-83-4); not a named fact any more | I01 to I03 kept as a regression of the sweep's mirror: 0 in 6,429 / 1,624 / 3,270 (whole check, lead83) | nothing |
| 162 | `BorrowInvD` | MasterBorrow.lean | CHECKER | stepBorrow_direct | swept; its prefix PROVED (`Machine.runs_evalCore_borrow`); FALSE as first written from any state (inside a private copy, a state already holding the fresh label's loan in an invalidated leaf), restated from a state whose labels are below the counter (`Inv`'s label-counter clause, `Pre.labels`) | A01: gating, 0 in 6,417 (whole check, lead83), at all 40 runs whose access ends a borrow and all 17 whose open writes (BC01) | [Repack]'s `what` reaches only its messages (the type part is the read's `placeTyPart`); `openWrite` leaves the pushed borrow on top (it ends no borrow the content holds: the access left none live in it) |
| 163 | `BorrowLendG` | MasterBorrow.lean | MIXED | the borrow's derivation | instantiated at MarkedFields.TreeRebPlain (a re-borrow ending a live borrow), DependentFields.LentIndexEnded, OpenAttacks.G1 (lead83) | BL01 (its checker side: the content lent holds no live loan, none in an erased position; the new label lent at the place alone, one plain site): gating, 0 in 6,417 (whole check, lead83), at all 40 and all 17 (BC01) | the content whole by the checker's tests (no `⊥`, no hole) means a whole `Sem` (`⊥` means `moved`); its strict membership from `SGood` (an open member, whole, is a member) |
| 164 | `OpenStepG` | MasterBorrow.lean | MIXED | the open step at a borrow, a write, [Entry]'s `&` capture | instantiated at LentIndexEnded (a leaf), OpenAttacks.G1 (a proof field under `*`), TreeRebPlain (nothing invalidated) | BO01 (no live label on an invalidated place's path), BO02 (an invalidated proof field holds no loan, no mark), BO03 (openWrite moves out exactly the existing invalidated places, ending exactly the borrows reached inside its leaves): gating, 0 in 10,908 (borrows, writes, match entries; whole check, lead83), at all 40 and all 17 borrows (BC01); BO04 (report: an invalidated place under `*` of a declaration with several constructors): met at 8 by the attack block `OpenAttacks83` (M1 to M4: index borrowed, written, sibling lent, proof sibling), BO01 to BO03 0 there; read: the reference's write of `moved` is defined at every typed future because the parent's constructor is the checker's (no live label at a prefix, BO01) and `Sem.updAt` writes the field by its index in that constructor value; with I01 to I03 (row 161) | BO01, BO02 (the reference accesses every invalidated place, path and content; the checker only a leaf's content); the reference's write of `moved` defined at every typed future where the checker's place exists (a field reached through a borrow of a type with more than one constructor: not yet met) |
| 165 | `LentOkG` | MasterBorrow.lean | MIXED (data model, table) | the borrow's derivation (at a field path; `lentOk` is `True` at a root and through `*`) | instantiated at LentIndexEnded, G1, TreeRebPlain, and at a TREE sibling (`OpenAttacks83.TreeSib`, `&c.b` with `x = Some(3) : W(b)`, `W(B1) = Void`: at the future `b = B1` the sibling is read by its own declaration, `Data.readTy`'s `ownTy` case: an open member; lead83, RULING-83-3) | LK01 (D112's coverage, checker side: after the open, a dependent sibling the decision did not invalidate holds a value typed by its content): gating, 0 in 368 (6 blocks with the attacks; 108 such siblings) | D112's coverage (every field whose declared type reads the index field written through is invalidated, or a tree typed by its content: `readTy`'s by-content case); the data model reads a field at its declared type (`DataFaithful`) |

**The write through a place is DERIVED** (`stepAssign_direct`, `assign_coreT`; no `sorry` beneath; docs/31 D426) from rows 166 to 171 with `OpenStepG` (row 164); the reference's write tests the value at the place's type AFTER the write since RULING-84-1 (docs/31 D425). (lead84, 2026-12-08; `Steps/MasterAssign.lean`): `evalCore`'s `.assign` at a direct place cut on the whole check (rows WA00 to WA07, WC01 the coverage of where something happens), one fact per seam, with `OpenStepG` (row 164) reused as it stands and `openWriteFoldG` (row 161) PROVED beneath it. The value waits in flight across the check, the access and the old borrow's end, inside single checker calls (no sub-run of `eval` between the push and the pop): the facts about the whole state carry it (WA05), so the deferred question of values waiting across later sub-runs (docs/31 D421) is not met here.

| # | fact | file | kind | consumer | status today | swept? | note (what its truth leans on that its hypotheses do not say) |
|---|---|---|---|---|---|---|---|
| 166 | `AssignInvD` | MasterAssign.lean | CHECKER | the write's derivation | swept (stated 2026-12-08); FALSE as first stated (the prefix and the check keep the KERNEL: the check makes unknowns at 7 of the whole check's 1,646 covered writes, the prefix moves the loan counter at 1), restated the same day: they are `Quiet` | WA01 (the seams re-run from the entry and the value's recorded run reproduce the recorded exit): 0 in 1,650 (whole check a); WA05 (the pop returns the value the run returned): 0 in 1,646 (whole check a); WA07 (the prefix and the check are `Quiet`): 0 in 204 on the three blocks where the kernel moves; WA07b reports which fields; WA09 (the check keeps the invariant, `KeepsInv`): gating | `lentProofAssign`'s branch is its own disjunct (a proof field assigned while part of its value is lent: the value runs on a private copy); the prefix and the check are quiet; `eval` restores the typing flag |
| 167 | `AssignHintG` | MasterAssign.lean | MIXED | the write's derivation (the prefix and the value's run) | swept; RESTATED AGAIN (lead85, D427): its untyped clause asked everywhere but at the OPEN case (an unchecked right-hand side handed no hint at a form the reference hints), which the induction hypothesis's open case covers at the place's content type; RESTATED (RULING-84-3): its untyped clause narrowed to right-hand sides whose run reads no hint (`Term.tailHintFree`); the rest is the stated class `AssignHintUC` (row 172). As restated before: false at 53 covered runs (whole check b, 2026-12-08: its untyped clause; the in-place close-off's write-back `*r := ⌈…⌉` in an UNCHECKED run, e.g. ReturnedBorrows.TailNoop: the checker hands no hint, the reference hands the place's type, and its run of the sealed program at the checker's (no hint, `err`) fails `ValGood`, so the induction hypothesis's untyped entry condition fails); stated (2026-12-08); RESTATED (RULING-84-2) as the prefix's fact, as `PlaceTypeG` is the type part's: from the step's entry conditions and the quiet prefix, the value's run's entry conditions at its end (`Pre`, a clean state, the term's unknowns typed, the hint below the counter and clean) and the hint agreement; attacked at a hinted bare constructor into an OPEN field (`AssignAttacks84.OpenHint`: the checker's hint the content's type, the reference's the read's at the old content's own record): stands, read | HT01 (RESTATED by lead85: an untyped right-hand side handed no hint where the reference hands the place's type is open; before: the narrowed clause, 0 in 221, whole check c), WA07 (the prefix `Quiet`); the per-run entry rows at the value's run (Inv E05, E11 `HintBelow`, E14 clean): gating | the checker's `placeType?` means the reference's content type at the place, also where the content is moved out or the field is open; `runT_hintIndep` where no tail reads the hint; the prefix keeps the invariant and cleanliness |
| 168 | `AssignMemG` | MasterAssign.lean | MIXED | the write's derivation (typed runs; an untyped one has the reference's success) | stated (2026-12-08); FALSE as first stated (its conclusion was the reference's test BEFORE the write, which fails at the accepted `StrongUpdate.OtherTree`: the model's fault, RULING-84-1, docs/31 D425); RESTATED at the after-write test (where the guarded write succeeds, the value a member of `placeTy` at the written state); attacked at strong updates to the same declaration at other parameters (`AssignAttacks84`): stands, read (`mem_readTy_tree'`, PROVED: the test is vacuous at a tree for a whole member of a data type of a declaration the context finds by name; no uniqueness of names needed) | MW01 (a typed borrow written only at a root), MW02 (a storable strong update writes a value typed by its content): gating; WA08 reports the strong updates by instance | conversion sound (the check's type is the place's type before the write, which at a root, through `*` (`Strict.placeTy_assignAt_rootDeref`) and at a leaf (`readTy_of_not_dat`) is its type after it); the declarations a data code names are the context's found by their names (how the model builds codes; `DataFaithful` for the shape's); a lent leaf (D112) checked on a private copy with the lent parts unknown |
| 169 | `AssignWriteG` | MasterAssign.lean | MIXED | the write's derivation (the counterpart of `BorrowLendG`, row 163) | stated (2026-12-08); RESTATED (RULING-84-2): no membership hypothesis (the clause tests after the write) | AW01 (after the owned access no live label is reached at the place where the old content is no borrow, none ended where it is a borrow at a root; the old borrow gone; the place holds the value popped), WA05: gating | D106 (the access ends no borrow the value in flight holds) and WA05 (the pop returns it); the owned access is the reference's full one where the old content is no borrow (D48, D111); the [Drop] test |
| 170 | `AssignLentOkG` | MasterAssign.lean | MIXED (data model, table) | the write's derivation (at a field path; `lentOk` is `True` at a root and through `*`) | stated (2026-12-08); RESTATED (RULING-84-2): the membership at the type after the write, after the guarded write | LK01 at writes (D112's coverage after the open, from the state rebuilt from the value's run): gating | as `LentOkG` (row 165): D112's coverage, `DataFaithful`; and the written value a member at the place's type after the write, so the other positions keep theirs |
| 171 | `AssignLentProofC` | MasterAssign.lean | the step's CLASS, stated | `stepAssign_direct` (the `lentProofAssign` branch: a proof field of a dependent constructor assigned while part of its value is lent) | STATED as its own class (RULING-84-2): the value runs on a private copy with the lent parts unknown, so the induction hypothesis says nothing of the reference's run at the related state; the route: the erased constructor's (handoff eighty-two, STEP 3) | WA02 reports it: 4 covered runs (whole check a) | the reference's run of the proof at the related state succeeds (the private copy's run is the inner derivation) |
| 172 | `AssignHintUC` | MasterAssign.lean | the step's CLASS, stated (a SHORTCUT taken knowingly, RULING-84-3) | `stepAssign_direct` | DELETED (lead85, D427, the general statement's eleventh change): its 63 covered runs are DERIVED, the 53 sealed write-backs by the induction hypothesis's open case at the place's content type, the 10 bare constructors the checker hints by its closed case | HT02 now reports the open case at a write | |
| 173 | the open halves of `StepCtor`, `StepPrim` | Master.lean | the steps' statements (stated steps) | `master` (the third conjunct of `IH`) | STATED with the steps (lead85, D427): at a constructor reading no hint and at `rewrite`/`rewriteR` the reference's run reads no hint at all, so each follows from its closed half at no hint (`EvalAtO.of_hintEq`, PROVED) once the step is derived; a hole is outside (`hasHolePrim`) | HO01, HO05 at those forms | |
| 174 | `argTakesHint_open` | MasterSucc.lean | CHECKER | `succArg_hintO`, `succ_coreG` | PROVED (lead85, D427): `argTakesHint` answers no hint in an untyped run at an argument form only at an open form (a constructor's parameters written or its declaration without any) | (HO05) | the state's declarations are a prefix of the context's (`CtxS.inds`) |
| 175 | `MatchOneInvD` | MasterMatchOne.lean | CHECKER (inversion) | the one-constructor match's derivation | PROVED (lead86, RULING-86-1: `Machine.matchOneInvD`, by unfolding `evalMatchInd`; `Steps/Machine/MatchOneInv.lean`). Its second disjunct WEAKENED to "typed, the content after the access an unknown or a neutral": as lead85 stated it (the refined re-run) it was FALSE at a match named `""` (`scrutType` skips its name test), guard `Regress/MatchOneEmptyName.lean`; part 3 restates the re-run on the declaration `scrutType` returns | MI01 (gating; dev run 0 in 15) | |
| 176 | `MatchOneStepG` | MasterMatchOne.lean | the step's CLASS (the derivation's target) | `StepMatchInd` at a one-constructor declaration, direct scrutinee | DERIVED on the constructor-value class (lead86, RULING-86-2): `stepMatchOne_val` (MasterMatchOneStep.lean; `EvalSimK` on `MatchValAt`: not by type, the access ends at a constructor value, closed under the kernel) from `MatchIndTagG`, `ScrutTypeG` (MIXED) with `TypedKeptG`, `ValsCongrA`, `MachineClean`; the inversion (row 175), `evalCore`'s prefix (`runs_evalCore_matchInd`) and row 177 PROVED. STATED for an unknown or a neutral scrutinee (part 3) and the match by type | MI00 (report: the cut); the map's "matchInd \| … \| one ctor \| a constructor value" | |
| 177 | `runT_matchInd_one` | MasterMatchOne.lean | MODEL (the reference's clause unfolded) | the one-constructor match's derivation | PROVED (lead86, by unfolding the `.matchInd` clause; the marked hole closed) | | |
| 178 | the projections (a read, borrow or write through a positional projection) | Master*.lean (the place, borrow and write steps' projection case) | the steps' CLASS, stated | `StepPlace`, `StepBorrow`, `StepAssign` at a non-direct place | STATED (lead85, RULING-85-8): the checker runs a projection as the one-constructor match, the reference resolves it on the meaning; the clause making the reference run the match (`projThen`) is PARKED on `spine-lead85-proj` (measured above five real re-proofs; handoff eighty-five); a number's `.0` (its predecessor, no match) is counted apart in the map | PJ00 to PJ02 (reports) | |
| 179 | `MatchEntryG` | MasterMatch.lean | MIXED | the match not at tail on several constructors (lead86, part 2); `MatchKnownDerivation` (stated) | stated by lead75, NOT INVENTORIED until lead86; read true; reused at `.matchInd` as it stands (generic in the term) | EN01 (gating, lead86; checker side from the access's end; dev run 0 in 15); EN01b (report: an entry that ends or lends) | |
| 180 | `matchValInv_gen`, `runs_joinEnds_inv`, `runs_joinDrop_inv`, `keep_staticJoin`, `runT_matchSev_val` | Machine/MatchOneInv.lean, Machine/MatchSevInv.lean, Machine/StaticJoinKeep.lean, MasterMatchOneStep.lean | CHECKER (inversions), MODEL (the reference's clause) | the match on several constructors (lead86, part 2) | PROVED (lead86, by unfolding) | MI02 (report: the cut: declared borrow, drops, the popped value) | |
| 181 | `EntryKeepsG` | MasterMatchSevStep.lean | CHECKER | `stepMatchSev_val` | NEW (lead86): `blockEntry` keeps the tail flags, the old types' entries and cleanliness (its clean clause: the machine lane's `MachineCleanIH.blockEntry`, to be a theorem) | EN02 (gating: flags and old types; dev 0 in 15); cleanliness by X11 | |
| 182 | `stepMatchSev_val` | MasterMatchSevStep.lean | the step's CLASS (DERIVED) | `StepMatchInd` at several constructors, a constructor value, the join's list EMPTY, the declared type not a borrow | DERIVED (lead86) from `MatchIndTagG`, `ScrutTypeG`, `MatchEntryG`, `JoinDropG`, `EntryKeepsG` (+ `TypedKeptG`, `ValsCongrA`, `MachineClean`, `Strict.FundCtx`); the inversions and the reference's clause PROVED. The derivation does not use the empty list (the restated `JoinDropG` covers the drops): dropping `JoinEmptyAt` from the class is one line once the restated fact is attacked (RULING-86-5). STATED: the dropping class; the lending path (declared a borrow: `JoinMarkG`, `ReservedKeptG`, `JoinLendG` as stated) | the map's "several \| a constructor value \| declared other \| join empty" | |
