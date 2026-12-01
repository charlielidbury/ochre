# Conversion lane notes (conv3): entries for docs/31, numbered C1, C2, … (the orchestrator folds them in)

## C1. N3 inside the induction for values that hold no code: [Conv-fun]'s premise DISCHARGED by the induction hypothesis (conv3, 2026-12-01; `spine-conv3`; the brief's task 1)

**The question.** Every step that compares assumed a fact for it ("N3 at this comparison": `ArmConvG`, `LeafConvG`, the argument checks'), and N3's own model half assumed `PremFn` (two functions whose generic calls observe alike are alike), whose soundness is the simulation at the generic call, i.e. the induction's own hypothesis. Is the hypothesis available where a step calls `conv`?

**Answer: yes, for values that hold no code** (`Conv/ConvAt.lean`). `ConvAt K φ n Q`: at every `Δ`, assignment and renaming of labels, a successful `conv` at a fuel `m ≤ n` of a pair in `Q`, from a state meeting `ConvEntry` (`Pre`, the [Rec] stack's tie, clean, plain mode, no tail flag, the table aligned at the comparison's end), changes only names and makes the two values alike. `convAt_fo`: `IH K φ N → CodeAt K φ N → ConvAt K φ N FOPair`, by induction on `N`, DERIVED from 7 named facts (below); `PremFn` is gone.

How each of the brief's four points is met, in Lean:
- (i) FUEL. `Refine` now records the fuel of every [Conv-fun] premise (`machPremisesRF R B`, `conv_refine_fuel`, PROVED, nothing assumed): a comparison at fuel `m` runs `convFnRun` below `m` and `callFn` two below that; `CallFnG` asks `IH` at the call's fuel plus one, which `IH K φ N` covers for every `m ≤ N`. Every consumer inside a step at fuel `n` compares at a fuel below `n`; the leaf compares outside the induction, where `master` gives `IH` at every fuel (`ih_all`).
- (ii) THE ASSIGNMENT. `IH` ranges over every `Δ` and `ρ`, so `CallFnG` is applied at every good assignment `ρ₁` of the generic unknowns (`GenGood`: agreeing with the comparison's below its counter, meeting `Asg` at the call point). The two sides run ONE AFTER THE OTHER (`g`'s from the state `f`'s private run left, names kept), so `g`'s call is applied at the extension `f`'s call PRODUCED, and the observations are compared under `g`'s final extension: the extensions compose, no merge of two independent extensions is needed.
- (iii) THE CONTEXT. The tie at both call points and at the comparison of the observations is the comparison's own, moved (`RecTie.move`; `convFnRun` keeps the stack): DERIVED. EXCEPTION, the function under check: its meaning is a member of its type only below the rank bound (`memBelow`), the generic unknowns are not on the stack, so the reference's call of it at them need not succeed and `CallFnG`'s untyped entry condition cannot be met. The hypothesis is NOT available there; what is used instead is a checker fact, `CurApartG`: a [Conv-fun] between the function under check and another global never succeeds (its generic call closes off at once to a sealed call of itself, D135; the other global, checked earlier, cannot name it). Closures (task 4) are not covered.
- (iv) THE REFERENCE SIDE. The reference never compares; at the generic call point a reference state is BUILT (one frame holding the borrow parameters' cells, the arguments' meanings as results): `GenPtG` (mixed).

**Found on the way.**
- (v) N3 for values WITHOUT code needs N3 for values WITH code: the observations of two first-order functions (a global returning a closure, or stuck at its argument) hold code. `conv_sound_fo'`'s `PremFn` hid this. `convAt_fo` takes N3 at code below `N` as a hypothesis (`CodeAt`, task 4's), and proves the first-order pairs itself.
- (vi) `CallFnG` is stated for the head's type `evalCall` hands (`fT` = the global's recorded type); `convFnRun` hands `none`. The same run (`funType?` reads the same type, `lookupGlobal`); `GenRunG` states it with the type.
- (vii) THE GENERIC CALL IS UNTYPED (`callFn … false`): N3 rests on the UNCHECKED instance of the hypothesis (`CallFnG` at `typed = false`, with its entry condition "the reference's call succeeds"). The brief's "checked instances only" cannot hold for [Conv-fun]. The code run is an accepted global's body (checked code), started untyped; when the lead lane's boundary for unchecked runs lands, the restated hypothesis must cover this call (no boundary: the callee is checked) or say what boundary it carries.
- (viii) As first written, `GenRunG` took any first-order second side and concluded it a global: FALSE (a generic run against an unknown function `.abs σ` succeeds, closing off). Repaired by asking [Conv-fun]'s premise only where the derivation's rule asks it, both sides function values (`isFnV`).
- (ix) The two consumers as stated (`ArmConvG`: every context, every fuel, from `Pre` alone; `LeafConvG` through `N3Hyps`: `PremFn` at every state and context) are NOT derivable from N3 inside the induction, which is per context (the `K` whose 32 steps hold), at a covered fuel, from the entry conditions, and needs of two types: no code, no `Prop` constructor value, a level, no loan. Loan-freedom is new: types are read at the constant future and the claim is at `φ ∘ π`; `meanV_congr` bridges them given that no global's type carries a label (`hK`, the m2-proofs proposal clause). Restated and DERIVED: `ArmConvAt` (`armConvAt_of`, from `ConvAt` and `hK`), the leaf (`leafConvAt_of`, from the 32 steps, `convAt_fo`'s facts, N3 at code, `hK`, `LeafGoalPopAt`, `LeafSideAt`).

**The named facts** (C checker, M model, X mixed):
1. `CallFnG` (X; the lead lane's call step, unproved; through it the hypothesis is applied, at `typed = false`).
2. `GenRunG` (C; `convFnRun` inverted; READ TRUE against Machine.lean).
3. `GenPtG` (X; READ TRUE, unattacked: the generic call points related to built reference states, clean, the reference's call succeeding, the table aligned; the comparison state meets `Pre`). Doubt to test first: `Inv` at a state whose environment `convFnRun` REPLACED (one fresh frame) while the caller's records (`neutrals`, `refs`, `etaRefs`, the goal) are kept.
4. `ObsExtG` (X; READ TRUE, unattacked; the paper's CV5: the observation's tail simulated, the call's result read as the function's value, every member argument list reached by a good assignment, a member of a Π-type determined by its values).
5. `CurApartG` (C; READ TRUE, unattacked).
6. `NamesPreG` (X; READ TRUE: a comparison's exit keeps `Pre` and cleanliness).
7. `LibAt` (C+M; conv2's `LibDecls`, `LibAnd`).

## C2. The function under check against another function, attacked; the acceptance test of `ConvAt` at three accepted programs; the leaf's comparison restated (conv3, 2026-12-01; the brief's task 2; RULING-C3-T1)

**`CurApartG` attacked first** (`Conv/AttackCur.lean`, block `ConvAtkCur`, verdicts and reasons asserted). The function under check is never a value in its own text but as a call's head (fix L1: `A2`; with no `by` it is not in scope, `A1`; in its own type it is rejected, `A7`, `A7b`; a constructor field of function type does not exist, D36). It is compared only as the HEAD of its own closed-off call `⌈f(σ)⌉`, whose comparison with another sealed call compares the heads and reaches [Conv-fun] between `f` and the other global: every such comparison is REJECTED (`S1`; `S2`, a body like `Gr`'s; `S9`, as an argument whose parameter's type names `Gs`; `S10`, through a global that calls `Gs`; `S4c`, through two closures). The argument why always: `f`'s generic call closes off again to `⌈f(σ')⌉`, so the other side's observation would have to be a sealed call whose head converts with `f`, which (no earlier global names `f`) is the same pair again, on the comparison stack, or another earlier global's pair: a finite descent, the relation being the least one. Compared with itself the fast path answers (`S3`, `S8`, `S11`), so the fact says "different". No accepted comparison of the function under check with a different function. Incompleteness: two accepted globals with the same stuck body are not identified (`S7`).

**The acceptance test** (`Conv/AccConvAt.lean`): `EF` (`Eq(Π(n : Nat). Nat, F, H)` in a declared type), `EW` (`Eq(Π(x : &Nat). Unit, W1, W2)`, the observation has a cell), `UV` (`P6(H, refl)`: [Call-type] evaluates a parameter type naming `F`), all accepted. From the state at a hole after the globals, `convFnRun`'s own code is replayed up to the generic call point and guarded: `GenPoint`'s clauses (temporaries end with the head and the generic arguments; one frame; stack, globals, tail flag kept; unknowns grown; plain mode), finding (vi) (`callFn` handed `none` and handed the global's type: one run, `sameCall`), the observations (`Z` and no cell; `()` and one cell holding `Z`, `W2`'s first write overwritten), the comparison keeping names only, and `GenPtG`'s doubt: the records and types the generic state keeps (the caller's) hold no loan and name only unknowns below the counter (WF11, WF6 at the call point), so nothing they hold points into the environment `convFnRun` replaced. `CurApartG` is vacuous at these (no recursion); exercised in `AttackCur`.

**The leaf's comparison restated** (`LeafGoalPopAt`, read): as first written in C1 it gave the entry conditions under the SAME assignment; the pop's ends re-run sealed programs and may close off again, naming fresh unknowns, so the right form is an extension agreeing below the leaf's counter (now stated), and `leafConvAt_of` carries the equality back by `hintM_congrA` (both types name only unknowns below the counter, from cleanliness). At `EF`, `EW`, `UV` the leaf compares `⊤` with `⊤` (the declared `Eq` computed to `⊤` at the type's evaluation, through [Conv-fun]): the fast path; the [Conv-fun] comparisons there are the `.eq` step's (`mkEqM`'s [Eq-refl]) and [Call-type]'s, not the leaf's.

**Loan-freedom at the consumers** (the orchestrator's (ix)): both comparisons see a type that is NOT stored (the arm's body type; the leaf's returned type): the stored-type clause is not enough; what gives it is cleanliness of a returned type (`TyClean`: no loan, unknowns below the counter; `MachineClean`'s postcondition of `eval`, `KeepsClean`'s clean value and type at the leaf), and for the goal and a given type `StClean`/`OptTyClean`.

**Truth inside the generic runs** (the orchestrator's (vii)(b)): none used. `premFnFO_of` discards `CallFnG`'s type agreement (`StrAgree`), the label and the deferred-type clauses; `ObsExtG` asks the meanings of the results (a proof result is the token on both sides) and the reference's call at MEMBER argument lists, where a proof parameter's domain is a true proposition by membership, not by any stored type; `GenPtG`'s call point has no typed argument (`tys` all `none`), a proof parameter's generic argument is `⋆`, and no generic unknown has a proposition's type. When the boundary lands, the call step is instantiated at boundary 0.

## C3. Attacks at values that hold code (conv3, 2026-12-01; the brief's task 3; RULING-C3-T2)

`Conv/AttackCode.lean` (block `ConvAtkCode3`; verdicts and reasons asserted): 37 declarations, nine families: (A) readings, (B) sealed programs equal after a refinement, (C) a stuck match before and after its refinement, (D) function types whose later parameter types read a borrow parameter, (E) η and globals of the same body, (F) a captured place written after the closure was formed, (G) arguments the generic call cannot reach (a false proposition, an empty type, a function argument, a function argument used through a borrow), (H) bodies that borrow from their parameter, (I) the orchestrator's addition, the first side's generic run refining a capture in place. **No false equation is accepted** (`MCf`, `MCc`, `SBf`, `DT3`, `EF`, `WF2`, `FHE`, `BXY`, `BAB`, `EtaF`, `EtaG` rejected; closures capture no borrow, `WF`). Every acceptance is true in the model (`RB`, `SB`, `MC`, `DT2`, `EG`, `EE`, `GG`, `BXR`). Incompletenesses (true, rejected): a `Unit` capture against a `TF(Z)` capture (`()` against an unknown, `RA`); two symmetric equations as parameter types (`DT4`); a closure against its own η-expansion, and a closure against one with fewer captures (`EtaL`, `WF3`: captures of different length are never identified); functions on an empty domain differing in their result (`GP`, `GV`); two closures over one unknown of a one-constructor type when the first reads its field (`EtaC`, `EtaD`: the first run's η-refinement makes only the first observation more defined).

**(I) answered:** the first side's run CAN change the state the second side runs in (an η-refinement and a generalisation record survive the private run, `restoreKeep`), but it cannot change what the second side's captures MEAN: the second closure value is held outside the state (its captures are not substituted), an η record is a path condition true at every assignment of the type, and a generalisation record is pinned by exact equality of text. Observed effect: only rejections (`EtaC`, `EtaD`). For N3 for code (task 4) this is the fact that the composition of extensions in C1 (ii) needs: `g`'s run is applied at the extension `f`'s produced, which meets the records `f`'s run left.

## C4. N3 for values that hold code, STATED inside the induction; the two halves are ONE induction on fuel (conv3, 2026-12-01; the brief's task 4; RULING-C3-T3)

`Conv/CodeAt.lean` replaces `Hyps.CodeOk` (outside the induction, at every premise set, from nothing) by N3 at EVERY pair of values of the class `Q` the checker holds, in `ConvAt`'s form: `convAt_merged : IH K φ N → ConvAt K φ N (QPair Q)`, by ONE induction on fuel. It is DERIVED from:
- task 1's 6 facts for the generic call of globals;
- the class (`CodeClass Q`: closed under the parts conversion compares, embedded values, captures);
- one named fact per clause:

| clause | Lean | status |
|---|---|---|
| CV1/CV4 `==` on code | `ReflQ` | UNPROVED; reduces to "the reference run never reads a binder's name" (MODEL; an induction over the whole run, the size of `RunCongr.lean`) and "an embedded constructor value records the parameters its position's type determines" (CHECKER; `==` ignores them, the run reads them; conv2) |
| CV2 data | the walk `convV_alike_Q` | PROVED: the congruences hold at any values, code inside included |
| CV3 sealed / Π-closure fast path | `SealedQ`, `PiCongQ` (over `AlikeT`: same text, alike embedded values) | UNPROVED; reduce to a congruence of the strict run in its embedded values' meanings and readings (MODEL; not the future congruence `RunCongr.lean` proves; not a theorem) and principle 7 (CHECKER: [Close]'s shape) |
| CV5 at two globals | `premFnFO_of` (now over any pair class) | DERIVED from the induction hypothesis (C1) and `ObsQG` |
| CV5 at a closure | `PremFnCloAt` | UNPROVED; reduces to the closure's call step (`StepCall`'s closure case, not built) |
| CV6 [Conv-pi] | `PremPiAt` | UNPROVED; reduces to (II) for `evalType` at `convPi`'s generic state and D210's transfer |
| unit laws on code | `UnitOk Q` (in `CodeModelAt`) | read true |
| observations of the class | `ObsQG` | CHECKER, read true at the class; FALSE at the first-order class (guarded: `AccConvAt`, `ERC`) |

The new facts are attacked as follows. `ObsQG` at the first-order class is refuted at an accepted program (`ERC`: two globals returning closures; the comparison of the first-order pair observes closures), which is why the class must be the checker's own. The code clauses' own attacks are task 3's 37 declarations (sealed programs (B)/(C) for `SealedQ`; closures (A)/(E)/(F)/(I) for `ReflQ`, `PiCongQ`, `PremFnCloAt`; function types (D) for `PremPiAt`). Not yet attacked: `ReflQ`'s recorded-parameter half (two code values equal by `==` but for an embedded constructor value's recorded parameters; conv2 read it true at reached states).

**(v), the orchestrator's question: ONE statement, ONE induction.** It works because no clause needs N3 at the same fuel. The derivation's sub-derivations (fields, captures, embedded values) are taken by the walk, a structural induction on the derivation, and the two function rules' premises by the hypothesis below `N`. The first-order statement (C1) needed N3 at code as a separate hypothesis ONLY because the first-order class is not closed under the generic observations. At the checker's class (closed under them, `ObsQG`) the halves merge. The class itself is a PARAMETER: its definition (the [Close]-shape invariant of the rules trial's sweep, `Rules/ShapeSweep.lean` on the unmerged `rules-trial`) is not on the proof line.

**RULING-C3-T3 note 1 (a stale value against a refreshed state).** Two things happen inside a comparison. It ends with names only (`NamesKept`). A generic run inside it may refine an unknown in place in the state, while a value held outside the state (the second closure in [Conv-fun]) keeps its old text. So the claim is made at the start's assignment, and two values clean at the start (naming only unknowns below its counter) are alike at EVERY assignment agreeing with it there, the end's included (`ConvAt.atEnd`, PROVED). The lemma that carries a value's meaning across the refinement is `AssignCongr.meanV_congrA` (PROVED, the meaning's congruence under an extension agreeing on the unknowns the value names), through `Alike.congrA` (PROVED; with `noProp_congr`, PROVED). Inside [Conv-fun] the same lemma carries the first side's observation across the second side's run; that is part of `ObsExtG`'s content.

**RULING-C3-T3 note 2: is item 147 in the paper?** YES. The paper's [Conv-fun] (appendix, after [Conv-pi]) says "their captured values are pairwise convertible (none, for a top-level function)", and the next paragraph says "There is no η rule". So `EtaL` and `WF3` (different numbers of captures) are rejected as the paper states. Nothing for the checker lane.

**`CurApartG`: not proved, the argument written beside it.** Its part (3), the descent in the least relation, is short. Parts (1) (the observation of the function under check is a sealed call headed by it: `callFn`'s closed-off branch) and (2) (no earlier global names it: an invariant of the globals table the proof line does not state) are facts about whole machine functions and the table. Over 30k.

## C5. `ReflQ`'s recorded-parameter half attacked; the class `Q` instantiated and swept (conv3, 2026-12-01; RULING-C3-T4)

**`ReflQ`, the recorded-parameter half** (`AttackRec.lean`, 14 declarations, verdicts and reasons asserted; guards on `==`): no false equation is accepted. `==` ignores a constructor value's recorded parameters (guarded: `MkPh[Nat](Z) == MkPh[Unit](Z)`), and the run reads them. `R2` is accepted and TRUE: two closures whose captures are exactly those two values. The closures themselves are not `==`, because their recorded capture types differ (guarded). So [Conv-fun] runs, and both observe `0`. The captures are alike only vacuously: no type has both as members.

Rejected:
- a returned value's parameters pinned by the codomain: `R3`, and `R3L` (`Nil` at `Li(Nat)` against `Li(Unit)`);
- one position, different parameters: `R4`, `R6b`, `R9`, at typing;
- through an unknown function: `R5` (a type parameter), `R6` (a value parameter `2` against `1`);
- through a refinement in place: `R8` true, `R8f` false.

An unchecked generic run records the parameters too (`NilF` against `NilG`, guarded in `AccConvAt`).

**The rule that makes the ignored parameters determined**, which the fact's statement can carry:
- A constructor value's type is its declaration at its RECORDED parameters (`ctorType`; D88, D105: written, inferred from the fields' types, or the expected type's).
- Every position a value enters compares that type with the position's by conversion: [Call-type], the field check, `Eq`'s and `Id`'s sides, an ascription, a typed `let`, the leaf against the goal. A capture's position is its recorded type, which `==` on code DOES compare.
- So two `==` values at ONE position mean the same.

**The class `Q`** (`ClassQ.lean`). The rules trial's [Close]-shape invariant is on the unmerged branch and is not ported. The smallest definition from what the proof line names, per value (`QB`):
- every constructor value records its parameters (WF10);
- every sealed program ends in a read (WF16);
- no misplaced `&` (WF8).

It is not [Close]'s full shape, so that half stays in `SealedQ`'s debt. It was SWEPT before anything was proved about it. At every state recorded over `CleanAttack`'s 47 blocks, every value the state holds is in `Q`: Ω's values, temporaries, stored types, unknowns' types, the goal, the records, the globals' types and values, and the comparison stack's pairs (the values a running [Conv-fun]/[Conv-pi] holds). At `ERC` the generic observations (closures) are in `Q`. `Q` is not every value (guard: a bare `Nil` is outside). NO value the checker holds is outside `Q`. `CodeClass Q` is not proved.

## The table of N3's clauses at the stop (wording: proved / derived from N named facts / read true / unread)

| Clause | Lean | Status |
|---|---|---|
| The machine half with the generic runs' fuel | `conv_refine_fuel` | proved |
| CV2 data, at any values | `convV_alike_Q`'s constructor cases (`alike_*`) | proved |
| The claim carried to the comparison's end | `ConvAt.atEnd`, `Alike.congrA`, `noProp_congr` | proved |
| CV5 at two globals | `premFnFO_of` | derived from 6 named facts (`CallFnG` unread here, the lead's; `GenRunG` read true, guarded at 4 programs; `GenPtG` read true, guarded in part; `ObsExtG` read true; `CurApartG` read true, attacked at 18; `NamesPreG` read true) and N3 below `N` |
| N3 at first-order pairs | `convAt_fo` | derived from those 6 + `LibAt` (read true) and `CodeAt` |
| N3 at the checker's class, one induction | `convAt_merged` | derived from those 6 + `CodeClass Q` (unread; `Q` swept), `CodeModelAt` (below), `PremPiAt`, `PremFnCloAt`, `ObsQG` (read true at `Q`, guarded at `ERC`) |
| CV1/CV4 `==` on code | `ReflQ` | unread as a proof; recorded-parameter half attacked (`AttackRec`), binder-name half unread |
| CV3 sealed and the Π-closure fast path | `SealedQ`, `PiCongQ` | read true (attacked at task 3's (B), (C)); unproved |
| CV5 at a closure | `PremFnCloAt` | unread as a proof (needs the closure's call step); attacked at task 3's (A), (E), (F), (I) |
| CV6 [Conv-pi] | `PremPiAt` | unread as a proof; attacked at task 3's (D) |
| unit laws on code | `UnitOk Q` | read true |
| the arm's comparison | `armConvAt_of` | derived from `ConvAt` and `hK` |
| the leaf's comparison | `leafConvAt_of` | derived from the 32 steps, `convAt_fo`'s facts, `CodeAt`, `hK`, `LeafGoalPopAt` (restated under an extension; read), `LeafSideAt` |
