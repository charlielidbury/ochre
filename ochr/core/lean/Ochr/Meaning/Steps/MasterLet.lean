import Ochr.Meaning.Steps.MasterTail
import Ochr.Meaning.Steps.FragLet
import Ochr.Meaning.Steps.MachineClean
import Ochr.Meaning.Steps.TempsUniform
import Ochr.Meaning.Steps.EvalCoreTyping

/-!
# The master induction's `let` step, typed and unerased, in general (lead22, 2026-11-22; docs/31 D152)

`letIn_core`/`stepLetIn_typed`: the step for `let x = u; w` from the induction hypothesis (`Master.IH`),
for every right-hand side and body, every value and type, every state with a frame meeting `Pre` and every
related good reference state, for a TYPED run of a `let` whose reading the table decides and does not make
a proof (so the table leaves it unerased). Its proof is the fragment's (`FragLet.letF_core`) with every
fragment-specific piece replaced by a general named fact, each stated here at the exact class it is used at:

* `ValsCongrA` (a fact about the model, NEW): the embedded values' condition moves to an extension of the
  assignment and `Δ` that agrees at the term's unknowns (the body is checked at the extension);
* `DeclOfScopeG` (since lead82; until then `LetTailDecl`, DELETED, FALSE where `u`'s reading fails): the table reads a `let` as its body in the scope extended by
  the right-hand side's reading, as the checker's `declOf` does (`Decide.lean`'s `.letIn` clause): what makes
  the reading the `let` hands its tail the table's reading of the tail, the hypothesis's entry condition;
* `LetPushG` (the push, NEW; the invariant's part is the checker's, the relation's the model's): moving the
  right-hand side's value from flight into the new binding on the checker's side, `pushBindShaped` of its
  meaning on the reference's, keeps `Pre` and `Rel` (the fragment's `push_frag`, for every value);
* `LetDropG` (the drop, NEW; the inversion of `dropTopBind` is the checker's, the relation across the ends the
  model's): the checker's `dropTopBind` is matched by the reference's drop (`LetDrop`: the binding's held label
  ended, or the borrows lent at it), with `Pre` and `Rel` after (the fragment's `drop_frag`, for every value);
  and, on the checker's side, the drop keeps the mode and the frames and pops the top binding's reading.

What the run keeps (`Kept`: the mode, the frames, the top readings; lead23, D154) is proved from `letInv`'s mode
facts, the sub-runs' induction hypotheses and the drop's; lead22's whole-machine `EvalTop` is gone.

The rest is proved: `letInv` (the machine lane's), (I) at `u` and `w` (`Strict.fund_all`), `SGood` after the
push (`Strict.sgood_pushBindShaped`), the body's reference run moved to the extended assignment
(`runT_congrA`, from the `let`'s unknowns being the start state's).

Not covered, each a separate obligation of `StepLetIn`: an UNTYPED `let` (`LetInv` is typed; the untyped
`evalCore` defers a call's type, `lazyTy`, and hands its tail the hint, where the reference hands none:
`HintIndep` needed, or the model's change of D151 extended); a `let` the table erases or reads as a proof or
`.any` (the erased mode, D150's ruling).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-! ## The facts the general step assumes -/

-- `LetTailDecl` / `LetTailDeclG` ("the table reads a `let` as its body in the extended scope", at every scope) are
-- DELETED (lead82, RULING-82-READS, docs/31 D423): FALSE where the right-hand side's own reading fails
-- (`TableFacts.letNope`). The `let` cores take `DeclOfScopeG` (`EvalReads.lean`), and the equation at a `let` whose own
-- reading succeeded (`letTailDeclStart_of`, PROVED from it) with the body's reading's success (`readsAt_letBody`).

/-- **A value fits a reading at every place under its binding** (lead27, docs/31 D185): the invariant's two shape clauses,
(V) (`ShapeFacts.fits`: a place the table reads as an inductive of `Γ` holds one of its constructors or a stand-in) and
(C⋆) (`ShapeFacts.proofCopy`: a place at the join's grain holding `⋆` is read as a copy), at every place rooted at a
binding read `du` that holds `v`, with the scope `sc` below it. The checker's content of such a place is `v` followed
along the place's path (`ckContent`), so this is what a push of `v` read `du` asks of the two clauses at the new
binding. -/
def FitsAt (D : Decisions) (Γ : List IndDecl) (sc : List DeclInfo) (du : DeclInfo) (v : Value) : Prop :=
  ∀ p : Place, p.steps.1 = 0 →
    (∀ w n args, v.follow p.steps.2 = some w → D.placeDecl (du :: sc) p = .ind n args →
      (Γ.find? (·.name == n)).isSome → w.fitsInd n = true) ∧
    (GrainOk D Γ (du :: sc) p → v.follow p.steps.2 = some .proof → D.copy (D.placeDecl (du :: sc) p) = true)

/-- **The value a typed `let` BINDS fits the table's reading of its right-hand side** (checker, NEW, lead27, docs/31 D185;
restated by machine12 on the lead's ruling, docs/31 D194): at the class the `let` runs its right-hand side at (typed,
no hint, not in tail position, no reading handed down, any erased depth), from a state meeting the checker's invariant,
where the binding's test passes (main's D131, `readingAgrees` at the value's type, the reading and the value: the
`let`'s inversion `LetInvD` exposes it), the value fits the table's reading of the term in the state's scope
(`FitsAt`). What the push needs of the invariant's shape clauses at the new binding. Before the restatement it was
asked of the right-hand side's run alone and was false (`Steps/Machine/FitProofCE.lean`: a `J` of a type function
returning `Prop` reads as data while its value is `⋆`; machine11), and still is after D131, which rejects the binding,
not the run (D193). Guarded on concrete programs in `Steps/FitGuards.lean`. UNREAD in this form. -/
def EvalFitsT : Prop :=
  ∀ (D : Decisions) (Γ : List IndDecl) (n : Nat) (h : Hint) (u : Term) (st₀ st₁ : MState) (bh : Nat) (v₀ : Value)
    (T₀ : Option Value),
    Inv D Γ st₀.norm → DecTab D st₁ → ModeR st₀ → st₀.tailNext = false → st₀.tailDecl = none →
    Runs (Ochr.eval n true u none) st₀ bh (v₀, T₀) st₁ →
    (∀ T, T₀ = some T → ∃ (s : MState) (b : Nat), Kern st₁ s ∧
      Runs (Ochr.readingAgrees n true h (some T) (D.declOf (DecideScope.topReadings st₀) u) v₀) s b () s) →
    FitsAt D Γ (DecideScope.topReadings st₀) (D.declOf (DecideScope.topReadings st₀) u) v₀

/-! ### `EvalFitsU`, `TableSoundL1`, `MemShapeL2`: DELETED (lead78, docs/31 D397)

The untyped `let`'s fit was `EvalFitsU` (mixed, unread), with its two links `TableSoundL1` (the table against the
reference at every place, root included) and `MemShapeL2` (a member's checker value has its type's shape, READ FALSE at
a borrow, machine12). All three are replaced by the derivation in `MasterUntyped.lean` (`fitsAt_unchecked`, from
`DeepFitG`'s five facts): the ROOT from the checker's own root test (`RootFit`, main's D159, PROVED) and two table facts;
BELOW the root from `MemShapeBelowG` (`MemShapeL2` restricted to non-borrows, which WF1 makes every sub-value) and
`TableSoundBelowG` (`TableSoundL1` below the root, its (C⋆) half read at the reference's meaning). -/

/-- The fit a sub-run gives, moved to the scope after it (its readings kept) and the reading the `let` names. -/
theorem fitsAt_of_eval {D : Decisions} {Γ : List IndDecl} {st st₀ st₁ : MState} {u : Term} {du : DeclInfo} {v₀ : Value}
    (hk₀ : Kern st st₀) (htop : DecideScope.topReadings st₁ = DecideScope.topReadings st₀)
    (hdu : D.declOf (DecideScope.topReadings st) u = du)
    (h : FitsAt D Γ (DecideScope.topReadings st₀) (D.declOf (DecideScope.topReadings st₀) u) v₀) :
    FitsAt D Γ (DecideScope.topReadings st₁) du v₀ := by
  rw [htop, ← hdu, ColumnC.topReadings_kern hk₀]
  exact h

/- `EvalKindW` (lead28, D188; restated by machine12, D192: "a typed or wanted run returns a borrow only at a borrow type")
is DELETED (lead80, docs/31 D412): it was FALSE in general at a global the checker never accepted (machine12's
`gb : Π(r : &Nat). Nat := r`, `Machine/KindCE.lean`'s `callGB`), and what it gave the `let` cores, the kind of the
right-hand side's value at its returned type, is now the general statement's CONCLUSION (R3, its ninth change:
`v.KindOf T?` in `EvalAt`), from the induction hypothesis at the right-hand side's run. -/

/-- **The push of a `let`'s binding, on both sides** (NEW; the fragment's `push_frag` for every value): from
the checker's state with the right-hand side's value `v₀` in flight at `T₀`, meeting `Pre` and related to the
reference's state after the right-hand side, whose result `ru` the value means and the type agrees with,
and which (I) makes good: the state with the value moved into a new top binding (read `du`) meets `Pre` and is
related to the reference's state with the result bound (`pushBindShaped`, read `du`). Since lead28 (docs/31 D188) also: the value has its type's kind
(`v₀.KindOf T₀`, what the invariant's clause (K) asks of the new binding; from `EvalAt`'s conclusion at the right-hand side, R3, D412).
Since lead55 (docs/31 D312) also: the type is CLEAN (`OptTyClean`: only typed unknowns, no misplaced `&`, no loan), what
the invariant's WF6, WF8, WF11 ask of the stored type, which nothing else here gives (`StrAgree` is meaning-level and
`⟦&A⟧ = ⟦A⟧`). The step supplies it from `MachineClean.eval` at the right-hand side's own run. As stated before
(`LetPushG_unclean`) it read FALSE: a returned `Eq(&Nat, 0, 0)` agrees with `Eq(Nat, 0, 0)` and breaks WF8 when stored.
RESTATED (lead64, RULING-64-GUARD, docs/31 D358): the agreement is GUARDED (`AgreeOwed K v₀`, what the right-hand side's
step gives) and the boundary is below the frame count (`UcBelow K st₁`; lead64 wrote it `UcEntry K false st₁`, which meant
the same until RULING-65-UCENTRY made the no-boundary case checked-only). Still read true: where the guard fails the
context has a boundary `k` and `v₀` is the token `⋆`, so the new position (frame `st₁.env.size - 1 ≥ k`) is ERASED in
the relation's skeleton (`tokAt`), and `⋆` means `•` at every hint (`Value.mean`), so nothing else the push concludes
reads the type; where it holds, the hypotheses are the old ones. Before: `LetPushG_noBoundary`. EXPOSED (lead118, 17
December), FALSE AS STATED where the state is admitted: since `AgreeOwed` sees through a borrow and a global loan (the
team lead's ruling on rows 77, 163), the guard also fails at `v₀ = borrow_l ⋆` under a boundary (a `let y = &x` of a
binding `x` of the unchecked suffix holding `⋆` at a data reading, lead115's state for row 77), and there the new
position was NOT erased: the skeleton's `tokAt` read the bare token, which does not see through the borrow, so the
relation asked the stored `&Nat` to agree with the reference's `&P`, which nothing gives. Before the ruling the same state
made `BorrowLendG` false instead (it promised that agreement). REPAIRED (lead120, 17 December, the team lead's ruling:
one erasure predicate): the skeleton's erasure reads `tokThru` too (`tokAt`), so at the pushed position (frame
`st₁.env.size - 1 ≥ k` by `UcBelow`) the new binding is erased EXACTLY where `AgreeOwed K v₀` fails; the statement is
unchanged. The cost of the change, measured: the join's data drop needed the checker fact `DropNotWrappedTokG`. -/
def LetPushG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st₁ stB : MState) (v₀ : Value)
    (T₀ : Option Value) (x : Hint) (p : Bool) (du : DeclInfo) (ru : Res) (s₁ : SState),
    0 < st₁.env.size → UcBelow K st₁ →
    Pre K ρ (st₁.withTempT v₀ T₀) → Rel K ρ φ π (st₁.withTempT v₀ T₀) s₁ → Strict.SGood K.dm K.Γ φ s₁ →
    meanV K ρ (fun l => φ (π l)) ru.2 v₀ = ru.1 → (∀ T, T₀ = some T → AgreeOwed K v₀ → StrAgree K ρ T ru.2) →
    (T₀ = none → ru.2.m = TyM.err) →
    ru.2.label = (Value.heldLabel v₀).map π →
    Strict.GoodRes K.dm.read ru → Strict.LabOk K.dm s₁ ru → LoU s₁ ru.2.label →
    FitsAt K.D K.Γ (DecideScope.topReadings st₁) du v₀ → v₀.KindOf T₀ → OptTyClean st₁.absTy.size T₀ →
    Kern { st₁ with env := Env.pushBindE st₁.env x T₀ v₀ p du } stB →
    Pre K ρ stB ∧ Rel K ρ φ π stB (pushBindShaped s₁ { ty := ru.2, val := fun _ => ru.1, decl := du })

/-- **`LetPushG` as stated from lead55 to lead63**, before the boundary of the unchecked suffix (kept as the record): the
agreement unguarded, no boundary hypothesis. -/
def LetPushG_noBoundary : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st₁ stB : MState) (v₀ : Value)
    (T₀ : Option Value) (x : Hint) (p : Bool) (du : DeclInfo) (ru : Res) (s₁ : SState),
    0 < st₁.env.size →
    Pre K ρ (st₁.withTempT v₀ T₀) → Rel K ρ φ π (st₁.withTempT v₀ T₀) s₁ → Strict.SGood K.dm K.Γ φ s₁ →
    meanV K ρ (fun l => φ (π l)) ru.2 v₀ = ru.1 → (∀ T, T₀ = some T → StrAgree K ρ T ru.2) →
    (T₀ = none → ru.2.m = TyM.err) →
    ru.2.label = (Value.heldLabel v₀).map π →
    Strict.GoodRes K.dm.read ru → Strict.LabOk K.dm s₁ ru → LoU s₁ ru.2.label →
    FitsAt K.D K.Γ (DecideScope.topReadings st₁) du v₀ → v₀.KindOf T₀ → OptTyClean st₁.absTy.size T₀ →
    Kern { st₁ with env := Env.pushBindE st₁.env x T₀ v₀ p du } stB →
    Pre K ρ stB ∧ Rel K ρ φ π stB (pushBindShaped s₁ { ty := ru.2, val := fun _ => ru.1, decl := du })

/-- **`LetPushG` as stated from lead28 to lead54: read FALSE** (docs/31 D310 finding 1; D312), kept as the record: it asked
nothing of the stored type's contents, so a right-hand side returning `Eq(&Nat, 0, 0)` (agreeing in meaning with
`Eq(Nat, 0, 0)`) meets its hypotheses and the pushed binding breaks the invariant's WF8. -/
def LetPushG_unclean : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st₁ stB : MState) (v₀ : Value)
    (T₀ : Option Value) (x : Hint) (p : Bool) (du : DeclInfo) (ru : Res) (s₁ : SState),
    0 < st₁.env.size →
    Pre K ρ (st₁.withTempT v₀ T₀) → Rel K ρ φ π (st₁.withTempT v₀ T₀) s₁ → Strict.SGood K.dm K.Γ φ s₁ →
    meanV K ρ (fun l => φ (π l)) ru.2 v₀ = ru.1 → (∀ T, T₀ = some T → StrAgree K ρ T ru.2) →
    (T₀ = none → ru.2.m = TyM.err) →
    ru.2.label = (Value.heldLabel v₀).map π →
    Strict.GoodRes K.dm.read ru → Strict.LabOk K.dm s₁ ru → LoU s₁ ru.2.label →
    FitsAt K.D K.Γ (DecideScope.topReadings st₁) du v₀ → v₀.KindOf T₀ →
    Kern { st₁ with env := Env.pushBindE st₁.env x T₀ v₀ p du } stB →
    Pre K ρ stB ∧ Rel K ρ φ π stB (pushBindShaped s₁ { ty := ru.2, val := fun _ => ru.1, decl := du })

/-- **`LetPushG` as stated before lead27: FALSE** (machine10's reading; docs/31 D185), kept as the record. Two ways: the
pushed value `v₀` and the reading `du` it is bound at were unrelated (now the hypothesis `FitsAt`; the conclusion's
shape clause fails at a value that does not fit, `letPush_old_breaks_fits`); and at a value with no type (`T₀ = none`)
the checker's binding reads `err` while the reference's has the result's type (D183; ruling asked, D185). -/
def LetPushG_old : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st₁ stB : MState) (v₀ : Value)
    (T₀ : Option Value) (x : Hint) (p : Bool) (du : DeclInfo) (ru : Res) (s₁ : SState),
    0 < st₁.env.size →
    Pre K ρ (st₁.withTempT v₀ T₀) → Rel K ρ φ π (st₁.withTempT v₀ T₀) s₁ → Strict.SGood K.dm K.Γ φ s₁ →
    meanV K ρ (fun l => φ (π l)) ru.2 v₀ = ru.1 → (∀ T, T₀ = some T → StrAgree K ρ T ru.2) →
    ru.2.label = (Value.heldLabel v₀).map π →
    Strict.GoodRes K.dm.read ru → Strict.LabOk K.dm s₁ ru → LoU s₁ ru.2.label →
    Kern { st₁ with env := Env.pushBindE st₁.env x T₀ v₀ p du } stB →
    Pre K ρ stB ∧ Rel K ρ φ π stB (pushBindShaped s₁ { ty := ru.2, val := fun _ => ru.1, decl := du })

/-- **The first form's shape clause fails where the value does not fit** (kernel-checked, lead27): `Z` bound at a
reading the table reads as an inductive of `Γ` does not fit it. With machine10's reading (the premises of
`LetPushG_old` say nothing relating `v₀` and `du`, and the pushed state's `ShapeFacts.fits` asks exactly this at the new
binding), this is why `LetPushG_old` is false. -/
theorem letPush_old_breaks_fits {D : Decisions} {Γ : List IndDecl} {sc : List DeclInfo} {du : DeclInfo} {n : String}
    {args : List DeclInfo} (hD : D.placeDecl (du :: sc) (.var 0) = .ind n args) (hΓ : (Γ.find? (·.name == n)).isSome) :
    ¬ FitsAt D Γ sc du .zero := by
  intro h
  have := (h (.var 0) rfl).1 .zero n args rfl hD hΓ
  simp [Value.fitsInd] at this

open Classical in
/-- **The reference's drop succeeds only as `LetDrop` says** (PROVED, by unfolding; the converse of `letDrop_eval`,
lead154): where the state has a frame, a drop of the top binding that returns something is a `LetDrop`. -/
theorem letDrop_of_isSome {K : RunCtx} {φ : Future} {s₂ : SState} {x : Res}
    (h : (let held : Option Nat := match s₂.env.getLast? with
        | some fr => s₂.shape (.bind s₂.topIdx (fr.binds.length - 1))
        | none => none
      if (match held with | some l => EndOk K φ s₂ l | none => LetLendersOk K φ s₂) then
        let s := match held with | some l => s₂.endLabel l | none => letLenders s₂
        some (x, s.dropLast)
      else none).isSome)
    (hl : s₂.env.getLast?.isSome) : ∃ s₃, LetDrop K φ s₂ s₃ := by
  obtain ⟨frs, hfr⟩ := Option.isSome_iff_exists.1 hl
  simp only [hfr] at h
  cases hsh : s₂.shape (.bind s₂.topIdx (frs.binds.length - 1)) with
  | none =>
    simp only [hsh] at h
    split at h
    · exact ⟨_, frs, hfr, .inl ⟨hsh, ‹_›, rfl⟩⟩
    · simp at h
  | some L =>
    simp only [hsh] at h
    split at h
    · exact ⟨_, frs, hfr, .inr ⟨L, hsh, ‹_›, rfl⟩⟩
    · simp at h

/-- **The drop of a `let`'s binding, on both sides** (NEW; the fragment's `drop_frag` for every value): the
checker's successful `dropTopBind` from a state meeting `Pre`, related to a good reference state, is matched by
the reference's drop of its top binding (`LetDrop`), keeping the temporaries, only growing the tables, with
`Pre` and `Rel` after; on the checker's side it keeps the mode and the frames and pops the top binding's
reading, and keeps the [Rec] stack (R1, lead47, docs/31 D284: read true, `dropTopBind` ends borrows and re-runs sealed
programs, each re-run restoring the stack it saved) and the goal (the goal clause, lead48, docs/31 D290: read true, an
[End] substitutes with `types := false`, so neither the drop nor its ends write the goal, D288), and the reading mode
(`liveScope`, lead165: `ModeR.liveScope` is carried across a run by `Kept.live`; the checker writes the flag only in
`withLive`, which restores it). RESTATED (lead170, 23 December; the orchestrator's ruling (3); row 9 UNSETTLED at one
link, lead166): it takes the induction hypothesis at the drop's fuel (`IH K φ n`, the form `DropValueG` takes): the
value a sealed program's re-run puts back where the drop ends a borrow is sound by the hypothesis at the re-run. Its
consumers (`letIn_core`, `letIn_coreU`, `letCall_coreU`) are inside the induction and pass `ih.lower`. A full attack of
the restated fact is owed. -/
def LetDropG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (W st₃ : MState) (s₂ : SState) (n bh : Nat),
    -- lead170 (the orchestrator's ruling (3), 23 December): the induction hypothesis at the drop's fuel (as
    -- `DropValueG` takes it): a drop that ends a borrow puts back the value a sealed program's RE-RUN returns, whose
    -- soundness the hypothesis gives; the three consumers are inside the induction (`ih.lower`)
    IH K φ n →
    0 < W.env.size → Pre K ρ W → Rel K ρ φ π W s₂ → Strict.SGood K.dm K.Γ φ s₂ →
    -- lead154 (row 9, lead144's attack): in a run that is not type-checking the checker's drop ends a borrow without
    -- re-testing its content, so the reference's strict end is an ENTRY condition there (the untyped consumers hold it
    -- from the reference's run of the whole `let`); in a type-checking run it is concluded
    (W.typing = false → s₂.env.getLast?.isSome → ∃ s₃, LetDrop K φ s₂ s₃) →
    Runs (Ochr.dropTopBind n) W bh () st₃ →
    ∃ s₃, LetDrop K φ s₂ s₃ ∧ topTemps st₃.env = topTemps W.env ∧
      (W.absTy.size ≤ st₃.absTy.size ∧ W.nextLoan ≤ st₃.nextLoan) ∧ Pre K ρ st₃ ∧ Rel K ρ φ π st₃ s₃ ∧
      ModeEq W st₃ ∧ st₃.env.size = W.env.size ∧
      DecideScope.topReadings st₃ = (DecideScope.topReadings W).tail ∧ st₃.recStack = W.recStack ∧ st₃.goal = W.goal ∧
      st₃.liveScope = W.liveScope

/-- **The embedded values' condition moves to an extension that agrees at the term's unknowns** (a fact about
the model, NEW; at each embedded value by `runT_congrA`, whose run reads only the unknowns it holds). The
fragment had it for free (its terms embed no value); a `let`'s body is checked at the extension its
right-hand side handed on. Restated at the ENTRY condition `Strict.ValsE` (lead123: `ValsP` and soundness, `VOk`);
PROVED (`valsCongrA`, MatchModel.lean: the soundness half is `Strict.vok_congrA`). -/
def ValsCongrA : Prop :=
  ∀ (K : RunCtx) (Δ' : Nat → TyS) (ρ ρ' : Assignment) (φ : Future) (t : Term),
    (∀ σ, t.anyAtom (· == .abs σ) = true → AgreeA K Δ' ρ ρ' σ) →
    t.valsOk (Strict.ValsE K ρ φ) → t.valsOk (Strict.ValsE (KA K Δ') ρ' φ)

namespace LetGuards

open Ochr.Meaning.Regress.GenNeutralContent (isOk outSt outVal)

/-- `let x = S(Z); let y = (); x`: a body whose run pushes and drops two bindings. -/
def bodyLL : Term := .letIn ⟨"x"⟩ (.succ .zero) (.letIn ⟨"y"⟩ .tt (.place (.var 1)))

/-- A state with one frame holding one binding read `.unit`. -/
def stLL : MState := { env := #[{ binds := #[{ hint := ⟨"z"⟩, ty := some .tUnit, val := .unit, decl := .unit }] }] }

-- `Kept` at a concrete run: the run succeeds, in the plain mode, with the frames and the top readings kept
#guard isOk (Ochr.eval 100 true bodyLL none) stLL 100000
#guard (outSt (Ochr.eval 100 true bodyLL none) stLL 100000).env.size == stLL.env.size
#guard DecideScope.topReadings (outSt (Ochr.eval 100 true bodyLL none) stLL 100000) == DecideScope.topReadings stLL
#guard let st' := outSt (Ochr.eval 100 true bodyLL none) stLL 100000
  !st'.copying && !st'.inPlace && !st'.headEval && st'.erasedDepth == 0

-- the `let`'s clause at the checker's `declOf` (the old `LetTailDecl`'s instance): `let y = (); #1` read in the scope `[.other]` is `#1` read in
-- `[.unit, .other]` (`.other`), and `let y = (); #0` is `.unit`
#guard outVal (withLive true (Ochr.declOf 100 false [] [] (.letIn ⟨"y"⟩ .tt (.place (.var 1)))))
    (scopeState stLL [.other]) 100000 ==
  outVal (withLive true (Ochr.declOf 100 false [] [] (.place (.var 1)))) (scopeState stLL [.unit, .other]) 100000
#guard outVal (withLive true (Ochr.declOf 100 false [] [] (.letIn ⟨"y"⟩ .tt (.place (.var 0)))))
    (scopeState stLL [.other]) 100000 == .unit

/-- One frame holding `z` read `.unit` and, on top, `x ↦ 1` read `.other` at `Nat`. -/
def stLL2 : MState := { env := #[{ binds := #[{ hint := ⟨"z"⟩, ty := some .tUnit, val := .unit, decl := .unit },
  { hint := ⟨"x"⟩, ty := some .tNat, val := .succ .zero, decl := .other }] }] }

-- `LetDropG`'s checker part at a concrete drop: `dropTopBind` keeps the frames and the mode and pops the top
-- binding's reading
#guard isOk (Ochr.dropTopBind 100) stLL2 100000
#guard (outSt (Ochr.dropTopBind 100) stLL2 100000).env.size == stLL2.env.size
#guard DecideScope.topReadings (outSt (Ochr.dropTopBind 100) stLL2 100000) == (DecideScope.topReadings stLL2).tail
#guard let st' := outSt (Ochr.dropTopBind 100) stLL2 100000
  !st'.copying && !st'.inPlace && !st'.headEval && st'.erasedDepth == 0

end LetGuards

/-! ## Small lemmas -/

theorem size_pushBindE (E : Env) (h : Hint) (ty : Option Value) (v : Value) (p : Bool) (d : DeclInfo) :
    (Env.pushBindE E h ty v p d).size = E.size := by
  simp [Env.pushBindE]

theorem absBelow_mono {t : Term} {a b : Nat} (h : t.absBelow a) (hab : a ≤ b) : t.absBelow b :=
  fun σ hσ => Nat.lt_of_lt_of_le (h σ hσ) hab

theorem absBelow_letIn {x : Hint} {u w : Term} {n : Nat} (h : (Term.letIn x u w).absBelow n) :
    u.absBelow n ∧ w.absBelow n :=
  ⟨fun σ hσ => h σ (by simp [Term.anyAtom, hσ]), fun σ hσ => h σ (by simp [Term.anyAtom, hσ])⟩

/-- **The push of a binding keeps the state clean** (PROVED; lead55, docs/31 D312, the orchestrator's condition (3): a
pure state update carrying `StClean` is proved, not named): a clean value at a clean type, or none, bound on top. -/
theorem StClean.pushBindE {st : MState} {h : Hint} {T? : Option Value} {v : Value} {p : Bool} {d : DeclInfo}
    (hs : StClean st) (hv : ValClean st.absTy.size v) (hT : OptTyClean st.absTy.size T?)
    (hvr : v.borrowBelowRoot = false) :
    StClean { st with env := Env.pushBindE st.env h T? v p d } := by
  refine hs.of_env fun fr hfr => ?_
  simp only [Env.pushBindE, Array.toList_modify] at hfr
  rcases mem_modify_cases hfr with h₁ | ⟨fr₀, h₀, rfl⟩
  · exact .inl h₁
  · right
    have hc := hs.frame h₀
    refine ⟨hc.1, fun b hb => ?_⟩
    simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hb
    rcases hb with hb | rfl
    · exact hc.2 b hb
    · exact ⟨⟨hv, hvr⟩, fun T e => hT T e, fun P ws j e => by cases e⟩

/-- The right-hand side's run, from a clean start, returns a clean value and type and ends clean (`MachineClean.eval`
at the run the step holds; lead55, docs/31 D312). -/
theorem eval_clean (hcl : MachineClean) {m : Nat} {typed : Bool} {u : Term} {hint : Option Value} {st₀ st₁ : MState}
    {b : Nat} {v₀ : Value} {T₀ : Option Value} (hs : StClean st₀) (hu : TermClean st₀.absTy.size u)
    (hh : OptTyClean st₀.absTy.size hint) (hr : Runs (Ochr.eval m typed u hint) st₀ b (v₀, T₀) st₁) :
    StClean st₁ ∧ ValClean st₁.absTy.size v₀ ∧ OptTyClean st₁.absTy.size T₀ ∧
      (∀ P ws, st₁.callTyLater = some (P, ws) → TyClean st₁.absTy.size P ∧
        ∀ w ∈ ws, ValClean st₁.absTy.size w ∧ w.borrowBelowRoot = false) ∧
      v₀.borrowBelowRoot = false :=
  let ⟨h₁, h₂, h₃, h₄, h₅⟩ := (hcl.eval m typed u hint none st₀ hu (.of_optTyClean hh) (optTyClean_none _)).run hs hr
  ⟨h₁.clean, h₂, h₃, h₄, h₅⟩

/-- The tables grow from a state to one whose environment alone was replaced and which is then the kernel of another. -/
theorem TablesGrow.of_kern_env {a b : MState} {E : Env} (hk : Kern { a with env := E } b) : TablesGrow a b :=
  (⟨rfl, rfl, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, Nat.le_refl _⟩ : TablesGrow a { a with env := E }).trans
    (Machine.TablesGrow.of_kern hk)

/-! ## The step -/

section
variable {K : RunCtx} {φ : Future}

/-- **A typed, unerased `let`, at `evalCore`, in general.** From the induction hypothesis at the fuel of the
`let`'s `eval` and the facts above. -/
theorem letIn_core (hDS : DeclOfScopeG) (hPu : LetPushG) (hDr : LetDropG)
    (hTK : TypedKeptG) (hVC : ValsCongrA) (hFT : EvalFitsT) (hcl : MachineClean) (hQB : QuietDropTopBindG)
    (hc : Strict.FundCtx K) {ρ : Assignment} {m : Nat} {x : Hint} {u w : Term} (ih : IH K φ (m + 3)) :
    CoreSimK K ρ φ (m + 1) (.letIn x u w) (fun st => 0 < st.env.size ∧ st.typing = true) (· = true) := by
  intro st st' typed hint v T? s π hue ⟨hne, hflag⟩ hty hm hctl htn htd hcd hp hrt hr hS hv hab het hcho hhb hec hnh hfl _ hD given hgc bh h
  subst hty
  have huc : K.uc = none := hue.none_of_typed
  -- D158: the right-hand side returned a type (a typed run defers none), so the promised type's clause of its step is
  -- not consumed here
  obtain ⟨du, st₀, st₁, stB, st₂, st₃, v₀, r, T₀, p, bh₁, bh₂, bh₃, hk₀, hm₀, htn₀, htd₀, htdB, hru, hdu,
    hkB, hmeB, htnB, hrw, hrd, hk₃, hme₃', hD₁, hD₂, hRA, hT₀s, hty₂⟩ := Machine.letInvD m x u w hint st st' bh v T? K.D htn htd hD h
  obtain ⟨habu, habw⟩ := absBelow_letIn hab
  have hnhu : u.hasHolePrim = false := by simp [Term.hasHolePrim] at hnh; exact hnh.1
  have hnhw : w.hasHolePrim = false := by simp [Term.hasHolePrim] at hnh; exact hnh.2
  have hsz₀ : st₀.env.size = st.env.size := (ColumnC.size_of_erase hk₀.env).symm
  -- the right-hand side starts clean, and returns a clean value and type (`MachineClean.eval` at its run)
  have hec₀ := hec.of_kern hk₀
  have habu₀ : u.absBelow st₀.absTy.size := by rw [← hk₀.absTy]; exact habu
  have hetu₀ : u.EmbTyped K ρ st₀ := (het.sub (fun σ hσ => by simp [Term.anyAtom, hσ])).of_absTy hk₀.absTy.symm
  have hetw₀ : w.EmbTyped K ρ st₀ := (het.sub (fun σ hσ => by simp [Term.anyAtom, hσ])).of_absTy hk₀.absTy.symm
  obtain ⟨hcl₁, hcv₀, hcT₀, -, hvr₀⟩ := eval_clean hcl hec₀.clean ⟨habu₀, hec.refOk.1, embOk_bbr hec.vals.1⟩ (optTyClean_none _) hru
  -- the step for `u`
  have hOu := (ih m (by omega) K.Δ ρ).1 K.uc u st₀ st₁ true none v₀ T₀ s π (UcEntry.of_none huc) (hm.of_kern hk₀ hm₀) (fun _ => htn₀) (by omega) (.inl htd₀)
    (hp.of_kern hk₀) (hrt.of_kern hk₀) (hr.of_kern hk₀) hS hv.1 habu₀ hetu₀
    (hcho.of_imp (fun _ h => by simp_all [Ochr.Term.headOnlyN])) (hintBelow_none _)
    ⟨hec₀.clean, hec.vals.1, HintClean.none _⟩ hnhu (fun e => by cases e) hD₁ none (optTyClean_none _) bh₁ hru
  rw [htn₀] at hOu
  obtain ⟨⟨ρ₁, Δ₁, π₁, ru, s₁, he₁, hxu, hmu, hau, hlu, hp₁, hr₁, -, hglu, hTu⟩, hK₁, hkind₁⟩ := hOu
  have hxu' : runT K ρ φ false (.plain TyM.err) u s = some (ru, s₁) := hxu
  obtain ⟨hgu, hlabu, hlouu, hS₁⟩ := Strict.fund_all hc u (valsP_of_E hv.1) false (.plain TyM.err) s s₁ ru hS hxu'
  have hm₁ : ModeR st₁ := (hm.of_kern hk₀ hm₀).of_kept hK₁
  have hsz₁ := hK₁.size
  have htop₁ := hK₁.top
  have hne₁ : 0 < st₁.env.size := by omega
  -- the value fits its reading at the new binding (the checker's fact, at the typed run of `u`)
  have hfit := fitsAt_of_eval hk₀ htop₁ hdu
    (hFT K.D K.Γ m x u st₀ st₁ bh₁ v₀ T₀ (hp.of_kern hk₀).inv hD₁ (hm.of_kern hk₀ hm₀) htn₀ htd₀ hru
      (by rw [← ColumnC.topReadings_kern hk₀, hdu]; exact hRA))
  -- the push, on both sides
  obtain ⟨hpB, hrB⟩ := hPu { K with Δ := Δ₁ } ρ₁ φ π₁ st₁ stB v₀ T₀ x p du ru s₁ hne₁ (UcBelow.of_none huc) hp₁ hr₁ hS₁ hmu hau (fun hn => absurd hT₀s (by rw [hn]; decide)) hlu
    hgu hlabu hlouu hfit hkind₁ hcT₀ hkB
  -- the pushed state is clean (the push lemma, PROVED)
  have hclB : StClean stB := (hcl₁.pushBindE hcv₀ hcT₀ hvr₀).of_kern hkB
  have hSB : Strict.SGood K.dm K.Γ φ (pushBindShaped s₁ { ty := ru.2, val := fun _ => ru.1, decl := du }) := by
    by_cases hs₁ : s₁.env = []
    · rw [Strict.pushBindShaped_nil _ _ hs₁]; exact hS₁
    · exact Strict.sgood_pushBindShaped hS₁ _ rfl hgu hlabu hlouu hs₁
  have hpb : pushBindShaped s₁ { ty := ru.2, val := fun _ => ru.1, decl := K.D.declOf (scopeOf s) u } =
      pushBindShaped s₁ { ty := ru.2, val := fun _ => ru.1, decl := du } := by
    rw [scopeOf_rel hr, hdu]
  -- the step for `w`, at the extended context
  have hszB : stB.env.size = st₁.env.size := by
    rw [← ColumnC.size_of_erase hkB.env]; exact size_pushBindE _ _ _ _ _ _
  obtain ⟨fr₁, hfr₁⟩ : ∃ fr₁, st₁.env[st₁.env.size - 1]? = some fr₁ :=
    ⟨_, Array.getElem?_eq_getElem (by omega : st₁.env.size - 1 < st₁.env.size)⟩
  have htopB : DecideScope.topReadings stB = du :: DecideScope.topReadings st := by
    rw [← ColumnC.topReadings_kern hkB, ColumnC.topReadings_pushBindE hfr₁, htop₁, ColumnC.topReadings_kern hk₀.symm]
  -- the table aligned at the `let`'s start (back along `u`'s run, then the kernel)
  have hDst : DecTab K.D st := DecTab.of_kern hk₀.symm (hD₁.back (hru.grows (grows_eval _ _ _ _)))
  -- the tables only grow from the `let`'s start to the body's (`u`'s run; the push writes the frame only)
  have hgB : TablesGrow st stB := (Machine.TablesGrow.of_kern hk₀).trans ((hru.grows (grows_eval _ _ _ _)).trans
    (TablesGrow.of_kern_env hkB))
  have htdB' : stB.tailDecl = none ∨
      (stB.tailDecl = some (K.D.declOf (DecideScope.topReadings stB) w) ∧ ReadsAt stB w) :=
    -- RULING-82-READS: the equation at a `let` whose own reading succeeded (`hcd.2`), and the body's reading's success
    -- (L), both from `DeclOfScopeG` (the old `LetTailDecl` at every scope was FALSE where `u`'s reading fails)
    .inr ⟨by
        rw [htdB, hcd.1, htopB, letTailDeclStart_of hDS K.D st _ x u w hDst
          (let ⟨f, b, d, s', hr⟩ := hcd.2; ⟨f, d, b, s', hr⟩), hdu],
      readsAt_letBody hDS hDst hcd.2 hgB (by rw [htopB, hdu])⟩
  have habB : st.absTy.size ≤ stB.absTy.size := by
    have := he₁.abs; rw [← hkB.absTy]; rw [← hk₀.absTy] at this; exact this
  have hagree : ∀ σ, w.anyAtom (· == .abs σ) = true → AgreeA K Δ₁ ρ ρ₁ σ := fun σ hσ => by
    have hσ' : σ < st₀.absTy.size := by rw [← hk₀.absTy]; exact habw σ hσ
    obtain ⟨a, d⟩ := he₁.agree σ hσ'
    exact ⟨a.symm, d.symm⟩
  have hrtB : RecTie { K with Δ := Δ₁ } ρ₁ stB :=
    (hrt.of_kern hk₀).move (by rw [← hkB.recStack]; exact hK₁.stack) (by rw [← hkB.absTy]; exact he₁.abs)
      fun σ hσ => (he₁.agree σ hσ).1
  have hOw := (ih m (by omega) Δ₁ ρ₁).1 K.uc w stB st₂ true none r T? _ π₁ (UcEntry.of_none huc) (hm₁.of_modeEq hmeB hkB.liveScope)
    (fun _ => htnB.trans (hctl rfl)) (by omega) htdB'
    hpB hrtB hrB hSB (hVC K Δ₁ ρ ρ₁ φ w hagree hv.2) (absBelow_mono habw habB)
    ((hTK.1 m true u none none { K with Δ := K.Δ } ρ π st₀ st₁ bh₁ (v₀, T₀) ρ₁ Δ₁ π₁ w none (some (v₀, T₀))
      (hp.of_kern hk₀) hru he₁ hp₁ hetw₀).of_absTy
      (show stB.absTy = st₁.absTy from hkB.absTy.symm))
    (hcho.of_imp (fun _ h => by simp_all [Ochr.Term.headOnlyN])) (hintBelow_none _)
    ⟨hclB, hec.vals.2, HintClean.none _⟩ hnhw (fun e => by cases e) hD₂ given (hgc.mono habB) bh₂ hrw
  replace hOw := outGK_of_outLK hOw
  rw [htnB] at hOw
  obtain ⟨⟨ρ₂, Δ₂, π₂, rw', s₂, he₂, hxw, hmw, haw, hlw, hp₂, hr₂, hglw, hTw⟩, hK₂, hkind₂⟩ := hOw
  -- the records stay loan-free across `w`'s run (the third fact), so the drop's run starts at its anchor
  have hRL₂ : Machine.RefsLF (st₂.withTempT r T?) :=
    (Machine.keepsTemps_eval Machine.machineTemps _ _ _ _ _ _ _ _ _ (refsLF_of_clean hclB) hrw).2
  have hxw' : runT K ρ φ st.curTail (.plain TyM.err) w
      (pushBindShaped s₁ { ty := ru.2, val := fun _ => ru.1, decl := du }) = some (rw', s₂) := by
    rw [runT_congrA K Δ₁ ρ ρ₁ φ _ w _ _ hagree]; exact hxw
  obtain ⟨-, -, -, hS₂⟩ := Strict.fund_all hc w (valsP_of_E hv.2) st.curTail (.plain TyM.err) _ s₂ rw' hSB hxw'
  have hsz₂ := hK₂.size
  have hne₂ : 0 < st₂.env.size := by omega
  -- the drop
  obtain ⟨s₃, hLD, htt, ⟨hga, hgl⟩, hP₃, hR₃, hme₃, hsz₃, htop₃, hrs₃, hgs₃, hls₃⟩ := hDr { K with Δ := Δ₂ } ρ₂ φ π₂ (st₂.withTempT r T?) st₃ s₂ m bh₃
    (fun k hk => ih k (by omega)) -- lead170 (ruling (3)): the induction hypothesis at the drop's fuel
    (by rw [size_withTempT]; exact hne₂) hp₂ hr₂ hS₂
    -- lead154 (row 9): the run is type-checking, and the body's exit has the `let`'s flag (`LetInvD`)
    (fun hf _ => by
      have h1 : st₂.typing = false := hf
      rw [hty₂, hflag] at h1
      cases h1) hrd
  obtain rfl : v = r := popped_of_topTemps hne₂ htt hk₃
  have hext : Ext K ρ π st st' ρ₂ Δ₂ π₂ :=
    (he₁.congr hk₀.absTy hk₀.nextLoan hkB.absTy hkB.nextLoan).trans
      ((he₂.grow hga hgl).congr rfl rfl (by rw [hk₃.absTy]; rfl) (by rw [hk₃.nextLoan]; rfl))
  have hW : ModeEq st₂ (st₂.withTempT v T?) := ⟨rfl, rfl, rfl, rfl⟩
  have hkept : Kept st st' := by
    refine ⟨hm₀.trans (hK₁.mode.trans (hmeB.trans (hK₂.mode.trans
      (hW.trans (hme₃.trans hme₃'))))), ?_, ?_, ?_, ?_⟩
    · have e1 := ColumnC.size_of_erase hk₃.env
      rw [size_withTempT] at e1 hsz₃
      omega
    · rw [← topReadings_withTempT st' v T?, ← ColumnC.topReadings_kern hk₃, htop₃, topReadings_withTempT,
        hK₂.top, htopB]
      rfl
    · show (st'.withTempT v T?).recStack = st.recStack
      rw [← hk₃.recStack, hrs₃]; show st₂.recStack = st.recStack
      rw [hK₂.stack, ← hkB.recStack, hK₁.stack, ← hk₀.recStack]
    · show (st'.withTempT v T?).liveScope = st.liveScope
      rw [← hk₃.liveScope, hls₃]; show st₂.liveScope = st.liveScope
      rw [hK₂.live, ← hkB.liveScope]; show st₁.liveScope = st.liveScope
      rw [hK₁.live, ← hk₀.liveScope]
  -- the goal's meaning: kept by the drop and the push (equal goals), carried by the two sub-runs' clauses
  have hgoal : hintM { K with Δ := Δ₂ } ρ₂ st'.goal = hintM K ρ st.goal := by
    have e1 : st'.goal = st₂.goal := by
      show (st'.withTempT v T?).goal = (st₂.withTempT v T?).goal
      rw [← hk₃.goal, hgs₃]
    rw [e1, hglw, ← hkB.goal]
    show hintM { K with Δ := Δ₁ } ρ₁ st₁.goal = _
    rw [hglu, ← hk₀.goal]
  refine ⟨⟨ρ₂, Δ₂, π₂, rw', s₃, hext, ?_, hmw, haw, hlw, hP₃.of_kern hk₃, hR₃.of_kern hk₃, hgoal,
    -- the twelfth change: `u`'s clause; the binding pushed and the result held (no temporary moved); `w`'s clause; the
    -- drop (a quiet operation, `KeptOrEnded`); the result popped (the profile kept: the third fact)
    (((TempsMean.of_kern (Kern.rfl' _) hk₀ (TempsMean.refl K ρ φ π st)).trans' (hTu.trans'
      ((TempsMean.of_kern (Kern.rfl' _) hkB TempsMean.pushBind).trans' (hTw.trans'
      (TempsMean.withTempT.trans' (TempsMean.of_kern (Kern.rfl' _) hk₃
        (tempsMean_of_quiet_same (hQB m) hRL₂ hrd))))))).pop
      (profM_le_of_evalCore (refsLF_of_clean hec.clean) h))⟩,
    hkept, hkind₂⟩
  -- the reference's `let`
  -- a typed `let` is not in tail position (`hctl`): its tail runs with no hint on both sides (D156)
  have hth : tailHint st.curTail (hintM K ρ hint) = .plain TyM.err := by rw [hctl rfl]; rfl
  rw [runT_letIn _ _ x u w s hfl, hxu']
  simp only [bind, Option.bind]
  rw [hpb, hth, hxw']
  exact letDrop_eval hLD rw'

/-- **The step for a typed `let` the table reads as decided data, in general**: from the induction
hypothesis, at every fuel, `Δ` and assignment, for every right-hand side and body, `EvalSim` (`EvalAt` for typed
runs from a state with a frame where the table reads the `let` as neither `.any` nor a proof, so it leaves it
unerased), with what the run keeps (`EvalSimK`). ASSUMES 4 facts: `DeclOfScopeG` (the decision procedure; until lead82 `LetTailDecl`, DELETED), `ValsCongrA` (model),
`LetPushG` and `LetDropG` (each part checker, part model); and `Strict.FundCtx K` of the context; and, since lead55
(docs/31 D312), `MachineClean` (applied to the right-hand side's run: its returned type, stored by the push, is clean, and
so is the state the body starts from). -/
theorem stepLetIn_typed (hDS : DeclOfScopeG) (hPu : LetPushG) (hDr : LetDropG)
    (hTK : TypedKeptG) (hVC : ValsCongrA) (hFT : EvalFitsT) (hcl : MachineClean) (hQB : QuietDropTopBindG)
    (hc : Strict.FundCtx K) :
    ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (x : Hint) (u w : Term),
      EvalSimK { K with Δ := Δ } ρ φ n (.letIn x u w)
        (fun st => (0 < st.env.size ∧ st.deferCallTy = false) ∧ K.D.declOf (DecideScope.topReadings st) (.letIn x u w) ≠ .any ∧
          (K.D.declOf (DecideScope.topReadings st) (.letIn x u w)).isProof = false) (· = true) := by
  intro n ih Δ ρ x u w
  by_cases hn : n < 3
  · intro st st' typed hint v T? s π _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ given _ bh h
    exact absurd h (Machine.evalLow n typed _ hint st st' bh _ hn (fun w e => by cases e))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 2 := ⟨n - 3, by omega⟩
  have hc' : CoreSimK { K with Δ := Δ } ρ φ (m + 1) (.letIn x u w)
      (fun st => ((0 < st.env.size ∧ st.deferCallTy = false) ∧ K.D.declOf (DecideScope.topReadings st) (.letIn x u w) ≠ .any ∧
        (K.D.declOf (DecideScope.topReadings st) (.letIn x u w)).isProof = false) ∧ st.typing = true) (· = true) :=
    fun st st' typed hint v T? s π hue hP => letIn_core (K := { K with Δ := Δ }) hDS hPu hDr hTK hVC hFT hcl hQB ⟨hc.globals, hc.sorts⟩ ih
      st st' typed hint v T? s π hue ⟨hP.1.1.1, hP.2⟩
  -- lead154 (row 9): the core is handed the run's typing flag (`eval_of_coreK_typing`)
  exact Machine.eval_of_coreK_typing (K := { K with Δ := Δ })
    (Pc := fun st => ((0 < st.env.size ∧ st.deferCallTy = false) ∧ K.D.declOf (DecideScope.topReadings st) (.letIn x u w) ≠ .any ∧
        (K.D.declOf (DecideScope.topReadings st) (.letIn x u w)).isProof = false) ∧ st.typing = true)
    (fun a b typed hT hk hf htyb ha => ⟨⟨⟨by rw [← ColumnC.size_of_erase hk.env]; exact ha.1.1, hf⟩,
      by rw [← ColumnC.topReadings_kern hk]; exact ha.2⟩, htyb.trans hT⟩)
    (fun w e => by cases e) (fun f as h e => by cases e) (fun st hst => hst.2) hc'

end

end Ochr.Meaning.Steps.Form.Master
