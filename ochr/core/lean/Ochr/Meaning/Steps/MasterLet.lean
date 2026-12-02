import Ochr.Meaning.Steps.MasterTail
import Ochr.Meaning.Steps.FragLet
import Ochr.Meaning.Steps.MachineClean

/-!
# The master induction's `let` step, typed and unerased, in general (lead22, 2026-11-22; docs/31 D152)

`letIn_core`/`stepLetIn_typed`: the step for `let x = u; w` from the induction hypothesis (`Master.IH`),
for every right-hand side and body, every value and type, every state with a frame meeting `Pre` and every
related good reference state, for a TYPED run of a `let` whose reading the table decides and does not make
a proof (so the table leaves it unerased). Its proof is the fragment's (`FragLet.letF_core`) with every
fragment-specific piece replaced by a general named fact, each stated here at the exact class it is used at:

* `ValsCongrA` (a fact about the model, NEW): the embedded values' condition moves to an extension of the
  assignment and `Δ` that agrees at the term's unknowns (the body is checked at the extension);
* `LetTailDecl` (a fact about the table, NEW): the table reads a `let` as its body in the scope extended by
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

/-- **The table reads a `let` as its body in the extended scope** (a fact about the table, NEW): as the
checker's `declOf` does. Where the checker's `declOf` of the `let` succeeds this is `DecTab` at its two
sub-runs; the fuel-free table can differ only at a scope where it fails, where no `eval` of the `let`
succeeds either. -/
def LetTailDecl (D : Decisions) : Prop :=
  ∀ (sc : List DeclInfo) (x : Hint) (u w : Term), D.declOf sc (.letIn x u w) = D.declOf (D.declOf sc u :: sc) w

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

/-- (READ FALSE by machine11, FALSE until main's D131, as `EvalFitsT`; its two links are `TableSoundL1` and
`MemShapeL2` below, docs/31 D189.) **The value an UNTYPED evaluation returns fits the table's reading of its term, where the reference's run of the
term succeeds** (mixed, NEW, lead27, docs/31 D185; UNREAD): at the class an untyped `let` runs its right-hand side at,
from related states, the reference's run of the term succeeding (the untyped `let`'s entry condition gives it). The
checker's untyped run tests nothing of the value's shape, so the fit comes from the reference: its strict tests make
the result a member of its type (`GoodRes`), the value means the result (`Out`), and two things link that to the
table's reading: the table reads a term as an inductive `n` only where the reference's result type is `n`'s data code,
and as a non-copy only where it is not a proposition (the decisions' soundness against the reference); and a value
whose meaning is a member of `n`'s data code is a constructor of `n` or a stand-in. Neither is stated alone yet; this
fact is the two together at the one class the `let` needs. -/
def EvalFitsU : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (n : Nat) (u : Term) (st₀ st₁ : MState) (bh : Nat)
    (v₀ : Value) (T₀ : Option Value) (s : SState),
    Pre K ρ st₀ → Rel K ρ φ π st₀ s → Strict.SGood K.dm K.Γ φ s → DecTab K.D st₁ → ModeR st₀ →
    st₀.tailNext = false → st₀.tailDecl = none →
    (runT K ρ φ false (.plain TyM.err) u s).isSome →
    Runs (Ochr.eval n false u none) st₀ bh (v₀, T₀) st₁ →
    FitsAt K.D K.Γ (DecideScope.topReadings st₀) (K.D.declOf (DecideScope.topReadings st₀) u) v₀

/-! ### The two links `EvalFitsU` needs (lead28, docs/31 D189; machine11's reading)

`EvalFitsT` and `EvalFitsU` are FALSE today on one accepted program (`Steps/Machine/FitProofCE.lean`: the table reads
the `J` of a type function returning `Prop` as data, `other`, while its value is `⋆`), until main's D131 (a binding's
reading must agree with its type). Both stay as stated. The checker's untyped run tests nothing of a value's shape, so
`EvalFitsU`'s fit must come from the reference: the strict run makes its result a member of its type, the value means
the result (`Out`), and these two links carry membership to `FitsAt`. Each is stated at a reference result `ru` (its
meaning `ru.1` at its type `ru.2`) followed along a path (`Sem.follow`). -/

/-- The reference's type is a proposition. -/
def _root_.Ochr.Meaning.TyM.IsPropCode : TyM → Prop
  | .t0 _ (.prop _) => True
  | _ => False

/-- **(L1) The table is sound against the reference at every place under the binding** (a statement about the TABLE,
mixed: the decisions against the reference's result type; NEW, lead28, docs/31 D189; UNREAD): where the reference's
run of `u` from `s` succeeds with `ru`, and `du` is the table's reading of `u` in `s`'s own scope (`scopeOf s`), at every
place `p` rooted at the new binding, if the table reads `p` as an inductive `n` of `Γ` then the reference's type there
is `n`'s data code; and at the join's grain, if the reference's type there is a proposition then the table reads `p` as
a copy. FALSE today at the `J` above (the reference's type `⊤`, the table's reading `other`), until main's D131.
Restated by machine12 (the lead's ruling, docs/31 D192): the scope was quantified apart from `s`, which made it false
whatever the table (a scope reading `#0` as an inductive while `s`'s `#0` is a number); it is now `s`'s, as `OutL` reads
`K.D.flags (scopeOf s) t` and `Rel` gives `topReadings st = scopeOf s` (`scopeOf_rel`). No consumer yet. -/
def TableSoundL1 : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (u : Term) (s s₁ : SState) (ru : Res),
    runT K ρ φ false (.plain TyM.err) u s = some (ru, s₁) →
    ∀ p : Place, p.steps.1 = 0 → ∀ s' T', Sem.follow K.dm K.Γ ru.2 ru.1 p.steps.2 = some (s', T') →
      (∀ n args, K.D.placeDecl (K.D.declOf (scopeOf s) u :: scopeOf s) p = .ind n args → (K.Γ.find? (·.name == n)).isSome →
        (T'.m.dataRec?).map Prod.fst = some n) ∧
      (GrainOk K.D K.Γ (K.D.declOf (scopeOf s) u :: scopeOf s) p → T'.m.IsPropCode →
        K.D.copy (K.D.placeDecl (K.D.declOf (scopeOf s) u :: scopeOf s) p) = true)

/-- **(L2) A member's checker value has its type's shape** (a statement about the MODEL: the meaning of checker values;
NEW, lead28, docs/31 D189; UNREAD): a checker value whose meaning at a data type `n`'s code is a member is, at every
sub-path, a constructor of `n` or a stand-in (`fitsInd n`) where the reference's type is `n`'s code there; and a
checker value `⋆` at a sub-path means a proof only where the reference's type is a proposition. READ FALSE as stated
(machine12, docs/31 D192): `meanV` means `borrow_ℓ w` by `w`'s meaning, so `borrow_0(MkB)` at `B`'s data code is a
member while at the empty path it is a borrow, not `fitsInd B`. Left as stated, for the next lead: restricting the first
conjunct to values that are not borrows makes it true but then the derivation of `EvalFitsU` from (L1) and (L2) needs a
third link, "where the table reads a place as an inductive, the checker's value there is not a borrow" (a place holding
a borrow is read `.ref`; borrows are never inside data). No consumer yet. -/
def MemShapeL2 : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (ψ : Future) (R : TyS) (v : Value),
    meanV K ρ ψ R v ∈ₛ[K.dm.read] R.m →
    ∀ (path : List Step) (w : Value) (s' : Sem) (T' : TyS), v.follow path = some w →
      Sem.follow K.dm K.Γ R (meanV K ρ ψ R v) path = some (s', T') →
      (∀ n r, T'.m.dataRec? = some (n, r) → w.fitsInd n = true) ∧ (w = .proof → T'.m.IsPropCode)

/-- The fit a sub-run gives, moved to the scope after it (its readings kept) and the reading the `let` names. -/
theorem fitsAt_of_eval {D : Decisions} {Γ : List IndDecl} {st st₀ st₁ : MState} {u : Term} {du : DeclInfo} {v₀ : Value}
    (hk₀ : Kern st st₀) (htop : DecideScope.topReadings st₁ = DecideScope.topReadings st₀)
    (hdu : D.declOf (DecideScope.topReadings st) u = du)
    (h : FitsAt D Γ (DecideScope.topReadings st₀) (D.declOf (DecideScope.topReadings st₀) u) v₀) :
    FitsAt D Γ (DecideScope.topReadings st₁) du v₀ := by
  rw [htop, ← hdu, ColumnC.topReadings_kern hk₀]
  exact h

/-- **A typed or wanted run's value has its type's kind** (lead28, docs/31 D188; restated by machine12 on the lead's
rulings R1 and R3, docs/31 D192): from a state meeting the invariant, a run whose type is computed (typed, or untyped
with the type wanted, as a `let` runs its right-hand side) returns a borrow only at a borrow type, where it returns a
type at all (`Value.KindOf`, borrows only since R1). What the binding a `let` pushes owes the invariant's clause (K)
(`LetPushG`'s hypothesis `v₀.KindOf T₀`). TO BE REPLACED BY `OutL`'s conclusion (R3); READ FALSE as a fact about the
checker alone (machine12, `Machine/KindCE.lean`'s `stL`, now excluded by (K)'s R2 clause, and an ill-typed global). -/
def EvalKindW : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (n : Nat) (typed : Bool) (u : Term) (hint : Option Value) (st₀ st₁ : MState)
    (bh : Nat) (v : Value) (T? : Option Value),
    Pre K ρ st₀ → (typed = true ∨ st₀.wantTy = true) → Runs (Ochr.eval n typed u hint) st₀ bh (v, T?) st₁ →
    v.KindOf T?

/-- **The push of a `let`'s binding, on both sides** (NEW; the fragment's `push_frag` for every value): from
the checker's state with the right-hand side's value `v₀` in flight at `T₀`, meeting `Pre` and related to the
reference's state after the right-hand side, whose result `ru` the value means and the type agrees with,
and which (I) makes good: the state with the value moved into a new top binding (read `du`) meets `Pre` and is
related to the reference's state with the result bound (`pushBindShaped`, read `du`). Since lead28 (docs/31 D188) also: the value has its type's kind
(`v₀.KindOf T₀`, what the invariant's clause (K) asks of the new binding; from `EvalKindW` at the right-hand side).
Since lead55 (docs/31 D312) also: the type is CLEAN (`OptTyClean`: only typed unknowns, no misplaced `&`, no loan), what
the invariant's WF6, WF8, WF11 ask of the stored type, which nothing else here gives (`StrAgree` is meaning-level and
`⟦&A⟧ = ⟦A⟧`). The step supplies it from `MachineClean.eval` at the right-hand side's own run. As stated before
(`LetPushG_unclean`) it read FALSE: a returned `Eq(&Nat, 0, 0)` agrees with `Eq(Nat, 0, 0)` and breaks WF8 when stored.
RESTATED (lead64, RULING-64-GUARD, docs/31 D358): the agreement is GUARDED (`AgreeOwed K v₀`, what the right-hand side's
step gives) and the boundary is below the frame count (`UcBelow K st₁`; lead64 wrote it `UcEntry K false st₁`, which meant
the same until RULING-65-UCENTRY made the no-boundary case checked-only). Still read true: where the guard fails the
context has a boundary `k` and `v₀` is the token `⋆`, so the new position (frame `st₁.env.size - 1 ≥ k`) is ERASED in
the relation's skeleton (`tokAt`), and `⋆` means `•` at every hint (`Value.mean`), so nothing else the push concludes
reads the type; where it holds, the hypotheses are the old ones. Before: `LetPushG_noBoundary`. -/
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

/-- **The drop of a `let`'s binding, on both sides** (NEW; the fragment's `drop_frag` for every value): the
checker's successful `dropTopBind` from a state meeting `Pre`, related to a good reference state, is matched by
the reference's drop of its top binding (`LetDrop`), keeping the temporaries, only growing the tables, with
`Pre` and `Rel` after; on the checker's side it keeps the mode and the frames and pops the top binding's
reading, and keeps the [Rec] stack (R1, lead47, docs/31 D284: read true, `dropTopBind` ends borrows and re-runs sealed
programs, each re-run restoring the stack it saved) and the goal (the goal clause, lead48, docs/31 D290: read true, an
[End] substitutes with `types := false`, so neither the drop nor its ends write the goal, D288). -/
def LetDropG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (W st₃ : MState) (s₂ : SState) (n bh : Nat),
    0 < W.env.size → Pre K ρ W → Rel K ρ φ π W s₂ → Strict.SGood K.dm K.Γ φ s₂ →
    Runs (Ochr.dropTopBind n) W bh () st₃ →
    ∃ s₃, LetDrop K φ s₂ s₃ ∧ topTemps st₃.env = topTemps W.env ∧
      (W.absTy.size ≤ st₃.absTy.size ∧ W.nextLoan ≤ st₃.nextLoan) ∧ Pre K ρ st₃ ∧ Rel K ρ φ π st₃ s₃ ∧
      ModeEq W st₃ ∧ st₃.env.size = W.env.size ∧
      DecideScope.topReadings st₃ = (DecideScope.topReadings W).tail ∧ st₃.recStack = W.recStack ∧ st₃.goal = W.goal

/-- **The embedded values' condition moves to an extension that agrees at the term's unknowns** (a fact about
the model, NEW; at each embedded value by `runT_congrA`, whose run reads only the unknowns it holds). The
fragment had it for free (its terms embed no value); a `let`'s body is checked at the extension its
right-hand side handed on. -/
def ValsCongrA : Prop :=
  ∀ (K : RunCtx) (Δ' : Nat → TyS) (ρ ρ' : Assignment) (φ : Future) (t : Term),
    (∀ σ, t.anyAtom (· == .abs σ) = true → AgreeA K Δ' ρ ρ' σ) →
    t.valsOk (Strict.ValsP K ρ φ) → t.valsOk (Strict.ValsP (KA K Δ') ρ' φ)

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

-- `LetTailDecl` at the checker's `declOf`: `let y = (); #1` read in the scope `[.other]` is `#1` read in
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
    (hs : StClean st) (hv : ValClean st.absTy.size v) (hT : OptTyClean st.absTy.size T?) :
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
    · exact ⟨hv, fun T e => hT T e, fun P ws j e => by cases e⟩

/-- The right-hand side's run, from a clean start, returns a clean value and type and ends clean (`MachineClean.eval`
at the run the step holds; lead55, docs/31 D312). -/
theorem eval_clean (hcl : MachineClean) {m : Nat} {typed : Bool} {u : Term} {hint : Option Value} {st₀ st₁ : MState}
    {b : Nat} {v₀ : Value} {T₀ : Option Value} (hs : StClean st₀) (hu : TermClean st₀.absTy.size u)
    (hh : OptTyClean st₀.absTy.size hint) (hr : Runs (Ochr.eval m typed u hint) st₀ b (v₀, T₀) st₁) :
    StClean st₁ ∧ ValClean st₁.absTy.size v₀ ∧ OptTyClean st₁.absTy.size T₀ ∧
      ∀ P ws, st₁.callTyLater = some (P, ws) → TyClean st₁.absTy.size P ∧ ∀ w ∈ ws, TyClean st₁.absTy.size w :=
  let ⟨h₁, h₂, h₃, h₄⟩ := (hcl.eval m typed u hint none st₀ hu hh (optTyClean_none _)).run hs hr
  ⟨h₁.clean, h₂, h₃, h₄⟩

/-! ## The step -/

section
variable {K : RunCtx} {φ : Future}

/-- **A typed, unerased `let`, at `evalCore`, in general.** From the induction hypothesis at the fuel of the
`let`'s `eval` and the facts above. -/
theorem letIn_core (hLT : LetTailDecl K.D) (hPu : LetPushG) (hEK : EvalKindW) (hDr : LetDropG)
    (hTK : TypedKeptG) (hVC : ValsCongrA) (hFT : EvalFitsT) (hcl : MachineClean) (hc : Strict.FundCtx K) {ρ : Assignment} {m : Nat} {x : Hint} {u w : Term} (ih : IH K φ (m + 3)) :
    CoreSimK K ρ φ (m + 1) (.letIn x u w) (fun st => 0 < st.env.size) (· = true) := by
  intro st st' typed hint v T? s π hue hne hty hm hctl htn htd hcd hp hrt hr hS hv hab het hhb hec hnh hfl _ hD given hgc bh h
  subst hty
  have huc : K.uc = none := hue.none_of_typed
  -- D158: the right-hand side returned a type (a typed run defers none), so the promised type's clause of its step is
  -- not consumed here
  obtain ⟨du, st₀, st₁, stB, st₂, st₃, v₀, r, T₀, p, bh₁, bh₂, bh₃, hk₀, hm₀, htn₀, htd₀, htdB, hru, hdu,
    hkB, hmeB, htnB, hrw, hrd, hk₃, hme₃', hD₁, hD₂, hRA, hT₀s⟩ := Machine.letInvD m x u w hint st st' bh v T? K.D htn htd hD h
  obtain ⟨habu, habw⟩ := absBelow_letIn hab
  have hnhu : u.hasHolePrim = false := by simp [Term.hasHolePrim] at hnh; exact hnh.1
  have hnhw : w.hasHolePrim = false := by simp [Term.hasHolePrim] at hnh; exact hnh.2
  have hsz₀ : st₀.env.size = st.env.size := (ColumnC.size_of_erase hk₀.env).symm
  -- the right-hand side starts clean, and returns a clean value and type (`MachineClean.eval` at its run)
  have hec₀ := hec.of_kern hk₀
  have habu₀ : u.absBelow st₀.absTy.size := by rw [← hk₀.absTy]; exact habu
  have hetu₀ : u.EmbTyped K ρ st₀ := (het.sub (fun σ hσ => by simp [Term.anyAtom, hσ])).of_absTy hk₀.absTy.symm
  have hetw₀ : w.EmbTyped K ρ st₀ := (het.sub (fun σ hσ => by simp [Term.anyAtom, hσ])).of_absTy hk₀.absTy.symm
  obtain ⟨hcl₁, hcv₀, hcT₀, -⟩ := eval_clean hcl hec₀.clean ⟨habu₀, hec.refOk.1⟩ (optTyClean_none _) hru
  -- the step for `u`
  have hOu := (ih m (by omega) K.Δ ρ).1 K.uc u st₀ st₁ true none v₀ T₀ s π (UcEntry.of_none huc) (hm.of_modeEq hm₀) (fun _ => htn₀) (by omega) (.inl htd₀)
    (hp.of_kern hk₀) (hrt.of_kern hk₀) (hr.of_kern hk₀) hS hv.1 habu₀ hetu₀ (hintBelow_none _)
    ⟨hec₀.clean, hec.vals.1, optTyClean_none _⟩ hnhu (fun e => by cases e) hD₁ none (optTyClean_none _) bh₁ hru
  rw [htn₀] at hOu
  obtain ⟨⟨ρ₁, Δ₁, π₁, ru, s₁, he₁, hxu, hmu, hau, hlu, hp₁, hr₁, -, hglu⟩, hK₁⟩ := hOu
  have hxu' : runT K ρ φ false (.plain TyM.err) u s = some (ru, s₁) := hxu
  obtain ⟨hgu, hlabu, hlouu, hS₁⟩ := Strict.fund_all hc u hv.1 false (.plain TyM.err) s s₁ ru hS hxu'
  have hm₁ : ModeR st₁ := (hm.of_modeEq hm₀).of_modeEq hK₁.mode
  have hsz₁ := hK₁.size
  have htop₁ := hK₁.top
  have hne₁ : 0 < st₁.env.size := by omega
  -- the value fits its reading at the new binding (the checker's fact, at the typed run of `u`)
  have hfit := fitsAt_of_eval hk₀ htop₁ hdu
    (hFT K.D K.Γ m x u st₀ st₁ bh₁ v₀ T₀ (hp.of_kern hk₀).inv hD₁ (hm.of_modeEq hm₀) htn₀ htd₀ hru
      (by rw [← ColumnC.topReadings_kern hk₀, hdu]; exact hRA))
  -- the push, on both sides
  obtain ⟨hpB, hrB⟩ := hPu { K with Δ := Δ₁ } ρ₁ φ π₁ st₁ stB v₀ T₀ x p du ru s₁ hne₁ (UcBelow.of_none huc) hp₁ hr₁ hS₁ hmu hau (fun hn => absurd hT₀s (by rw [hn]; decide)) hlu
    hgu hlabu hlouu hfit (hEK K ρ m true u none st₀ st₁ bh₁ v₀ T₀ (hp.of_kern hk₀) (.inl rfl) hru) hcT₀ hkB
  -- the pushed state is clean (the push lemma, PROVED)
  have hclB : StClean stB := (hcl₁.pushBindE hcv₀ hcT₀).of_kern hkB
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
  have htdB' : stB.tailDecl = none ∨ stB.tailDecl = some (K.D.declOf (DecideScope.topReadings stB) w) :=
    .inr (by rw [htdB, hcd, htopB, hLT, hdu])
  have habB : st.absTy.size ≤ stB.absTy.size := by
    have := he₁.abs; rw [← hkB.absTy]; rw [← hk₀.absTy] at this; exact this
  have hagree : ∀ σ, w.anyAtom (· == .abs σ) = true → AgreeA K Δ₁ ρ ρ₁ σ := fun σ hσ => by
    have hσ' : σ < st₀.absTy.size := by rw [← hk₀.absTy]; exact habw σ hσ
    obtain ⟨a, d⟩ := he₁.agree σ hσ'
    exact ⟨a.symm, d.symm⟩
  have hrtB : RecTie { K with Δ := Δ₁ } ρ₁ stB :=
    (hrt.of_kern hk₀).move (by rw [← hkB.recStack]; exact hK₁.stack) (by rw [← hkB.absTy]; exact he₁.abs)
      fun σ hσ => (he₁.agree σ hσ).1
  have hOw := (ih m (by omega) Δ₁ ρ₁).1 K.uc w stB st₂ true none r T? _ π₁ (UcEntry.of_none huc) (hm₁.of_modeEq hmeB)
    (fun _ => htnB.trans (hctl rfl)) (by omega) htdB'
    hpB hrtB hrB hSB (hVC K Δ₁ ρ ρ₁ φ w hagree hv.2) (absBelow_mono habw habB)
    ((hTK.1 m true u none none { K with Δ := K.Δ } ρ π st₀ st₁ bh₁ (v₀, T₀) ρ₁ Δ₁ π₁ w none (some (v₀, T₀))
      (hp.of_kern hk₀) hru he₁ hp₁ hetw₀).of_absTy
      (show stB.absTy = st₁.absTy from hkB.absTy.symm)) (hintBelow_none _)
    ⟨hclB, hec.vals.2, optTyClean_none _⟩ hnhw (fun e => by cases e) hD₂ given (hgc.mono habB) bh₂ hrw
  replace hOw := outGK_of_outLK hOw
  rw [htnB] at hOw
  obtain ⟨⟨ρ₂, Δ₂, π₂, rw', s₂, he₂, hxw, hmw, haw, hlw, hp₂, hr₂, hglw⟩, hK₂⟩ := hOw
  have hxw' : runT K ρ φ st.curTail (.plain TyM.err) w
      (pushBindShaped s₁ { ty := ru.2, val := fun _ => ru.1, decl := du }) = some (rw', s₂) := by
    rw [runT_congrA K Δ₁ ρ ρ₁ φ _ w _ _ hagree]; exact hxw
  obtain ⟨-, -, -, hS₂⟩ := Strict.fund_all hc w hv.2 st.curTail (.plain TyM.err) _ s₂ rw' hSB hxw'
  have hsz₂ := hK₂.size
  have hne₂ : 0 < st₂.env.size := by omega
  -- the drop
  obtain ⟨s₃, hLD, htt, ⟨hga, hgl⟩, hP₃, hR₃, hme₃, hsz₃, htop₃, hrs₃, hgs₃⟩ := hDr { K with Δ := Δ₂ } ρ₂ φ π₂ (st₂.withTempT r T?) st₃ s₂ m bh₃
    (by rw [size_withTempT]; exact hne₂) hp₂ hr₂ hS₂ hrd
  obtain rfl : v = r := popped_of_topTemps hne₂ htt hk₃
  have hext : Ext K ρ π st st' ρ₂ Δ₂ π₂ :=
    (he₁.congr hk₀.absTy hk₀.nextLoan hkB.absTy hkB.nextLoan).trans
      ((he₂.grow hga hgl).congr rfl rfl (by rw [hk₃.absTy]; rfl) (by rw [hk₃.nextLoan]; rfl))
  have hW : ModeEq st₂ (st₂.withTempT v T?) := ⟨rfl, rfl, rfl, rfl⟩
  have hkept : Kept st st' := by
    refine ⟨hm₀.trans (hK₁.mode.trans (hmeB.trans (hK₂.mode.trans
      (hW.trans (hme₃.trans hme₃'))))), ?_, ?_, ?_⟩
    · have e1 := ColumnC.size_of_erase hk₃.env
      rw [size_withTempT] at e1 hsz₃
      omega
    · rw [← topReadings_withTempT st' v T?, ← ColumnC.topReadings_kern hk₃, htop₃, topReadings_withTempT,
        hK₂.top, htopB]
      rfl
    · show (st'.withTempT v T?).recStack = st.recStack
      rw [← hk₃.recStack, hrs₃]; show st₂.recStack = st.recStack
      rw [hK₂.stack, ← hkB.recStack, hK₁.stack, ← hk₀.recStack]
  -- the goal's meaning: kept by the drop and the push (equal goals), carried by the two sub-runs' clauses
  have hgoal : hintM { K with Δ := Δ₂ } ρ₂ st'.goal = hintM K ρ st.goal := by
    have e1 : st'.goal = st₂.goal := by
      show (st'.withTempT v T?).goal = (st₂.withTempT v T?).goal
      rw [← hk₃.goal, hgs₃]
    rw [e1, hglw, ← hkB.goal]
    show hintM { K with Δ := Δ₁ } ρ₁ st₁.goal = _
    rw [hglu, ← hk₀.goal]
  refine ⟨⟨ρ₂, Δ₂, π₂, rw', s₃, hext, ?_, hmw, haw, hlw, hP₃.of_kern hk₃, hR₃.of_kern hk₃, hgoal⟩, hkept⟩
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
unerased), with what the run keeps (`EvalSimK`). ASSUMES 4 facts: `LetTailDecl` (table), `ValsCongrA` (model),
`LetPushG` and `LetDropG` (each part checker, part model); and `Strict.FundCtx K` of the context; and, since lead55
(docs/31 D312), `MachineClean` (applied to the right-hand side's run: its returned type, stored by the push, is clean, and
so is the state the body starts from). -/
theorem stepLetIn_typed (hLT : LetTailDecl K.D) (hPu : LetPushG) (hEK : EvalKindW) (hDr : LetDropG)
    (hTK : TypedKeptG) (hVC : ValsCongrA) (hFT : EvalFitsT) (hcl : MachineClean) (hc : Strict.FundCtx K) :
    ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (x : Hint) (u w : Term),
      EvalSimK { K with Δ := Δ } ρ φ n (.letIn x u w)
        (fun st => (0 < st.env.size ∧ st.deferCallTy = false) ∧ K.D.declOf (DecideScope.topReadings st) (.letIn x u w) ≠ .any ∧
          (K.D.declOf (DecideScope.topReadings st) (.letIn x u w)).isProof = false) (· = true) := by
  intro n ih Δ ρ x u w
  by_cases hn : n < 3
  · intro st st' typed hint v T? s π _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ given _ bh h
    exact absurd h (Machine.evalLow n typed _ hint st st' bh _ hn (fun w e => by cases e))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 2 := ⟨n - 3, by omega⟩
  have hc' : CoreSimK { K with Δ := Δ } ρ φ (m + 1) (.letIn x u w)
      (fun st => (0 < st.env.size ∧ st.deferCallTy = false) ∧ K.D.declOf (DecideScope.topReadings st) (.letIn x u w) ≠ .any ∧
        (K.D.declOf (DecideScope.topReadings st) (.letIn x u w)).isProof = false) (· = true) :=
    fun st st' typed hint v T? s π hue hP => letIn_core (K := { K with Δ := Δ }) hLT hPu hEK hDr hTK hVC hFT hcl ⟨hc.globals, hc.sorts⟩ ih
      st st' typed hint v T? s π hue hP.1.1
  exact eval_of_coreK (K := { K with Δ := Δ }) Machine.evalInvD
    (fun a b hk hf ha => ⟨⟨by rw [← ColumnC.size_of_erase hk.env]; exact ha.1.1, hf⟩,
      by rw [← ColumnC.topReadings_kern hk]; exact ha.2⟩)
    (fun w e => by cases e) (fun f as h e => by cases e) (fun st hst => hst.2) hc'

end

end Ochr.Meaning.Steps.Form.Master
