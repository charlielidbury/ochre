import Ochr.Meaning.Steps.MasterUntyped
import Ochr.Meaning.Steps.AccessAttack
import Ochr.Meaning.Steps.PlaceGuards
import Ochr.Meaning.DataModel.PlainMem
import Ochr.Meaning.Steps.HeldMem

/-!
# The master induction's read of a place, decomposed (lead26, 2026-11-22; docs/31 D181)

`.place p` has no sub-run, so its step is a composition of facts, not an induction. Its core, shared with
`borrow` and `assign`, is ONE fact, part checker and part model: the checker's [Access] of the place
(`accessPath`, then `accessInside`) is the reference's (`SState.access pos (dataHit steps)`), with the entry
conditions holding afterwards (`AccessG`). It was attacked first on the cases the fragment and the columns did not
cover (`Steps/AccessAttack.lean`: a field path, a place under a borrow, a place lent twice, a proof place, a place
whose content holds an unknown, a partly moved place; every case agrees on the labels ended and the sites and
holders left). The read of one place, the place's type, and the step around them are stated here, and the two
assemblies are PROVED from them:

* `readPlace_sim`: the checker's `readPlace` against the reference's `SM.guarded ContentOk (readPlace …)`, from
  `ReadInvD`, `BorrowReadWhole` (checker), `AccessG` (mixed), `ReadOutG` (mixed: the read after its access);
* `stepPlace_direct`: the evaluation step for a place read directly (no positional projection, which the checker runs
  as the one-constructor match naming the field, D81), from `PlaceInvD` (checker), `PlaceTypeG` (mixed),
  `readPlace_sim`'s three, and `EvalInvDT` (checker: `eval` hands `evalCore` the typing flag `typed`).

The class: a direct place, an unerased term the table reads as decided data. NOT covered: a place with a positional
projection (a one-constructor match, `projMatch`; its arm is a direct read of the field); an erased read (the erased
wrapper, D158). The read of a borrow whose content is partly moved is accepted today (`PlaceGuards.MB2`, D181) and
is rejected since main's D127 (RULED (A); merged into the proof line by machine11): the step takes it as one named
checker fact, `BorrowReadWhole`, PROVED (`Machine.borrowReadWhole`, `Steps/Machine/BorrowRead.lean`).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

-- `Place.Direct` moved to `Master.lean` (lead49: the end-of-body match inversions read it too, main's D145)

/-- The checker's write of `⊥` at a place, as a function of Ω (`Machine.setPlace`): at the variable's position, the
path updated. -/
def ckSetBot (env : Env) (pos : Pos) (steps : List Step) : Option Env :=
  ((valAt env pos).updAt (fun _ => .bot) steps).map (Env.setAtE env pos)

/-- What the checker's read leaves in place: a proof (never moved), or a value that is not a borrow at a place whose
reading the table says copies (D80). A borrow always moves. -/
def ReadCopies (v : Value) (c : Bool) : Prop := v = .proof ∨ ((∀ l w, v ≠ .borrow l w) ∧ c = true)

-- `OpaqueCtx` (lead113; its last field `globals`, lead134: every global's meaning closed wherever it is open) was
-- DELETED by lead138 (19 December, the orchestrator's ruling): the field moved into the context clause every fact
-- already holds, `CtxS.closed` (`Steps/Form.lean`, `Pre`'s `ctx`); its uses `hoc.globals` are `hp.ctx.closed`.

/-! ## The access: the shared core -/

/-- **The checker's [Access] of a place is the reference's** (mixed; STATED, attacked in `Steps/AccessAttack.lean`;
the core of `place`, `borrow` and `assign`). From related states with a frame, the checker's `accessPath; accessInside`
of `p` ends the borrows the reference's access of `p`'s position at its steps ends (`dataHit`: on the path, at the
place, inside its content; in rounds, an end passing its sites to the borrows of the content it gives back), and the
entry conditions hold afterwards, under an extension (an end's [Repack] and a fill's re-run may make unknowns).

The strict end tests (`AccessOk`, ruling (A) of D106): in a TYPED run (`typing`) the checker's own tests give them
(no borrow ends over moved-out content, D53, D98; [Repack], D64), so the fact concludes them; in an untyped run the
checker runs no [Repack], and they are an entry condition (an untyped run's step has the reference's success,
`hok`).

Its parts, for whoever proves it: (C) the checker's access is a chain of single ends `endTopLoan`, each of a live
label reached at the place by the checker's sites (`Env.sitesOf`), to a state where none is reached; (X) one end,
`endBorrow l` against `SState.endLabel (π l)` (the old `endBorrow_step_stmt` in this form; the fragment's
`FragEnd.rel_end` is its case of one loan of a number); (M) the reference's access is any such chain (its rounds end
in label order, the checker in path and content order; ends reached together commute: `RelendComm.relend_comm`,
`SState.endLabel_comm`), with the strict tests carried across the orders. It keeps the goal (the goal clause, lead48,
docs/31 D290; READ TRUE: an [End] substitutes with `types := false`, and a fill's re-run is a private run, D288).

RESTATED (lead134, 18 December; `OPEN.md` row 79). CASE (A), a TEMPORARY holding a borrow over an open value ended
inside a private copy (where `endBorrow` skips [Repack], `tyAt` of a temporary being `none`), is EXCLUDED BY PREMISES:
`Rel.tempBorrow` now carries WF-T (no loan or mark in a temporary) and no borrow below a temporary's root, and the new
context clause `CtxS.closed` (in `Pre`; was the premise `OpaqueCtx K`, lead138; proved at the real context by `Top.closedTip_ctxAt`) gives a global's
meaning closed wherever it is open; from these the strict end at every label whose holder is a temporary is PROVED at
every related state (`endOk_temp`, `Steps/HeldMem.lean`).
CASE (B), a fill's end re-running a sealed program, is a sub-run of the evaluator: the fact now takes the induction
hypothesis below the access's fuel (`IH K φ n`, as `PlaceTypeG` takes it), supplied by its two consumers
(`place_coreT`, `borrow_coreT`) from theirs. -/
def AccessG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st st' : MState) (s : SState) (p : Place)
    (pos : Pos) (n bh : Nat),
    -- lead134 (case (B), row 79): the induction hypothesis below the access's fuel, in `PlaceTypeG`'s form (a fill's
    -- end re-runs a sealed program: a sub-run of the evaluator)
    IH K φ n →
    ModeR st → 0 < st.env.size → Pre K ρ st → Rel K ρ φ π st s → Strict.SGood K.dm K.Γ φ s →
    -- lead134 (case (A), row 79): a global's meaning closed wherever it is open is `Pre`'s `ctx.closed` (lead138: was the
    -- premise `OpaqueCtx K`; with `Rel.tempBorrow`, the strict end at a temporary holder: `endOk_temp`)
    resolve s p = some (pos, p.steps.2) →
    (st.typing = false → AccessOk K φ s pos (dataHit p.steps.2)) →
    DecTab K.D st' →
    Runs (do Ochr.accessPath n p; Ochr.accessInside n p) st bh () st' →
    AccessOk K φ s pos (dataHit p.steps.2) ∧
    ∃ (ρ' : Assignment) (Δ' : Nat → TyS) (π' : Nat → Nat),
      Ext K ρ π st st' ρ' Δ' π' ∧ Kept st st' ∧ st'.typing = st.typing ∧
      Pre { K with Δ := Δ' } ρ' st' ∧ Rel { K with Δ := Δ' } ρ' φ π' st' (s.access pos (dataHit p.steps.2)) ∧
      st'.goal = st.goal ∧ TempsMean K ρ φ π st st' ρ' Δ' π'

/-! ## The read of a place -/

/-- **`readPlace`, inverted** (a fact about the checker alone; STATED, for the machine lane): the access, then the
place's content at the variable's position (not `⊥`; D111's internal check and the unsized check pass), then, in the
plain mode, the read leaves the place (`ReadCopies`: a proof, or a non-borrow at a place the aligned table reads as
copying) or writes `⊥` there (a borrow always; a value not partly moved otherwise, D53). Bookkeeping only around the
two; the read keeps the mode, the frames and the top readings (`Kept`). -/
def ReadInvD : Prop :=
  ∀ (n : Nat) (p : Place) (st st' : MState) (bh : Nat) (v : Value) (D : Decisions),
    ModeR st → DecTab D st' → Runs (Ochr.readPlace (n + 1) p) st bh v st' →
    ∃ (stA : MState) (pos : Pos) (bA : Nat),
      Runs (do Ochr.accessPath n p; Ochr.accessInside n p) st bA () stA ∧ DecTab D stA ∧
      ckVarPos st.env p.steps.1 = some pos ∧ (valAt stA.env pos).follow p.steps.2 = some v ∧ v ≠ .bot ∧
      Kept stA st' ∧ st'.typing = stA.typing ∧
      (ReadCopies v (D.copy (D.placeDecl (DecideScope.topReadings stA) p)) → Kern stA st') ∧
      (¬ ReadCopies v (D.copy (D.placeDecl (DecideScope.topReadings stA) p)) →
        ((∀ l w, v ≠ .borrow l w) → v.hasHole = false) ∧
        ∃ E', ckSetBot stA.env pos p.steps.2 = some E' ∧ Kern { stA with env := E' } st')

/-- **A read of a place holding a borrow finds the borrow's content whole** (a fact about the checker alone; PROVED
since main's D127 was merged, machine11: `Machine.borrowReadWhole`, `Steps/Machine/BorrowRead.lean`; the lead's ruling
(A) on D181, D182): `readPlace`'s borrow branch runs before the
`hasHole` test every other moved value meets. Pin: `PlaceGuards.readR` (at `MB2`'s point the read of `r` now fails, D127;
before it, it returned a borrow over `(⊥, σb)`), beside `MB1` (accepted) and `MB3` (rejected). -/
def BorrowReadWhole : Prop :=
  ∀ (n : Nat) (p : Place) (st st' : MState) (bh : Nat) (v : Value),
    Runs (Ochr.readPlace n p) st bh v st' → ∀ l w, v = .borrow l w → w.hasHole = false

mutual
/-- **A `⊥` in a value's DATA** (lead94; the sweep's `dataHole` (RO01) without its fuel): the value itself, a
constructor's field, a successor's predecessor, a borrow's or a mark's content. The model's `Sem.whole` reads those; a `⊥`
inside a type or a sealed program is no data (D68). The successor's clause (lead153, 21 December; lead151's attack on
rows 282 and 234): without it `S(⊥)`, the state a split on `S` leaves, counted as whole, while its meaning
`Sem.succ .moved` is a tuple number holding a moved field, not whole. -/
def dataHole : Value → Bool
  | .bot => true
  | .succ w => dataHole w
  | .ind _ _ _ _ fs => dataHoleList fs
  | .borrow _ c => dataHole c
  | .gloan _ c => dataHole c
  | _ => false
termination_by structural v => v

/-- `dataHole` of some field. -/
def dataHoleList : List Value → Bool
  | [] => false
  | a :: as => dataHole a || dataHoleList as
termination_by structural as => as
end

/-- **The read's CHECKER half** (lead94, split from `ReadOutG`, which is now its MODEL half; CHECKER): the value a read
returns holds no `⊥` in its DATA, at a copy as at a move (RO01, gating: the checker reads a copy-type value whole
whatever it holds, D68, but a `⊥` it then holds is inside a type or a sealed program, never in its data), and the
checker's invariant holds after the read with the value in flight (X08, gating, at the exit).
lead141 (19 December): and the value read holds NO LOAN AND NO MARK anywhere (`hasLoanOrMark = false`: sealed programs,
closures and captures included) and NO BORROW BELOW ITS ROOT (`borrowBelowRoot = false`): what a temporary may hold
(`TempOk`, `Rel.tempBorrow`) and what makes its soundness future-free (`Strict.vok_close_noLoan`). Why the checker
gives it: the read's access ends every loan lent from the place (`accessInside`) and its tests D156/D175 fail the run on
a loan or mark it would still copy; no borrow inside data (D48, `StClean`) leaves none below the root of a sub-value.
OWED: the two new conjuncts need their own gating row in the test tool (the orchestrator adds it with the next sweep). -/
def ReadOutC : Prop :=
  ∀ (D : Decisions) (Γ : List IndDecl) (n : Nat) (p : Place) (st st' : MState) (bh : Nat) (v : Value),
    ModeR st → Inv D Γ st.norm → Runs (Ochr.readPlace n p) st bh v st' →
    dataHole v = false ∧ Inv D Γ (st'.withTempT v none).norm ∧ v.hasLoanOrMark = false ∧ v.borrowBelowRoot = false

/-- **The read after its access** (MODEL since lead94: its checker half is `ReadOutC`, whose conclusion it takes, the
value's data whole (`dataHole`) and the invariant after; before, mixed; STATED; the model's half of the read): at the
checker's state after the
access, related to the reference's state after its own access, the reference's `readPlace` of `p` at the copy
decision `c` (the aligned table's, the checker's) succeeds in a typed run (in an untyped one it is an entry condition)
and gives the value the checker's content means, carrying its borrow's label; the states after are related with the
value in flight: the place unchanged where the checker copies, `⊥` against the reference's `moved` where it moves (a
whole borrow parked in a temporary on both sides, `rel_moveOut`'s case; a field path through `Sem.updAt`,
`botWrite_rel`'s). A borrow read is whole (`hbw`, from `BorrowReadWhole`): as first stated, without it, FALSE at a
borrow whose content is partly moved (`PlaceGuards.MB2`, D181).
lead141 (19 December): the relation's two new clauses at the pushed temporary. `Rel.tempBorrow` (`TempOk v`): GIVEN by
the premises `v.hasLoanOrMark = false`, `v.borrowBelowRoot = false` (NEW: `ReadOutC`'s new conjuncts, which
`readPlace_sim` holds) and, at a borrow, its content not `⊥` (`hasHole = false`, `BorrowReadWhole`). `Rel.vok` at the
CLOSED reading: the binding's content is open-sound at every future of the old family (`Rel.vok`, `HeldAt.bind`), so
the value read is (`Strict.vok_follow`, L4); it holds no loan, so its soundness and meaning read no future
(`vok_of_noLoan`, `meanV_congrE`); the reference's acceptance (typed: the premise `ReadGood`; untyped: `readPlace`
succeeds, whose test is `ReadGood`) is `MeanClosed` of `r.1 = meanV … v` (`meanClosed_of_readGood`); then
`Strict.vok_close_noLoan` (PROVED) gives closed soundness at every future. lead142 (19 December): the premise lead141's
bridge needed (`CloseOk`: written parameters well-typed, no `Prop`-sorted constructor value) is GONE: the readings
were redefined (the open reading keeps the parameters' typing, `Strict.PsOk`; a `Prop`-sorted constructor value's
fields are read open and its `IndOk` asked at every reading), so the closed soundness of the pushed temporary is GIVEN
from this fact's own premises (OPEN.md row 80). At a move, the binding keeps open soundness with `⊥` written at the
path (`Strict.vok_updAt`, PROVED: `⊥` asks nothing). -/
def ReadOutG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (stA stR : MState) (s : SState) (p : Place)
    (pos : Pos) (v : Value) (c : Bool),
    0 < stA.env.size → resolve s p = some (pos, p.steps.2) → Strict.SGood K.dm K.Γ φ s →
    AccessOk K φ s pos (dataHit p.steps.2) →
    Pre K ρ stA → Rel K ρ φ π stA (s.access pos (dataHit p.steps.2)) →
    (valAt stA.env pos).follow p.steps.2 = some v → v ≠ .bot →
    K.D.copy (K.D.placeDecl (DecideScope.topReadings stA) p) = c →
    (stA.typing = false → (readPlace K φ p c s).isSome) →
    (ReadCopies v c → stR = stA) →
    (¬ ReadCopies v c → ((∀ l w, v ≠ .borrow l w) → v.hasHole = false) ∧
      ∃ E', ckSetBot stA.env pos p.steps.2 = some E' ∧ stR = { stA with env := E' }) →
    (∀ l w, v = .borrow l w → w.hasHole = false) →
    dataHole v = false → Inv K.D K.Γ (stR.withTempT v none).norm →
    v.hasLoanOrMark = false → v.borrowBelowRoot = false →
    (stA.typing = true → ∀ x s'', contentOf K φ p s = some (x, s'') → ReadGood K.dm.read x.2.1.m x.1) →
    ∃ (r : Res) (s' : SState), readPlace K φ p c s = some (r, s') ∧
      meanV K ρ (fun l => φ (π l)) r.2 v = r.1 ∧ r.2.label = (Value.heldLabel v).map π ∧
      Pre K ρ (stR.withTempT v none) ∧ Rel K ρ φ π (stR.withTempT v none) s'

/-- **[Repack] "read whole" passes at `p`** (lead94, RULING-94-1 (2)): the checker's test, re-run at the state. -/
def RepackHolds (n : Nat) (p : Place) (T : Value) (st : MState) : Prop :=
  ∃ (b : Nat) (st' : MState), Runs (Ochr.repackAt n p T "read whole") st b () st'

/-- **The checker's access of `p` from `st₁` finds the content `v`, whole in its data** (lead136): `accessPath` then
`accessInside` (at some fuel) from `st₁`, the place's root at `pos` in `st₁`, its content `v` there after the access,
not `⊥`, no `⊥` in its data (`dataHole`). What BOTH whole readers of a place hold where [Repack] ran: the read
(`ReadInvD` with `ReadOutC`: `accessWhole_of_read`) and the borrow (`BorrowInvD`, whose `hasHole` test is stronger:
`dataHole_false_of_hasHole`). [Repack]'s model half (`RepackSoundM`, its parts) and its entry premise (`SealedReadG`)
take it in place of the read's run (lead136, 19 December), so that the borrow takes them too: what they argue from
is the access and the content's wholeness, never the read's move or copy. A borrow reaches what the read does not:
a content of an UNSIZED type (`readPlace`'s `unsizedCheck`; a borrow is how such a place is used). -/
def AccessWhole (p : Place) (st₁ : MState) (v : Value) : Prop :=
  ∃ (k b : Nat) (stA : MState) (pos : Pos), Runs (do Ochr.accessPath k p; Ochr.accessInside k p) st₁ b () stA ∧
    ckVarPos st₁.env p.steps.1 = some pos ∧ (valAt stA.env pos).follow p.steps.2 = some v ∧ v ≠ .bot ∧
    dataHole v = false

mutual
/-- A `⊥` in a value's data is an atom `⊥` of it. -/
theorem anyAtom_bot_of_dataHole : (v : Value) → dataHole v = true → v.anyAtom (· == .bot) = true
  | .bot, _ => by unfold Value.anyAtom; rfl
  | .ind _ _ _ _ fs, h => by
    unfold Value.anyAtom; rw [dataHole] at h; simp only [anyAtomList_bot_of_dataHoleList fs h, Bool.or_true]
  | .borrow _ c, h => by
    unfold Value.anyAtom; rw [dataHole] at h; simp only [anyAtom_bot_of_dataHole c h, Bool.or_true]
  | .gloan _ c, h => by
    unfold Value.anyAtom; rw [dataHole] at h; simp only [anyAtom_bot_of_dataHole c h, Bool.or_true]
  | .succ w, h => by
    unfold Value.anyAtom; rw [dataHole] at h; simp only [anyAtom_bot_of_dataHole w h, Bool.or_true]
  | .zero, h | .unit, h | .gfn _, h | .clo _ _ _, h | .loan _, h | .abs _, h | .sealed _, h
  | .proof, h | .tNat, h | .tUnit, h | .tEq _ _ _, h | .tRef _, h | .tPi _ _ _, h | .sort _, h | .tInd _ _, h => by
    simp [dataHole] at h
termination_by structural v => v

theorem anyAtomList_bot_of_dataHoleList : (fs : List Value) → dataHoleList fs = true →
    Value.anyAtomList (· == .bot) fs = true
  | [], h => by simp [dataHoleList] at h
  | a :: as, h => by
    rw [dataHoleList, Bool.or_eq_true] at h
    unfold Value.anyAtomList
    rcases h with h | h
    · simp only [anyAtom_bot_of_dataHole a h, Bool.true_or]
    · simp only [anyAtomList_bot_of_dataHoleList as h, Bool.or_true]
termination_by structural fs => fs
end

/-- The borrow's test (`hasHole`: no `⊥` anywhere) is stronger than the read's (`dataHole`: none in its data). -/
theorem dataHole_false_of_hasHole {v : Value} (h : v.hasHole = false) : dataHole v = false := by
  cases e : dataHole v
  · rfl
  · have := anyAtom_bot_of_dataHole v e
    unfold Value.hasHole at h; rw [this] at h; cases h

/-- **The read's run gives `AccessWhole`** (from the checker facts the place step already takes: `ReadInvD`, the
access and its content; `ReadOutC`, its data whole). -/
theorem accessWhole_of_read (hRI : ReadInvD) (hROC : ReadOutC) {D : Decisions} {Γ : List IndDecl} {n : Nat}
    {p : Place} {st st' : MState} {bh : Nat} {v : Value} (hm : ModeR st) (hinv : Inv D Γ st.norm)
    (hD : DecTab D st') (h : Runs (Ochr.readPlace (n + 1) p) st bh v st') : AccessWhole p st v := by
  obtain ⟨stA, pos, bA, hacc, -, hpos, hcont, hnb, -⟩ := hRI n p st st' bh v D hm hD h
  exact ⟨n, bA, stA, pos, hacc, hpos, hcont, hnb, (hROC D Γ (n + 1) p st st' bh v hm hinv h).1⟩


/-- **A sealed program means what the checker types it at** (lead114, the orchestrator's ruling on lead114's State
1): at hint `hint`, the sealed program `t` means `err` or a member of the meaning of every type the checker's
`valType?` reads off it at `st` (D182's `sealedType`: read off its TEXT, never by running it). The checker's
[Repack] types a sealed program by its text while the reference RUNS it; nothing else says the two agree. -/
def SealedTypedAt (K : RunCtx) (ρ : Assignment) (φ : Future) (st : MState) (hint : TyS) (t : Term) : Prop :=
  ∀ (n b : Nat) (S : Value) (st' : MState), Runs (Ochr.valType? n (.sealed t)) st b (some S) st' →
    meanV K ρ φ hint (.sealed t) = .err ∨
      meanV K ρ φ hint (.sealed t) ∈ₛ[K.dm.read] (meanV K ρ φ (.plain TyM.err) S).asTy

mutual
/-- **`SealedReadOk`** (lead114; the ENTRY premise's predicate, OPEN.md row of `SealedReadG`): every sealed program
[Repack]'s walk can reach in `v` (`v` itself, a root borrow's or a mark's content, a successor's predecessor, a
constructor value's fields; NOT inside a closure, a sealed program or an abstract value, which the walk does not
enter) is `SealedTypedAt` at the hint the reference's meaning passes it (`meanV`'s clauses: a field at its
declaration's `fieldTyR` after the earlier fields' meanings; a predecessor at `Nat`). -/
def SealedReadOk (K : RunCtx) (ρ : Assignment) (φ : Future) (st : MState) : TyS → Value → Prop
  | hint, .sealed t => SealedTypedAt K ρ φ st hint t
  | _, .succ w => SealedReadOk K ρ φ st (.plain TyM.nat) w
  | hint, .borrow _ w => SealedReadOk K ρ φ st hint w
  | hint, .gloan _ w => SealedReadOk K ρ φ st hint w
  | hint, .ind ty c _ ps fs =>
    ∀ d, K.Γ.find? (·.name == ty) = some d → d.sort ≠ 0 → ∀ r,
      (if ps.isEmpty && !d.params.isEmpty then
          (match hint.data with | some (n, r) => if n = ty then some r else none | none => none)
        else some (K.dm.recOf d (meanParams K ρ φ d 0 [] ps))) = some r →
      SealedFieldsOk K ρ φ st d r c 0 [] fs
  | _, _ => True

/-- The fields, each at the hint `meanFields` passes it. -/
def SealedFieldsOk (K : RunCtx) (ρ : Assignment) (φ : Future) (st : MState) :
    IndDecl → Rec → Nat → Nat → List Sem → List Value → Prop
  | _, _, _, _, _, [] => True
  | d, r, c, i, e, w :: ws =>
    SealedReadOk K ρ φ st (.plain (K.dm.fieldTyR d r c i e)) w ∧
      SealedFieldsOk K ρ φ st d r c (i + 1) (e ++ [meanV K ρ φ (.plain (K.dm.fieldTyR d r c i e)) w]) ws
end

/-- **The ENTRY premise `SealedReadOk`, as the place step takes it** (lead114, the orchestrator's ruling; ENTRY;
STATED, supplied by nothing yet: OPEN.md row 232): at a typed read whole, every sealed program the read's value `v`
holds where [Repack]'s walk reaches (a sealed program that reaches the place through an ended loan included) means
`err` or a member of the type the checker reads off its text, at the state [Repack] reads it (`st₁`). WITHOUT IT
`RepackSoundM` IS FALSE (lead114's State 1): `MkSig(3, s)` at `Sig := MkSig(n : Nat, v : Fin(n))`, `s` a sealed
call of a closure meaning a member of `Fin(5)`: `valType?` reads `Fin(3)` off the text, `conv` passes, `SGood` reads
a tree in a dependent field at its own record, and the context's old `OpaqueCtx.sealed` (deleted, lead117) asked only
that the meaning be good at its OWN type.
RESTATED (lead129, 18 December) at the future the reference's read actually uses: `contentOf` reads the content at
`s'.typedFuture φ` (Run.lean's `contentOf`: `s'` is the state after the read's access, the `s` it rebinds), read
through the renaming `π`; it was stated at the raw `fun l => φ (π l)`, where it can be FALSE (lead128 §4): at a live
label the raw future may hold an untyped value, and a fill over that label (a borrow-returning call's [Lend]) then
means a whole ill-typed value, which `SealedTypedAt`'s `err` disjunct does not cover. The typed future is a member
of the family the relation's soundness field (`VOk` at every future of the family) speaks of, so that field can
supply this premise. Its consumers (`RepackSoundM`, `RepackPlainG`, `RepackFullG`) take it at the same future. -/
def SealedReadG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st₁ : MState) (s : SState) (p : Place) (v : Value),
    ModeR st₁ → Pre K ρ st₁ → Rel K ρ φ π st₁ s → st₁.typing = true → AccessWhole p st₁ v →
    ∀ x s', contentOf K φ p s = some (x, s') → SealedReadOk K ρ (fun l => s'.typedFuture φ (π l)) st₁ x.2.1 v

/-- **[Repack]'s MODEL half** (lead94, RULING-94-1 (2); MODEL; unproved. FALSE AS FIRST STATED, by unfolding, at a
NON-dependent record holding in a tree field a tree of the field's declaration at another record, `MkBox(Cons(True, Nil))`
at `Box(List(Nat))`: `SGood`'s open membership admitted it, `readTy` reading a tree at its own record in every data field;
the checker's test skips a value with no dependent constructor; the reference asks a closed member. That state is gone
with the model change (lead111, RULING-94-2 (1), at FIELD level): `readTy` reads a tree by its content only in a field
whose declared type mentions an earlier field, the checker's own test (`depFieldType`, `strongUpdate`); six programs
through the checker reach no state the new `readTy` makes `SGood`-false. What its proof still needs (lead111): the
non-dependent case cannot come from open membership alone, which also admits a whole number in its tuple form
(`.dat natDecl natRec 1 [.el0 Nat 5]` at `Nat`, `OMem.succ`) and a constructor value at a data code over a foreign carrier
(`OMem.dat`), neither a member; the relation, which fixes the reference's value to the checker's meaning, excludes
both): where the checker's test passes at a
place it then reads, at a related reference state the content the reference's read finds after its access is a
CLOSED member of the type it gives it (`ReadGood`): the soundness of "fits at the current earlier fields, lent parts
unknown" in the model. Its truth is D64's and D112's design (a tree field is typed by what it holds while open; an
open value read whole fails [Repack]). TWO PREMISES ADDED (lead113, the orchestrator's ruling on lead112's attack):
a typed run (`st₁.typing = true`) and the read's strict ends (`ContentOk`: each borrow the read's access ends has its
holder's content a member of its recorded type, `EndOk`); without them FALSE at an untyped read ending a borrow whose
content was left open (OPEN.md row 225). The one consumer (`place_coreT`, through `readPlace_sim`) reads it only in a
typed run, where `AccessG` gives the strict ends. -/
def RepackSoundM : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st₁ : MState) (s : SState) (p : Place)
    (n : Nat) (T v : Value),
    ModeR st₁ → 0 < st₁.env.size → Pre K ρ st₁ → Rel K ρ φ π st₁ s → Strict.SGood K.dm K.Γ φ s →
    st₁.typing = true → ContentOk K φ p s →
    K.D.flags (scopeOf s) (.place p) = (false, false) → RepackHolds n p T st₁ → AccessWhole p st₁ v →
    ∀ x s', contentOf K φ p s = some (x, s') → SealedReadOk K ρ (fun l => s'.typedFuture φ (π l)) st₁ x.2.1 v →
      ReadGood K.dm.read x.2.1.m x.1

/-- **[Repack]'s model half after the split** (lead112; MODEL, with the relation; unproved): at `RepackSoundM`'s premises, the content
the reference's read finds is good to read (`ReadGood`: what [Repack]'s full test, `packedErr` at `lentUnknown`,
establishes where the value holds a dependent constructor), OR it is an open member of its type that is whole and
PLAIN (`DataModel.Plain`, restated lead114: where a constructor value that is not already a member sits at a data
code, it is not a number in tuple form, its constructor has no dependent field, `IndDecl.dependent`, and its fields
are plain at their shapes' types; inside a member nothing is asked): what the test's SKIP (`hasDependent` false: no visible constructor of the value is
dependent, `IndDecl.dependent` being "some field is `fieldDependent`") leaves. Its premise `RepackHolds` is `RepackC`'s
conclusion (row 209, swept RS01: that sweep tests `RepackC`, not this fact). Its parts: open membership (`SGood`'s, through the path
the place takes); wholeness (the checker's read succeeded on a value with no hole; `Sem.succAt` builds no tuple around
a whole predecessor, and no declaration is named `Nat`, (N)); plainness (the meaning of the checker's value at its
type: every type a checker type means is over the model's own carrier, no visible constructor is dependent, and an
OPAQUE part, a loan, an abstract value, a closure, a sealed program, which `hasDependent` does not look into, means a
member of the type its field's shape gives, `Plain.mem`). Implied by `RepackSoundM` (its left disjunct): the split
moves the closedness argument of the skip case into the model, `plain_mem`. ATTACKED (lead112, OPEN.md row 225): an
abstract value in a non-dependent field stands (`Pre.asg.asg.mem` and `SGood`'s open membership of the parent); a LENT
part under the place does not: the read's [Access] ends its borrow and the reference reads the holder's content, whose
membership only [End]'s [Repack] (run when `typing` is on, which neither this fact nor `RepackSoundM` assumes) or the
strict end (`EndOk`, via `ContentOk`, not a premise) gives: FALSE AS STATED, by that reading, at an untyped read ending
a borrow whose content was left open; REPAIRED (lead113, the orchestrator's ruling): both facts take `st₁.typing = true`
and `ContentOk K φ p s`. Then attacked again (lead113): FALSE at a type variable meaning a data code over a foreign
carrier (repaired in the model: `OMem.dat` at the model's own data type, `DataModel.OwnData`, RULING 1) and at a
sealed program meaning an open value (repaired by the context condition `OpaqueCtx`, a premise of both facts,
RULING 2; that repair was itself vacuous, its fields reading dead fields of `K.C`, and is deleted (lead117): what a
sealed program or closure in the read's value needs is to come from the soundness invariant on values, `Strict.VOk`). -/
def RepackPlainG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st₁ : MState) (s : SState) (p : Place)
    (n : Nat) (T v : Value),
    ModeR st₁ → 0 < st₁.env.size → Pre K ρ st₁ → Rel K ρ φ π st₁ s → Strict.SGood K.dm K.Γ φ s →
    st₁.typing = true → ContentOk K φ p s →
    K.D.flags (scopeOf s) (.place p) = (false, false) → RepackHolds n p T st₁ → AccessWhole p st₁ v →
    ∀ x s', contentOf K φ p s = some (x, s') → SealedReadOk K ρ (fun l => s'.typedFuture φ (π l)) st₁ x.2.1 v →
      ReadGood K.dm.read x.2.1.m x.1 ∨
        (K.dm.OMem K.Γ x.2.1.m x.1 ∧ x.1.whole ∧ K.dm.Plain x.2.1.m x.1)

/-- **`RepackSoundM` DERIVED** (lead112) from its mixed half `RepackPlainG` and the model lemma `plain_mem` (PROVED:
a plain whole open member is a member; lead114: `Plain` asks "not a number in tuple form" only at the nodes the walk
visits, so no `NoTuple` of the whole value). -/
theorem repackSoundM_of_plain (h : RepackPlainG) : RepackSoundM := by
  intro K ρ φ π st₁ s p n T v hM hsz hP hR hS hty hok hfl hRH hrd x s' hx hsr
  rcases h K ρ φ π st₁ s p n T v hM hsz hP hR hS hty hok hfl hRH hrd x s' hx hsr with hg | ⟨hO, hw, hpl⟩
  · exact hg
  · exact .inl (DataModel.plain_mem hO hw hpl)

/-- `repackCheck`'s first step: a root borrow at a reference type is checked by its content at the content type. -/
def repackStrip (v T : Value) : Value × Value :=
  match v, T with
  | .borrow _ c, .tRef A => (c, A)
  | _, _ => (v, T)

/-- **[Repack] took the SKIP at the content `w`** (lead114): after `repackCheck`'s root-borrow step, `hasDependent`
answers `false` (no visible constructor of a dependent constructor outside loans, closures, sealed programs and
abstract values). -/
def RepackSkipped (T : Value) (st : MState) (w : Value) : Prop :=
  ∃ (b : Nat) (st' : MState), Runs (Ochr.hasDependent (repackStrip w T).1) st b false st'

/-- **[Repack] passed its FULL TEST at the content `w`** (lead114): `hasDependent` answers `true`, `lentUnknown`
makes each live loan an unknown of its borrow's content's type (`valType?`), and `packedErr` finds nothing open
(`none`), at the field types its telescopes give. -/
def RepackPassed (T : Value) (st : MState) (w : Value) : Prop :=
  ∃ (b₁ b₂ b₃ b₄ k : Nat) (st₂ st₃ st₄ st₅ : MState) (w' : Value) (msg : Unit → String),
    Runs (Ochr.hasDependent (repackStrip w T).1) st b₁ true st₂ ∧
    Runs (Ochr.lentUnknown k (repackStrip w T).1) st₂ b₂ w' st₃ ∧ Runs (Ochr.fire .Repack msg) st₃ b₃ () st₄ ∧
    Runs (Ochr.packedErr k w' (repackStrip w T).2) st₄ b₄ none st₅

/-- **[Repack]'s run, inverted** (lead114; CHECKER; PROVED: `repackSplitC`, Steps/RepackSplit.lean): where "read whole"
passes at `p`, the checker's `content? p` gave `none` (the place lies behind a loan: `stepV` on a loan is `none`), `⊥`,
or a content `w` where [Repack] skipped or passed its full test. As first stated (lead114) it took the read's run and
claimed a content always: FALSE at a place behind a loan, which the read reaches after its [Access]. -/
def RepackSplitC : Prop :=
  ∀ (n : Nat) (p : Place) (T : Value) (st₁ : MState), RepackHolds n p T st₁ →
    ∃ o, (∃ (b' : Nat) (st'' : MState), Runs (Ochr.content? p) st₁ b' o st'') ∧
      (o = none ∨ o = some .bot ∨ ∃ w, o = some w ∧ (RepackSkipped T st₁ w ∨ RepackPassed T st₁ w))

/-- **Where [Repack] tested nothing, the read is still good** (lead114; MIXED; unproved): at `RepackPlainG`'s premises,
where the checker's `content? p` gave `none` or `⊥` (so [Repack] returned without a test), the content the reference's
read finds is `ReadGood`. Argued: `none` is a place behind a loan at `st₁`; the read's [Access] ends that borrow, whose
holder's content is a member of its recorded type (`EndOk`, through `ContentOk`), and the place is a part of it; at
`⊥` the read fails. Not tested. -/
def RepackUnreachedG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st₁ : MState) (s : SState) (p : Place)
    (v : Value) (o : Option Value),
    ModeR st₁ → 0 < st₁.env.size → Pre K ρ st₁ → Rel K ρ φ π st₁ s → Strict.SGood K.dm K.Γ φ s →
    st₁.typing = true → ContentOk K φ p s →
    K.D.flags (scopeOf s) (.place p) = (false, false) →
    (∃ (b' : Nat) (st'' : MState), Runs (Ochr.content? p) st₁ b' o st'') → (o = none ∨ o = some .bot) →
    AccessWhole p st₁ v →
    ∀ x s', contentOf K φ p s = some (x, s') → ReadGood K.dm.read x.2.1.m x.1

/-- **The full test is sound in the model** (lead114; MIXED; unproved): at `RepackPlainG`'s premises (the entry
premise `SealedReadOk` included), where [Repack] passed its full test at the checker's content, the content the
reference's read finds is `ReadGood`. The argument (lead114's report, step 2, attacked at a sealed program, a closure,
an abstract value, a global, a mark, a loan, a proof, nesting): a non-constructor value is a member at the field's
read type by `SGood` alone (open membership at a type with no data code admits only members); a constructor value in
a dependent data field is read at its own record (`readTy`) and `packedErr` ties that record to the field's type:
a tree by its stored parameters (`valType?` and `meanV` read the same), an unknown by `Pre.asg`, a global by
`CtxS.globals`, a sealed program by `SealedReadOk`, a loan by `EndOk` and unique names; with the conversion
soundness (`conv_sound_plain`/`conv_sound_fo`: `PremFn`, `UnitOk`) and the soundness of the field types `packedErr`
compares with (`fieldTypesOf`: the shape's type at the earlier fields' meanings), and the content meaning the read's
value at the walk's hints (what `readPlace_sim` concludes, here owed inside). -/
def RepackFullG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st₁ : MState) (s : SState) (p : Place)
    (T v w : Value),
    ModeR st₁ → 0 < st₁.env.size → Pre K ρ st₁ → Rel K ρ φ π st₁ s → Strict.SGood K.dm K.Γ φ s →
    st₁.typing = true → ContentOk K φ p s →
    K.D.flags (scopeOf s) (.place p) = (false, false) →
    (∃ (b' : Nat) (st'' : MState), Runs (Ochr.content? p) st₁ b' (some w) st'') → RepackPassed T st₁ w →
    AccessWhole p st₁ v →
    ∀ x s', contentOf K φ p s = some (x, s') → SealedReadOk K ρ (fun l => s'.typedFuture φ (π l)) st₁ x.2.1 v →
      ReadGood K.dm.read x.2.1.m x.1

/-- **The skip leaves a plain whole open member** (lead114; MIXED; unproved): at `RepackPlainG`'s premises, where
[Repack] skipped at the checker's content (no visible dependent constructor), the content the reference's read finds
is an open member of its type (`SGood` after the access, `access_sgood` with `ContentOk`, through the place's path),
whole (the read succeeded on a value with no hole), and `Plain` (by induction on the checker's value, one kind at a
time: an ENDED LOAN, `EndOk` and the record argument: the parent's open membership puts its content at the field's
shape type `U`, `OwnData U` pins the record and the tree's own recorded declaration the declaration (`DataModel.mem_of_omem_mem`; no unique-names condition since 18 December), so `Plain.mem`; the checker's
declarations are a prefix of the context's, `Pre.ctx.inds`; a SEALED PROGRAM, its run succeeding whole in its text
type (`Strict.VOk`'s sealed clause, lead117: once held of the state's values; the context's `OpaqueCtx.sealed`, which
read a dead field, is deleted) plus the record argument; a CLOSURE, whole (`Strict.VOk`'s closure clause: its meaning a
member of its recorded Π), a member at a type with no data code; an ABSTRACT value, `Pre.asg.asg.mem` plus the
record argument; a constructor value of a constructor with no dependent field: `Plain.dat`, its fields at their
shapes' types, not a number in tuple form (no member of a declaration at `natRec` has a field: `natRec`'s shapes are
error leaves); the leaves: no constructor value, `Plain.leaf`). Its conclusion has `RepackPlainG`'s left disjunct
too (lead114, second burst): as first stated (open member ∧ whole ∧ plain) FALSE at a type value whose type means
`err` (`Type₁` as a value, its type `Type₂` meaning `err`): `GoodVal`'s second branch, a value with no data at `err`,
is `ReadGood`'s `err` clause, and no open member. -/
def RepackSkipG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st₁ : MState) (s : SState) (p : Place)
    (T v w : Value),
    ModeR st₁ → 0 < st₁.env.size → Pre K ρ st₁ → Rel K ρ φ π st₁ s → Strict.SGood K.dm K.Γ φ s →
    st₁.typing = true → ContentOk K φ p s →
    K.D.flags (scopeOf s) (.place p) = (false, false) →
    (∃ (b' : Nat) (st'' : MState), Runs (Ochr.content? p) st₁ b' (some w) st'') → RepackSkipped T st₁ w →
    AccessWhole p st₁ v →
    ∀ x s', contentOf K φ p s = some (x, s') →
      ReadGood K.dm.read x.2.1.m x.1 ∨ (K.dm.OMem K.Γ x.2.1.m x.1 ∧ x.1.whole ∧ K.dm.Plain x.2.1.m x.1)

/-- **`RepackPlainG` DERIVED** (lead114) from the inversion of [Repack]'s run (`RepackSplitC`, PROVED in
Steps/RepackSplit.lean, where `repackPlainG_of'` takes only the other three), and one fact per exit: no content or
`⊥` (`RepackUnreachedG`), the full test passed (`RepackFullG`), the skip (`RepackSkipG`). -/
theorem repackPlainG_of (hC : RepackSplitC) (hU : RepackUnreachedG) (hF : RepackFullG) (hK : RepackSkipG) :
    RepackPlainG := by
  intro K ρ φ π st₁ s p n T v hM hsz hP hR hS hty hok hfl hRH hrd x s' hx hsr
  obtain ⟨o, hw, hno | hbot | ⟨w, rfl, hsk | hpa⟩⟩ := hC n p T st₁ hRH
  · exact .inl (hU K ρ φ π st₁ s p v o hM hsz hP hR hS hty hok hfl hw (.inl hno) hrd x s' hx)
  · exact .inl (hU K ρ φ π st₁ s p v o hM hsz hP hR hS hty hok hfl hw (.inr hbot) hrd x s' hx)
  · exact hK K ρ φ π st₁ s p T v w hM hsz hP hR hS hty hok hfl hw hsk hrd x s' hx
  · exact .inl (hF K ρ φ π st₁ s p T v w hM hsz hP hR hS hty hok hfl hw hpa hrd x s' hx hsr)

/-- A holder's stored type as the checker's `tyAt` (`Env.lean`) reads it: a binding's, `none` at a temporary (D104). -/
def tyAtE (env : Env) : Pos → Option Value
  | .bind f i => env[f]!.binds[i]!.ty
  | .temp _ _ => none

/-- **[Repack] "a borrow of it ends", re-tested at the end of `l`** (lead145): what the checker's [End ℓ] (`endBorrow`,
`Machine.lean`, D64) runs in a TYPE-CHECKING run at the holder `p` of `l`, between finding the holder and writing the
content `c` back: where the holder is a ROOT borrow at a stored reference type `&A` (a binding's), `repackCheck … "a
borrow of it ends" c A` passes; elsewhere nothing is tested: at a TEMPORARY holder (`tyAt` is `none`; there the strict
end is PROVED from the relation, `endOk_temp`) and at a binding whose stored type is not a reference type. What a
successful run of `endBorrow` at a state whose `typing` flag is set gives at its holder, without a case split. -/
def EndRetest (n : Nat) (st : MState) (p : Pos) (c : Value) : Prop :=
  ∀ (m : Nat) (w A : Value), valAt st.env p = .borrow m w → tyAtE st.env p = some (.tRef A) →
    ∃ (b : Nat) (st' : MState), Runs (Ochr.repackCheck n "a borrow of it ends" c A) st b () st'

/-- **[Repack]'s MODEL half AT THE END OF A BORROW** (lead145, 19 December; MIXED; UNPROVED; `OPEN.md` row 295): the
same kind of fact as `RepackSoundM` (the read's), at [End ℓ] instead of a read whole. Where the checker ends the borrow
`l` in a TYPE-CHECKING run (`st₁.typing = true`) and its re-test passes (`EndRetest` at the holder `p` that
`findBorrow` gives, `c` the content `takeBorrow` takes; D53's test after it, `c.hasHole = false`, also passed), at a
related reference state the reference's STRICT END holds at the label `π l` (`EndOk`, `Run.lean`: the holder's content a
CLOSED member of the label's content type at every typed future). This is what the checker's re-test MEANS: the strict
end is the checker's re-test, and in a run that is not type-checking the checker re-tests nothing, so no fact may
conclude a strict end there (the facts that end a borrow take it as an entry condition instead: `OPEN.md` rows 9, 69).
The entry premise on sealed programs is the read's (`SealedReadOk`, at the label's content type and every typed future:
without it lead114's State 1, `MkSig(3, s)` written through the borrow, `s` sealed, its text read `Fin(3)`, its meaning a
member of `Fin(5)`, passes the full test and is no member). Its proof splits as the read's: the end's own split is
`repackCheck_split` (PROVED, `Steps/RepackSplit.lean`; the read's `repackSplitC` restricted to `repackCheck`): no test
(a temporary holder: `endOk_temp`; a binding not at a reference type: the read's UNREACHED question), the SKIP
(`RepackSkipped A st₁ c`: the read's `RepackSkipG` with `plain_mem`), the FULL test (`RepackPassed A st₁ c`: the read's
`RepackFullG`). -/
def RepackEndM : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st₁ : MState) (s : SState) (n l : Nat) (p : Pos)
    (c rest : Value),
    ModeR st₁ → 0 < st₁.env.size → Pre K ρ st₁ → Rel K ρ φ π st₁ s → Strict.SGood K.dm K.Γ φ s →
    st₁.typing = true →
    findBorrow st₁.env l = some p → (valAt st₁.env p).takeBorrow l = some (c, rest) → c.hasHole = false →
    EndRetest n st₁ p c →
    (∀ ψ, TypedFut K φ s ψ → SealedReadOk K ρ (fun l => ψ (π l)) st₁ (.plain (s.heldTy (π l))) c) →
      EndOk K φ s (π l)

/-- `readPlace` of a structure update of the context at `Δ` is `readPlace` at the context (it reads the data model,
the declarations and the decisions only). -/
theorem readPlace_withΔ (K : RunCtx) (Δ : Nat → TyS) (φ : Future) (p : Place) (c : Bool) :
    readPlace { K with Δ := Δ } φ p c = readPlace K φ p c := rfl

theorem contentOk_withΔ (K : RunCtx) (Δ : Nat → TyS) (φ : Future) (p : Place) :
    ContentOk { K with Δ := Δ } φ p = ContentOk K φ p := rfl

/-- A root variable's position is a binding's. -/
theorem ckVarPos_bind {e : Env} {i : Nat} {pos : Pos} (h : ckVarPos e i = some pos) : ∃ f j, pos = .bind f j := by
  unfold ckVarPos at h
  split at h
  · exact ⟨_, _, (Option.some.inj h).symm⟩
  · cases h

/-- A binding written leaves the temporaries. -/
theorem tempAtM_setAtE_bind (st : MState) (f j : Nat) (x : Value) (g i : Nat) :
    tempAtM { st with env := Env.setAtE st.env (.bind f j) x } g i = tempAtM st g i := by
  unfold tempAtM
  simp only [Env.setAtE, Array.getElem?_modify]
  split
  · cases st.env[g]? <;> rfl
  · rfl

/-- **The checker's `readPlace` simulates the reference's** (`readPlace_step_stmt` in the master's form), PROVED from
`ReadInvD`, `BorrowReadWhole` (checker), `AccessG`, `ReadOutG` (mixed). -/
theorem readPlace_sim (hRI : ReadInvD) (hBW : BorrowReadWhole) (hA : AccessG) (hROC : ReadOutC) (hRO : ReadOutG) {K : RunCtx} {ρ : Assignment} {φ : Future}
    {π : Nat → Nat} {st st' : MState} {s : SState} {p : Place} {v : Value} {n bh : Nat}
    (hm : ModeR st) (hne : 0 < st.env.size) (hp : Pre K ρ st) (hr : Rel K ρ φ π st s)
    (hS : Strict.SGood K.dm K.Γ φ s)
    -- lead134 (`AccessG`'s new premises): the context condition and the induction hypothesis below the access's fuel
    (hih : IH K φ n)
    (hok : st.typing = false →
      (SM.guarded (ContentOk K φ p) (readPlace K φ p (K.D.copy (K.D.placeDecl (scopeOf s) p))) s).isSome)
    (hcl : st.typing = true → ContentOk K φ p s → ∀ x s'', contentOf K φ p s = some (x, s'') →
      ReadGood K.dm.read x.2.1.m x.1)
    (hD : DecTab K.D st') (h : Runs (Ochr.readPlace (n + 1) p) st bh v st') :
    ∃ (ρ' : Assignment) (Δ' : Nat → TyS) (π' : Nat → Nat) (r : Res) (s' : SState),
      Ext K ρ π st st' ρ' Δ' π' ∧
      SM.guarded (ContentOk K φ p) (readPlace K φ p (K.D.copy (K.D.placeDecl (scopeOf s) p))) s = some (r, s') ∧
      meanV { K with Δ := Δ' } ρ' (fun l => φ (π' l)) r.2 v = r.1 ∧ r.2.label = (Value.heldLabel v).map π' ∧
      Pre { K with Δ := Δ' } ρ' (st'.withTempT v none) ∧ Rel { K with Δ := Δ' } ρ' φ π' (st'.withTempT v none) s' ∧
      Kept st st' ∧ st'.typing = st.typing ∧ st'.goal = st.goal ∧ TempsMean K ρ φ π st st' ρ' Δ' π' := by
  obtain ⟨stA, pos, bA, hacc, hDA, hpos, hcont, hnb, hmA, htyA, hcp, hmv⟩ := hRI n p st st' bh v K.D hm hD h
  have hres : resolve s p = some (pos, p.steps.2) := rel_resolve_ck K ρ φ st s π p pos hr hpos
  -- the copy decision: the reference's scope is the checker's, which the access keeps
  have hsc := scopeOf_rel hr
  -- the strict tests of the access, from the reference's success in an untyped run
  have hokA : st.typing = false → AccessOk K φ s pos (dataHit p.steps.2) := fun e => by
    have := hok e
    revert this
    unfold SM.guarded
    split
    · rename_i hc; unfold ContentOk at hc; rw [hres] at hc; exact fun _ => hc
    · simp
  obtain ⟨hAok, ρ', Δ', π', hext, hkept, htyp, hpA, hrA, hgA, hTA⟩ := hA K ρ φ π st stA s p pos n bA hih hm hne hp hr hS hres hokA hDA hacc
  have hsc' : scopeOf s = DecideScope.topReadings stA := by rw [hsc, hkept.top]
  have hneA : 0 < stA.env.size := by rw [hkept.size]; exact hne
  -- the reference's read is not guarded away: the access's tests pass
  have hguard : SM.guarded (ContentOk K φ p) (readPlace K φ p (K.D.copy (K.D.placeDecl (scopeOf s) p))) s =
      readPlace K φ p (K.D.copy (K.D.placeDecl (scopeOf s) p)) s :=
    SM.guarded_of (by unfold ContentOk; rw [hres]; exact hAok)
  -- the read itself, on the state after the access
  generalize hc : K.D.copy (K.D.placeDecl (scopeOf s) p) = c at hok hguard ⊢
  have hcA : (({ K with Δ := Δ' } : RunCtx).D.copy (({ K with Δ := Δ' } : RunCtx).D.placeDecl
      (DecideScope.topReadings stA) p)) = c := by rw [← hc, hsc']
  -- the checker's state after the read, as `ReadOutG` takes it
  obtain ⟨stR, hR₁, hR₂, hkR, hRa, hRl, hRg⟩ : ∃ stR, (ReadCopies v c → stR = stA) ∧
      (¬ ReadCopies v c → ((∀ l w, v ≠ .borrow l w) → v.hasHole = false) ∧
        ∃ E', ckSetBot stA.env pos p.steps.2 = some E' ∧ stR = { stA with env := E' }) ∧ Kern stR st' ∧
      stR.absTy = stA.absTy ∧ stR.nextLoan = stA.nextLoan ∧ stR.goal = stA.goal := by
    by_cases hrc : ReadCopies v c
    · refine ⟨stA, fun _ => rfl, fun h => absurd hrc h, hcp ?_, rfl, rfl, rfl⟩
      rw [← hsc', hc]; exact hrc
    · obtain ⟨hh, E', hE', hk⟩ := hmv (by rw [← hsc', hc]; exact hrc)
      exact ⟨{ stA with env := E' }, fun h => absurd h hrc, fun _ => ⟨hh, E', hE', rfl⟩, hk, rfl, rfl, rfl⟩
  have hROC' := hROC K.D K.Γ (n + 1) p st st' bh v hm hp.inv h
  obtain ⟨r, s', hrd, hmean, hlab, hpR, hrR⟩ := hRO { K with Δ := Δ' } ρ' φ π' stA stR s p pos v c hneA hres hS hAok
    hpA hrA hcont hnb hcA
    (fun e => by
      have := hok (by rw [← htyp]; exact e)
      rw [hguard] at this; exact this)
    hR₁ hR₂ (hBW (n + 1) p st st' bh v h) hROC'.1 (by rw [(hkR.withTempT v none).norm]; exact hROC'.2.1)
    hROC'.2.2.1 hROC'.2.2.2
    (fun e => hcl (by rw [← htyp]; exact e) (by unfold ContentOk; rw [hres]; exact hAok))
  refine ⟨ρ', Δ', π', r, s', ?_, by rw [hguard]; exact hrd, hmean, hlab,
    Pre.of_kern (hkR.withTempT v none) hpR, Rel.of_kern (hkR.withTempT v none) hrR, ?_, ?_, ?_, ?_⟩
  · exact hext.congr rfl rfl (hRa.symm.trans hkR.absTy) (hRl.symm.trans hkR.nextLoan)
  · exact hkept.trans hmA
  · rw [htyA, htyp]
  · rw [← hkR.goal, hRg, hgA]
  · -- the twelfth change: the access's clause (`AccessG`), then the read: a copy leaves Ω, a move writes `⊥` at the
    -- place, a binding's (`ckVarPos`): no temporary moves
    obtain ⟨f₀, j₀, rfl⟩ := ckVarPos_bind hpos
    refine hTA.trans' (TempsMean.of_kern (Kern.rfl' _) hkR (TempsMean.of_tempAt fun f i w hw => ?_))
    by_cases hrc : ReadCopies v c
    · rw [hR₁ hrc]; exact hw
    · obtain ⟨-, E', hE', rfl⟩ := hR₂ hrc
      unfold ckSetBot at hE'
      obtain ⟨x, -, rfl⟩ := Option.map_eq_some_iff.1 hE'
      rw [tempAtM_setAtE_bind]; exact hw

/-! ## The step -/

/-- **`eval` around `evalCore` hands it the typing flag** (a fact about the checker alone; STATED, for the machine
lane: `EvalInvD` with one more conjunct, `evalAt`'s `modify typing := typed` before `evalCore`). The read's strict
end tests come from the checker's own tests only where the checker runs [Repack], which it does in a typed run
(`typing`); `CoreSimK` does not say which runs those are. -/
def EvalInvDT : Prop :=
  ∀ (n : Nat) (typed : Bool) (t : Term) (hint : Option Value) {given : Option Value} (st st' : MState) (bh : Nat) (v : Value)
    (T? : Option Value) (D : Decisions),
    ModeR st → DecTab D st' → (∀ w, t ≠ .val w) → (∀ f as h, t ≠ .call f as h) →
    D.declOf (DecideScope.topReadings st) t ≠ .any → (D.declOf (DecideScope.topReadings st) t).isProof = false →
    (st.tailDecl = none ∨ st.tailDecl = some (D.declOf (DecideScope.topReadings st) t)) →
    Runs (Ochr.eval (n + 2) typed t hint given) st bh (v, T?) st' →
    ∃ (st₀ st₁ : MState) (bh' : Nat), Kern st st₀ ∧ ModeEq st st₀ ∧ st₀.curTail = st.tailNext ∧
      st₀.tailNext = false ∧ st₀.tailDecl = none ∧ st₀.curDecl = some (D.declOf (DecideScope.topReadings st₀) t) ∧
      st₀.typing = typed ∧
      Runs (Ochr.evalCore n typed t hint given) st₀ bh' (v, T?) st₁ ∧ Kern st₁ st' ∧ ModeEq st₁ st'

/-- `CoreSimK` from states whose typing flag is the run's (`EvalInvDT`). -/
def CoreSimKT (K : RunCtx) (ρ : Assignment) (φ : Future) (n : Nat) (t : Term) (P : MState → Prop := fun _ => True) :
    Prop :=
  ∀ (st st' : MState) (typed : Bool) (hint : Option Value) (v : Value) (T? : Option Value) (s : SState)
    (π : Nat → Nat),
    UcEntry K typed st → P st → st.typing = typed → ModeR st → (typed = true → st.curTail = false) → st.tailNext = false →
    st.tailDecl = none →
    st.curDecl = some (K.D.declOf (DecideScope.topReadings st) t) → EntryC K ρ φ π st s t (HintBelow hint st.absTy.size → EvalClean K.Γ st t hint →
    t.hasHolePrim = false → K.D.flags (scopeOf s) t = (false, false) →
    (typed = false → (runT K ρ φ st.curTail (hintM K ρ hint) t s).isSome) →
    DecTab K.D st' →
    ∀ (given : Option Value), OptTyClean st.absTy.size given →
    ∀ bh, Runs (Ochr.evalCore n typed t hint given) st bh (v, T?) st' →
    OutG K ρ φ π st st' s (runT K ρ φ st.curTail (hintM K ρ hint) t) v T? ∧ Kept st st' ∧ v.KindOf T?)

/-- **`eval` around `evalCore`, with the typing flag**: `eval_of_coreK` from `CoreSimKT`. -/
theorem eval_of_coreKT {K : RunCtx} {ρ : Assignment} {φ : Future} (hE : EvalInvDT) {n : Nat} {t : Term}
    {P : MState → Prop}
    (hP : ∀ a b, Kern a b → P a → P b) (ht : ∀ w, t ≠ .val w) (hcall : ∀ f as h, t ≠ .call f as h)
    (hany : ∀ st, P st → K.D.declOf (DecideScope.topReadings st) t ≠ .any ∧
      (K.D.declOf (DecideScope.topReadings st) t).isProof = false) (hc : CoreSimKT K ρ φ n t P) :
    EvalSimK K ρ φ (n + 2) t P := by
  intro st st' typed hint v T? s π hue hPs _ hm htl htd hp hrt hr hS hv hab het hcho hhb hec hnh hfl hok hD given hgc bh h
  obtain ⟨st₀, st₁, bh', hk₀, hm₀, hct, htn, htd₀, hcd₀, hty₀, h₀, hk₁, hm₁⟩ :=
    hE n typed t hint st st' bh v T? K.D hm hD ht hcall (hany st hPs).1 (hany st hPs).2 (htd.imp id And.left) h
  obtain ⟨hc', hkp, hkind⟩ := hc st₀ st₁ typed hint v T? s π (hue.mono (Nat.le_of_eq (ColumnC.size_of_erase hk₀.env))) (hP st st₀ hk₀ hPs) hty₀ (hm.of_modeEq hm₀)
    (fun e => hct.trans (htl e)) htn htd₀ hcd₀ (hp.of_kern hk₀) (hrt.of_kern hk₀) (hr.of_kern hk₀) hS hv
    (by rw [← hk₀.absTy]; exact hab) (het.of_absTy hk₀.absTy.symm) hcho (by rw [← hk₀.absTy]; exact hhb) (hec.of_kern hk₀) hnh hfl (by rw [hct]; exact hok)
    (DecTab.of_kern hk₁.symm hD) given (by rw [← hk₀.absTy]; exact hgc) bh' h₀
  rw [hct] at hc'
  exact ⟨OutG.of_kern hk₀ hk₁ hc', ((Kept.of_kern hk₀ hm₀).trans hkp).trans (Kept.of_kern hk₁ hm₁), hkind⟩

/-- The place's type and, typed, its [Repack] whole: the first two lines of `evalCore`'s `.place` clause. -/
def placeTyPart (n : Nat) (typed want : Bool) (p : Place) : M (Option Value) := do
  let T ← if typed then some <$> Ochr.placeType n p else if want then Ochr.placeType? n p else pure none
  if typed then if let some T := T then Ochr.repackAt n p T "read whole"
  pure T

/-- **[Repack]'s CHECKER half** (lead94, RULING-94-1 (2); CHECKER): what the test computed. A TYPED run of the type
part (`placeTyPart`, whose last act is [Repack] "read whole" at the type it computed) gives a type at which the test,
re-run at the state the type part leaves, passes ("fits at the current earlier fields, lent parts unknown": D64's
`packedErr` after `lentUnknown`, or a value with no dependent constructor). Row RS01. -/
def RepackC : Prop :=
  ∀ (n : Nat) (want : Bool) (p : Place) (st st₁ : MState) (b : Nat) (T? : Option Value),
    ModeR st → Runs (placeTyPart n true want p) st b T? st₁ → ∃ T, T? = some T ∧ RepackHolds n p T st₁

/-- **`evalCore` of a direct place read, inverted** (a fact about the checker alone; STATED, guarded below): no
projection to run as a match (`projIn` finds none), then the type part (`placeTyPart`, at the wanted flag), then
`readPlace` at the same fuel; `readPlace 0` is out of fuel. -/
def PlaceInvD : Prop :=
  ∀ (m : Nat) (typed : Bool) (p : Place) (hint : Option Value) {given : Option Value} (st st' : MState) (bh : Nat)
    (v : Value) (T? : Option Value),
    p.Direct → Runs (Ochr.evalCore (m + 1) typed (.place p) hint given) st bh (v, T?) st' →
    ∃ (n : Nat) (st₁ : MState) (b₁ b₂ : Nat), m = n + 1 ∧
      Runs (placeTyPart m typed st.wantHere p) st b₁ T? st₁ ∧ Runs (Ochr.readPlace m p) st₁ b₂ v st'

/-- **Where the place's type agreement is owed** (lead117; `OPEN.md` row 77): `AgreeOwed` (the guard of `OutG`: a checked
run, or a value that is not the token) at the checker's value of the place after its type part: the value a read of it
returns (the place step's consumer), or the content an access of it leaves there (the borrow step's consumer, which
reads nothing). A position of the unchecked suffix holding `⋆` gives neither. Since lead118 each disjunct is the
consumer's own guard, `AgreeOwed` (which sees through a borrow and a global loan, `tokThru`): the read value's, and the
borrow value's, which is its content's. It cannot be one `AgreeOwed K v` at one value: the type part runs before the read
or the access, so no value is in hand at its statement; the two disjuncts name the value each consumer later holds. -/
def PlaceOwed (K : RunCtx) (st₁ : MState) (p : Place) : Prop :=
  K.uc = none ∨
  (∃ (n' b : Nat) (v : Value) (st₂ : MState), Runs (Ochr.readPlace n' p) st₁ b v st₂ ∧ tokThru v = false) ∨
  (∃ (n' b : Nat) (stA : MState) (pos : Pos) (w : Value),
    Runs (do Ochr.accessPath n' p; Ochr.accessInside n' p) st₁ b () stA ∧ ckVarPos stA.env p.steps.1 = some pos ∧
    (valAt stA.env pos).follow p.steps.2 = some w ∧ tokThru w = false)

/-- **The place's type** (mixed; STATED): the checker's type part (a private computation: a field's type evaluates
the declaration's field types, a dependent one through the borrows of earlier fields, D117; [Repack] may make
unknowns) keeps the entry conditions under an extension, leaves the reference untouched, names only unknowns below the
counter, and its type, if any, is the reference's read's type (a typed run has one). It keeps the goal (the goal clause,
lead48, docs/31 D290; READ TRUE: the field types are evaluated on a private copy, which restores the goal, and [Repack]
checks, writing none, D288). RESTATED (lead52, docs/31 D300) at the class its one use reads, a place the table reads
as data (`hfl`): as first quantified (every place) it was FALSE at a named proof field of a proof the checker accepts
(`X (t : And(True, True)) : True := t.l`, made by hand; main's D153 keeps it): the checker's type part gives the field's
type `True`, while the reference reads a field of `•` as `•` at the ERROR type (`ProofFieldRead.readPlace_proofField`),
so `StrAgree True err` fails. Such a place is a proof, which the step for a direct read does not take (the erased
wrapper does). RESTATED (lead117, row 77's repair): the type clause is GUARDED by `PlaceOwed` (below): as lead115 stated
it, it was FALSE at an unchecked run reading a binding of the unchecked suffix that holds `⋆` at a data reading (the
relation's skeleton erases that binding's type, so the reference may store `err` or a true proposition there). -/
def PlaceTypeG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st st₁ : MState) (s : SState) (p : Place)
    (n bh : Nat) (typed want : Bool) (T? : Option Value),
    -- lead94 (RULING-94-2 (2)): the induction hypothesis below the type part's fuel (its field types are private runs
    -- of the evaluator: `fieldTypes`, `depFieldType`)
    IH K φ n →
    K.D.flags (scopeOf s) (.place p) = (false, false) →
    ModeR st → 0 < st.env.size → Pre K ρ st → Rel K ρ φ π st s → Strict.SGood K.dm K.Γ φ s →
    Runs (placeTyPart n typed want p) st bh T? st₁ →
    (typed = true → T?.isSome) ∧
    ∃ (ρ₁ : Assignment) (Δ₁ : Nat → TyS) (π₁ : Nat → Nat),
      Ext K ρ π st st₁ ρ₁ Δ₁ π₁ ∧ Kept st st₁ ∧ st₁.typing = st.typing ∧ st₁.goal = st.goal ∧
      Pre { K with Δ := Δ₁ } ρ₁ st₁ ∧ Rel { K with Δ := Δ₁ } ρ₁ φ π₁ st₁ s ∧ HintBelow T? st₁.absTy.size ∧
      (∀ T, T? = some T → ∀ (c : Bool) (r : Res) (s' : SState), readPlace K φ p c s = some (r, s') →
        PlaceOwed K st₁ p → StrAgree { K with Δ := Δ₁ } ρ₁ T r.2) ∧
      -- R3 (lead80, docs/31 D412): every value the read of `p` then returns has the type part's kind (the invariant's
      -- clause (K) at the binding read, (WF1) below a borrow's root)
      (∀ (n' b : Nat) (v : Value) (st₂ : MState), Runs (Ochr.readPlace n' p) st₁ b v st₂ → v.KindOf T?) ∧
      -- the twelfth change (lead89): the type part's clause (a per-fact clause: its reading may refine)
      TempsMean K ρ φ π st st₁ ρ₁ Δ₁ π₁

/-- The type part has the uniform role (the third whole-checker fact at its callees). -/
theorem tkeeps_placeTyPart (n : Nat) (typed want : Bool) (p : Place) : Machine.TKeeps (placeTyPart n typed want p) :=
  fun s₀ F P => by
    unfold placeTyPart
    have h := Machine.machineTemps n
    tin_go h

/-- The reference's run of a place the table reads as decided data: its guarded read at the aligned copy decision. -/
theorem runT_place (K : RunCtx) (ρ : Assignment) (φ : Future) (tl : Bool) (hint : TyS) (p : Place) (s : SState)
    (hfl : K.D.flags (scopeOf s) (.place p) = (false, false)) :
    runT K ρ φ tl hint (.place p) s =
      SM.guarded (ContentOk K φ p) (readPlace K φ p (K.D.copy (K.D.placeDecl (scopeOf s) p))) s := by
  rw [runT]; show SM.erasedIf (K.D.flags (scopeOf s) _) _ s = _; rw [hfl]; rfl

/-- The type in flight is not read by the entry conditions (`Env.erase` forgets a temporary's stored type). -/
theorem kern_withTempT_none (st : MState) (v : Value) (T? : Option Value) :
    Kern (st.withTempT v none) (st.withTempT v T?) :=
  ⟨by rw [erase_withTempT, erase_withTempT], rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- `StrAgree` is the hint's meaning at the type: moved across an extension as `hintM_congrA` moves it. -/
theorem strAgree_congrA {K : RunCtx} {ρ ρ₁ : Assignment} {Δ₁ : Nat → TyS} {T : Value} {R : TyS} {n : Nat}
    (hb : HintBelow (some T) n) (hag : ∀ σ, σ < n → ρ₁ σ = ρ σ ∧ Δ₁ σ = K.Δ σ) (h : StrAgree K ρ T R) :
    StrAgree { K with Δ := Δ₁ } ρ₁ T R := by
  -- `StrAgree` reads `Value.tyS` (a type the checker holds is never D124's deferred hint, docs/31 D243)
  show (Value.tyS K.dm (codeMeaning { K with Δ := Δ₁ }) K.Γ ρ₁ T).m = R.m
  have e : Value.tyS K.dm (codeMeaning { K with Δ := Δ₁ }) K.Γ ρ₁ T = Value.tyS K.dm (codeMeaning K) K.Γ ρ T := by
    show TyS.plain (Value.mean K.dm (codeMeaning { K with Δ := Δ₁ }) K.Γ ρ₁ (fun _ => .err) (.plain TyM.err) T).asTy =
      TyS.plain (Value.mean K.dm (codeMeaning K) K.Γ ρ (fun _ => .err) (.plain TyM.err) T).asTy
    rw [meanV_eq_mean { K with Δ := Δ₁ } ρ₁, meanV_eq_mean K ρ,
      meanV_congrA K Δ₁ ρ ρ₁ _ T _ (fun σ hσ => by
        obtain ⟨a, d⟩ := hag σ (hb T rfl σ hσ)
        exact ⟨a.symm, d.symm⟩)]
  rw [e]; exact h

section
variable {K : RunCtx} {φ : Future}

/-- **The read of a direct place, at `evalCore`, in general** (typed or untyped, at every tail flag), from the five
facts `PlaceInvD` (checker), `PlaceTypeG` (mixed), `ReadInvD` (checker), `AccessG` (mixed), `ReadOutG` (mixed). -/
theorem place_coreT (hPI : PlaceInvD) (hPT : PlaceTypeG) (hRI : ReadInvD) (hBW : BorrowReadWhole) (hA : AccessG)
    (hROC : ReadOutC) (hRO : ReadOutG) (hRC : RepackC) (hRS : RepackSoundM) (hSR : SealedReadG)
    {ρ : Assignment} {m : Nat} {p : Place} (hdir : p.Direct) (hih : IH K φ (m + 1)) :
    CoreSimKT K ρ φ (m + 1) (.place p) (fun st => 0 < st.env.size) := by
  intro st st' typed hint v T? s π hue hne hty hm _ _ _ _ hp _ hr hS _ _ _ _ _ _ _ hfl hok hD _ _ bh h
  obtain ⟨n, st₁, b₁, b₂, rfl, hT, hR⟩ := hPI m typed p hint st st' bh v T? hdir h
  obtain ⟨hTs, ρ₁, Δ₁, π₁, he₁, hK₁, hty₁, hg₁, hp₁, hr₁, hb₁, hag₁, hkind₁, hTP⟩ :=
    hPT K ρ φ π st st₁ s p (n + 1) b₁ typed st.wantHere T? (fun m' hm' => hih m' (Nat.lt_succ_of_lt hm')) hfl hm hne hp
      hr hS hT
  have hx := runT_place K ρ φ st.curTail (hintM K ρ hint) p s hfl
  obtain ⟨ρ', Δ', π', r, s', he', hrd, hmean, hlab, hp', hr', hK', hty', hg', hTR⟩ :=
    readPlace_sim (K := { K with Δ := Δ₁ }) hRI hBW hA hROC hRO (hm.of_modeEq hK₁.mode) (by rw [hK₁.size]; exact hne) hp₁ hr₁ hS
      (fun m' hm' Δ' ρ' => hih m' (by omega) Δ' ρ')
      (fun e => by
        have := hok (by rw [← hty, ← hty₁]; exact e)
        rw [hx] at this; exact this)
      (fun e hco x s'' hx' => by
        have ht : typed = true := by rw [← hty, ← hty₁]; exact e
        subst ht
        obtain ⟨T, -, hold⟩ := hRC (n + 1) st.wantHere p st st₁ b₁ T? hm hT
        have haw : AccessWhole p st₁ v := accessWhole_of_read hRI hROC (hm.of_modeEq hK₁.mode) hp₁.inv hD hR
        exact hRS { K with Δ := Δ₁ } ρ₁ φ π₁ st₁ s p (n + 1) T v (hm.of_modeEq hK₁.mode)
          (by rw [hK₁.size]; exact hne) hp₁ hr₁ hS e hco hfl hold haw x s'' hx'
          (hSR { K with Δ := Δ₁ } ρ₁ φ π₁ st₁ s p v (hm.of_modeEq hK₁.mode) hp₁ hr₁ e haw x s'' hx'))
      hD hR
  refine ⟨⟨ρ', Δ', π', r, s', he₁.trans he', by rw [hx]; exact hrd, hmean, ?_, hlab,
    Pre.of_kern (kern_withTempT_none st' v T?) hp', Rel.of_kern (kern_withTempT_none st' v T?) hr',
    goal_kept hp (he₁.trans he') (hg'.trans hg₁),
    -- the twelfth change: the type part's clause, then the read's (the access's, the read leaving Ω's temporaries)
    hTP.trans' hTR⟩,
    hK₁.trans hK', hkind₁ _ _ _ _ hR⟩
  intro T hT' hao
  have hrd' := (SM.guarded_some hrd).2
  exact strAgree_congrA (K := { K with Δ := Δ₁ }) (n := st₁.absTy.size)
    (fun T' e => by cases e; exact hb₁ T hT') he'.agree
    (hag₁ T hT' _ r s' hrd' (hao.elim Or.inl fun e => Or.inr (Or.inl ⟨_, _, v, st', hR, e⟩)))

/-- **The step for a direct place read, typed or untyped, at every tail flag, where the table reads it as decided
data** (docs/31 D181, D182), with what the run keeps. ASSUMES 7 facts: `EvalInvDT`, `PlaceInvD`, `ReadInvD`,
`BorrowReadWhole` (checker; PROVED, `Machine.borrowReadWhole`), `PlaceTypeG`, `AccessG`, `ReadOutG` (each
part checker, part model). It uses no induction hypothesis (a read has no sub-run). -/
theorem stepPlace_direct (hET : EvalInvDT) (hPI : PlaceInvD) (hPT : PlaceTypeG) (hRI : ReadInvD)
    (hBW : BorrowReadWhole) (hA : AccessG) (hROC : ReadOutC) (hRO : ReadOutG) (hRC : RepackC) (hRS : RepackSoundM)
    (hSR : SealedReadG) :
    ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (p : Place), p.Direct →
      EvalSimK { K with Δ := Δ } ρ φ n (.place p)
        (fun st => 0 < st.env.size ∧ K.D.declOf (DecideScope.topReadings st) (.place p) ≠ .any ∧
          (K.D.declOf (DecideScope.topReadings st) (.place p)).isProof = false) := by
  intro n hih Δ ρ p hdir
  by_cases hn : n < 3
  · intro st st' typed hint v T? s π hue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ given _ bh h
    exact absurd h (Machine.evalLow n typed _ hint st st' bh _ hn (fun w e => by cases e))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 2 := ⟨n - 3, by omega⟩
  exact eval_of_coreKT (K := { K with Δ := Δ }) hET
    (fun a b hk ha => ⟨by rw [← ColumnC.size_of_erase hk.env]; exact ha.1,
      by rw [← ColumnC.topReadings_kern hk]; exact ha.2⟩)
    (fun w e => by cases e) (fun f as h e => by cases e) (fun st hst => hst.2)
    (fun st st' typed hint v T? s π hue hP => place_coreT (K := { K with Δ := Δ }) hPI hPT hRI hBW hA hROC hRO hRC hRS hSR hdir
      (fun m' hm' => hih m' (by omega)) st st' typed hint v T? s π hue hP.1)

end

end Ochr.Meaning.Steps.Form.Master

/-! ## Pins of the stated checker facts, on the checker's own state at a hole (`AccessAttack.st1`: `x ↦ (σa, loan_0)`,
`r ↦ borrow_0 σb`; `x` is variable 1) -/

namespace Ochr.Meaning.Steps.Form.PlacePins
open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form.Master
open Ochr.Meaning.Steps.AccessAttack (st1 pf)

/-- Two runs agree: both succeed with the same value and type (compared exactly) and the same Ω. -/
def sameOut (a b : Outcome (Value × Option Value)) : Bool :=
  match a, b with
  | .ok (v, T) st, .ok (v', T') st' =>
    Value.exact v v' && (match T, T' with | some X, some Y => Value.exact X Y | none, none => true | _, _ => false) &&
      allPos st.env == allPos st'.env && (allPos st.env).all fun q => Value.exact (valAt st.env q) (valAt st'.env q)
  | _, _ => false

/-- `PlaceInvD`'s decomposition, run: the type part at the wanted flag, then `readPlace`, at `evalCore`'s fuel less
one. -/
def viaParts (typed : Bool) (p : Place) : M (Value × Option Value) := do
  let T ← placeTyPart 99 typed (← get).wantHere p
  let v ← Ochr.readPlace 99 p
  pure (v, T)

def core (typed : Bool) (p : Place) : Outcome (Value × Option Value) :=
  (runMachine (Ochr.evalCore 100 typed (.place p) none) st1 100000).1
def parts (typed : Bool) (p : Place) : Outcome (Value × Option Value) := (runMachine (viaParts typed p) st1 100000).1

-- `PlaceInvD`: typed and untyped, a copied field, the moved pair (its borrow ended first), the lent field
#guard sameOut (core true (pf 0 (.var 1))) (parts true (pf 0 (.var 1)))
#guard sameOut (core false (pf 0 (.var 1))) (parts false (pf 0 (.var 1)))
#guard sameOut (core true (.var 1)) (parts true (.var 1))
#guard sameOut (core false (.var 1)) (parts false (.var 1))
#guard sameOut (core true (pf 1 (.var 1))) (parts true (pf 1 (.var 1)))
-- control: the parts with the other flag give another type (typed `Nat`; untyped, not wanted, none)
#guard !sameOut (core true (pf 0 (.var 1))) (parts false (pf 0 (.var 1)))

/-- The state after `readPlace` of `p`, if it succeeds, with the value. -/
def readOut (p : Place) : Option (Value × MState) :=
  match (runMachine (Ochr.readPlace 100 p) st1 100000).1 with
  | .ok v st' => some (v, st')
  | _ => none

-- `ReadInvD`: reading the pair `x` ends `0` (the access) and moves `x` out (a pair is not a copy type)
#guard match readOut (.var 1) with
  | some (_, st') => !liveLoan st'.env 0 && Value.exact (valAt st'.env (.bind 1 3)) .bot
  | none => false
-- reading `x.0` copies (a number): `x` keeps its first field and `0` stays live (control: `x` is not `⊥`)
#guard match readOut (pf 0 (.var 1)) with
  | some (_, st') => liveLoan st'.env 0 && !Value.exact (valAt st'.env (.bind 1 3)) .bot
  | none => false

/-- The typing flags of the evaluations entered at call depth above 0 (`Config.recordDeep`), from `st1` at depth 1:
`S(x.0)`'s own entry, then its argument's, which `evalCore` of `S` runs at the state `eval` handed it. -/
def deepTyping (typed : Bool) : List Bool :=
  let st : MState := { st1 with depth := 1, cfg := { st1.cfg with recordDeep := true } }
  (runMachine (Ochr.eval 100 typed (.succ (.place (pf 0 (.var 1)))) none) st 100000).2.2.toList.filterMap fun
    | .deep false _ s => some s.typing | _ => none

-- `EvalInvDT`: the argument's evaluation is entered with the typing flag of the run around it
#guard (deepTyping true).getLast? == some true
#guard (deepTyping false).getLast? == some false
#guard (deepTyping true).length == 2

end Ochr.Meaning.Steps.Form.PlacePins
