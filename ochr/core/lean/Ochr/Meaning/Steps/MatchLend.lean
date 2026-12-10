import Ochr.Meaning.Steps.MasterMatch
import Ochr.Meaning.Steps.FrameMatch
import Ochr.Meaning.Steps.Machine.MatchSevInv

/-!
# A borrow-typed match's static ends, stated (lead75; docs/31 D388)

`StepMatchNat` at a known constructor, not at the end of a body, where the match's declared type is a borrow:
`joinEnds` (Machine.lean, rule 2) runs, after `blockEntry`,
1. the MARKING (`markReserved`): a label `g` is reserved (`freshLoan`) and the places lent by the borrow variables
   the block would take by move are marked for it (`lendEnv (.mark j g)`);
2. the arm and the join's drops (`joinDrop`), the reserved label untouched;
3. the LENDING (`lendResult`): with the arm's result `borrow k` held as a temporary, the places the block would take
   by `&` are lent to `k`, and `g`'s marks are handed to `k` (`lendEnv (.ended g [k])`).

The reference: `matchEntry` takes the snapshot (`entrySnapshot`, the by-move borrows' sites as fills) after its entry,
and after its join `entryLend` lends the result's label the `&`-captures' fills and the snapshot, absorbing the label's
own loans beneath them (the model's tenth named change, D386).

Here: the three facts the borrow-typed step needs beyond the non-borrow one's (`JoinMarkG`, `ReservedKeptG`,
`JoinLendG`), stated; and `JoinLendG`'s MODEL HALF, PROVED: the reference's lending changes only the result label's
table (`entryLend_eq`, `entryLend_dead`), keeps goodness (`sgood_entryLend`), keeps the relation exactly when the
sites clause holds at the new table (`rel_entryLend`), and the new table is the old one's unabsorbed sites, the
`&`-captures' fills and the snapshot (`mem_entryLend_lent`). The instances at `W1`: `Regress/JoinFacts.lean`.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

-- `markReserved` and `lendResult` (the marking and the lending, as the checker writes them): `Steps/JoinSegs.lean`
-- (lead91), where `joinEnds`' inversion exposes them.

/-- A label RESERVED and not issued: below the counter, and no borrow or loan of it anywhere (only marks). -/
def Reserved (g : Nat) (st : MState) : Prop := g < st.nextLoan ∧ ¬ st.Occurs g

/-- The reserved label's sites in the checker's environment (its marks, each a fill) are the reference's snapshot. -/
def MarksAre (g : Nat) (snap : List Site) (env : Env) : Prop := ∀ x, x ∈ snap ↔ x ∈ Env.sitesOf env g

/-- **The marking before the arm** (mixed, NEW, lead75; the first half of the prose `JoinLendG`): from the state after
the entry (related to the reference's after `matchEntry`'s access, `sE`), the checker's marking keeps `Pre` and the
relation to the SAME reference state (no clause reads a reserved label, D386), and the reserved label's marks are the
snapshot the reference takes at `sE`. The captures are the table's (`bc`, `Decisions.blockCaps`; `MatchEntryG` concludes
the alignment, lead91).
lead90 (D434) gave it the twelfth change's clause in CHECKER form (`TempsSame`); lead91 SPLIT it off: the checker half is
`QuietMarkReservedG` (below; the marking as the checker writes it, the other lane's), the step derives the clause from it.
Row: none at the marking itself (the state between the entry and the marking is not recorded); KO16 and TM05 across the
match. -/
def JoinMarkG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (stE stM : MState) (sE : SState)
    (bc : List Place × List (Place × Nat)) (caps : Array (Place × Nat)) (m b g : Nat),
    0 < stE.env.size → Pre K ρ stE → Rel K ρ φ π stE sE → Strict.SGood K.dm K.Γ φ sE → caps.toList = bc.2 →
    Runs (markReserved m caps) stE b g stM →
    Pre K ρ stM ∧ Rel K ρ φ π stM sE ∧ Kept stE stM ∧ Reserved g stM ∧ MarksAre g (entrySnapshot bc sE) stM.env

/-- **The reserved label is untouched by the arm and the drops** (a fact about the checker alone, NEW, lead75; READ
TRUE: only `joinEnds` and a call's static ends hand on marks, each its own label, issued later): `joinDrop` running an
arm keeps the label reserved and its marks where they were. -/
-- lead79 (RULING-79-B1 item 3; docs/31 D406): gains the hypothesis its consumer holds at the arm (`EvalClean.vals`:
-- the arm's text embeds no label), without which a hand-built arm embedding a loan of `g` makes `g` occur.
-- lead91: the join's fuel `m` and the arm's `n` apart (`joinEnds (k + 1)` runs `joinDrop k` around `eval (k + 1)`); as
-- stated (one fuel) no run of the checker met it.
def ReservedKeptG : Prop :=
  ∀ (Γ : List IndDecl) (m n b g : Nat) (t a : Term) (typed tl w : Bool) (e : Option Value) (stM st₂ : MState)
    (r : Value × Option Value),
    a.valsOk (EmbOk Γ) → Reserved g stM →
    Runs (Ochr.joinDrop m t (do Ochr.demand w; modify fun s => { s with tailNext := tl }; Ochr.eval n typed a e))
      stM b r st₂ →
    Reserved g st₂ ∧ ∀ x, x ∈ Env.sitesOf st₂.env g ↔ x ∈ Env.sitesOf stM.env g

/-- **The lending after the join** (mixed, NEW, lead75; the second half of the prose `JoinLendG`, in the form the
repaired model makes true): from the state after the drops, the result `v` in flight and related to the reference's
`r`, the reserved label's marks being the snapshot, the checker's lending (the `&`-captures to `k`, then `g`'s marks
handed to `k`) returns `v` and keeps `Pre`, and the relation holds to the reference's `entryLend` at the result's
label, under the same renaming (the lending makes no unknown and issues no label). FALSE under the old lend at `W1`
(`Regress/JoinSites.not_rel_E`); its model half is PROVED below. 
lead90 (D434) gave it the twelfth change's clause in CHECKER form (`TempsSame`); lead91 SPLIT it off: the checker half
is `QuietLendResultG` (below). lead91: the type agreement as `JoinDropG` concludes it (where owed, `AgreeOwed`); as stated
(unconditional) the drops' conclusion did not meet it. Row KO16 (report, the drops then the lend). -/
def JoinLendG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st₂ st₃ : MState) (s₂ : SState)
    (bc : List Place × List (Place × Nat)) (snap : List Site) (caps : Array (Place × Nat))
    (v : Value) (T? : Option Value) (r : Res) (out : Value × Option Value) (m b g : Nat),
    caps.toList = bc.2 →
    Pre K ρ (st₂.withTempT v T?) → Rel K ρ φ π (st₂.withTempT v T?) s₂ → Strict.SGood K.dm K.Γ φ s₂ →
    meanV K ρ (fun l => φ (π l)) r.2 v = r.1 → (∀ T, T? = some T → AgreeOwed K v → StrAgree K ρ T r.2) →
    r.2.label = (Value.heldLabel v).map π →
    Reserved g st₂ → MarksAre g snap st₂.env →
    Runs (lendResult m g caps v T?) st₂ b out st₃ →
    out = (v, T?) ∧ Kept st₂ st₃ ∧
      Pre K ρ (st₃.withTempT v T?) ∧ Rel K ρ φ π (st₃.withTempT v T?) (entryLend bc snap r.2.label s₂)

/-! ## The two segments as the checker writes them: checker facts (lead91; the other lane's)

`Machine.runs_joinEnds_inv` exposes the lending path's run at its segment boundaries, each segment a definition whose
body is `joinEnds`' own lines (`markReserved`, `lendResult`; equal to them by the monad laws). The facts below are about
exactly those terms. -/

/-- **The marking is quiet** (CHECKER, NEW, lead91; the other lane's, by its quiet walk: `freshLoan`, the loop's
`content?` reads, `lendEnv (.mark j g)` (`QuietLendMarkG`)): the waiting temporaries kept or ended at the whole profile.
No rename, so no premise. -/
def QuietMarkReservedG : Prop := ∀ nf caps, KeptOrEnded (markReserved nf caps) Machine.prof

/-- **The lending is quiet** (CHECKER, NEW, lead91; the other lane's: the result pushed and popped above the floor;
`setPlace` at the `&`-captures' places, binding positions; `lendEnv (.ended g [k])` or `(.ended g [])`,
`QuietLendEndedG`). No rename (no `.into`). -/
def QuietLendResultG : Prop := ∀ nf g caps v T, KeptOrEnded (lendResult nf g caps v T) Machine.prof

/-- **The marking keeps the arm's entry conditions** (CHECKER, NEW, lead91; as `EntryKeepsG` for `blockEntry`): the tail
flags, the table of unknowns' types and the goal as they were (`freshLoan` writes the counter; `lendEnv` maps Ω's values
only, `mapState … false`; `lendV` reads nothing and writes nothing), and a clean state stays clean. -/
def MarkKeepsG : Prop :=
  ∀ (m : Nat) (caps : Array (Place × Nat)) (st st' : MState) (b g : Nat), Runs (markReserved m caps) st b g st' →
    st'.tailDecl = st.tailDecl ∧ st'.tailNext = st.tailNext ∧ st'.absTy = st.absTy ∧ st'.goal = st.goal ∧
      (StClean st → StClean st')

/-- **The lending keeps the goal and the table of unknowns' types** (CHECKER, NEW, lead91): `pushTemp`, `setPlace`,
`lendEnv` (Ω's values only) and `popTemp` write neither. -/
def LendKeepsG : Prop :=
  ∀ (m g : Nat) (caps : Array (Place × Nat)) (v : Value) (T : Option Value) (st st' : MState) (b : Nat)
    (out : Value × Option Value), Runs (lendResult m g caps v T) st b out st' →
    st'.goal = st.goal ∧ st'.absTy = st.absTy

/-! ## `JoinLendG`'s model half (PROVED) -/

section
variable {K : RunCtx} {ρ : Assignment} {φ : Future}

/-- The reference's lending keeps goodness. -/
theorem sgood_entryLend {s : SState} (hs : Strict.SGood K.dm K.Γ φ s) (bc : List Place × List (Place × Nat))
    (snap : List Site) (lab : Option Nat) : Strict.SGood K.dm K.Γ φ (entryLend bc snap lab s) := by
  cases lab with
  | none => exact hs
  | some k =>
    by_cases hk : s.Live k
    · rw [FrameEnd.entryLend_eq bc snap k s hk]; exact Strict.sgood_setLent hs _ _
    · rw [FrameEnd.entryLend_dead bc snap k s hk]; exact hs

/-- Changing only the reference's lent table keeps the relation exactly when the sites clause holds at the new
table: no other clause reads it. -/
theorem rel_setLent {π : Nat → Nat} {st : MState} {s : SState} (hr : Rel K ρ φ π st s) (k : Nat) (L : List Site)
    (hsites : ∀ l, liveLoan st.env l = true → ∀ x, x ∈ (s.setLent k L).lent (π l) ↔ x ∈ Env.sitesOf st.env l) :
    Rel K ρ φ π st (s.setLent k L) :=
  { hr with sites := hsites }

/-- **The reference's lending keeps the relation exactly when the sites clause holds at its new table.** -/
theorem rel_entryLend {π : Nat → Nat} {st : MState} {s : SState} (hr : Rel K ρ φ π st s)
    (bc : List Place × List (Place × Nat)) (snap : List Site) (lab : Option Nat)
    (hsites : ∀ l, liveLoan st.env l = true → ∀ x,
      x ∈ (entryLend bc snap lab s).lent (π l) ↔ x ∈ Env.sitesOf st.env l) :
    Rel K ρ φ π st (entryLend bc snap lab s) := by
  cases lab with
  | none => exact hr
  | some k =>
    by_cases hk : s.Live k
    · rw [FrameEnd.entryLend_eq bc snap k s hk] at hsites ⊢; exact rel_setLent hr k _ hsites
    · rw [FrameEnd.entryLend_dead bc snap k s hk]; exact hr

end

/-- **The new table**: at the result's label (live), the old sites not absorbed by an added one, the `&`-captures'
fills, and the snapshot; every other label's table unchanged. -/
theorem mem_entryLend_lent (bc : List Place × List (Place × Nat)) (snap : List Site) (k : Nat) (s : SState)
    (hk : s.Live k) (l : Nat) (x : Site) :
    x ∈ (entryLend bc snap (some k) s).lent l ↔
      if l = k then (x ∈ s.lent k ∧ absorbedBy (FrameEnd.capSites bc.2 s ++ snap) x = false) ∨
        x ∈ FrameEnd.capSites bc.2 s ∨ x ∈ snap
      else x ∈ s.lent l := by
  rw [FrameEnd.entryLend_eq bc snap k s hk]
  simp only [SState.setLent]
  by_cases e : l = k
  · subst e; simp [List.mem_append, List.mem_filter, or_assoc]
  · simp [e]

/-! ## The step at a known constructor, not at a body's end: the derivation's STATEMENT (not yet a theorem)

`MatchKnownDerivation` is the decomposition as a statement: the six named facts and the induction hypothesis (the
seventh, `StaticJoinStableG`, the seam between `JoinDropG`'s after-arm list and the checker's entry-time one, was FALSE
as a list and is DELETED: `JoinDropG` now drops the entry-time list; lead79, RULING-79-SJS, docs/31 D402) give `EvalAt` at every run of a match on a number whose scrutinee is a known
constructor after its access, not at a body's end, that the table does not read as a proof. It is NOT PROVED. What its
proof needs beyond the facts is derivation work, not further facts:
(i) the checker's run unfolded at its seams (`eval` → `evalMatch`, no [Proj] step, the typed type test, the content
`Z`/`S _`, `joinEnds` with `tail = false`: `blockEntry`, the declared type's reading, `markReserved`, `joinDrop` (the
arm, the drops), `lendResult`; at a non-borrow type `joinDrop` alone): a fact about the checker alone, by unfolding;
(ii) the reference's `runT` at `.matchNat` unfolded the same way (the model alone; `Regress/JoinSites.run_sR0` is it at one
state); (iii) the induction hypothesis's entry conditions at the arm (`UcEntry`, `RecTie`, `tailDecl`, the clean
conditions at the arm, `DecTab` at the arm's end, which the run gives only at the match's end); (iv) composing the
stages' extensions and `Kept` into `OutL`. NOT COVERED by the statement (other parts of `StepMatchNat`): an unknown
scrutinee (closes off as a stuck block; decision (b)), a match at a body's end (`TStepMatchNat`), a match the table
reads as a proof (erased), a scrutinee with a field step ([Proj], D81: rewritten to a data match). -/

/-- `EvalAt` at the runs a condition on the start state admits (the same hypotheses and conclusion). -/
def EvalAtWhen (Q : MState → Prop) (K : RunCtx) (ρ : Assignment) (φ : Future) (n : Nat) (t : Term) : Prop :=
  ∀ (st st' : MState) (typed : Bool) (hint : Option Value) (v : Value) (T? : Option Value) (s : SState)
    (π : Nat → Nat), Q st →
    UcEntry K typed st → ModeR st → (typed = true → st.tailNext = false) → 0 < st.env.size →
    (st.tailDecl = none ∨ st.tailDecl = some (K.D.declOf (DecideScope.topReadings st) t)) →
    Pre K ρ st → RecTie K ρ st → Rel K ρ φ π st s → Strict.SGood K.dm K.Γ φ s →
    t.valsOk (Strict.ValsPS K ρ φ) → t.absBelow st.absTy.size → t.EmbTyped K ρ st → HintBelow hint st.absTy.size → EvalClean K.Γ st t hint →
    t.hasHolePrim = false →
    ((typed = false ∨ t.bareProof = true) → (runT K ρ φ st.tailNext (hintM K ρ hint) t s).isSome) →
    DecTab K.D st' →
    ∀ (given : Option Value), OptTyClean st.absTy.size given →
    ∀ bh, Runs (Ochr.eval n typed t hint given) st bh (v, T?) st' →
    OutL K ρ φ π st st' s (runT K ρ φ st.tailNext (hintM K ρ hint) t) v T? t ∧ Kept st st'

/-- The runs `MatchKnownDerivation` covers: not at a body's end, a direct scrutinee, the table not reading the match
as a proof, and the scrutinee's content after its access a constructor. -/
def KnownNonTail (K : RunCtx) (p : Place) (z u : Term) (st : MState) : Prop :=
  st.tailNext = false ∧ p.Direct ∧ (K.D.flags (DecideScope.topReadings st) (.matchNat p z u)).2 = false ∧
  ∀ m bA stA, Runs (do Ochr.natScrutinee m p; Ochr.accessPath m p; Ochr.accessNeutralHead m p) st bA () stA →
    ckContent stA.env p = some .zero ∨ ∃ w, ckContent stA.env p = some (.succ w)

/-- **The decomposition, STATED (not proved)**: from the six named facts, the induction hypothesis gives
`EvalAt` at every run of a match on a known constructor not at a body's end. -/
def MatchKnownDerivation : Prop :=
  MatchTagG → MatchEntryG → JoinMarkG → ReservedKeptG → JoinDropG → JoinLendG →
    ∀ (K : RunCtx) (φ : Future) (n : Nat), IH K φ n → ∀ Δ ρ p z u,
      EvalAtWhen (KnownNonTail { K with Δ := Δ } p z u) { K with Δ := Δ } ρ φ n (.matchNat p z u)

end Ochr.Meaning.Steps.Form.Master
