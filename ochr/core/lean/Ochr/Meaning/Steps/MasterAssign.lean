import Ochr.Meaning.Steps.MasterBorrow
import Ochr.Meaning.Steps.Machine.Temps.Quiet.Discharge
import Ochr.Meaning.Steps.ColumnWrite
import Ochr.Meaning.Steps.Machine.EvalInvT
import Ochr.Meaning.Steps.MasterLeaf

/-!
# The master induction's write through a place `p := u`, decomposed (lead84, 2026-12-08)

`evalCore`'s `.assign p u` clause, at a direct place (no positional projection), cut at the seams its code has
(measured on the whole check: `lake exe sweep --evalat --private`, rows WA00 to WA08; the seams re-run from the entry and
from the value's recorded run reproduce every covered direct write, WA01):
1. the prefix (`asgPrefix`): `lentProofAssign` where typed (a proof field of a dependent constructor assigned while part
   of its value is lent: the whole write on a private copy, its own branch), the hint (`placeType?` where `u` is a
   constructor or an embedded value and the run reads it), `Tp0` (typed), the strong update's decision and `storable`,
   `Td0`: QUIET (`Quiet`: the kernel but the counters, which grow, and the new unknowns' types; at 1 of 1,646 writes the
   loan counter moves, WA07b);
2. the value's run, `eval u` at the hint: the induction hypothesis;
3. the push, then the check (`asgCheck`: `lentLeafCheck`, else `expectTy`; typed, not a storable strong update): QUIET
   (at 7 of 1,646 writes it makes unknowns: `lentLeafCheck`'s copy at a lent leaf, a conversion; WA07b);
4. `assignPlace`: the OWNED access (`accessPath; accessInside … true`), the old content's tests, the old borrow's end at a
   root or the live-loan test, the POP (the value waited in flight unchanged, WA05), `setPlace`;
5. D112's invalidation, `openWrite` (`openWriteFoldG`, PROVED; `OpenStepG` against the reference's `invalidate`).

The reference (`runT`'s `.assign` clause, `ColumnWrite.runT_assign`): the right-hand side at the place's content type (a
constructor or an embedded value) or none, its label only at a root, the value a member of the place's type at the write
(`placeTy`, after the right-hand side) with a label's held type that type, the guarded `assignAt` (its access, the old
borrow's end at a root, `setContent`, the label's hold at a root), `invalidate`, `InvalidateOk ∧ lentOk`.

The bundle, one fact per seam: `AssignInvD` (CHECKER: the inversion), `AssignHintG` (MIXED: the hint the value runs at),
`AssignMemG` (MIXED: the strict test of the value against the place's type), `AssignWriteG` (MIXED: the write against the
strict `assignAt`), `OpenStepG` (reused as it stands) with `openWriteFoldG` (PROVED), `AssignLentOkG` (MIXED: the
reference's `lentOk` after a write).

THE VALUE IN FLIGHT. The value waits as a temporary across the check, the access and the old borrow's end, all inside one
checker function call each (no sub-run of `eval` between the push and the pop): the relation and the invariant are about
the whole state, temporaries included, so the facts at those seams carry it (the access ends no borrow a value in flight
holds, D106; WA05); its meaning crosses their extensions by `meanV_of_ext` under the invariant's bounds. The shortcut
of the constructor's fields (the question of values waiting across later SUB-RUNS, docs/31 D421) is not met here.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-- **`evalCore`'s `.assign` clause up to the value's run** (the checker's own lines): `lentProofAssign` where typed
(`some r`: that branch did the whole write), the hint, `Tp0`, the strong update's decision, `storable`, `Td0`. -/
def asgPrefix (n : Nat) (typed : Bool) (p : Place) (u : Term) :
    M (Option (Value × Option Value) × Option Value × Option Value × Bool × Bool × Option Value) := do
  if typed then
    if let some r ← Ochr.lentProofAssign n p u then return (some r, none, none, false, false, none)
  let hint ← if (u matches .ctor .. | .val _) && (typed || (← Ochr.readsHint n false false u)) then
      Ochr.placeType? n p
    else pure none
  let Tp0 ← if typed then Ochr.placeType? n p else pure none
  let strong ← if typed then Ochr.strongUpdate p else pure false
  let storable ← if strong then pure (strongStorable (← withLive true (Ochr.declOf n false [] [] u))) else pure false
  let Td0 ← if strong && !storable then some <$> Ochr.fieldDeclType n p else pure none
  pure (none, hint, Tp0, strong, storable, Td0)

/-- **The write's check after the push** (the checker's own lines): typed and not a storable strong update,
`lentLeafCheck` (D112: a leaf at a lent index, on a private copy), else `expectTy` against `Td0`, `Tp0` or the place's
type. -/
def asgCheck (n : Nat) (typed strong storable : Bool) (p : Place) (Tv Tp0 Td0 : Option Value) : M Unit := do
  if typed && !(strong && storable) then
    unless ← Ochr.lentLeafCheck n p Tv do
      Ochr.expectTy n "the assigned value" Tv (← match Td0, Tp0 with
        | some T, _ | none, some T => pure T
        | none, none => Ochr.placeType n p)

/-- The hint the reference hands the right-hand side: the place's content type at a constructor or an embedded value. -/
noncomputable def asgHintM (K : RunCtx) (φ : Future) (p : Place) (u : Term) (s : SState) : TyS :=
  if u.assignHinted then (match contentOf K φ p s with
    | some ((_, T, _, _), _) => T
    | none => .plain .err) else .plain .err

/-- **`evalCore` of a write through a direct place, inverted** (a fact about the checker alone; STATED, to prove by
unfolding; rows WA01, WA05, WA07, WA09): no projection to run as a match; the value `()` at `Unit`; either the
`lentProofAssign` branch (typed: a proof field assigned while part of its value is lent), or the prefix QUIET (`Quiet`:
the kernel but the counters and the new unknowns' types), the value's run at the prefix's hint, the push, the check QUIET,
`assignPlace` from there, `openWrite`, the end state. As first written the two stretches kept the KERNEL (`Kern`): false
at 8 of the whole check's 1,646 covered writes (the check makes unknowns at 7, the prefix a loan at 1; WA07b), restated
the same day. From a state whose labels are below the counter (`Inv`'s (WF6), as `BorrowInvD`). -/
def AssignInvD : Prop :=
  ∀ (m : Nat) (typed : Bool) (p : Place) (u : Term) (hint : Option Value) {given : Option Value} (st st' : MState)
    (bh : Nat) (v : Value) (T? : Option Value),
    p.Direct → (∀ l, st.Occurs l → l < st.nextLoan) →
    Runs (Ochr.evalCore (m + 1) typed (.assign p u) hint given) st bh (v, T?) st' →
    v = .unit ∧ T? = some .tUnit ∧
    ((typed = true ∧ ∃ b r st₀, Runs (asgPrefix m typed p u) st b (some r, none, none, false, false, none) st₀) ∨
     ∃ (n : Nat) (st₀ st₁ stK stT : MState) (hu Tp0 Td0 : Option Value) (strong storable : Bool) (v₀ : Value)
       (T₀ : Option Value) (b₀ b₁ b₂ b₃ b₄ : Nat),
      m = n + 1 ∧ Runs (asgPrefix m typed p u) st b₀ (none, hu, Tp0, strong, storable, Td0) st₀ ∧
      Quiet st st₀ ∧ ModeEq st st₀ ∧ st₀.tailNext = st.tailNext ∧ st₀.tailDecl = st.tailDecl ∧
      st₀.typing = st.typing ∧ st₀.curTail = st.curTail ∧
      Runs (Ochr.eval m typed u hu) st₀ b₁ (v₀, T₀) st₁ ∧
      Runs (asgCheck m typed strong storable p T₀ Tp0 Td0) (st₁.withTempT v₀ T₀) b₂ () stK ∧
      st₁.typing = st.typing ∧ Quiet (st₁.withTempT v₀ T₀) stK ∧ KeepsInv (st₁.withTempT v₀ T₀) stK ∧
      ModeEq (st₁.withTempT v₀ T₀) stK ∧ stK.typing = st.typing ∧
      Runs (Ochr.assignPlace m p) stK b₃ () stT ∧
      Runs (Ochr.openWrite m p) stT b₄ () st' ∧ TablesGrow st₁ st' ∧ TablesGrow stT st')

/-- **The prefix, and the hint the value runs at** (mixed; STATED; rows HT01, WA07 and, at the value's run, the per-run
entry rows (Inv, clean, E11, E14) for its checker side): the prefix (a quiet private computation: `Quiet`, WA07) leaves
the value's run its entry conditions (the invariant and the assignment, a clean state, the term's unknowns typed, the
hint below the counter and clean); and where the checker's prefix hands `u` the hint `hu`, the reference's run of `u` at the checker's hint (`hintM`, the induction hypothesis's) and at the
reference's own (`asgHintM`: the place's content type at a constructor or an embedded value, else none) give the same
value, label and state wherever the first succeeds, and in an untyped run the first succeeds where the second does (the
step's entry condition is the second's); and the hint names unknowns below the counter and is clean (the induction
hypothesis's entry conditions). Leans on (not in its hypotheses): the checker's `placeType?` means the type the reference's
read gives the content (`PlaceTypeG`'s agreement, here also at a place whose content is moved out, where the reference's
read fails and `contentOf` does not). RESTATED (lead85, the general statement's eleventh change, docs/31 D427): the
untyped clause is asked everywhere but at the OPEN case (an untyped run handed no hint at a form the reference hints,
`Term.hintOpen`), which the induction hypothesis's open case covers at the reference's own hint; as narrowed by
RULING-84-3 it excluded instead every right-hand side whose tail reads the hint (`AssignHintUC`, now DELETED).
RESTATED (lead145, 19 December; `OPEN.md` row 167, lead144's attack, the orchestrator's ruling): the untyped clause is
asked only where the checker's own run of `u` at its hint `hu` succeeds (the run the step is about, `AssignInvD`'s).
STILL UNSETTLED: lead144's state survives the premise unless the table erases the term: the checker's untyped bare
constructor with no hint SUCCEEDS (`evalCtor`'s untyped tail records the parameters it solved, none, and returns `⋆`
at a `Prop`-sorted declaration), while the reference's run at the checker's hint (`err`) fails its strict test; so the
clause rests on the table erasing a bare constructor of a `Prop`-sorted declaration (`K.D.flags (scopeOf s) u`), which
no premise ties (no `DecTab` here). RESTATED (lead170, 23 December; the orchestrator's ruling (2)): the untyped clause's
run of `u` carries the table's tie at its end, `DecTab K.D st₁` (the checker's tables only grow, so this is the tie at
`st₀` too, `DecTab.back`, given the run's growth); its consumer `assign_coreTQ` holds it (`hDb₁`). Whether the checker's
own procedure erases a bare constructor of a `Prop`-sorted declaration is then a question about the checker; a full attack
of the restated fact is owed. -/
def AssignHintG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (n : Nat) (typed : Bool) (p : Place) (u : Term)
    (st st₀ : MState) (s : SState) (b : Nat) (hu Tp0 Td0 : Option Value) (strong storable : Bool),
    p.Direct → ModeR st → 0 < st.env.size → Pre K ρ st → Rel K ρ φ π st s → Strict.SGood K.dm K.Γ φ s →
    StClean st → u.absBelow st.absTy.size → u.EmbTyped K ρ st →
    st.typing = typed → Runs (asgPrefix n typed p u) st b (none, hu, Tp0, strong, storable, Td0) st₀ → Quiet st st₀ →
    Pre K ρ st₀ ∧ StClean st₀ ∧ u.EmbTyped K ρ st₀ ∧
    HintBelow hu st₀.absTy.size ∧ OptTyClean st₀.absTy.size hu ∧
    (typed = false → ¬ (hu = none ∧ u.hintOpen K.Γ = true) →
      -- lead145 (row 167, the orchestrator's ruling on lead144's attack): asked only where the checker's own run of `u`
      -- at its hint succeeds (`AssignInvD`'s run, which the consumer holds); lead170 (the orchestrator's ruling (2), 23
      -- December): with the table tied to the checker's state at that run's END (`DecTab`, as every sub-run's statement
      -- takes it; the consumer holds it: `assign_coreTQ`'s `hDb₁`, from the step's own end by `DecTab.back`)
      (∃ (b' : Nat) (vT : Value × Option Value) (st₁ : MState), Runs (Ochr.eval n typed u hu) st₀ b' vT st₁ ∧
        DecTab K.D st₁) →
      (runT K ρ φ false (asgHintM K φ p u s) u s).isSome → (runT K ρ φ false (hintM K ρ hu) u s).isSome) ∧
    ∀ (r : Res) (s₁ : SState), runT K ρ φ false (hintM K ρ hu) u s = some (r, s₁) →
      ∃ r' : Res, runT K ρ φ false (asgHintM K φ p u s) u s = some (r', s₁) ∧ r'.1 = r.1 ∧ r'.2.label = r.2.label

/-- **The strict test of the value against the place's type** (mixed; STATED; typed runs: in an untyped one it is the
reference's success, the entry condition; row MW01 for its checker side): after the value's run (the induction
hypothesis's conclusion at the run of `u` at the checker's hint) and the checker's check after the push, the reference's
tests pass: a label only at a root, and, where the write succeeds, the value GOOD at the place's type AFTER the write
(`placeTy` at the written state, docs/31 D425, RULING-84-1): a member, or, where that type means the error type, a value
with no data (RESTATED by lead140, 19 December: the reference's test is the read's `ReadGood`; as stated before, bare
membership, it was FALSE at lead137's binding at `Eq(Nat, (), ())` assigned `⋆`); a label's held type that type. Leans on (not in its
hypotheses): conversion is sound (`T₀` means the result's type, the check's type means the place's type before the write,
which at a root, through `*` (`Strict.placeTy_assignAt_rootDeref`) and at a leaf (`readTy_of_not_dat`) is its type after
it); a strong update of a dependent TREE field (D64, D110: nothing checked) writes a whole constructor value, which the
model reads by its own type after the write (`mem_readTy_tree'`: the declarations a data code names are the context's,
found by their names; no uniqueness of names is needed); a
leaf at a lent index (D112, `lentLeafCheck`) is checked on a private copy where the lent parts are unknowns of their types,
which the typed futures range over; a typed borrow is written only at a root (a field's declared type and `*r`'s are never
borrow types, D48). -/
def AssignMemG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (n : Nat) (p : Place) (u : Term)
    (st st₀ st₁ stK : MState) (s s₁ : SState) (b₀ b₁ b₂ : Nat) (hu Tp0 Td0 : Option Value) (strong storable : Bool)
    (v₀ : Value) (T₀ : Option Value) (r : Res) (ρ₁ : Assignment) (Δ₁ : Nat → TyS) (π₁ : Nat → Nat),
    -- lead153 (row 168, lead152's attack): a type-checking run above every erasure boundary (`K.uc = none`): without it
    -- an erased binding below the boundary broke `ReadGood`; the consumer holds it from its `UcEntry K true st`
    K.uc = none →
    p.Direct → ModeR st → 0 < st.env.size → Pre K ρ st → Rel K ρ φ π st s → Strict.SGood K.dm K.Γ φ s →
    Runs (asgPrefix n true p u) st b₀ (none, hu, Tp0, strong, storable, Td0) st₀ → Quiet st st₀ →
    Runs (Ochr.eval n true u hu) st₀ b₁ (v₀, T₀) st₁ →
    Ext K ρ π st₀ st₁ ρ₁ Δ₁ π₁ → runT K ρ φ false (hintM K ρ hu) u s = some (r, s₁) →
    meanV { K with Δ := Δ₁ } ρ₁ (fun l => φ (π₁ l)) r.2 v₀ = r.1 →
    (∀ T, T₀ = some T → StrAgree { K with Δ := Δ₁ } ρ₁ T r.2) → r.2.label = v₀.heldLabel.map π₁ →
    v₀.KindOf T₀ → Strict.GoodRes K.dm.read r →
    Pre { K with Δ := Δ₁ } ρ₁ (st₁.withTempT v₀ T₀) → Rel { K with Δ := Δ₁ } ρ₁ φ π₁ (st₁.withTempT v₀ T₀) s₁ →
    Strict.SGood K.dm K.Γ φ s₁ →
    Runs (asgCheck n true strong storable p T₀ Tp0 Td0) (st₁.withTempT v₀ T₀) b₂ () stK →
    (r.2.label = none ∨ p.steps.2 = []) ∧
      ∀ (r₀ : Res) (s₂ : SState), SM.guarded (AssignOk K φ p) (assignAt K φ p r.1 r.2.label) s₁ = some (r₀, s₂) →
        ReadGood K.dm.read (placeTy K φ p s₂).m r.1 ∧ labTyOk s₁ r.2.label (placeTy K φ p s₂).m

/-- **The write** (mixed; STATED; the counterpart of `BorrowLendG`; row AW01 for its checker side): from related
states with the value `v₀` in flight on top (meaning the reference's value `w`, holding the renamed label `lab`, which
passed the reference's label test), the checker's `assignPlace` (the owned access, the old content's tests, the old borrow's
end at a root or the live-loan test, the pop, the write) against the reference's guarded `assignAt`: its ends pass
(`AssignOk`: concluded in a typed run, an entry condition in an untyped one), it succeeds, and the states after are
related under an extension, the reference's structurally good. Leans on (not in its hypotheses): the access ends no
borrow the value in flight holds (D106) and leaves it on top unchanged (WA05), so the pop returns `v₀`; the owned access
is the reference's full one wherever the old content is no borrow (a borrow is a whole position's value, D48, D111), and
at a root holding a borrow both end exactly that borrow; the old content after the access holds no live loan where it is
no borrow (the checker's [Drop] test). -/
def AssignWriteG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (n : Nat) (p : Place) (stB stK stT : MState)
    (s : SState) (b : Nat) (v₀ : Value) (T₀ : Option Value) (w : Sem) (R : TyS),
    p.Direct → ModeR stK → 0 < stB.env.size → Quiet (stB.withTempT v₀ T₀) stK → ModeEq (stB.withTempT v₀ T₀) stK →
    Pre K ρ stK → Rel K ρ φ π stK s → Strict.SGood K.dm K.Γ φ s → DecTab K.D stT →
    meanV K ρ (fun l => φ (π l)) R v₀ = w → R.label = v₀.heldLabel.map π →
    (R.label = none ∨ p.steps.2 = []) →
    (stK.typing = false → AssignOk K φ p s) →
    Runs (Ochr.assignPlace (n + 1) p) stK b () stT →
    AssignOk K φ p s ∧
    ∃ (s₂ : SState) (ρ' : Assignment) (Δ' : Nat → TyS) (π' : Nat → Nat),
      assignAt K φ p w R.label s = some ((.el0 Unit (), .plain TyM.unit), s₂) ∧
      Ext K ρ π stK stT ρ' Δ' π' ∧ Kept stK stT ∧ stT.typing = stK.typing ∧ stT.goal = stK.goal ∧
      Pre { K with Δ := Δ' } ρ' stT ∧ Rel { K with Δ := Δ' } ρ' φ π' stT s₂ ∧ Strict.SStruct K.dm s₂

/-- **The reference's test after a write** (mixed: the data model and the table; STATED; the counterpart of `LentOkG`;
its checker lean LK01 at writes): from a good state related to a checker state, after the strict guarded `assignAt` of a
member of the place's type and the invalidation the table gives, every position holds an open member of its type at every
typed future (`lentOk`: at a field path `StateOk`). Leans on (not in its hypotheses): D112's coverage, that every field
whose declared type reads the index field written through is invalidated (`invalidated`) or is a tree, typed by its
content (`readTy`'s by-content case); the data model reads a field at its declared type (`DataFaithful`); the written value
a member at the place's type after the write (the clause's own test, D425), so the write keeps every other position's
membership. -/
def AssignLentOkG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st : MState) (s s₂ : SState) (p : Place) (w : Sem)
    (lab : Option Nat),
    Strict.SGood K.dm K.Γ φ s → Pre K ρ st → Rel K ρ φ π st s → DecTab K.D st →
    (lab = none ∨ p.steps.2 = []) →
    SM.guarded (AssignOk K φ p) (assignAt K φ p w lab) s = some ((.el0 Unit (), .plain TyM.unit), s₂) →
    ReadGood K.dm.read (placeTy K φ p s₂).m w → labTyOk s lab (placeTy K φ p s₂).m →
    InvalidateOk K φ p s₂ →
    lentOk K φ p (invalidate K φ p s₂)

/-! ## The derivation's pieces (lead84, RULING-84-2) -/

section
variable {K : RunCtx} {φ : Future}

/-- A quiet stretch keeps what the general statement says a run keeps (with the mode). -/
theorem Kept.of_quiet {a b : MState} (hq : Quiet a b) (hm : ModeEq a b) : Kept a b :=
  ⟨hm, Machine.quiet_size hq, (ColumnC.topReadings_of_erase hq.env).symm, hq.recStack.symm, hq.liveScope.symm⟩

/-- A quiet stretch is an extension that changes nothing of the assignment. -/
theorem Ext.of_quiet {ρ : Assignment} {π : Nat → Nat} {a b : MState} (hq : Quiet a b) :
    Ext K ρ π a b ρ K.Δ π :=
  ⟨hq.absSize, hq.nextLoan, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩

/-- `Pre` across a quiet stretch that keeps the invariant. -/
theorem Pre.of_quiet {ρ : Assignment} {a b : MState} (hq : Quiet a b) (hk : KeepsInv a b) (hp : Pre K ρ a) :
    Pre K ρ b :=
  ⟨hp.ctx.of_eq hq.inds.symm hq.globals.symm, hk _ _ hp.inv, Asg.of_quiet hq hp.asg hp.inv.wf6⟩

open Classical in
/-- **The reference's write, where each of its tests passes.** -/
theorem runT_assign_of {ρ : Assignment} {tl : Bool} {hint : TyS} {p : Place} {u : Term} {s s₁ s₂ : SState}
    {r r₀ : Res} (hfl : K.D.flags (scopeOf s) (.assign p u) = (false, false))
    (hx : runT K ρ φ false (asgHintM K φ p u s) u s = some (r, s₁)) (hlab : r.2.label = none ∨ p.steps.2 = [])
    (hg : SM.guarded (AssignOk K φ p) (assignAt K φ p r.1 r.2.label) s₁ = some (r₀, s₂))
    (hm : ReadGood K.dm.read (placeTy K φ p s₂).m r.1 ∧ labTyOk s₁ r.2.label (placeTy K φ p s₂).m)
    (hio : InvalidateOk K φ p s₂ ∧ lentOk K φ p (invalidate K φ p s₂)) :
    runT K ρ φ tl hint (.assign p u) s = some (r₀, invalidate K φ p s₂) := by
  rw [runT_assign _ _ _ _ s hfl]
  obtain ⟨v, R⟩ := r
  show (runT K ρ φ false (asgHintM K φ p u s) u s).bind _ = _
  rw [hx]
  simp only [Option.bind_some]
  rw [if_pos hlab, hg]
  simp only
  rw [if_pos hm, if_pos hio]

open Classical in
/-- **The reference's write, inverted** (its success: each of its tests passes). -/
theorem runT_assign_inv {ρ : Assignment} {tl : Bool} {hint : TyS} {p : Place} {u : Term} {s : SState}
    (hfl : K.D.flags (scopeOf s) (.assign p u) = (false, false))
    (h : (runT K ρ φ tl hint (.assign p u) s).isSome) :
    ∃ (r r₀ : Res) (s₁ s₂ : SState), runT K ρ φ false (asgHintM K φ p u s) u s = some (r, s₁) ∧
      (r.2.label = none ∨ p.steps.2 = []) ∧
      SM.guarded (AssignOk K φ p) (assignAt K φ p r.1 r.2.label) s₁ = some (r₀, s₂) ∧
      (ReadGood K.dm.read (placeTy K φ p s₂).m r.1 ∧ labTyOk s₁ r.2.label (placeTy K φ p s₂).m) ∧
      (InvalidateOk K φ p s₂ ∧ lentOk K φ p (invalidate K φ p s₂)) := by
  rw [runT_assign _ _ _ _ s hfl] at h
  rcases hx : runT K ρ φ false (asgHintM K φ p u s) u s with _ | ⟨⟨⟨v, R⟩, s₁⟩⟩
  · exfalso
    have : (runT K ρ φ false (asgHintM K φ p u s) u s).bind (fun _ => (none : Option (Res × SState))) = none := by
      rw [hx]; rfl
    revert h
    show ((runT K ρ φ false (asgHintM K φ p u s) u s).bind _).isSome → False
    rw [hx]; simp
  · show ∃ r r₀ s₁' s₂, some ((v, R), s₁) = some (r, s₁') ∧ _
    revert h
    show ((runT K ρ φ false (asgHintM K φ p u s) u s).bind _).isSome → _
    rw [hx]
    simp only [Option.bind_some]
    intro h
    by_cases hl : R.label = none ∨ p.steps.2 = []
    · rw [if_pos hl] at h
      rcases hg : SM.guarded (AssignOk K φ p) (assignAt K φ p v R.label) s₁ with _ | ⟨⟨r₀, s₂⟩⟩
      · rw [hg] at h; cases h
      · rw [hg] at h
        simp only at h
        by_cases hm : ReadGood K.dm.read (placeTy K φ p s₂).m v ∧ labTyOk s₁ R.label (placeTy K φ p s₂).m
        · rw [if_pos hm] at h
          by_cases hio : InvalidateOk K φ p s₂ ∧ lentOk K φ p (invalidate K φ p s₂)
          · exact ⟨(v, R), r₀, s₁, s₂, rfl, hl, hg, hm, hio⟩
          · rw [if_neg hio] at h; cases h
        · rw [if_neg hm] at h; cases h
    · rw [if_neg hl] at h; cases h

end

/-- `lentProofAssign` takes the write (typed: a proof field of a dependent constructor assigned while part of its value
is lent; the value runs on a private copy where the lent parts are unknowns). -/
def LentProofFires (m : Nat) (p : Place) (u : Term) (st : MState) : Prop :=
  ∃ b r st₀, Runs (asgPrefix m true p u) st b (some r, none, none, false, false, none) st₀

/-- **The `lentProofAssign` class of the write, LEFT STATED** (4 covered runs of the whole check; RULING-84-2): the value
runs on a private copy, so the induction hypothesis says nothing of the reference's run of it at the related state. The
route: the erased constructor's (a run on a private copy, then the copy's restore; handoff eighty-two, STEP 3). -/
def AssignLentProofC (K : RunCtx) (φ : Future) : Prop :=
  ∀ (m : Nat) (ρ : Assignment) (p : Place) (u : Term), p.Direct →
    CoreSimKT K ρ φ (m + 1) (.assign p u) (fun st => 0 < st.env.size ∧ LentProofFires m p u st)

/-- **The run is NOT of the `lentProofAssign` class** (lead125; the premise of `stepAssign_plain`): at `evalCore`'s entry
state, where the run type-checks (`typing`), the write's prefix does not take the `lentProofAssign` branch. Tested by the
sweep at the recorded entry (`asgPlainClassAt`, which `mapCls` tags " | assign plain class"). -/
def NotLentProof (m : Nat) (p : Place) (u : Term) (st : MState) : Prop :=
  st.typing = true → ¬ LentProofFires m p u st

/- `AssignHintUC` (the untyped write of a right-hand side the reference reads at the hint, a class LEFT STATED by
RULING-84-3 as a shortcut taken knowingly, docs/31 D426: 63 covered runs, 53 sealed write-backs and 10 bare constructors
the checker hints) is DELETED (lead85, the general statement's eleventh change, docs/31 D427): the write-backs take the
induction hypothesis's open case at the place's content type, the hinted constructors its closed case. -/

/-! ## The derivation (lead84, RULING-84-2) -/

section
variable {K : RunCtx} {φ : Future}

set_option maxHeartbeats 4000000 in
/-- **The write through a direct place, at `evalCore`, in general, under a class `Q` of entry states** (typed or
untyped, at every tail flag; lead125: `assign_coreT` with the class a parameter), from the bundle: `AssignInvD`
(checker), `AssignHintG`, `AssignMemG`, `AssignWriteG`, `OpenStepG`, `AssignLentOkG` (mixed), the `lentProofAssign`
class's run AT THE CLASS `Q` (`hLP`: vacuous where `Q` excludes it, `NotLentProof`), the induction hypothesis at the
value's run, and `Strict.FundCtx`. -/
theorem assign_coreTQ {Q : MState → Prop} (hAI : AssignInvD) (hHt : AssignHintG) (hMm : AssignMemG)
    (hW : AssignWriteG) (hOS : OpenStepG) (hLO : AssignLentOkG) (hQA : QuietAssignPlaceG)
    (hQO : QuietOpenWriteG) (hc : Strict.FundCtx K)
    {ρ : Assignment} {m : Nat} {p : Place} {u : Term}
    (hLP : CoreSimKT K ρ φ (m + 1) (.assign p u)
      (fun st => 0 < st.env.size ∧ Q st ∧ st.typing = true ∧ LentProofFires m p u st))
    (hdir : p.Direct) (ih : IH K φ (m + 3)) :
    CoreSimKT K ρ φ (m + 1) (.assign p u) (fun st => 0 < st.env.size ∧ Q st) := by
  intro st st' typed hint v T? s π hue hPQ hty hm hctl htn htd hcd hp hrt hr hS hv hab het hcho hhb hec hnh hfl hok hD given hgc bh h
  have hP : 0 < st.env.size := hPQ.1
  obtain ⟨rfl, rfl, hcase⟩ := hAI m typed p u hint st st' bh v T? hdir hp.labels h
  rcases hcase with ⟨rfl, b, r, st₀, hpl⟩ | ⟨n, st₀, st₁, stK, stT, hu, Tp0, Td0, strong, storable, v₀, T₀, b₀, b₁, b₂,
    b₃, b₄, rfl, hpre, hq₀, hm₀, htn₀, htd₀, hty₀, hct₀, hu₀, hchk, hty₁, hqK, hKI, hmK, htyK, hasg, hopen, hg₁, hgT⟩
  · exact hLP st st' true hint .unit (some .tUnit) s π hue ⟨hP, hPQ.2, hty, b, r, st₀, hpl⟩ hty hm hctl htn htd hcd hp hrt
      hr hS hv hab het hcho hhb hec hnh hfl hok hD given hgc bh h
  -- the prefix: the value's run's entry conditions, and the hint
  have hab' : u.absBelow st.absTy.size := fun σ hσ => hab σ (by simpa [Term.anyAtom] using hσ)
  have het' : u.EmbTyped K ρ st := het.sub (fun σ hσ => by simpa [Term.anyAtom] using hσ)
  obtain ⟨hp₀, hcl₀, het₀, hhb₀, hhc₀, hokH, hagree⟩ :=
    hHt K ρ φ π (n + 1) typed p u st st₀ s b₀ hu Tp0 Td0 strong storable hdir hm hP hp hr hS hec.clean hab' het' hty hpre hq₀
  have hsz₀ : st₀.env.size = st.env.size := Machine.quiet_size hq₀
  have hr₀ : Rel K ρ φ π st₀ s := Rel.of_quiet hq₀ hp.labels hr
  have hrt₀ : RecTie K ρ st₀ := hrt.move (Δ' := K.Δ) hq₀.recStack.symm hq₀.absSize fun _ _ => rfl
  -- lead85 (the general statement's eleventh change, D427): the value runs at the reference's own hint where the untyped
  -- checker hands none at an open form (the induction hypothesis's open case), at the checker's elsewhere (`Hv`)
  obtain ⟨Hv, hHv⟩ : ∃ Hv : TyS,
      Hv = if typed = false ∧ hu.isNone = true ∧ u.hintOpen K.Γ = true then asgHintM K φ p u s else hintM K ρ hu :=
    ⟨_, rfl⟩
  -- the untyped entry condition, at `u`: the reference's write succeeds, so its run of `u` at its own hint does
  have hokA : typed = false → (runT K ρ φ false (asgHintM K φ p u s) u s).isSome := fun e => by
    obtain ⟨r', -, s₁', -, hx', -⟩ := runT_assign_inv (K := K) (ρ := ρ) (φ := φ) hfl (hok e)
    rw [hx']; rfl
  have hDb₁ : DecTab K.D st₁ := DecTab.back hD hg₁
  have hOu : OutL K ρ φ π st₀ st₁ s (runT K ρ φ st₀.tailNext Hv u) v₀ T₀ u ∧ Kept st₀ st₁ ∧ v₀.KindOf T₀ := by
    by_cases hO : typed = false ∧ hu.isNone = true ∧ u.hintOpen K.Γ = true
    · -- the open case (D427)
      obtain ⟨rfl, hn, ho⟩ := hO
      obtain rfl : hu = none := Option.isNone_iff_eq_none.mp hn
      have hH : Hv = asgHintM K φ p u s := by rw [hHv, if_pos ⟨rfl, hn, ho⟩]
      exact (ih (n + 1) (by omega) K.Δ ρ).2.2 K.uc u ho st₀ st₁ Hv v₀ T₀ s π (hue.mono (Nat.le_of_eq hsz₀.symm))
        (hm.of_modeEq hm₀ hq₀.liveScope) (by rw [hsz₀]; exact hP) (.inl (htd₀.trans htd)) hp₀ hrt₀ hr₀ hS
        (by simpa [Term.valsOk] using hv) (fun σ hσ => Nat.lt_of_lt_of_le (hab' σ hσ) hq₀.absSize) het₀ (hcho.of_imp (fun _ h => by simp_all [Ochr.Term.headOnlyN]))
        ⟨hcl₀, by simpa [Term.valsOk] using hec.vals, .of_optTyClean hhc₀⟩ (by simpa [Term.hasHolePrim] using hnh)
        (by rw [htn₀, htn, hH]; exact hokA rfl) hDb₁ none (optTyClean_none _) b₁ hu₀
    · have hH : Hv = hintM K ρ hu := by rw [hHv, if_neg hO]
      have hokU : typed = false → (runT K ρ φ st₀.tailNext (hintM K ρ hu) u s).isSome := fun e => by
        rw [htn₀, htn]
        exact hokH e (fun ⟨hn, ho⟩ => hO ⟨e, by rw [hn]; rfl, ho⟩) ⟨b₁, _, st₁, hu₀, hDb₁⟩ (hokA e)
      rw [hH]
      exact (ih (n + 1) (by omega) K.Δ ρ).1 K.uc u st₀ st₁ typed hu v₀ T₀ s π (hue.mono (Nat.le_of_eq hsz₀.symm))
        (hm.of_modeEq hm₀ hq₀.liveScope) (fun _ => htn₀.trans htn) (by rw [hsz₀]; exact hP) (.inl (htd₀.trans htd)) hp₀ hrt₀ hr₀ hS
        (by simpa [Term.valsOk] using hv) (fun σ hσ => Nat.lt_of_lt_of_le (hab' σ hσ) hq₀.absSize) het₀ (hcho.of_imp (fun _ h => by simp_all [Ochr.Term.headOnlyN])) hhb₀
        ⟨hcl₀, by simpa [Term.valsOk] using hec.vals, .of_optTyClean hhc₀⟩ (by simpa [Term.hasHolePrim] using hnh) hokU hDb₁ none
        (optTyClean_none _) b₁ hu₀
  replace hOu := outGK_of_outLK hOu
  rw [htn₀, htn] at hOu
  obtain ⟨⟨ρ₁, Δ₁, π₁, r, s₁, he₁, hx, hmean, hagr, hlab, hp₁, hr₁, hglu, hTu⟩, hK₁, hkind₁⟩ := hOu
  obtain ⟨hgu, -, -, hS₁⟩ := Strict.fund_all hc u (valsP_of_E (by simpa [Term.valsOk] using hv)) false _ s s₁ r hS hx
  -- the reference's own run of `u`: this one (the open case), or the same value, label and state (`AssignHintG`)
  obtain ⟨r', hx', hr'1, hr'l⟩ : ∃ r' : Res, runT K ρ φ false (asgHintM K φ p u s) u s = some (r', s₁) ∧ r'.1 = r.1 ∧
      r'.2.label = r.2.label := by
    by_cases hO : typed = false ∧ hu.isNone = true ∧ u.hintOpen K.Γ = true
    · rw [hHv, if_pos hO] at hx; exact ⟨r, hx, rfl, rfl⟩
    · rw [hHv, if_neg hO] at hx; exact hagree r s₁ hx
  -- a typed run: at the checker's hint
  have hxT : typed = true → runT K ρ φ false (hintM K ρ hu) u s = some (r, s₁) := fun e => by
    rw [hHv, if_neg (fun h => by rw [e] at h; exact Bool.noConfusion h.1)] at hx; exact hx
  -- the untyped run's reference success, taken apart: its run of `u` is this one
  have hU : typed = false → ∃ (r₀ : Res) (s₂ : SState),
      (r.2.label = none ∨ p.steps.2 = []) ∧
      SM.guarded (AssignOk K φ p) (assignAt K φ p r.1 r.2.label) s₁ = some (r₀, s₂) ∧
      (ReadGood K.dm.read (placeTy K φ p s₂).m r.1 ∧ labTyOk s₁ r.2.label (placeTy K φ p s₂).m) ∧
      (InvalidateOk K φ p s₂ ∧ lentOk K φ p (invalidate K φ p s₂)) := fun e => by
    obtain ⟨rU, r₀, s₁U, s₂, hxU, hl, hg, hmm, hio⟩ := runT_assign_inv (K := K) (ρ := ρ) (φ := φ) hfl (hok e)
    rw [hx'] at hxU
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj hxU)
    rw [hr'l] at hl
    rw [hr'1, hr'l] at hg hmm
    exact ⟨r₀, s₂, hl, hg, hmm, hio⟩
  -- the label test, and the membership AFTER the write wherever the guarded write succeeds
  have hLM : (r.2.label = none ∨ p.steps.2 = []) ∧ ∀ (r₀ : Res) (s₂ : SState),
      SM.guarded (AssignOk K φ p) (assignAt K φ p r.1 r.2.label) s₁ = some (r₀, s₂) →
        ReadGood K.dm.read (placeTy K φ p s₂).m r.1 ∧ labTyOk s₁ r.2.label (placeTy K φ p s₂).m := by
    cases typed with
    | true =>
      exact hMm K ρ φ π (n + 1) p u st st₀ st₁ stK s s₁ b₀ b₁ b₂ hu Tp0 Td0 strong storable v₀ T₀ r ρ₁ Δ₁ π₁ hue.none_of_typed hdir hm hP hp
        hr hS hpre hq₀ hu₀ he₁ (hxT rfl) hmean (fun T e => hagr T e hue.agree) hlab hkind₁ hgu hp₁ hr₁ hS₁ hchk
    | false =>
      obtain ⟨r₀, s₂, hl, hg, hmm, -⟩ := hU rfl
      refine ⟨hl, fun r₀' s₂' hg' => ?_⟩
      rw [hg] at hg'
      obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hg')
      exact hmm
  -- the check: a quiet stretch keeping the invariant
  have hmK' : ModeR stK := ((hm.of_modeEq hm₀ hq₀.liveScope).of_kept hK₁).of_modeEq
    ((show ModeEq st₁ (st₁.withTempT v₀ T₀) from ⟨rfl, rfl, rfl, rfl⟩).trans hmK) hqK.liveScope
  have hpK : Pre { K with Δ := Δ₁ } ρ₁ stK := Pre.of_quiet hqK hKI hp₁
  have hrK : Rel { K with Δ := Δ₁ } ρ₁ φ π₁ stK s₁ := Rel.of_quiet hqK hp₁.labels hr₁
  have hsz₁ : 0 < st₁.env.size := by rw [hK₁.size, hsz₀]; exact hP
  -- the write
  obtain ⟨hAO, s₂, ρ₂, Δ₂, π₂, hat, he₂, hK₂, hty₂, hgl₂, hp₂, hr₂, hst₂⟩ :=
    hW { K with Δ := Δ₁ } ρ₁ φ π₁ n p st₁ stK stT s₁ b₃ v₀ T₀ r.1 r.2 hdir hmK' hsz₁ hqK hmK hpK hrK hS₁
      (DecTab.back hD hgT) hmean hlab hLM.1
      (fun e => by
        obtain ⟨r₀, s₂, -, hg, -⟩ := hU (by rw [← hty, ← htyK]; exact e)
        exact (SM.guarded_some hg).1) hasg
  have hg : SM.guarded (AssignOk K φ p) (assignAt K φ p r.1 r.2.label) s₁ =
      some ((.el0 Unit (), .plain TyM.unit), s₂) := by
    unfold SM.guarded; rw [if_pos (show AssignOk K φ p s₁ from hAO)]; exact hat
  have hmem := hLM.2 _ _ hg
  -- D112's open
  obtain ⟨hIO, ρ₄, Δ₄, π₄, he₄, hK₄, hty₄, hg₄, hp₄, hr₄⟩ :=
    hOS { K with Δ := Δ₂ } ρ₂ φ π₂ stT st' s₂ p n b₄ (hmK'.of_kept hK₂)
      (by rw [hK₂.size, Machine.quiet_size hqK, size_withTempT]; exact hsz₁) hp₂ hr₂ hst₂ hD
      (.inr ⟨s₁, _, _, _, hat⟩)
      (fun e => by
        obtain ⟨r₀, s₂', -, hg', -, hio⟩ := hU (by rw [← hty, ← htyK, ← hty₂]; exact e)
        rw [hg] at hg'
        obtain ⟨-, rfl⟩ := Prod.mk.inj (Option.some.inj hg')
        exact hio.1) hopen
  rw [invalidateOk_withΔ] at hIO
  rw [invalidate_withΔ] at hr₄
  have hDw : DecTab K.D (st₁.withTempT v₀ T₀) := DecTab.back hDb₁ (Machine.tablesGrow_of_eq rfl rfl rfl rfl rfl)
  have hlent : lentOk K φ p (invalidate K φ p s₂) :=
    hLO { K with Δ := Δ₁ } ρ₁ φ π₁ (st₁.withTempT v₀ T₀) s₁ s₂ p r.1 r.2.label hS₁ hp₁ hr₁ hDw hLM.1 hg hmem.1 hmem.2 hIO
  have hrun : runT K ρ φ st.curTail (hintM K ρ hint) (.assign p u) s =
      some ((.el0 Unit (), .plain TyM.unit), invalidate K φ p s₂) :=
    runT_assign_of hfl hx' (by rw [hr'l]; exact hLM.1) (by rw [hr'1, hr'l]; exact hg) (by rw [hr'1, hr'l]; exact hmem)
      ⟨hIO, hlent⟩
  -- the extension and what the run kept
  have heK : Ext { K with Δ := Δ₁ } ρ₁ π₁ (st₁.withTempT v₀ T₀) stK ρ₁ Δ₁ π₁ :=
    ⟨hqK.absSize, hqK.nextLoan, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
  have heK₁ : Ext { K with Δ := Δ₁ } ρ₁ π₁ st₁ stK ρ₁ Δ₁ π₁ :=
    ⟨hqK.absSize, hqK.nextLoan, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
  have heT : Ext K ρ π st st' ρ₄ Δ₄ π₄ :=
    ((((Ext.of_quiet hq₀).trans he₁).trans heK₁).trans he₂).trans he₄
  have hKw : Kept st₁ (st₁.withTempT v₀ T₀) := ⟨⟨rfl, rfl, rfl, rfl⟩, size_withTempT _ _ _, topReadings_withTempT _ _ _, rfl, rfl⟩
  refine ⟨⟨ρ₄, Δ₄, π₄, (.el0 Unit (), .plain TyM.unit), invalidate K φ p s₂, heT, hrun, by rw [meanV],  -- REFOUND (lead99): meanV at () by its equation
    fun T hT _ => by cases hT; rfl, rfl,
    ⟨hp₄.ctx.of_eq rfl rfl, Machine.invSteps.pushInert K.D K.Γ st' .unit _ (.inr rfl) hp₄.inv,
      asg_withTempT_inert hp₄.asg Value.inert_unit _⟩,
    rel_withTempT_inert hr₄ Value.inert_unit _ vokAt_unit, ?_⟩, ?_, Value.KindOf.of_notBorrow fun _ _ e => by cases e⟩
  · -- the goal kept: through the value's run's own clause
    refine ⟨?_, ?_⟩
    rotate_left
    · -- the twelfth change: the prefix (quiet: Ω as it was), the value's clause, its push, the check (quiet), the
      -- write (a quiet operation at `subTop 1`: the value assigned lies above the floor), the open (a quiet operation)
      have hRL₀ : Machine.RefsLF st₀ := fun q hq => refsLF_of_clean hec.clean q (by rw [hq₀.refs]; exact hq)
      have hRL₁ : Machine.RefsLF st₁ := (Machine.keepsTemps_eval Machine.machineTemps _ _ _ _ _ _ _ _ _ hRL₀ hu₀).2
      have hRLK : Machine.RefsLF stK := fun q hq => hRL₁ q (by rw [← hqK.refs] at hq; exact hq)
      have hRLT : Machine.RefsLF stT := refsLF_after ((Machine.machineTemps (n + 1)).assignPlace p stK _ _
        (Machine.PLe.refl _)) (ple_subTop 1 _) hRLK hasg
      have hF : ∀ f, (profM st).getD f 0 ≤ (Machine.subTop 1 (Machine.prof stK)).getD f 0 := fun f => by
        have e₁ : Machine.prof st₁ = Machine.prof st₀ :=
          (Machine.keepsTemps_eval Machine.machineTemps _ _ _ _ _ _ _ _ _ hRL₀ hu₀).1.1
        refine Nat.le_of_eq ?_
        rw [← profM_eq stK, ← profM_of_eraseEq hqK.env, subTop_one_profM_withTempT, profM_eq st₁, e₁,
          ← profM_eq st₀, ← profM_of_eraseEq hq₀.env]
      exact ((((TempsMean.of_eraseEq (K := K) (ρ := ρ) (φ := φ) (π := π) hq₀.env).trans' (hTu.trans'
        (TempsMean.withTempT.trans' (TempsMean.of_eraseEq hqK.env)))).trans_below hF
        (tempsMeanBelow_of_quiet (hQA (n + 1) p) hpK.ctx.noLabel he₂ (tempBounds_of_pre hpK) hRLK hasg)).trans'
        (tempsMeanBelow_of_quiet (hQO (n + 1) p) hp₂.ctx.noLabel he₄ (tempBounds_of_pre hp₂) hRLT hopen))
    have h1 := goal_kept (K := { K with Δ := Δ₁ }) hp₁ ((heK.trans he₂).trans he₄)
      (hg₄.trans (hgl₂.trans hqK.goal.symm))
    rw [h1]
    show hintM { K with Δ := Δ₁ } ρ₁ st₁.goal = hintM K ρ st.goal
    rw [hglu, ← hq₀.goal]
  · exact (((((Kept.of_quiet hq₀ hm₀).trans hK₁).trans hKw).trans (Kept.of_quiet hqK hmK)).trans hK₂).trans hK₄

/-- `CoreSimKT` at a smaller class of entry states (its entry predicate is a premise). -/
theorem CoreSimKT.mono {ρ : Assignment} {n : Nat} {t : Term} {P P' : MState → Prop} (h : ∀ st, P' st → P st)
    (hc : CoreSimKT K ρ φ n t P) : CoreSimKT K ρ φ n t P' :=
  fun st st' typed hint v T? s π hue hP => hc st st' typed hint v T? s π hue (h st hP)

/-- **The write through a direct place, at `evalCore`, in general** (as before lead125): `assign_coreTQ` at every entry
state, the `lentProofAssign` class stated (`AssignLentProofC`). -/
theorem assign_coreT (hAI : AssignInvD) (hHt : AssignHintG) (hMm : AssignMemG) (hW : AssignWriteG)
    (hOS : OpenStepG) (hLO : AssignLentOkG) (hLP : AssignLentProofC K φ) (hQA : QuietAssignPlaceG)
    (hQO : QuietOpenWriteG) (hc : Strict.FundCtx K)
    {ρ : Assignment} {m : Nat} {p : Place} {u : Term} (hdir : p.Direct) (ih : IH K φ (m + 3)) :
    CoreSimKT K ρ φ (m + 1) (.assign p u) (fun st => 0 < st.env.size) :=
  (assign_coreTQ (Q := fun _ => True) hAI hHt hMm hW hOS hLO hQA hQO hc
    ((hLP m ρ p u hdir).mono fun _ h => ⟨h.1, h.2.2.2⟩) hdir ih).mono fun _ h => ⟨h, trivial⟩

/-- The table reads every assignment as `()`, unerased (the decision procedure's `declOf` and `preFlags` at it). -/
theorem decTab_assign {D : Decisions} {st : MState} (hD : DecTab D st) (p : Place) (u : Term) :
    (∀ sc, D.declOf sc (.assign p u) = .unit) ∧ (∀ sc, D.flags sc (.assign p u) = (false, false)) :=
  decTab_fixed hD (.assign p u) .unit (fun k S f l => by rw [Ochr.declOf]; rfl) (fun S f l => rfl)

/-- **The step for a write through a direct place, typed or untyped, at every tail flag** (lead84, RULING-84-2), with
what the run keeps, the returned value's kind and the reading handed down (`EvalSimK`'s entry conditions). ASSUMES 6
named facts: `AssignInvD` (checker), `AssignHintG`, `AssignMemG`, `AssignWriteG`, `OpenStepG` (with `openWriteFoldG`,
PROVED, beneath it), `AssignLentOkG` (mixed); one class stated: `lentProofAssign`'s (`AssignLentProofC`, 4 covered
runs; the untyped write of a right-hand side the reference reads at the hint, `AssignHintUC`, DELETED by lead85, D427: the
induction hypothesis's open case); and `Strict.FundCtx`. `EvalInvDT` is PROVED (`Machine.evalInvDT`); the table's reading of a write is computed
(`decTab_assign`). -/
theorem stepAssign_direct (hAI : AssignInvD) (hHt : AssignHintG) (hMm : AssignMemG) (hW : AssignWriteG)
    (hOS : OpenStepG) (hLO : AssignLentOkG) (hLP : ∀ Δ, AssignLentProofC { K with Δ := Δ } φ)
    (hc : Strict.FundCtx K) :
    ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (p : Place) (u : Term), p.Direct →
      EvalSimK { K with Δ := Δ } ρ φ n (.assign p u) (fun st => 0 < st.env.size) := by
  -- lead90: the write's two quiet operations are the other lane's theorems (PROVED), no longer hypotheses
  have hQA : QuietAssignPlaceG := quietAssignPlaceG
  have hQO : QuietOpenWriteG := quietOpenWriteG
  intro n ih Δ ρ p u hdir
  by_cases hn : n < 3
  · intro st st' typed hint v T? s π hue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ given _ bh h
    exact absurd h (Machine.evalLow n typed _ hint st st' bh _ hn (fun w e => by cases e))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 2 := ⟨n - 3, by omega⟩
  intro st st' typed hint v T? s π hue hPs hty hm htl htd hp hrt hr hS hv hab het hcho hhb hec hnh hfl hok hD given hgc bh h
  obtain ⟨hdz, -⟩ := decTab_assign hD p u
  exact eval_of_coreKT (K := { K with Δ := Δ }) Machine.evalInvDT
    (fun a b hk ha => by rw [← ColumnC.size_of_erase hk.env]; exact ha)
    (fun w e => by cases e) (fun f as h e => by cases e)
    (fun st _ => by rw [hdz]; exact ⟨(fun e => by cases e), rfl⟩)
    (assign_coreT (K := { K with Δ := Δ }) hAI hHt hMm hW hOS hLO (hLP Δ) hQA hQO ⟨hc.globals, hc.sorts⟩ hdir ih)
    st st' typed hint v T? s π hue hPs hty hm htl htd hp hrt hr hS hv hab het hcho hhb hec hnh hfl hok hD given hgc bh h

/-- **The step for a write through a direct place that is NOT the `lentProofAssign` class** (lead125; split by class as
`stepVal_untyped` is from `stepVal_of3`): at `evalCore` (as `stepMatchTailSev_val` is stated, its class a property of
`evalCore`'s entry state), from the entry states where the run does not take the `lentProofAssign` branch
(`NotLentProof`: untyped, or the prefix's `lentProofAssign` returns no write), DERIVED from 6 named facts WITHOUT the
class `AssignLentProofC`: `AssignInvD` (checker), `AssignHintG`, `AssignMemG`, `AssignWriteG`, `OpenStepG`,
`AssignLentOkG` (mixed), and `Strict.FundCtx`. The class's 4 covered runs keep `stepAssign_direct`. -/
theorem stepAssign_plain (hAI : AssignInvD) (hHt : AssignHintG) (hMm : AssignMemG) (hW : AssignWriteG)
    (hOS : OpenStepG) (hLO : AssignLentOkG) (hc : Strict.FundCtx K) :
    ∀ m, IH K φ (m + 3) → ∀ (Δ : Nat → TyS) (ρ : Assignment) (p : Place) (u : Term), p.Direct →
      CoreSimKT { K with Δ := Δ } ρ φ (m + 1) (.assign p u)
        (fun st => 0 < st.env.size ∧ NotLentProof m p u st) := by
  intro m ih Δ ρ p u hdir
  exact assign_coreTQ (K := { K with Δ := Δ }) (Q := NotLentProof m p u) hAI hHt hMm hW hOS hLO quietAssignPlaceG
    quietOpenWriteG ⟨hc.globals, hc.sorts⟩
    (fun _ _ _ _ _ _ _ _ _ hP => absurd hP.2.2.2 (hP.2.1 hP.2.2.1)) hdir ih

end

/-! ## The type the read gives the place AFTER the write (lead84, RULING-84-1 step 1; on the present definitions)

The reference's `.assign` clause is to test the value against the type the read gives the place after the write. These
lemmas say what that type is, on the definitions as they stand: (i) at a root and through `*` it is the type before the
write (`Strict.placeTy_assignAt_rootDeref`, in `Strict/OpsPlace.lean` beside the fundamental lemma's write case that
uses it: the root position's stored type, which no part of `assignAt` changes); (ii) at a
field path it is `readTy` at the NEW content with the parent's record and earlier fields as they were
(`stepField_set`): at a field whose shape is a tree and whose new content is a constructor value, that value's own type
(`readTy_tree_dat`), so a whole constructor value of a declaration the program names uniquely is a member
(`mem_readTy_tree`: the test is vacuous there, at exactly the checker's unchecked strong updates); at any other field,
the shape's type at the current earlier fields, whatever the content (`readTy_of_not_dat`). -/

section
variable (dm : DataModel) (Γ : List IndDecl)

open Classical in
/-- **(ii) At a field, after a write of `w` there, the read gives the field `readTy` at the NEW content**, with the
parent's record and earlier fields as they were (a write at field `i` rebuilds the parent by `reDat`, which keeps its
record, and changes no field before `i`). -/
theorem stepField_set (T : TyS) {n : IndDecl} {r : Rec} {c i : Nat} {fs : List Sem} (w : Sem) (hi : i < fs.length) :
    Sem.stepField dm Γ T c i (.dat n r c (fs.set i w)) =
      (match T.m.dataCode? with
        | some (d, _) => if d = n then (dm.readTy Γ d r c i (fs.take i) w).map fun U => (w, .plain U) else none
        | none => none) := by
  simp only [Sem.stepField]
  rcases hT : T.m.dataCode? with _ | ⟨d, x⟩
  · rfl
  · simp only
    by_cases hn : d = n
    · rw [if_pos ⟨hn, trivial⟩, if_pos hn, List.getElem?_set_self (by simpa using hi), List.take_set_of_le (Nat.le_refl _)]
    · rw [if_neg (fun h => hn h.1), if_neg hn]

open Classical in
/-- **(ii), a DEPENDENT tree field holding a constructor value**: the content's own type: its declaration at its own
record where it is the shape's declaration, else its own declaration found by name (`ownTy`, a strong update's tree).
A field that is not dependent is read at its shape whatever it holds (lead111, `DataModel.readTy_of_not_dep`). -/
theorem readTy_tree_dat {d : IndDecl} {r : Rec} {c i : Nat} {earlier : List Sem} {d' : IndDecl} {r₀ : Rec}
    (hdep : d.fieldDependent c i = true)
    (hsh : dm.sig.shape d r c i (earlier.map Sem.small) = .sub d' r₀) (n : IndDecl) (r' : Rec) (c' : Nat) (fs : List Sem) :
    dm.readTy Γ d r c i earlier (.dat n r' c' fs) =
      if n = d' then some (dm.rawTy d' r') else dm.ownTy Γ n.name r' := by
  unfold DataModel.readTy; rw [if_pos hdep, hsh]

/-- **(ii), every other field**: the shape's type at the current earlier fields, whatever the content (a leaf, a proof
field, or a tree holding no constructor value: an unknown's or a sealed program's meaning that is none, `moved`). -/
theorem readTy_of_not_dat {d : IndDecl} {r : Rec} {c i : Nat} {earlier : List Sem} {w : Sem}
    (h : ∀ d' r₀ n r' c' fs, dm.sig.shape d r c i (earlier.map Sem.small) = .sub d' r₀ → w ≠ .dat n r' c' fs) :
    dm.readTy Γ d r c i earlier w = dm.shapeReadTy (dm.sig.shape d r c i (earlier.map Sem.small)) := by
  unfold DataModel.readTy
  split
  case isFalse => rfl
  generalize hs : dm.sig.shape d r c i (earlier.map Sem.small) = sh at h
  cases sh with
  | sub d' r₀ =>
    cases w with
    | dat n r' c' fs => exact absurd rfl (h d' r₀ n r' c' fs rfl)
    | _ => rfl
  | _ => rfl

/-- **The test is vacuous at a dependent tree field for a whole member of a data type** (what "storable" must mean in the
model for the checker's unchecked strong update, which only a DEPENDENT field takes, `Machine.strongUpdate`; lead111: at a
field that is not dependent the test is the shape's type): at a dependent field whose shape is a tree, a member of the data type of a declaration `D` at
some record is a member of the type the read gives it, where `D` is the shape's declaration if it has its name, and the
program's declaration of that name otherwise. -/
theorem mem_readTy_tree {d : IndDecl} {r : Rec} {c i : Nat} {earlier : List Sem} {d' : IndDecl} {r₀ : Rec}
    {D : IndDecl} {R : Rec} {w : Sem} (hdep : d.fieldDependent c i = true)
    (hsh : dm.sig.shape d r c i (earlier.map Sem.small) = .sub d' r₀) (hw : w ∈ₛ[dm.read] dm.rawTy D R)
    (hD : D.name = d'.name → D = d') (hΓ : D.name ≠ d'.name → Γ.find? (·.name == D.name) = some D) :
    ∃ U, dm.readTy Γ d r c i earlier w = some U ∧ w ∈ₛ[dm.read] U := by
  have hm : dm.Mem D R w := by
    obtain ⟨a, ha⟩ := hw
    exact (dm.mem_iff_meanC D R w).2 ⟨a, (dm.read_car a).symm.trans ha⟩
  obtain ⟨c₁, fs, rfl, -⟩ := (DataLib.mem_iff dm.sig D R _).1 hm
  rw [readTy_tree_dat dm Γ hdep hsh]
  by_cases hn : D = d'
  · rw [if_pos hn, ← hn]; exact ⟨_, rfl, hw⟩
  · rw [if_neg hn]; unfold DataModel.ownTy; rw [hΓ (fun h => hn (hD h))]; exact ⟨_, rfl, hw⟩

/-- **`mem_readTy_tree` from the context's declarations, with no uniqueness of names**: where both the shape's declaration
and the value's are what the context finds by their names (`Γ.find?` returns the FIRST declaration of a name, so two
declarations found by one name are one), the test is vacuous at a tree for a whole member of a data type. -/
theorem mem_readTy_tree' {d : IndDecl} {r : Rec} {c i : Nat} {earlier : List Sem} {d' : IndDecl} {r₀ : Rec}
    {D : IndDecl} {R : Rec} {w : Sem} (hdep : d.fieldDependent c i = true)
    (hsh : dm.sig.shape d r c i (earlier.map Sem.small) = .sub d' r₀) (hw : w ∈ₛ[dm.read] dm.rawTy D R)
    (hD : Γ.find? (·.name == D.name) = some D) (hd' : Γ.find? (·.name == d'.name) = some d') :
    ∃ U, dm.readTy Γ d r c i earlier w = some U ∧ w ∈ₛ[dm.read] U :=
  mem_readTy_tree dm Γ hdep hsh hw (fun e => by rw [e] at hD; exact Option.some.inj (hD.symm.trans hd')) (fun _ => hD)

end

end Ochr.Meaning.Steps.Form.Master
