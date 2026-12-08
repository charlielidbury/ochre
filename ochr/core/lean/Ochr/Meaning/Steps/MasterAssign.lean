import Ochr.Meaning.Steps.MasterBorrow
import Ochr.Meaning.Steps.ColumnWrite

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
unfolding; rows WA01, WA05, WA07): no projection to run as a match; the value `()` at `Unit`; either the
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
      st₁.typing = st.typing ∧ Quiet (st₁.withTempT v₀ T₀) stK ∧ ModeEq (st₁.withTempT v₀ T₀) stK ∧ stK.typing = st.typing ∧
      Runs (Ochr.assignPlace m p) stK b₃ () stT ∧
      Runs (Ochr.openWrite m p) stT b₄ () st')

/-- **The hint the value runs at** (mixed; STATED; row HT01 for its checker side): where the checker's prefix hands
`u` the hint `hu`, the reference's run of `u` at the checker's hint (`hintM`, the induction hypothesis's) and at the
reference's own (`asgHintM`: the place's content type at a constructor or an embedded value, else none) give the same
value, label and state wherever the first succeeds, and in an untyped run the first succeeds where the second does (the
step's entry condition is the second's); and the hint names unknowns below the counter and is clean (the induction
hypothesis's entry conditions). Leans on (not in its hypotheses): the checker's `placeType?` means the type the reference's
read gives the content (`PlaceTypeG`'s agreement, here also at a place whose content is moved out, where the reference's
read fails and `contentOf` does not); where the checker hands no hint and the reference does (an untyped run whose term
reads none: `readsHint` false), the term's run reads no hint (`Term.tailHintFree`, `runT_hintIndep`). -/
def AssignHintG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (n : Nat) (typed : Bool) (p : Place) (u : Term)
    (st st₀ : MState) (s : SState) (b : Nat) (hu Tp0 Td0 : Option Value) (strong storable : Bool),
    p.Direct → ModeR st → 0 < st.env.size → Pre K ρ st → Rel K ρ φ π st s → Strict.SGood K.dm K.Γ φ s →
    st.typing = typed → Runs (asgPrefix n typed p u) st b (none, hu, Tp0, strong, storable, Td0) st₀ →
    HintBelow hu st.absTy.size ∧ OptTyClean st.absTy.size hu ∧
    (typed = false → (runT K ρ φ false (asgHintM K φ p u s) u s).isSome → (runT K ρ φ false (hintM K ρ hu) u s).isSome) ∧
    ∀ (r : Res) (s₁ : SState), runT K ρ φ false (hintM K ρ hu) u s = some (r, s₁) →
      ∃ r' : Res, runT K ρ φ false (asgHintM K φ p u s) u s = some (r', s₁) ∧ r'.1 = r.1 ∧ r'.2.label = r.2.label

/-- **The strict test of the value against the place's type** (mixed; STATED; typed runs: in an untyped one it is the
reference's success, the entry condition; row MW01 for its checker side): after the value's run (the induction
hypothesis's conclusion at the run of `u` at the checker's hint) and the checker's check after the push, the reference's
tests pass: a label only at a root, the value a member of the place's type at the write (`placeTy`, read after the
right-hand side ran), a label's held type that type. Leans on (not in its hypotheses): conversion is sound (`T₀` means the
result's type, the check's type means `placeTy`); a strong update of a dependent TREE field (D64, D110: nothing checked)
writes a constructor of the field's declaration, which the model reads by its content (`Data.readTy`'s `ownTy` case); a
leaf at a lent index (D112, `lentLeafCheck`) is checked on a private copy where the lent parts are unknowns of their types,
which the typed futures range over; a typed borrow is written only at a root (a field's declared type and `*r`'s are never
borrow types, D48). -/
def AssignMemG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (n : Nat) (p : Place) (u : Term)
    (st st₀ st₁ stK : MState) (s s₁ : SState) (b₀ b₁ b₂ : Nat) (hu Tp0 Td0 : Option Value) (strong storable : Bool)
    (v₀ : Value) (T₀ : Option Value) (r : Res) (ρ₁ : Assignment) (Δ₁ : Nat → TyS) (π₁ : Nat → Nat),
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
    (r.2.label = none ∨ p.steps.2 = []) ∧ r.1 ∈ₛ[K.dm.read] (placeTy K φ p s₁).m ∧
      labTyOk s₁ r.2.label (placeTy K φ p s₁).m

/-- **The write** (mixed; STATED; the counterpart of `BorrowLendG`; row AW01 for its checker side): from related
states with the value `v₀` in flight on top (meaning the reference's value `w`, holding the renamed label `lab`, which
passed the reference's tests), the checker's `assignPlace` (the owned access, the old content's tests, the old borrow's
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
    (R.label = none ∨ p.steps.2 = []) → w ∈ₛ[K.dm.read] (placeTy K φ p s).m → labTyOk s R.label (placeTy K φ p s).m →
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
a member at the place's type at the write, so the write keeps every other position's membership. -/
def AssignLentOkG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st : MState) (s s₂ : SState) (p : Place) (w : Sem)
    (lab : Option Nat),
    Strict.SGood K.dm K.Γ φ s → Pre K ρ st → Rel K ρ φ π st s → DecTab K.D st →
    (lab = none ∨ p.steps.2 = []) → w ∈ₛ[K.dm.read] (placeTy K φ p s).m → labTyOk s lab (placeTy K φ p s).m →
    SM.guarded (AssignOk K φ p) (assignAt K φ p w lab) s = some ((.el0 Unit (), .plain TyM.unit), s₂) →
    InvalidateOk K φ p s₂ →
    lentOk K φ p (invalidate K φ p s₂)

/-! ## The type the read gives the place AFTER the write (lead84, RULING-84-1 step 1; on the present definitions)

The reference's `.assign` clause is to test the value against the type the read gives the place after the write. These
lemmas say what that type is, on the definitions as they stand: (i) at a root and through `*` it is the type before the
write (`placeTy_assignAt_rootDeref`: the root position's stored type, which no part of `assignAt` changes); (ii) at a
field path it is `readTy` at the NEW content with the parent's record and earlier fields as they were
(`stepField_set`): at a field whose shape is a tree and whose new content is a constructor value, that value's own type
(`readTy_tree_dat`), so a whole constructor value of a declaration the program names uniquely is a member
(`mem_readTy_tree`: the test is vacuous there, at exactly the checker's unchecked strong updates); at any other field,
the shape's type at the current earlier fields, whatever the content (`readTy_of_not_dat`). -/

section
variable {K : RunCtx} {φ : Future}

/-- At a root and through `*`, the place's type is its root position's stored type. -/
theorem placeTy_rootDeref (p : Place) (s : SState) (h : p.steps.2 = [] ∨ p.steps.2 = [.deref]) :
    placeTy K φ p s = match resolve s p with
      | some (pos, _) => .plain (s.tyAt pos).m
      | none => .plain TyM.err := by
  unfold placeTy contentOf
  rcases hr : resolve s p with _ | ⟨pos, steps⟩
  · rfl
  · have hs : steps = p.steps.2 := by
      unfold resolve at hr
      rcases hv : s.varPos p.steps.1 with _ | q <;> simp [hv] at hr
      exact hr.2.symm
    subst hs
    rcases h with h | h
    · simp only [h, Sem.follow, List.isEmpty_nil, if_true, Strict.tyAt_access]
    · simp only [h, Sem.follow, Sem.step, Option.bind_some, List.isEmpty_cons, Bool.false_eq_true, if_false]

/-- `assignAt` keeps every position's stored type and the frames' shape. -/
theorem assignAt_keeps {p : Place} {v : Sem} {lab : Option Nat} {s s' : SState} {r : Res}
    (h : assignAt K φ p v lab s = some (r, s')) : EnvLe s s' ∧ ∀ q, s'.tyAt q = s.tyAt q := by
  unfold assignAt at h
  rcases hr : resolve s p with _ | ⟨pos, steps⟩
  · rw [hr] at h; cases h
  · rw [hr] at h
    simp only at h
    generalize hs₁ : (if steps.isEmpty && (s.shape pos).isSome then s else s.access pos (dataHit steps)) = s₁ at h
    generalize hs₂ : (if steps.isEmpty then (match s₁.shape pos with | some l => s₁.endLabel l | none => s₁) else s₁) = s₂ at h
    have e₁ : EnvLe s s₁ ∧ ∀ q, s₁.tyAt q = s.tyAt q := by
      rw [← hs₁]; split
      · exact ⟨EnvLe.refl _, fun _ => rfl⟩
      · exact ⟨envLe_access _ _ _, fun q => Strict.tyAt_access _ _ _ _⟩
    have e₂ : EnvLe s₁ s₂ ∧ ∀ q, s₂.tyAt q = s₁.tyAt q := by
      rw [← hs₂]; split
      · split
        · exact ⟨envLe_endLabel _ _, fun q => Strict.tyAt_endLabel _ _ _⟩
        · exact ⟨EnvLe.refl _, fun _ => rfl⟩
      · exact ⟨EnvLe.refl _, fun _ => rfl⟩
    rcases hc : setContent K φ pos steps v s₂ with _ | ⟨⟨⟩, s₃⟩
    · rw [hc] at h; cases h
    · rw [hc] at h
      have e₃ : EnvLe s₂ s₃ ∧ ∀ q, s₃.tyAt q = s₂.tyAt q := by
        refine ⟨setContent_envLe K φ hc, fun q => ?_⟩
        unfold setContent at hc; simp only at hc; split at hc
        · simp only [Option.some.injEq, Prod.mk.injEq] at hc; rw [← hc.2]; exact Strict.tyAt_setAt _ _ _ _
        · cases hc
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      obtain ⟨-, rfl⟩ := h
      split
      · exact ⟨e₁.1.trans (e₂.1.trans (e₃.1.trans ((envLe_takeLabel _ _).trans (EnvLe.of_env rfl)))),
          fun q => (Strict.tyAt_takeLabel _ _ q).trans ((e₃.2 q).trans ((e₂.2 q).trans (e₁.2 q)))⟩
      · exact ⟨e₁.1.trans (e₂.1.trans e₃.1), fun q => (e₃.2 q).trans ((e₂.2 q).trans (e₁.2 q))⟩

/-- **(i) At a root and through `*`, the place's type after a write is its type before it.** -/
theorem placeTy_assignAt_rootDeref {p : Place} {v : Sem} {lab : Option Nat} {s s' : SState} {r : Res}
    (h : assignAt K φ p v lab s = some (r, s')) (hp : p.steps.2 = [] ∨ p.steps.2 = [.deref]) :
    placeTy K φ p s' = placeTy K φ p s := by
  obtain ⟨he, ht⟩ := assignAt_keeps h
  rw [placeTy_rootDeref p s' hp, placeTy_rootDeref p s hp, Strict.resolve_envLe he]
  split <;> simp only [ht]

end

section
variable (dm : DataModel) (Γ : List IndDecl)

/-- **(ii) At a field, after a write of `w` there, the read gives the field `readTy` at the NEW content**, with the
parent's record and earlier fields as they were (a write at field `i` rebuilds the parent by `reDat`, which keeps its
record, and changes no field before `i`). -/
theorem stepField_set (T : TyS) {n : String} {r : Rec} {c i : Nat} {fs : List Sem} (w : Sem) (hi : i < fs.length) :
    Sem.stepField dm Γ T c i (.dat n r c (fs.set i w)) =
      (match T.m.dataCode? with
        | some (d, _) => if d.name = n then (dm.readTy Γ d r c i (fs.take i) w).map fun U => (w, .plain U) else none
        | none => none) := by
  simp only [Sem.stepField]
  rcases hT : T.m.dataCode? with _ | ⟨d, x⟩
  · rfl
  · simp only
    by_cases hn : d.name = n
    · rw [if_pos ⟨hn, trivial⟩, if_pos hn, List.getElem?_set_self (by simpa using hi), List.take_set_of_le (Nat.le_refl _)]
    · rw [if_neg (fun h => hn h.1), if_neg hn]

/-- **(ii), a tree holding a constructor value**: the content's own type: its declaration at its own record where it is
the shape's declaration, else its own declaration found by name (`ownTy`, a strong update's tree). -/
theorem readTy_tree_dat {d : IndDecl} {r : Rec} {c i : Nat} {earlier : List Sem} {d' : IndDecl} {r₀ : Rec}
    (hsh : dm.sig.shape d r c i (earlier.map Sem.small) = .sub d' r₀) (n : String) (r' : Rec) (c' : Nat) (fs : List Sem) :
    dm.readTy Γ d r c i earlier (.dat n r' c' fs) =
      if n = d'.name then some (dm.rawTy d' r') else dm.ownTy Γ n r' := by
  unfold DataModel.readTy; rw [hsh]

/-- **(ii), every other field**: the shape's type at the current earlier fields, whatever the content (a leaf, a proof
field, or a tree holding no constructor value: an unknown's or a sealed program's meaning that is none, `moved`). -/
theorem readTy_of_not_dat {d : IndDecl} {r : Rec} {c i : Nat} {earlier : List Sem} {w : Sem}
    (h : ∀ d' r₀ n r' c' fs, dm.sig.shape d r c i (earlier.map Sem.small) = .sub d' r₀ → w ≠ .dat n r' c' fs) :
    dm.readTy Γ d r c i earlier w = dm.shapeReadTy (dm.sig.shape d r c i (earlier.map Sem.small)) := by
  unfold DataModel.readTy
  generalize hs : dm.sig.shape d r c i (earlier.map Sem.small) = sh at h
  cases sh with
  | sub d' r₀ =>
    cases w with
    | dat n r' c' fs => exact absurd rfl (h d' r₀ n r' c' fs rfl)
    | _ => rfl
  | _ => rfl

/-- **The test is vacuous at a tree for a whole member of a data type** (what "storable" must mean in the model for the
checker's unchecked strong update): at a field whose shape is a tree, a member of the data type of a declaration `D` at
some record is a member of the type the read gives it, where `D` is the shape's declaration if it has its name, and the
program's declaration of that name otherwise. -/
theorem mem_readTy_tree {d : IndDecl} {r : Rec} {c i : Nat} {earlier : List Sem} {d' : IndDecl} {r₀ : Rec}
    {D : IndDecl} {R : Rec} {w : Sem}
    (hsh : dm.sig.shape d r c i (earlier.map Sem.small) = .sub d' r₀) (hw : w ∈ₛ[dm.read] dm.rawTy D R)
    (hD : D.name = d'.name → D = d') (hΓ : D.name ≠ d'.name → Γ.find? (·.name == D.name) = some D) :
    ∃ U, dm.readTy Γ d r c i earlier w = some U ∧ w ∈ₛ[dm.read] U := by
  have hm : dm.Mem D R w := by
    obtain ⟨a, ha⟩ := hw
    exact (dm.mem_iff_meanC D R w).2 ⟨a, (dm.read_car a).symm.trans ha⟩
  obtain ⟨c₁, fs, rfl, -⟩ := (DataLib.mem_iff dm.sig D R _).1 hm
  rw [readTy_tree_dat dm Γ hsh]
  by_cases hn : D.name = d'.name
  · rw [if_pos hn, ← hD hn]; exact ⟨_, rfl, hw⟩
  · rw [if_neg hn]; unfold DataModel.ownTy; rw [hΓ hn]; exact ⟨_, rfl, hw⟩

end

end Ochr.Meaning.Steps.Form.Master
