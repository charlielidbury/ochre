import Ochr.Meaning.Steps.MasterLet

/-!
# The master induction's `S(u)` step, in general (lead24, 2026-11-22; docs/31 D173)

`stepSucc`: `EvalAt` for `S(u)`, typed or untyped, at every erased depth, for every argument `u`, every state with a
frame where the table reads the term as neither `.any` nor a proof, from the induction hypothesis at `u`. Since main's
D150 (lead52, docs/31 D301) the reference runs `u` at `Nat` exactly at an argument form (`Term.succHint`), as the typed
checker does (`argTakesHint`), so in a typed run the hypothesis at `u` is exactly the run the `.succ` clause makes; in an
untyped one it is too wherever the checker hands the same hint, and up to the result's type wherever `u`'s tail reads no
hint (`runT_hintIndep`). (D171, before: no hint on either side.) Proved here: the checker's inversion at any depth (`Machine.succInvD`), (I) at `u`
(`Strict.fund_all`, for the strict test of an untyped run's result is the clause's own), what the run keeps.

ASSUMES 4 facts (and `Strict.FundCtx K`), each at the exact class it is used at (lead27 restated `SuccFlightG` and added
`SuccArgNoBorrowT`, docs/31 D185; lead52's `SuccHintUG`, docs/31 D301, DELETED by lead85, D427: the untyped argument form
handed no hint takes the induction hypothesis's open case):
* `SuccStrictG` (mixed): in a TYPED run, the strict test at `S`'s result passes: the argument's reference result `r`
  has `r.1.succ` a number. Its checker half: a typed `eval` returns a type (`T₀` is `some`), and `expectTy T₀ Nat`
  passed; its model half: conversion to `Nat` is sound (`T₀` means `Nat`, so `r.2.m = Nat`, D101) and a value the
  checker reads is not `⊥` (so `r.1` is not `moved`, and `GoodRes` makes it a number). An untyped run needs none of
  this: its entry condition (`hok`, the reference's run of `S(u)` succeeds) IS the strict test.
* `SuccMeanG` (model): the meaning of the argument's value at `Nat` (`meanV`'s `.succ` clause reads `v₀` at `Nat`) has
  the successor the meaning at the reference's result type has, wherever that successor is a number. True for a
  number and an unknown at `Nat`; a sealed program's meaning runs it at the hint (`meanV`'s `.sealed`).
* `SuccFlightG` (mixed): the value in flight changes from `v₀` (at `T₀`) to `S(v₀)` (at `Nat`) across the quiet stretch
  and `expectTy` after `u`: `Pre` (its invariant the checker's) and `Rel` (the model's) survive. For a number, the
  column's `popInert`/`pushInert` and `rel_withTempT_num`; for every value at `Nat` (unknowns, sealed programs) it is
  stated here. RESTATED (lead27): the argument's value `v₀` is not a borrow. As first stated (`SuccFlightG_old`) it was
  FALSE in an untyped run, where nothing stops `v₀` being a borrow (`S(&x)`).
* `SuccArgNoBorrowT` (checker, typed only): a typed argument whose type passes `expectTy _ Nat` is not a borrow.
The untyped half's "the argument is not a borrow" is the reference's strict test at `S` (the lead's ruling (A): it fails
on a labelled argument), `succRefNoLabel`, PROVED.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-- **The strict test at a typed `S(u)` passes** (mixed; see the header). -/
def SuccStrictG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (n : Nat) (u : Term) (hu : Option Value) (st₀ st₁ st₂ : MState)
    (bh₁ bh₂ : Nat) (v₀ : Value) (T₀ : Option Value) (r : Res),
    Runs (Ochr.eval n true u hu) st₀ bh₁ (v₀, T₀) st₁ →
    Runs (Ochr.expectTy n "the argument of S" T₀ .tNat) st₁ bh₂ () st₂ →
    Pre K ρ (st₁.withTempT v₀ T₀) → (∀ T, T₀ = some T → StrAgree K ρ T r.2) →
    meanV K ρ φ r.2 v₀ = r.1 → Strict.GoodRes K.dm.read r →
    r.1.succ ∈ₛ[K.dm.read] TyM.nat

/-- A value of a kind that can mean a number: a numeral, `S` of a value, an unknown, a sealed program (SS01's). -/
def numKind : Value → Bool
  | .zero | .succ _ | .abs _ | .sealed _ => true
  | _ => false

/-- **`SuccStrictG`'s CHECKER half** (lead94, split; CHECKER; SS01, gating): at a typed `S(u)`, the argument's type that
`expectTy _ Nat` passed is `Nat` itself, and its value is of a kind that can mean a number (so not `⊥`). -/
def SuccStrictC : Prop :=
  ∀ (n : Nat) (u : Term) (hu : Option Value) (st₀ st₁ st₂ : MState) (bh₁ bh₂ : Nat) (v₀ : Value) (T₀ : Option Value),
    Runs (Ochr.eval n true u hu) st₀ bh₁ (v₀, T₀) st₁ →
    Runs (Ochr.expectTy n "the argument of S" T₀ .tNat) st₁ bh₂ () st₂ →
    T₀ = some .tNat ∧ numKind v₀ = true

/-- **`SuccStrictG`'s MODEL half** (lead94, split; MODEL): from the checker half's conclusion (the argument typed `Nat`
itself, of a numeric kind), `Pre` with the argument in flight, the agreement at `Nat`, the meaning and the reference
result's goodness, the successor of the result is a number. FALSE AS STATED (lead94, by unfolding): at the value
`.sealed (.val ⊥)`, which every hypothesis admits (no clause of the invariant refuses a `⊥` inside a sealed program, and
its tail reads no hint, (WF16)), the meaning is the run of `.val ⊥`, which is `moved` (the reference's `.val ⊥` is good
at every type), `GoodRes` holds by its `moved` disjunct, and `Sem.succ moved` is the partly moved tuple `S(⊥…)`, no
number. Every other kind is a number: a numeral, `S` of a value (`Sem.succ` is never `moved`), an unknown (`ρ σ` a
member of its type, `TypedAssignment`, so whole). -/
def SuccStrictM : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (st₁ : MState) (v₀ : Value) (r : Res),
    numKind v₀ = true → Pre K ρ (st₁.withTempT v₀ (some .tNat)) → StrAgree K ρ .tNat r.2 →
    meanV K ρ φ r.2 v₀ = r.1 → Strict.GoodRes K.dm.read r →
    r.1.succ ∈ₛ[K.dm.read] TyM.nat

/-- **`SuccStrictG` from its two halves** (lead94): the consuming step is unchanged. -/
theorem succStrictG_of (hC : SuccStrictC) (hM : SuccStrictM) : SuccStrictG := by
  intro K ρ φ n u hu st₀ st₁ st₂ bh₁ bh₂ v₀ T₀ r h₁ h₂ hp hag hmean hgood
  obtain ⟨rfl, hk⟩ := hC n u hu st₀ st₁ st₂ bh₁ bh₂ v₀ T₀ h₁ h₂
  exact hM K ρ φ st₁ v₀ r hk hp (hag _ rfl) hmean hgood

/-- **The argument's meaning at `Nat` has the same successor** (model; see the header). RESTATED (lead92, docs/31 D437):
at a TOP-HINT-FREE value (no bare constructor, no sealed program with a hint-reading tail: the invariant's (WF10),
(WF16) at the argument's value in flight), where it is PROVED (`succMeanG`): such a value means the same at every hint.
As first stated, at every value, its truth leaned on a sealed program with a hint-reading tail that returns a number
meaning the same number at `Nat` as at the reference's type, which no hypothesis said. -/
def SuccMeanG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (ψ : Future) (R : TyS) (v : Value), Value.topHintFree K.Γ v = true →
    (meanV K ρ ψ R v).succ ∈ₛ[K.dm.read] TyM.nat →
    (meanV K ρ ψ (.plain TyM.nat) v).succ = (meanV K ρ ψ R v).succ

/-- **`SuccMeanG` PROVED** (lead92): a top-hint-free value means the same at every hint (`meanV_hintIndep`). -/
theorem succMeanG : SuccMeanG := fun K ρ ψ R v htf _ => by
  rw [meanV_hintIndep K ρ ψ v htf (.plain TyM.nat) R]

/-- **The value in flight becomes `S(v₀)`, as first stated: FALSE** (machine10's reading, lead27's record, docs/31 D185):
nothing stops `v₀` being a borrow in an untyped run (the checker's untyped run of `S(&x)` returns `S(borrow_l v)`,
`SuccGuards` below), and then the conclusion's state holds a borrow inside data in a temporary, which breaks the
invariant's first clause (`succFlight_old_breaks_wf1`, kernel-checked at every state with a frame). Kept as the record. -/
def SuccFlightG_old : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (n : Nat) (typed : Bool) (st₁ st' : MState)
    (v₀ : Value) (T₀ : Option Value) (s₁ : SState),
    Pre K ρ (st₁.withTempT v₀ T₀) → Rel K ρ φ π (st₁.withTempT v₀ T₀) s₁ → Strict.SGood K.dm K.Γ φ s₁ →
    Quiet st₁ st' →
    (typed = true → ∃ (st₂ : MState) (bh₂ : Nat),
      Runs (Ochr.expectTy n "the argument of S" T₀ .tNat) st₁ bh₂ () st₂ ∧ Kern st₂ st') →
    Pre K ρ (st'.withTempT (.succ v₀) (some .tNat)) ∧ Rel K ρ φ π (st'.withTempT (.succ v₀) (some .tNat)) s₁

/-- **The value in flight becomes `S(v₀)`** (mixed; see the header; RESTATED by lead27, docs/31 D185: `v₀` is not a
borrow, the hypothesis the first form lacked; WF1 at the premise already excludes a borrow below the root). RESTATED by
lead120 (17 December; `OPEN.md` row 73, lead119's attack): `v₀` holds no loan and no mark (`Machine.LF`), so no site:
without it the conclusion's `Rel.sites` failed at an argument holding a site of a live borrow (a sealed program holding
`loan_l`), since `S` moves the site inside the temporary (`.proj 0` prepended) while the reference's `lent` is unchanged.
`succ_coreG` supplies it from `EvalRetLFG` at the argument's run. RESTATED by lead153 (21 December; row 73, lead152's
attack): an untyped run keeps the argument's kernel (`typed = false → Kern st₁ st'`, from `SuccInvD`: the untyped `S`
runs nothing after its argument); without it `st'` was tied to `st₁` only by `Quiet`, which leaves `nextAbs` free. -/
def SuccFlightG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (n : Nat) (typed : Bool) (st₁ st' : MState)
    (v₀ : Value) (T₀ : Option Value) (s₁ : SState),
    (∀ l w, v₀ ≠ .borrow l w) → Machine.LF v₀ →
    -- lead138 (row 73, lead137's attack): the successor's meaning is a number (what `Rel.vok` asks of the new temporary
    -- `S(v₀)` at the closed reading; false untyped at `v₀ = ()` without it); `succ_coreG` holds it as its strict test
    (meanV K ρ (fun l => φ (π l)) (.plain TyM.nat) v₀).succ ∈ₛ[K.dm.read] TyM.nat →
    Pre K ρ (st₁.withTempT v₀ T₀) → Rel K ρ φ π (st₁.withTempT v₀ T₀) s₁ → Strict.SGood K.dm K.Γ φ s₁ →
    Quiet st₁ st' →
    (typed = true → ∃ (st₂ : MState) (bh₂ : Nat),
      Runs (Ochr.expectTy n "the argument of S" T₀ .tNat) st₁ bh₂ () st₂ ∧ Kern st₂ st') →
    -- lead153 (row 73, lead152's attack): untyped, the final state keeps `st₁`'s kernel (without it `st'` was tied to
    -- `st₁` only by `Quiet`, which leaves `nextAbs` free: (WF6) failed); `succ_coreG` holds it from `SuccInvD`
    (typed = false → Kern st₁ st') →
    Pre K ρ (st'.withTempT (.succ v₀) (some .tNat)) ∧ Rel K ρ φ π (st'.withTempT (.succ v₀) (some .tNat)) s₁

/-- **A typed `S`'s argument is not a borrow** (checker, NEW, lead27, docs/31 D185; UNREAD): a typed run of the
argument from a state meeting the checker's invariant, whose type passes `expectTy _ Nat`, returns no borrow. Read off
the code: a typed run returns a borrow only at a borrow type (`&p` returns `T.map .tRef`; a read returns the place's
stored type, and every binder stores a borrow at the type of what it bound: a `let` at its right-hand side's, a
parameter at its declared `&A`), and `conv (&A) Nat` fails. Its truth at every state `Pre` allows needs that the
invariant ties a binding holding a borrow to a borrow type, which is not one of its clauses (to be read). Guarded:
`S(&x)` and `S(y)` with `y : &Nat` are rejected typed (`SuccGuards`).
R3 (lead80, docs/31 D412): the argument's kind (`v₀.KindOf T₀`) is now a HYPOTHESIS, given by the induction hypothesis's
conclusion at the argument's run (the general statement's ninth change); what is left is that a typed run returns a
type (`EvalTypedTyG`) and that `expectTy` of `&A` against `Nat` fails (`ExpectRefNat`, PROVED). -/
def SuccArgNoBorrowT : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (n : Nat) (u : Term) (hu : Option Value) (st₀ st₁ st₂ : MState) (bh₁ bh₂ : Nat)
    (v₀ : Value) (T₀ : Option Value),
    Pre K ρ st₀ → Runs (Ochr.eval n true u hu) st₀ bh₁ (v₀, T₀) st₁ → v₀.KindOf T₀ →
    Runs (Ochr.expectTy n "the argument of S" T₀ .tNat) st₁ bh₂ () st₂ → ∀ l w, v₀ ≠ .borrow l w

/-- **The reference's `S` takes no borrow** (lead27, docs/31 D185): where the reference's `S(u)` succeeds (the untyped
step's entry condition, `hok`), `u`'s result carries no label. It was FALSE as first found: the reference means a borrow
by its content (`meanV`'s `.borrow` clause) and its `&x` returns the content's meaning with the label on the type
(`borrowPlace`), so `S(&x)` at `x : Nat` passed the strict test at `S`. By the lead's ruling (A) the reference's `S` now
fails on a labelled argument, so this is a lemma of the clause (`succRefNoLabel`, PROVED). -/
def SuccRefNoLabel : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (tl : Bool) (hint : TyS) (u : Term) (s : SState),
    K.D.flags (scopeOf s) (.succ u) = (false, false) → (runT K ρ φ tl hint (.succ u) s).isSome →
    ∀ r s₁, runT K ρ φ false u.succHint u s = some (r, s₁) → r.2.label = none

/-- **`SuccRefNoLabel`, PROVED** from the reference's `S` clause (`Column.runT_succ_label`). -/
theorem succRefNoLabel : SuccRefNoLabel := by
  intro K ρ φ tl hint u s hfl hok r s₁ hx
  cases hl : r.2.label with
  | none => rfl
  | some l => rw [runT_succ_label tl hint u s hfl hx hl] at hok; cases hok

/-- **The first form's conclusion fails at a borrow in flight** (kernel-checked, lead27): at every state with a frame,
`S(borrow_l w)` in a temporary breaks the invariant's first clause, so `Pre` fails there. With the guard below (the
checker's untyped run of `S(&x)` returns `S(borrow_0 (S(Z)))`) and machine10's reading that the premises hold there,
this is why `SuccFlightG_old` is false. -/
theorem succFlight_old_breaks_wf1 (st : MState) (hne : 0 < st.env.size) (l : Nat) (w : Value) (T? : Option Value) :
    ¬ WF1 (st.withTempT (.succ (.borrow l w)) T?).norm.env := by
  intro h
  obtain ⟨p, hp, hv⟩ := Machine.mem_values_iff.mp (mem_values_withTempT st _ T? hne)
  have h1 := h.1 p hp
  rw [hv] at h1
  exact h1 (by simp [Value.hasBorrow, Value.anyAtom])

/-- The reference's `&p` returns a result carrying a label, wherever it succeeds unerased (`borrowPlace`). -/
theorem borrowPlace_label {K : RunCtx} {φ : Future} {p : Place} {s s' : SState} {r : Res}
    (h : borrowPlace K φ p s = some (r, s')) : ∃ l, r.2.label = some l := by
  unfold borrowPlace at h
  simp only [bind, Option.bind] at h
  split at h
  · cases h
  · rename_i x hx
    dsimp only at h
    split at h
    · cases h
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      exact ⟨_, rfl⟩

theorem run_borrow_label {K : RunCtx} {ρ : Assignment} {φ : Future} {tl : Bool} {hint : TyS} {p : Place} {s s' : SState}
    {r : Res} (hfl : K.D.flags (scopeOf s) (.borrow p) = (false, false)) (h : runT K ρ φ tl hint (.borrow p) s = some (r, s')) :
    ∃ l, r.2.label = some l := by
  rw [runT] at h
  dsimp only at h
  rw [hfl] at h
  simp only [SM.erasedIf, SM.stmtIf, Bool.false_eq_true, if_false] at h
  split at h
  · rename_i r₁ s₁ h1
    split at h
    · obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
      exact borrowPlace_label (SM.guarded_some (SM.strictS_some h1).1).2
    · cases h
  · cases h

/-- **`S(&p)` FAILS in the reference** (the lead's ruling (A) on docs/31 D185; kernel-checked, every state and place where
the table erases neither): a borrow's result carries a label, and the reference's `S` refuses a labelled argument, as
the checker's typed run refuses `S(&x)` (`SuccGuards`). Before the ruling it succeeded at `x : Nat` (a borrow means its
content), while the checker's untyped run returns `S(borrow)`, which breaks the invariant. -/
theorem ref_succ_borrow_fails {K : RunCtx} {ρ : Assignment} {φ : Future} (tl : Bool) (hint : TyS) (p : Place)
    (s : SState) (hfl : K.D.flags (scopeOf s) (.succ (.borrow p)) = (false, false))
    (hflb : K.D.flags (scopeOf s) (.borrow p) = (false, false)) :
    runT K ρ φ tl hint (.succ (.borrow p)) s = none := by
  cases e : runT K ρ φ false (Term.borrow p).succHint (.borrow p) s with
  | none =>
    rw [runT_succ _ _ _ s hfl]
    unfold SM.strictS
    simp only [Bind.bind]
    rw [e]
  | some x =>
    obtain ⟨r, s₁⟩ := x
    obtain ⟨l, hl⟩ := run_borrow_label hflb e
    exact runT_succ_label tl hint _ s hfl e hl

namespace SuccGuards

open Ochr.Meaning.Regress.GenNeutralContent (isOk outSt outVal)

/-- One frame, `x ↦ σ0` at `Nat` (an unknown), read `.other`. -/
def bS : Binding := { hint := ⟨"x"⟩, ty := some .tNat, val := .abs 0, decl := .other }
def stS : MState := { env := #[{ binds := #[bS] }], nextAbs := 1, absTy := #[.tNat], absDecl := #[.other] }

-- `SuccStrictG`'s checker half at a concrete argument over an unknown: the typed run of the argument returns a type
-- (`Nat`), and `S(x)`'s typed run returns `S(σ0)` at `Nat`, `x` moved (the value in flight `SuccFlightG` changes)
#guard (outVal (Ochr.eval 100 true (.place (.var 0)) none) stS 100000).2 == some .tNat
#guard (outVal (Ochr.eval 100 true (.succ (.place (.var 0))) none) stS 100000) == (.succ (.abs 0), some .tNat)
#guard (outSt (Ochr.eval 100 true (.succ (.place (.var 0))) none) stS 100000).env[0]!.binds[0]!.val == .bot
-- untyped: the same value, no type checked
#guard (outVal (Ochr.eval 100 false (.succ (.place (.var 0))) none) stS 100000).1 == .succ (.abs 0)

/-- One frame, `x ↦ S(Z)` at `Nat`. -/
def bN : Binding := { hint := ⟨"x"⟩, ty := some .tNat, val := .succ .zero, decl := .other }
def stN : MState := { env := #[{ binds := #[bN] }] }
/-- One frame, `x ↦ S(Z)` at `Nat` lent to `y ↦ &x` at `&Nat`. -/
def stB : MState := { env := #[{ binds := #[{ bN with val := .loan 0 },
  { hint := ⟨"y"⟩, ty := some (.tRef .tNat), val := .borrow 0 (.succ .zero), decl := .ref .other }] }], nextLoan := 1 }

-- `S(&x)` from `x : Nat`, the regression of the lead's ruling (A) (docs/31 D185), on both sides: the checker's TYPED run
-- rejects (below), its UNTYPED run returns a borrow under `S` (`SuccFlightG_old`'s counterexample), and the reference now
-- FAILS (`ref_succ_borrow_fails`, kernel-checked at every state)
-- (`Value.exact` compares constructors; a wrong expectation, `S(S(Z))`, fails)
-- RE-RECORDED (mc12, the merge of main's D177): the UNTYPED run no longer returns `S(borrow_0 (S Z))`: D177 (A) refuses a
-- borrow as `S`'s argument in every run ("INTERNAL [Succ] …"), so the untyped run fails as the typed one does
#guard !isOk (Ochr.eval 100 false (.succ (.borrow (.var 0))) none) stN 100000
-- `SuccArgNoBorrowT`: the TYPED runs of `S(&x)` and of `S(y)` at `y : &Nat` are rejected (and `S(x)` is accepted, so the
-- guard distinguishes)
#guard !isOk (Ochr.eval 100 true (.succ (.borrow (.var 0))) none) stN 100000
#guard !isOk (Ochr.eval 100 true (.succ (.place (.var 0))) none) stB 100000
#guard isOk (Ochr.eval 100 true (.succ (.place (.var 0))) none) stN 100000

-- D150's attack (lead52, docs/31 D301): where the checker hands `S`'s argument the hint `Nat` (`argTakesHint`, the call's
-- test). Typed: exactly at the argument forms, `Term.argHinted` (a constructor, an embedded value, `rewrite`, `rewriteR`,
-- a hole), as the reference's `Term.succHint`. Untyped: only where the run reads it (`readsHint`): a bare constructor of
-- a declaration with parameters, not one whose parameters are written, not an embedded value, not `rewrite`.
/-- A declaration with a parameter, `Box(A) := MkBox(x : A)`. -/
def declBox : IndDecl := { name := "Box", params := [(⟨"A"⟩, .sort 1)], ctors := [("MkBox", [("x", .place (.var 0))])] }
def stBox : MState := { stS with inds := [declBox] }
def ctorBare : Term := .ctor "Box" 0 ⟨"MkBox"⟩ [] [.zero]
def ctorWritten : Term := .ctor "Box" 0 ⟨"MkBox"⟩ [.nat] [.zero]
def hinted (typed : Bool) (t : Term) : Bool := outVal (Ochr.argTakesHint 10 typed false t) stBox 1000
#guard [ctorBare, ctorWritten, .val .zero, .prim "rewrite" [.zero, .zero], .prim "hole" [], .zero, .place (.var 0)].map
  (hinted true) == [true, true, true, true, true, false, false]
#guard [ctorBare, ctorWritten, .val .zero, .prim "rewrite" [.zero, .zero], .prim "hole" [], .zero, .place (.var 0)].map
  (hinted false) == [true, false, false, false, false, false, false]
-- the reference's test is the typed one, form for form
#guard [ctorBare, ctorWritten, .val .zero, .prim "rewrite" [.zero, .zero], .prim "hole" [], .zero, .place (.var 0)].map
  Term.argHinted == [true, true, true, true, true, false, false]

end SuccGuards

/- `SuccHintUG` (main's D150, lead52, docs/31 D301: the untyped step at an argument form whose tail the reference reads
the hint at, a stated class) is DELETED (lead85, the general statement's eleventh change, docs/31 D427): an untyped
argument form handed no hint is open (`succArg_hintO`, from `argTakesHint_open`, PROVED), and the induction hypothesis's
open case runs it at the reference's own hint `Nat`; `succ_coreG` derives every case. -/

/-- **Where an untyped run hands an argument form no hint, the form is open** (lead85, D427; PROVED): `argTakesHint`
answers `false` in an untyped run at a constructor only where its parameters are written or its declaration (found in
the state's declarations, a prefix of the context's) has none. -/
theorem argTakesHint_open {Γ : List IndDecl} {n : Nat} {u : Term} {s s' : MState} {bh : Nat}
    (h : Runs (Ochr.argTakesHint n false false u) s bh false s') (hpre : s.inds <+: Γ) (ha : u.argHinted = true) :
    u.hintOpen Γ = true := by
  cases u with
  | val w => rfl
  | prim nm as => simpa [Term.hintOpen, Term.argHinted] using ha
  | ctor ty c hh ps as =>
    unfold Ochr.argTakesHint at h
    simp only [Bool.false_eq_true, ↓reduceIte] at h
    unfold Ochr.readsHint at h
    cases n with
    | zero => simp [Machine.runs_exhausted_iff] at h
    | succ n' =>
      simp only at h
      obtain ⟨d, st₁, b₁, hl, hp⟩ := Runs.bind_inv h
      obtain ⟨rfl, hf⟩ := runs_lookupInd_inv hl
      obtain ⟨he, -⟩ := Machine.runs_pure_inv' hp
      obtain ⟨l, rfl⟩ := hpre
      simp only [Term.hintOpen, List.find?_append, hf, Option.some_or]
      clear h hp hl; revert he; cases ps.isEmpty <;> cases d.params.isEmpty <;> decide
  | _ => simp [Term.argHinted] at ha

/-- `SuccArg.hint` with the open clause (lead85, D427; PROVED): in an untyped run, an argument form handed no hint is
open. -/
theorem succArg_hintO {Γ : List IndDecl} {n : Nat} {typed : Bool} {u : Term} {st₀ st₁ : MState} {bh₁ : Nat}
    {r : Value × Option Value} (h : Machine.SuccArg n typed u st₀ bh₁ r st₁) (hpre : st₀.inds <+: Γ) :
    ∃ hu : Option Value, (hu = none ∨ (hu = some Value.tNat ∧ u.argHinted = true)) ∧
      (typed = true → hu = if u.argHinted then some Value.tNat else none) ∧
      (typed = false → hu = none → u.argHinted = true → u.hintOpen Γ = true) ∧
      Runs (Ochr.eval n typed u hu) st₀ bh₁ r st₁ := by
  obtain ⟨bt, bh₀, hb, he⟩ := h
  obtain ⟨-, h1, h2⟩ := Machine.runs_argTakesHint hb
  refine ⟨_, ?_, fun ht => by rw [← h2 ht], ?_, he⟩
  · cases bt with
    | false => exact Or.inl rfl
    | true => exact Or.inr ⟨rfl, h1 rfl⟩
  · intro ht hn ha
    subst ht
    cases bt with
    | true => cases hn
    | false => exact argTakesHint_open hb hpre ha

section
variable {K : RunCtx} {φ : Future}

/-- `S`'s value holds no borrow. -/
theorem heldLabel_succ (v : Value) : Value.heldLabel (.succ v) = none := rfl

/-- **`S(u)`, at `evalCore`, in general.** -/
theorem succ_coreG (hST : SuccStrictG) (hSM : SuccMeanG) (hSF : SuccFlightG) (hNT : SuccArgNoBorrowT) (hRet : EvalRetLFG)
    (hc : Strict.FundCtx K)
    {ρ : Assignment} {m : Nat} {u : Term} (ih : IH K φ (m + 3)) :
    CoreSimK K ρ φ (m + 1) (.succ u) (fun st => 0 < st.env.size) := by
  intro st st' typed hint v T? s π hue hne hTY hm hctl htn htd hcd hp hrt hr hS hv hab het hcho hhb hec hnh hfl hok hD given hgc bh h
  -- `S(u)` does not read the given type (D157)
  rw [GivenFree.succ] at h
  obtain ⟨st₀, st₁, v₀, T₀, bh₁, hk₀, hm₀, htn₀, htd₀, hu₀, rfl, rfl, hq, hme, hDb, hty, hkU⟩ :=
    Machine.succInvD m typed u hint st st' bh v T? htn htd h
  -- D150: the hint `u` ran at (`argTakesHint`), and the reference's clause's (`Term.succHint`) give one run of `u` up to
  -- its result's type: equal hints (typed; untyped at a handed hint or a term that is no argument form), or a tail
  -- that reads no hint (`runT_hintIndep`)
  -- lead85 (the general statement's eleventh change, D427): an untyped argument form handed no hint is open, and the
  -- induction hypothesis's open case runs it at the reference's own hint, `Nat`; elsewhere at the checker's (`Hs`)
  obtain ⟨hu, hcase, htyH, hopen, hu₀⟩ := succArg_hintO (Γ := K.Γ) hu₀ (hp.of_kern hk₀).ctx.inds
  obtain ⟨Hs, hHs⟩ : ∃ Hs : TyS,
      Hs = if typed = false ∧ hu.isNone = true ∧ u.argHinted = true then u.succHint else hintM K ρ hu := ⟨_, rfl⟩
  have hagree : ∀ s', (runT K ρ φ false Hs u s').map resVS = (runT K ρ φ false u.succHint u s').map resVS := by
    intro s'
    by_cases hO : typed = false ∧ hu.isNone = true ∧ u.argHinted = true
    · rw [hHs, if_pos hO]
    rw [hHs, if_neg hO]
    by_cases heq : hintM K ρ hu = u.succHint
    · rw [heq]
    · have hfree : Term.tailHintFree K.Γ u = true := by
        cases typed with
        | true =>
          exfalso; apply heq; rw [htyH rfl]
          cases ha : u.argHinted <;> simp [Term.succHint, ha] <;> rfl
        | false =>
          cases hf : Term.tailHintFree K.Γ u
          · exfalso
            rcases hcase with rfl | ⟨rfl, ha⟩
            · cases ha : u.argHinted
              · exact heq (by simp [Term.succHint, ha]; rfl)
              · exact hO ⟨rfl, rfl, ha⟩
            · exact heq (by simp [Term.succHint, ha]; rfl)
          · rfl
      exact runT_hintIndep K ρ φ false u hfree _ _ s'
  have hsz₀ : st₀.env.size = st.env.size := (ColumnC.size_of_erase hk₀.env).symm
  have hnh' : u.hasHolePrim = false := by simpa [Term.hasHolePrim] using hnh
  have hab' : u.absBelow st₀.absTy.size := fun σ hσ => by
    rw [← hk₀.absTy]; exact hab σ (by simpa [Term.anyAtom] using hσ)
  -- the untyped entry condition, at `u`
  have hokU : typed = false → (runT K ρ φ st₀.tailNext Hs u s).isSome := fun ht => by
    have hs := hok ht
    rw [runT_succ _ _ u s hfl] at hs
    rw [htn₀]
    have e2 := congrArg Option.isSome (hagree s)
    simp only [Option.isSome_map] at e2
    rw [e2]
    unfold SM.strictS at hs
    simp only [Bind.bind] at hs
    cases e : runT K ρ φ false u.succHint u s with
    | none => rw [e] at hs; simp at hs
    | some _ => rfl
  have hHB : HintBelow hu st₀.absTy.size := by
    rcases hcase with rfl | ⟨rfl, -⟩
    · exact hintBelow_none _
    · intro T e σ hσ; cases e
      have : ∀ σ, Value.tNat.hasAbs σ = false := fun _ => rfl
      rw [this] at hσ; cases hσ
  -- the argument starts clean: the start's kernel, the argument's values, and the hint none or `Nat` (closed)
  have hHC : OptTyClean st₀.absTy.size hu := by
    rcases hcase with rfl | ⟨rfl, -⟩
    · exact optTyClean_none _
    · intro T e; cases e; exact tyClean_of_closed (by decide) (by decide)
  have hOu : OutL K ρ φ π st₀ st₁ s (runT K ρ φ st₀.tailNext Hs u) v₀ T₀ u ∧ Kept st₀ st₁ ∧ v₀.KindOf T₀ := by
    by_cases hO : typed = false ∧ hu.isNone = true ∧ u.argHinted = true
    · -- the open case (D427)
      obtain ⟨rfl, hn, ha⟩ := hO
      have hn' : hu = none := Option.isNone_iff_eq_none.mp hn
      subst hn'
      exact (ih m (by omega) K.Δ ρ).2.2 K.uc u (hopen rfl rfl ha) st₀ st₁ Hs v₀ T₀ s π (hue.mono (by simp [hsz₀]))
        (hm.of_kern hk₀ hm₀) (by omega) (.inl htd₀) (hp.of_kern hk₀) (hrt.of_kern hk₀) (hr.of_kern hk₀) hS
        (by simpa [Term.valsOk] using hv) hab' ((het.sub (fun σ hσ => by simpa [Term.anyAtom] using hσ)).of_absTy hk₀.absTy.symm) (hcho.of_imp (fun _ h => by simp_all [Ochr.Term.headOnlyN]))
        ⟨(hec.of_kern hk₀).clean, by simpa [Term.valsOk] using hec.vals, .of_optTyClean hHC⟩ hnh' (hokU rfl)
        (hDb K.D hD) none (optTyClean_none _) bh₁ hu₀
    · have hH : Hs = hintM K ρ hu := by rw [hHs, if_neg hO]
      rw [hH] at hokU ⊢
      exact (ih m (by omega) K.Δ ρ).1 K.uc u st₀ st₁ typed hu v₀ T₀ s π (hue.mono (by simp [hsz₀])) (hm.of_kern hk₀ hm₀) (fun _ => htn₀)
        (by omega) (.inl htd₀) (hp.of_kern hk₀) (hrt.of_kern hk₀) (hr.of_kern hk₀) hS (by simpa [Term.valsOk] using hv) hab'
        ((het.sub (fun σ hσ => by simpa [Term.anyAtom] using hσ)).of_absTy hk₀.absTy.symm) (hcho.of_imp (fun _ h => by simp_all [Ochr.Term.headOnlyN])) hHB
        ⟨(hec.of_kern hk₀).clean, by simpa [Term.valsOk] using hec.vals, .of_optTyClean hHC⟩ hnh' hokU
        (hDb K.D hD) none (optTyClean_none _) bh₁ hu₀
  replace hOu := outGK_of_outLK hOu
  rw [htn₀] at hOu
  obtain ⟨⟨ρ₁, Δ₁, π₁, r, s₁, he₁, hx, hmean, hagr, hlab, hp₁, hr₁, hglu, hTu⟩, hK₁, hkind₁⟩ := hOu
  have hxI : runT K ρ φ false Hs u s = some (r, s₁) := hx
  obtain ⟨hgu, -, -, hS₁⟩ := Strict.fund_all hc u (valsP_of_E (by simpa [Term.valsOk] using hv)) false _ s s₁ r hS hxI
  -- the clause's run of `u`: the same value, label and state
  obtain ⟨r', hx', hr'1, hr'l⟩ : ∃ r' : Res, runT K ρ φ false u.succHint u s = some (r', s₁) ∧ r'.1 = r.1 ∧
      r'.2.label = r.2.label := by
    have e2 := hagree s
    rw [hxI] at e2
    cases e : runT K ρ φ false u.succHint u s with
    | none => rw [e] at e2; cases e2
    | some x =>
      rw [e] at e2
      obtain ⟨r', s'⟩ := x
      simp only [Option.map_some, Option.some.injEq, resVS, Prod.mk.injEq] at e2
      obtain ⟨h1, h2, rfl⟩ := e2
      exact ⟨r', rfl, h1.symm, h2.symm⟩
  -- the argument carries no borrow: typed, by the checker's fact; untyped, by the reference's success (`hok`: since
  -- the lead's ruling (A) the reference's `S` fails on a labelled argument)
  have hrl : r.2.label = none := by
    cases typed with
    | true =>
      obtain ⟨st₂, bh₂, hx₂, -⟩ := hty rfl
      have hnb := hNT K ρ m u hu st₀ st₁ st₂ bh₁ bh₂ v₀ T₀ (hp.of_kern hk₀) hu₀ hkind₁ hx₂
      rw [hlab]
      cases v₀ with
      | borrow l w => exact absurd rfl (hnb l w)
      | _ => rfl
    | false => rw [← hr'l]; exact succRefNoLabel K ρ φ st.curTail (hintM K ρ hint) u s hfl (hok rfl) r' s₁ hx'
  have hnb : ∀ l w, v₀ ≠ .borrow l w := by
    intro l w e
    rw [hlab, e] at hrl
    cases hrl
  -- the reference's `S(u)`, where its strict test passes
  have hcl : ∀ (hmem : r.1.succ ∈ₛ[K.dm.read] TyM.nat),
      runT K ρ φ st.curTail (hintM K ρ hint) (.succ u) s = some ((r.1.succ, .plain TyM.nat), s₁) := fun hmem => by
    rw [runT_succ_of _ _ u s hfl hx' (by rw [hr'l]; exact hrl), hr'1]
    unfold SM.strictS
    exact if_pos hmem
  -- the strict test
  have hmem : r.1.succ ∈ₛ[K.dm.read] TyM.nat := by
    cases typed with
    | false =>
      have hs := hok rfl
      rw [runT_succ_of _ _ u s hfl hx' (by rw [hr'l]; exact hrl), hr'1] at hs
      unfold SM.strictS at hs
      rcases Classical.em (r.1.succ ∈ₛ[K.dm.read] TyM.nat) with hn | hn
      · exact hn
      · exfalso
        simp [TyS.plain, hn] at hs
    | true =>
      obtain ⟨st₂, bh₂, hx₂, -⟩ := hty rfl
      exact hST { K with Δ := Δ₁ } ρ₁ (fun l => φ (π₁ l)) m u hu st₀ st₁ st₂ bh₁ bh₂ v₀ T₀ r hu₀ hx₂ hp₁ (fun T e => hagr T e hue.agree) hmean hgu
  have hrun := hcl hmem
  have hmv0 : (meanV { K with Δ := Δ₁ } ρ₁ (fun l => φ (π₁ l)) (.plain TyM.nat) v₀).succ = r.1.succ := by
    -- the argument's value in flight is top-hint-free: the invariant's (WF10), (WF16) at it
    have hne₁ : 0 < st₁.env.size := by
      have h1 := hK₁.size; have h2 := ColumnC.size_of_erase hk₀.env; omega
    have hvm := mem_values_withTempT st₁ v₀ T₀ hne₁
    have hi := hp₁.inv
    have htf : Value.topHintFree K.Γ v₀ = true :=
      topHintFree_of K.Γ v₀ (hi.2.2.2.2.2.2.1 v₀ hvm) (hi.2.2.2.2.2.2.2.2.2.2.2.1 v₀ hvm)
    rw [hSM { K with Δ := Δ₁ } ρ₁ (fun l => φ (π₁ l)) r.2 v₀ htf (by rw [hmean]; exact hmem), hmean]
  have hmv : meanV { K with Δ := Δ₁ } ρ₁ (fun l => φ (π₁ l)) (.plain TyM.nat) (.succ v₀) = r.1.succ := by
    rw [meanV]; exact hmv0
  -- lead120 (row 73): the argument's value holds no loan and no mark: an evaluation's returned value from a clean start
  have hLF : Machine.LF v₀ := by
    have hvU : u.valsOk (EmbOk K.Γ) := by simpa [Term.valsOk] using hec.vals
    exact (eval_waitOk hRet (hec.clean.of_kern hk₀)
      ⟨hab', valsOk_mono (fun _ hv => EmbOk.refOk hv) u hvU, embOk_bbr hvU⟩ hHC hu₀).1
  obtain ⟨hpF, hrF⟩ := hSF { K with Δ := Δ₁ } ρ₁ φ π₁ m typed st₁ st' v₀ T₀ s₁ hnb hLF (by rw [hmv0]; exact hmem) hp₁ hr₁ hS₁ hq hty hkU
  have hkept : Kept st st' := by
    refine ⟨hm₀.trans (hK₁.mode.trans hme), ?_, ?_, ?_, ?_⟩
    · rw [← ColumnC.size_of_erase hq.env, hK₁.size, hsz₀]
    · rw [← ColumnC.topReadings_of_erase hq.env, hK₁.top, ColumnC.topReadings_kern hk₀.symm]
    · rw [← hq.recStack, hK₁.stack, ← hk₀.recStack]
    · rw [← hq.liveScope, hK₁.live, ← hk₀.liveScope]
  refine ⟨⟨ρ₁, Δ₁, π₁, (r.1.succ, .plain TyM.nat), s₁, ⟨?_, ?_, ?_, ?_⟩, hrun, hmv, fun T hT _ => ?_,
    by rw [heldLabel_succ]; rfl, hpF, hrF, by rw [← hq.goal, hglu, ← hk₀.goal],
    -- the twelfth change: the argument's clause, then `S`'s wrap (a quiet stretch: Ω as it was)
    (TempsMean.of_kern (Kern.rfl' _) hk₀ (TempsMean.refl _ _ _ _ _)).trans' (hTu.trans' (TempsMean.of_eraseEq hq.env))⟩,
    hkept,
    Value.KindOf.of_notBorrow fun _ _ e => by cases e⟩
  · rw [hk₀.absTy]; exact Nat.le_trans he₁.abs hq.absSize
  · rw [hk₀.nextLoan]; exact Nat.le_trans he₁.lab hq.nextLoan
  · intro σ hσ; rw [hk₀.absTy] at hσ; exact he₁.agree σ hσ
  · intro l hl; rw [hk₀.nextLoan] at hl; exact he₁.ren l hl
  · cases hT; exact strAgree_tNat

/-- **The step for `S(u)`, in general**: from the induction hypothesis, at every fuel, `Δ` and assignment, for every
argument, typed or untyped, `EvalSimK` from a state with a frame where the table reads `S(u)` as neither `.any` nor a
proof (so it leaves it unerased). ASSUMES 4 facts (lead85, D427: `SuccHintUG` DELETED, its class derived by the induction
hypothesis's open case): `SuccStrictG` (mixed, typed), `SuccMeanG` (model), `SuccFlightG`
(mixed, restated by lead27: the argument is not a borrow), `SuccArgNoBorrowT` (checker, typed; unread); and
`Strict.FundCtx K`. The untyped half's "not a borrow" is the reference's own strict test since the lead's ruling (A)
(`succRefNoLabel`, proved; docs/31 D185). -/
theorem stepSucc (hST : SuccStrictG) (hSM : SuccMeanG) (hSF : SuccFlightG) (hNT : SuccArgNoBorrowT) (hRet : EvalRetLFG)
    (hc : Strict.FundCtx K) :
    ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (u : Term),
      EvalSimK { K with Δ := Δ } ρ φ n (.succ u)
        (fun st => 0 < st.env.size ∧ K.D.declOf (DecideScope.topReadings st) (.succ u) ≠ .any ∧
          (K.D.declOf (DecideScope.topReadings st) (.succ u)).isProof = false) := by
  intro n ih Δ ρ u
  by_cases hn : n < 3
  · intro st st' typed hint v T? s π hue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ given _ bh h
    exact absurd h (Machine.evalLow n typed _ hint st st' bh _ hn (fun w e => by cases e))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 2 := ⟨n - 3, by omega⟩
  have hc' : CoreSimK { K with Δ := Δ } ρ φ (m + 1) (.succ u)
      (fun st => 0 < st.env.size ∧ K.D.declOf (DecideScope.topReadings st) (.succ u) ≠ .any ∧
        (K.D.declOf (DecideScope.topReadings st) (.succ u)).isProof = false) :=
    fun st st' typed hint v T? s π hue hP => succ_coreG (K := { K with Δ := Δ }) hST hSM hSF hNT hRet ⟨hc.globals, hc.sorts⟩ ih
      st st' typed hint v T? s π hue hP.1
  exact eval_of_coreK (K := { K with Δ := Δ }) Machine.evalInvD
    (fun a b hk _ ha => ⟨by rw [← ColumnC.size_of_erase hk.env]; exact ha.1,
      by rw [← ColumnC.topReadings_kern hk]; exact ha.2⟩)
    (fun w e => by cases e) (fun f as h e => by cases e) (fun st hst => hst.2) hc'

end

end Ochr.Meaning.Steps.Form.Master
