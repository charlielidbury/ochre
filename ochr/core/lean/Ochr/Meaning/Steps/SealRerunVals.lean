import Ochr.Meaning.Steps.UnderCheck

/-!
# `SealRerunG`'s entry condition on embedded values at a real re-run (lead78, docs/31 D396)

`SealRerunG` (the re-run of a sealed program, `Steps/UnderCheck.lean`) assumes the text's `valsOk ValsP`. Before the
model's eleventh change that was FALSE at every [Close] text embedding a type value, `⋆` or a sealed program (docs/31
D395: one gated run in nine). Now `ValsP` there is a theorem (`Strict.valsP_of_hintTested`), a constructor value is
strict already (`valsP_ind`), and a global is the context's (`valsP_gfn`). So at a [Close] text whose arguments are
of those kinds, the hypothesis holds OUTRIGHT, given the context.

The instance: `ArrayLemmas.CountJoin`, the closed-off call `WAdd(Zero, ⌈Count(σ0, σ1, σ4)⌉)` re-run unchecked inside a
match (the sweep's V02 example under D395, class "a sealed program, not of Π type, a call's argument, unchecked"). Its
text is `.call (.val (.gfn "WAdd")) [.val Zero, .val ⌈Count(σ0, σ1, σ4)⌉] true` (`closeCall`'s `C`: head and
arguments values, the head call marked).
-/

namespace Ochr.Meaning.Strict

open Ochr Ochr.Meaning

section
variable {K : RunCtx} {ρ : Assignment} {φ : Future}

/-- **`ValsP` at a constructor value** (PROVED): the `.val` clause is strict there (D83 row 8), so a successful run
returns a member. -/
theorem valsP_ind (ty : String) (c : Nat) (hd : Hint) (ps fs : List Value) : ValsP K ρ φ (.ind ty c hd ps fs) := by
  intro tl hint s s' r hs h
  rw [runT_val_def' (hv := curVal_of_runT_val (by rw [h]; rfl))] at h
  have hr := strictVal_some h
  simp only [strictVal] at h
  split at h
  · cases h
  · unfold SM.strictS at h
    simp only [pure] at h
    split at h
    · obtain ⟨rfl, rfl⟩ := hr
      exact ⟨.inl ‹_›, (fun l h' => by cases h'), (fun l h' => by cases h'), hs⟩
    · cases h

/-- **`ValsP` at a global** (PROVED, given the context): a global's meaning is good (`FundCtx.globals`). -/
theorem valsP_gfn (hc : FundCtx K) (n : String) : ValsP K ρ φ (.gfn n) := by
  intro tl hint s s' r hs h
  rw [runT_val_def' (hv := curVal_of_runT_val (by rw [h]; rfl))] at h
  obtain ⟨rfl, rfl⟩ := strictVal_some h
  rw [meanV]  -- REFOUND (lead99): meanV at the value's clause by its equation
  exact ⟨(hc.globals n).1, (fun l h' => by cases h'), (fun l h' => by cases h'), hs⟩

/-- **`ValsP` at `0`** (PROVED, by the clause): `0` is a member of `Nat`. -/
theorem valsP_zero : ValsP K ρ φ .zero := by
  intro tl hint s s' r hs h
  rw [runT_val_def' (hv := curVal_of_runT_val (by rw [h]; rfl))] at h
  obtain ⟨rfl, rfl⟩ := strictVal_some h
  rw [meanV]  -- REFOUND (lead99): meanV at the value's clause by its equation
  exact ⟨.inl ⟨0, rfl⟩, (fun l h' => by cases h'), (fun l h' => by cases h'), hs⟩

/-- **`ValsP` at `()`** (PROVED, by the clause). -/
theorem valsP_unit : ValsP K ρ φ .unit := by
  intro tl hint s s' r hs h
  rw [runT_val_def' (hv := curVal_of_runT_val (by rw [h]; rfl))] at h
  obtain ⟨rfl, rfl⟩ := strictVal_some h
  rw [meanV]  -- REFOUND (lead99): meanV at the value's clause by its equation
  exact ⟨.inl ⟨(), rfl⟩, (fun l h' => by cases h'), (fun l h' => by cases h'), hs⟩

/-- **`ValsP` at `⊥`** (PROVED, by the clause): `moved` is good at every type. -/
theorem valsP_bot : ValsP K ρ φ .bot := by
  intro tl hint s s' r hs h
  rw [runT_val_def' (hv := curVal_of_runT_val (by rw [h]; rfl))] at h
  obtain ⟨rfl, rfl⟩ := strictVal_some h
  rw [meanV]  -- REFOUND (lead99): meanV at the value's clause by its equation
  exact ⟨.inr (.inl rfl), (fun l h' => by cases h'), (fun l h' => by cases h'), hs⟩

/-- **`ValsP` at an unknown** (PROVED from its membership in its type in the context, which `EmbTyped`'s `TypedAt`
gives at the state's reading of the stored type). -/
theorem valsP_abs {σ : Nat} (hm : ρ σ ∈ₛ[K.dm.read] (K.Δ σ).m) : ValsP K ρ φ (.abs σ) := by
  intro tl hint s s' r hs h
  rw [runT_val_def' (hv := curVal_of_runT_val (by rw [h]; rfl))] at h
  obtain ⟨rfl, rfl⟩ := strictVal_some h
  rw [meanV]  -- REFOUND (lead99): meanV at the value's clause by its equation
  exact ⟨.inl hm, (fun l h' => by cases h'), (fun l h' => by cases h'), hs⟩

end

end Ochr.Meaning.Strict

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning

/-- **`SealRerunG`'s hypothesis `t.valsOk ValsP` at `ArrayLemmas.CountJoin`'s re-run** (PROVED, given the context;
was FALSE under the old `.val` clause): the text `WAdd(Zero, ⌈Count(σ0, σ1, σ4)⌉)`, any constructor value for `Zero`
and any text for the sealed argument. -/
theorem valsOk_countJoin_rerun {K : RunCtx} {ρ : Assignment} {φ : Future} (hc : Strict.FundCtx K)
    (ty : String) (c : Nat) (hd : Hint) (ps fs : List Value) (cnt : Term) :
    (Term.call (.val (.gfn "WAdd")) [.val (.ind ty c hd ps fs), .val (.sealed cnt)] true).valsOk
      (Strict.ValsP K ρ φ) :=
  ⟨⟨Strict.valsP_gfn hc "WAdd", trivial⟩, ⟨Strict.valsP_ind ty c hd ps fs, trivial⟩,
    ⟨Strict.valsP_of_hintTested rfl, trivial⟩, trivial⟩

end Ochr.Meaning.Steps.Form.Master

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning

/-- **`SealRerunG`'s hypothesis `t.valsOk ValsP` at `Nats.AddMZero`'s re-run** (RULING-78-VAL 4(ii); PROVED given the
context; FALSE under the old `.val` clause, at `(0 : Nat)`'s type): the closed-off text `let c1 = (0 : Nat); AddM(&c1,
0); c1` (`closeCall`'s cell at the borrowed content's type, re-run once the content is refined to `0`). -/
theorem valsOk_addMZero_rerun {K : RunCtx} {ρ : Assignment} {φ : Future} (hc : Strict.FundCtx K) (x : Hint) (p : Place) :
    (Term.letIn x (.ascribe (.val .zero) (.val .tNat))
      (.seq (.call (.val (.gfn "AddM")) [.borrow p, .val .zero] true) (.place p))).valsOk (Strict.ValsP K ρ φ) :=
  ⟨⟨⟨Strict.valsP_zero, trivial⟩, ⟨Strict.valsP_of_tyVal rfl, trivial⟩⟩,
    ⟨⟨⟨Strict.valsP_gfn hc "AddM", trivial⟩, trivial, ⟨Strict.valsP_zero, trivial⟩, trivial⟩, trivial⟩⟩

end Ochr.Meaning.Steps.Form.Master
