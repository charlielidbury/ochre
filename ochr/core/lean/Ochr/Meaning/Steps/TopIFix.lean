import Ochr.Meaning.Steps.TopILinks

/-!
# The acceptance test at `Idn`: `FixNG` (the nine links of a function without `by`; lead51, docs/31 D298 on)

`FixNG` at `Idn`'s program, the witness the inversion of `Idn`'s check (`I_check_inv`): `FixNCheckAt` (the inversion,
but for its `KeepsTab` clause, the whole-machine fact `KeepsTabFixI`), `FixFitsAt`, `FixNStartAt`, `FixNCongrAt`,
`FixNLeafAt` (from the three named leaf facts), `FixNStableAt`, `FixPartsAt`, `FixClosedAt`, `FixFlagAt`.
-/

namespace Ochr.Meaning.Steps.Form.Top.IT

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master
open Ochr.Consistency Ochr.Meaning.Assembly
open Ochr.Meaning.Steps.Form.Top.Leaf (LeafReturnG LeafConvG LeafPopG)
open Ochr.Meaning.Steps.Form.ColumnI (nB unitB stI)

/-- **`checkFix`'s continuation keeps the tables' invariant**, at `Idn`'s name (MACHINE; the clause of `FixNCheckAt` that
`TailAt` asks of every continuation, `KeepsTab`; the same whole-machine fact as `KeepsTabFixR` at `R`, owed by the
machine lane since docs/31 D250). -/
def KeepsTabFixI : Prop := ∀ (n : Nat) (v T : Value), KeepsTab (fixCont n "Idn" none v T)

/-- The function's generic start state is clean (`StClean`, the clause `TailAt` asks since docs/31 D311): the slot `()`
at `Unit`, `n ↦ σ0` at `Nat`, `σ0 : Nat`, the goal `Nat`, no global. -/
theorem stClean_st0I (I : List IndDecl) (u : Nat) : StClean (st0I I u) := by
  have hnat : TyClean 1 .tNat := tyClean_of_closed (by decide) (by decide)
  have hunit : TyClean 1 .tUnit := tyClean_of_closed (by decide) (by decide)
  have hu : TyClean 1 .unit := tyClean_of_closed (by decide) (by decide)
  have ha : ValClean 1 (.abs 0) :=
    ⟨fun σ h => by simp [Value.hasAbs, Value.anyAtom, BEq.beq, Value.beq] at h; omega, by decide⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro fr hfr
    simp [st0I, stI, Env.erase, Frame.erase] at hfr
    rcases hfr with rfl | rfl
    · simp
    · refine ⟨by simp, ?_⟩
      intro b hb
      simp [unitB, nB] at hb
      rcases hb with rfl | rfl
      · exact ⟨⟨hu.1, rfl⟩, fun T e => by cases e; exact hunit, fun P ws j e => by cases e⟩
      · exact ⟨⟨ha, rfl⟩, fun T e => by cases e; exact hnat, fun P ws j e => by cases e⟩
  · intro T hT; simp [st0I, stI] at hT; subst hT; exact hnat
  · intro G hG; simp [st0I, stI] at hG; subst hG; exact hnat
  · intro σ r h; simp [st0I, stI] at h
  · intro σ r h; simp [st0I, stI] at h
  · intro m σ h; simp [st0I, stI] at h
  · exact ⟨fun g hg' => by simp [st0I, stI] at hg', by first | rfl | simp [CounterAligned, st0I, stI]⟩

/-- **`FixNG` at `Idn`'s program** (PROVED but for `KeepsTabFixI`, itself PROVED, `keepsTabFixI`, `KeepsCleanFix`, NOT
proved, docs/31 D309, and the three leaf facts): the witness of `Idn`'s
check inverted (`I_check_inv`, `start = none`: `Idn` returns data), and the nine links. -/
theorem fixNG_I (hkt : KeepsTabFixI) (hkc : KeepsCleanFix) (hRet : LeafReturnG) (hConv : LeafConvG) (hPop : LeafPopG) (dm : DataModel)
    {items : List Item} (hr : ResolvesTo pq F items) :
    FixNG dm (chainDecisions F) (indsOf {} F items) F items := by
  intro P d st' hin _ _ hrun _ hfaith hcov hΓP
  obtain ⟨rfl, hPg, hPm⟩ := atStage_I hr hin
  have hrun' := hrun
  rw [hPg] at hrun'
  obtain ⟨n, bh, u, st₁, pt, hct, hg1, hi1, hg', hi'⟩ := I_check_inv hrun'
  refine ⟨⟨n, st0I P.inds u, st₁, bh, false, none⟩, ?_, fixFits_I P st',
    fixNStart_I (hsl := fun d hd => Ochr.Meaning.Steps.Form.Top.sortLe_indsOf {} F items d (hΓP.subset hd)) hPg hPm hfaith hcov hΓP
      (fun d hd => Ochr.Meaning.Steps.Form.Top.noRef_indsOf {} F items d (hΓP.subset hd)) _ u rfl hg1 hi1, fixNCongr_I P _, fixNLeaf_I hRet hConv hPop P _ rfl,
    fixNStable_I P st' _, fixParts_I P st', fixClosed_I, fixFlag_I P st'⟩
  exact ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, (by show 0 < 2; omega), rfl, by rw [hPg]; rfl, rfl, ⟨pt, hct⟩,
    fun v T => RT.grows_fixCont n "Idn" none v T, fun v T => hkt n v T, (hkc n "Idn").from _, stClean_st0I P.inds u,
    valsOk_of_valFree _ _ (by decide), by rw [hg', hPg]; rfl, by rw [hg']; rfl⟩

end Ochr.Meaning.Steps.Form.Top.IT
