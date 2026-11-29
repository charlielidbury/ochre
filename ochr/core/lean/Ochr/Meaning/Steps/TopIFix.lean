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

/-- **`checkFix`'s continuation keeps the tables' invariant**, at `Idn`'s name (MACHINE; the clause of `FixNCheckAt` that
`TailAt` asks of every continuation, `KeepsTab`; the same whole-machine fact as `KeepsTabFixR` at `R`, owed by the
machine lane since docs/31 D250). -/
def KeepsTabFixI : Prop := ∀ (n : Nat) (v T : Value), KeepsTab (fixCont n "Idn" none v T)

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
  obtain ⟨n, bh, u, st₁, hct, hg1, hi1, hg', hi'⟩ := I_check_inv hrun'
  refine ⟨⟨n, st0I P.inds u, st₁, bh, false, none⟩, ?_, fixFits_I P st',
    fixNStart_I hPg hPm hfaith hcov hΓP _ u rfl hg1 hi1, fixNCongr_I P _, fixNLeaf_I hRet hConv hPop P _ rfl,
    fixNStable_I P st' _, fixParts_I P st', fixClosed_I, fixFlag_I P st'⟩
  exact ⟨⟨rfl, rfl, rfl⟩, rfl, (by show 0 < 2; omega), rfl, by rw [hPg]; rfl, rfl, hct,
    fun v T => RT.grows_fixCont n "Idn" none v T, fun v T => hkt n v T, hkc n "Idn" none, by rw [hg', hPg]; rfl, by rw [hg']; rfl⟩

end Ochr.Meaning.Steps.Form.Top.IT
