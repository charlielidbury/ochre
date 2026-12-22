import Ochr.Meaning.Steps.TopRCheck
import Ochr.Meaning.Steps.MachineClean

/-!
# The acceptance test at `R`: the function's eight links (`FixG`; lead46, docs/31 D259 on)

`FixG` at `R`'s program, every link proved, the witness the inversion of `R`'s check (`R_check_inv`). One clause is
assumed: that `checkFix`'s continuation keeps the tables' invariant at every value and type (`KeepsTab`, a clause of
`FixCheckAt` that `TailAt` asks of every continuation; a whole-machine fact, owed by the machine lane since D250, not a
fact about `R`).
-/

namespace Ochr.Meaning.Steps.Form.Top.RT

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master
open Ochr.Consistency Ochr.Surface Ochr.Meaning.Assembly
open Ochr.Meaning.Steps.Form.ColumnR
open Ochr.Meaning.Steps.Form.ColumnI (piNat nB)

/-- **`checkFix`'s continuation keeps the tables' invariant** (MACHINE; the clause of `FixCheckAt` that `TailAt` asks of
every continuation, `KeepsTab`; a whole-machine fact, owed by the machine lane since docs/31 D250: `fixCont` runs [Return],
the frame's pop and the conversion, which reach the whole machine). At `R`'s name. -/
def KeepsTabFixR : Prop := ∀ (n : Nat) (v T : Value), KeepsTab (fixCont n "R" none v T)

/-- `R`'s generic start state is clean (`StClean`; the clause `TailAt` asks since docs/31 D311): `R`'s binding of itself
and its global (`gfn "R"` at `piNat`), `n ↦ σ0` at `Nat`, `σ0 : Nat`, the goal `Nat`. -/
theorem stClean_st0R (I : List IndDecl) (u : Nat) : StClean (st0R I u) := by
  have hpi : TyClean 1 piNat := tyClean_of_closed (by decide) (by decide)
  have hg : TyClean 1 (.gfn "R") := tyClean_of_closed (by decide) (by decide)
  have hnat : TyClean 1 .tNat := tyClean_of_closed (by decide) (by decide)
  have ha : ValClean 1 (.abs 0) :=
    ⟨fun σ h => by simp [Value.hasAbs, Value.anyAtom, BEq.beq, Value.beq] at h; omega, by decide⟩
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro fr hfr
    simp [st0R, envU, Env.erase, Frame.erase] at hfr
    rcases hfr with rfl | rfl
    · simp
    · refine ⟨by simp, ?_⟩
      intro b hb
      simp [selfRu, selfR, nB] at hb
      rcases hb with rfl | rfl
      · exact ⟨⟨hg.1, rfl⟩, fun T e => by cases e; exact hpi, fun P ws j e => by cases e⟩
      · exact ⟨⟨ha, rfl⟩, fun T e => by cases e; exact hnat, fun P ws j e => by cases e⟩
  · intro T hT; simp [st0R, stR] at hT; subst hT; exact hnat
  · intro G hG; simp [st0R, stR] at hG; subst hG; exact hnat
  · intro σ r h; simp [st0R, stR] at h
  · intro σ r h; simp [st0R, stR] at h
  · intro m σ h; simp [st0R, stR] at h
  · refine ⟨fun g hg' => ?_, by first | rfl | simp [CounterAligned, st0R, stR], fun r hr => ?rec⟩
    case rec =>
      -- mc10 (the [Rec] stack in "clean", RULING-mc10-4): `R`'s entry, its function `gfn R`, its entry σ0
      simp [st0R, stR] at hr; subst hr
      exact ⟨hg.1, rfl, fun o ho i e => by simp [rcR] at ho; subst ho; cases e; simp [st0R, stR]⟩
    simp [st0R, stR] at hg'
    subst hg'
    -- mc6 (F10's clause): `R`'s record holds no loan and no mark: its value `gfn R`, its code (value-free)
    refine ⟨hpi, hg.1, fun σ T h => by simp [gR] at h, rfl, rfl, fun f hf => ?_⟩
    simp only [gR, Option.some.injEq] at hf; subst hf
    refine ⟨⟨fun σ h => ?_, ?_⟩, ?_⟩
    · revert h; simp [fixR, bodyR, Term.anyAtom, Term.anyAtomList]
    · simp [fixR, bodyR, Term.valsOk, Term.valsOkList, Term.anyAtom, Term.anyAtomList]
    · simp [fixR, bodyR, Term.anyAtom, Term.anyAtomList]

/-- **`FixG` at `R`'s program** (PROVED but for `KeepsTabFixR`, itself PROVED, `keepsTabFixR`, and `KeepsCleanFix`, NOT
proved, docs/31 D309): the witness of `R`'s check inverted (`R_check_inv`), and
the eight links: `FixCheckAt` (the inversion), `FixFitsAt`, `FixStartAt` (`fixStart_R`), `BodyCongrAt`, `FixLeafAt`,
`FixPartsAt`, `FixClosedAt`, `FixFlagAt`. -/
theorem fixG_R (hkt : KeepsTabFixR) (hkc : KeepsCleanFix) (dm : DataModel) {items : List Item} (hr : ResolvesTo pq F items) :
    FixG dm (chainDecisions F) (indsOf {} F items) F items := by
  intro P d st' hin _ hrun _ hfaith hcov hΓP _
  obtain ⟨rfl, hPg, hPm⟩ := atStage_R hr hin
  have hrun' := hrun
  rw [hPg] at hrun'
  obtain ⟨n, bh, u, st₁, pt, hct, hgr, hg', hi'⟩ := R_check_inv hrun'
  have hg2 : st'.globals = gE false :: [] := hg'
  refine ⟨⟨n, st0R P.inds u, st₁, bh, false, none⟩, ?_, fixFits_R P st' hg2, ?_, bodyCongr_R _ P st',
    fixLeaf_R P st' hg2 _, fixParts_R P st' hg2, fixClosed_R, fixFlag_R P st' hg2⟩
  · refine ⟨⟨rfl, rfl, rfl, rfl⟩, rfl, (by show 0 < 2; omega), rfl, by rw [hPg]; rfl, ⟨pt, hct⟩, fun v T => grows_fixCont n "R" none v T,
      fun v T => hkt n v T, (hkc n "R").from _, stClean_st0R P.inds u, valsOk_of_valFree _ _ (by decide),
      by rw [hg', hPg]; rfl, by rw [hg']; rfl⟩
  · exact fixStart_R hr hin hPg hPm hg' hi' hfaith hcov hΓP (fun d hd => Ochr.Meaning.Steps.Form.Top.sortLe_indsOf {} F items d (hΓP.subset hd)) _ u rfl hgr

end Ochr.Meaning.Steps.Form.Top.RT
