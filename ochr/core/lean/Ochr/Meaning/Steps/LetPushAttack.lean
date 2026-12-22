import Ochr.Meaning.Steps.TopOne
import Ochr.Meaning.Steps.MasterLet

/-!
# `LetPushG` as stated before lead55 is FALSE, kernel-checked (lead55, 2026-11-29; docs/31 D310 finding 1, D313)

`LetPushG_unclean` (the push of a `let`'s binding as stated from lead28 to lead54) asked nothing of the stored type's
contents. Its hypotheses are met by a state with one empty frame, the value `()` in flight at the type `&&Unit` (a
misplaced `&`: `&` applied to a borrow type), and the reference's `()` at `Unit`: the type agrees in meaning
(`⟦&A⟧ = ⟦A⟧`, so `StrAgree` holds by `rfl`), `Pre` holds of the state with the value in flight (the kernel erases a
temporary's stored type), and every other hypothesis is about the value `()` or holds of the start. Its conclusion asks
`Pre` of the state with `()` bound at `&&Unit`, whose invariant's WF8 refuses the stored type. So the old fact is
refuted at the context of the empty program (no declaration, no definition, the trivial data model `dm0`).

The restated `LetPushG` asks the type clean (`OptTyClean`), which `&&Unit` is not (`refMisplaced`), and the step supplies
it from `MachineClean.eval` at the right-hand side's run. D310 read the same at `Eq(&Nat, 0, 0)`; `&&Unit` is the
smallest misplaced `&` whose reference result is a closed constant.
-/

namespace Ochr.Meaning.Steps.Form.Master.LetPushAttack

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master
open Ochr.Meaning.Steps.Machine Ochr.Meaning.Steps.Form.Top.One

/-- The empty program's context: no declarations, no definitions, the trivial data model. -/
noncomputable def K0 : RunCtx :=
  ProgState.ctx DataModel.Exists.Assembly.dm0 (chainDecisions 0) [] {} (stB [] {})

/-- One empty frame. -/
def st1 : MState := stB [] {}

/-- `&&Unit`: `&` applied to a borrow type, a misplaced `&`, meaning `Unit`. -/
def T0 : Value := .tRef (.tRef .tUnit)

theorem T0_misplaced : T0.refMisplaced = true := by decide

/-- The state with `()` bound at `&&Unit`. -/
def stP : MState := { st1 with env := Env.pushBindE st1.env ⟨"x"⟩ (some T0) .unit false .unit }

theorem pre_st1 (ρ : Assignment) : Pre K0 ρ st1 :=
  pre_stB (hpt := ⟨0, _, rfl⟩) (hsl := fun _ h => by cases h) [] {} ρ List.nil_prefix (fun _ h => by cases h) (fun _ h => by cases h) (fun _ h => by cases h) rfl

/-- `()` fits every reading at the empty program (no declaration, and `()` holds no `⋆`). -/
theorem fits_unit (sc : List DeclInfo) : FitsAt K0.D K0.Γ sc .unit .unit := by
  intro p _
  refine ⟨fun w n args _ _ hΓ => ?_, fun _ hf => ?_⟩
  · simp [K0, ProgState.ctx] at hΓ
  · cases e : p.steps.2 with
    | nil => rw [e] at hf; simp [Value.follow] at hf
    | cons s ss => rw [e] at hf; cases s <;> simp [Value.follow, stepV] at hf

/-- **The old `LetPushG` is FALSE** (kernel-checked; docs/31 D313): its hypotheses hold at `()` in flight at `&&Unit` from
one empty frame, and its conclusion's `Pre` fails at the binding's stored type (WF8). -/
theorem letPushG_unclean_false : ¬ LetPushG_unclean := by
  intro h
  have hp := pre_st1 (fun _ => .err)
  obtain ⟨hpB, -⟩ := h K0 (fun _ => .err) noFuture id st1 stP .unit (some T0) ⟨"x"⟩ false .unit
    (.el0 Unit (), .plain TyM.unit) (SM' K0 (fun _ => .err) st1) (by decide)
    ⟨hp.ctx.of_eq rfl rfl, invSteps.pushInert K0.D K0.Γ st1 .unit _ (.inr rfl) hp.inv,
      asg_withTempT_inert hp.asg Value.inert_unit _⟩
    (rel_withTempT_inert (rel_stB K0 (fun _ => .err) noFuture [] {}) Value.inert_unit _ vokAt_unit)
    (sgood_stB K0 (fun _ => .err) noFuture [] {}) (by rw [meanV]) (fun T hT => by cases hT; rfl) (fun e => by cases e) rfl
    (Or.inl (unit_mem _)) (fun l hl => by cases hl) (fun l hl => by cases hl) (fits_unit _)
    (fun T _ l c e => by cases e) (Kern.rfl' _)
  have hwf8 := hpB.inv.2.2.2.2.2.1.2.1 0 0
    { hint := ⟨"x"⟩, ty := some T0, val := .unit, proof := false, decl := .unit }
    (by simp [MState.norm, stP, st1, stB, Env.pushBindE, Env.erase, Frame.erase]) T0 rfl
  rw [T0_misplaced] at hwf8
  cases hwf8

/-- The restated `LetPushG` is not refuted there: `&&Unit` is not a clean type, so the instance misses its hypothesis. -/
theorem T0_not_clean (n : Nat) : ¬ OptTyClean n (some T0) := fun h => by
  have := (h T0 rfl).1.2.1
  rw [T0_misplaced] at this
  cases this

end Ochr.Meaning.Steps.Form.Master.LetPushAttack
