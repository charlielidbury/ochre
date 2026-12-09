import Ochr.Meaning.Steps.Machine.Clean.Core

/-!
# `clean_go`: the side-goal closer of the machine-clean induction (mc1, 2026-11-30)

The side goals a step of the induction leaves are "this value / type / optional type / state / term is clean", at some
counter, and "this counter is at most that one". `clean_go` closes them, honestly and in this order:
1. a hypothesis (`assumption`), including the facts every `OnAnchorC` hypothesis carries (`clean_facts` opens them:
   the counter grew, both states clean);
2. monotonicity in the counter (`ValClean.mono`, `TyClean.mono`, `OptTyClean.mono`, `TermClean.mono`), the `≤` by
   `omega` from the opened facts;
3. a clean type is a clean value (`TyClean.val`); an optional type from a type (`OptTyClean.some'`) or none;
4. constructors of clean parts (`ValClean.abs'`; the others to be added as the generated steps meet them);
5. a closed value by `decide` (`tyClean_of_closed`).
It never unfolds the checker and never uses `sorry` or `native_decide`.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

theorem OptTyClean.some' {n : Nat} {T : Value} (h : TyClean n T) : OptTyClean n (some T) :=
  fun _ e => by cases e; exact h

theorem ValClean.abs' {n σ : Nat} (h : σ < n) : ValClean n (.abs σ) :=
  ⟨fun σ' h' => by simp [Value.hasAbs, Value.anyAtom, BEq.beq, Value.beq] at h'; omega,
    by simp [Value.refMisplaced, Value.anyAtom], by simp [Value.loanMisplaced, Value.sensAny, Value.rdAny, Value.closAny, Value.anyAtom]⟩


end Ochr.Meaning.Steps.Form.Master

open Lean Elab Tactic Meta in
/-- Open every `OnAnchorC A s` hypothesis into its counter fact and its two clean states. -/
elab "clean_facts" : tactic => do
  let g ← getMainGoal
  g.withContext do
    let mut g := g
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if ty.consumeMData.isAppOfArity ``Ochr.Meaning.Steps.Form.Master.OnAnchorC 2 then
        let le ← mkAppM ``Ochr.Meaning.Steps.Form.Master.OnAnchorC.le #[d.toExpr]
        let (_, g') ← (← g.assert `hle (← inferType le) le).intro1P
        g := g'
    replaceMainGoal [g]

/-- **The side-goal closer**: a hypothesis, monotonicity along the counter, a type as a value, an optional type,
constructors, closed values (see the module docstring). Fails if none closes the goal. -/
macro "clean_go" : tactic => `(tactic| (
  clean_facts
  first
    | assumption
    | omega
    | rfl
    | (apply And.right; assumption)
    | exact Or.inl rfl
    | (apply Ochr.Meaning.Steps.Form.Master.TyClean.bbr; assumption)
    | (apply Ochr.Meaning.Steps.Form.Master.TyClean.side; assumption)
    | (apply Ochr.Meaning.Steps.Form.Master.TyClean.side; apply Ochr.Meaning.Steps.Form.Master.TyClean.mono;
       assumption; omega)
    | exact Ochr.Meaning.Steps.Form.Master.optTyClean_none _
    | exact Ochr.Meaning.Steps.Form.Master.OptTyClean.some' (by assumption)
    | exact Ochr.Meaning.Steps.Form.Master.OptTyClean.some' (Ochr.Meaning.Steps.Form.Master.TyClean.mono (by assumption) (by omega))
    | exact Ochr.Meaning.Steps.Form.Master.ValClean.mono (by assumption) (by omega)
    | exact Ochr.Meaning.Steps.Form.Master.ValClean.mono (Ochr.Meaning.Steps.Form.Master.TyClean.val (by assumption)) (by omega)
    | exact Ochr.Meaning.Steps.Form.Master.TyClean.val (by assumption)
    | exact Ochr.Meaning.Steps.Form.Master.TyClean.mono (by assumption) (by omega)
    | exact Ochr.Meaning.Steps.Form.Master.OptTyClean.mono (by assumption) (by omega)
    | exact Ochr.Meaning.Steps.Form.Master.HintClean.none _
    | exact Ochr.Meaning.Steps.Form.Master.HintClean.mono (by assumption) (by omega)
    | exact Ochr.Meaning.Steps.Form.Master.HintClean.of_optTyClean (by assumption)
    | exact Ochr.Meaning.Steps.Form.Master.HintClean.of_optTyClean (Ochr.Meaning.Steps.Form.Master.OptTyClean.mono (by assumption) (by omega))
    | exact Ochr.Meaning.Steps.Form.Master.HintClean.of_optTyClean (Ochr.Meaning.Steps.Form.Master.OptTyClean.some' (by assumption))
    | exact Ochr.Meaning.Steps.Form.Master.HintClean.of_optTyClean (Ochr.Meaning.Steps.Form.Master.OptTyClean.some' (Ochr.Meaning.Steps.Form.Master.TyClean.mono (by assumption) (by omega)))
    | exact Ochr.Meaning.Steps.Form.Master.TermClean.mono (by assumption) (by omega)
    | exact Ochr.Meaning.Steps.Form.Master.ValClean.abs' (by omega)
    | exact Ochr.Meaning.Steps.Form.Master.tyClean_of_closed (by decide) (by decide)))

namespace Ochr.Meaning.Steps.Form.Master
open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

-- the side goals of `evalType_step` and of the brackets, closed by `clean_go`
example {A s : MState} {t : Term} (hs : OnAnchorC A s) (ht : TermClean A.absTy.size t) : TermClean s.absTy.size t := by
  clean_go
example {n : Nat} : OptTyClean n none := by clean_go
example {A s s' : MState} {T : Value} (h₁ : OnAnchorC A s) (h₂ : OnAnchorC s s') (hT : TyClean A.absTy.size T) :
    OptTyClean s'.absTy.size (some T) := by clean_go
example {A s : MState} {T : Value} (h₁ : OnAnchorC A s) (hT : TyClean A.absTy.size T) : ValClean s.absTy.size T := by
  clean_go
example {n σ : Nat} (h : σ < n) : ValClean n (.abs σ) := by clean_go
example {n : Nat} : TyClean n .tNat := by clean_go

end Ochr.Meaning.Steps.Form.Master
