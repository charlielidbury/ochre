import Ochr.Meaning.Steps.TopLGoal
import Ochr.Meaning.Steps.TopICheck

namespace Ochr.Meaning.Steps.Form.Top.LT

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master
open Ochr.Meaning.Steps.Machine Ochr.Meaning.Steps.Slice
open Ochr.Meaning.Steps.Form.Top.RT (runs_inv_eval runs_false_eval runs_absAt_nat
  runs_readingAgrees_nat runs_refineDecl_other grows_fixCont)
open Ochr.Meaning.Steps.Form.ColumnI (psI outI nB unitB piNat stI)

/-- `L`'s entry in Σ, as `checkDef` appends it after the check (`model` false). -/
abbrev gL : GDef := fnEntry defL false

/-- **The state `checkFix` checks `L`'s body from**, at the stage's declarations `I` and the mark counter: the column's
`stI` (frame 1 holds the slot `()` and `n ↦ σ0`, `σ0 : Nat`, Σ empty, no [Rec] entry), the goal `⊤` (`Eq(Nat, σ0, σ0)`
evaluated, `GoalLG`), in the check's mode, at erased depth `1` (`withErasedIf`: `L`'s class is proofs, D53). -/
def st0L (I : List IndDecl) (u : Nat) : MState :=
  { stI with inds := I, typing := true, nextRecUid := u + 1, goal := some (.tInd "True" []), erasedDepth := 1 }

set_option maxHeartbeats 8000000 in
/-- **`L`'s check, inverted to its body's tail check** (PROVED from `GoalLG`, the goal's evaluation, from any
declarations `I` and the empty Σ): an accepted `def L` checked the body by `checkTail` with `checkFix`'s continuation
at `start = some` the start's environment (D142: `L`'s calls are erased, class `2`), from the generic state `st0L I u`
(erased depth `1`, the goal `⊤`), and then appended its entry (`model` false) to the state `restoreKeep` left; Σ after
is `L`'s entry, the declarations `I`; the state the body's check ends in keeps Σ empty and the declarations `I`. -/
theorem L_check_inv (hgoal : GoalLG) {I : List IndDecl} {fuel : Nat} {st' : MState}
    (hr : (runMachine (checkItem (.defn defL)) { globals := [], inds := I } fuel).1 = .ok () st') :
    ∃ (n bh u : Nat) (st₁ : MState) (pt : List (Value × Bool)),
      Runs (Ochr.checkTail n bodyL (fixCont n "L" (some (st0L I u).env))) (st0L I u) bh pt st₁ ∧
      st₁.globals = [] ∧ st₁.inds = I ∧ st'.globals = [gL] ∧ st'.inds = I := by
  have h := Machine.runs_of_runMachine_fst hr
  unfold checkItem at h
  obtain ⟨_, s₀₀, b₀₀, hsh, h⟩ := Runs.bind_inv h
  have hs0 : s₀₀ = { globals := [], inds := I } := by
    unfold seedHoles at hsh
    rw [Machine.runs_get_bind] at hsh
    exact (runs_pure_inv hsh).2
  subst hs0
  unfold checkDef at h
  obtain ⟨dcl, s₁, b₁, hd, h₁⟩ := Runs.bind_inv h
  clear h
  have := runs_keep (Machine.keep_declared _) hd; subst this
  dsimp only at h₁
  have e1 : ((defL.cod :: defL.doms).any (Term.mentionsConst defL.name)) = false := rfl
  have e2 : (!((defL.cod :: defL.doms).all Term.refTopOk && defL.body.refsOk)) = false := rfl
  by_cases hd1 : dcl = true
  · simp only [hd1, if_true] at h₁
    exact absurd h₁ (fun h => by obtain ⟨_, _, _, he, _⟩ := Runs.bind_inv h; exact runs_err_false he)
  simp only [hd1, e1, e2, Bool.false_eq_true, if_false] at h₁
  obtain ⟨fl, s₂, b₂, hfl, h₂⟩ := Runs.bind_inv h₁
  clear h₁
  have := runs_keep Machine.keep_fuelLeft hfl; subst this
  obtain ⟨_, s₃, b₃, hdo, h₃⟩ := Runs.bind_inv h₂
  clear h₂
  have := runs_keep (keep_discard ((decideKeep _).2.2.2.2.2.2.2.2.1 _ _ _ _)) hdo; subst this
  obtain ⟨_, s₄, b₄, hu, h₄⟩ := Runs.bind_inv h₃
  clear h₃
  have := runs_keep (Machine.keep_undeclaredCheck _ _) hu; subst this
  -- the function branch by `rw`, then D169's test of the term (mc7: a `simp` over both branches timed out at whnf,
  -- the new tests copying the tails into both arms of their `if`s)
  rw [if_neg (show ¬ defL.doms.isEmpty = true by decide)] at h₄
  rw [if_neg (show ¬ (Term.fix ⟨defL.name⟩ defL.hs defL.doms defL.cod defL.dec defL.body).hasLoanOrMark = true by
    decide)] at h₄
  simp only [defL, Bool.false_eq_true, if_false, Option.isSome_none] at h₄
  obtain ⟨model, s₅, b₅, hms, h₅⟩ := Runs.bind_inv h₄
  clear h₄
  obtain ⟨rfl, rfl⟩ := runs_modelSignature_L hms
  -- main's D147: `Idn` declares no `by`, so its global is appended after its check, not before
  simp only [Option.isSome_none, Option.isNone_none, if_true, Machine.runs_modify_bind, Bool.false_eq_true, if_false,
    bind_assoc, runs_pure_bind', pure_bind] at h₅
  obtain ⟨f, s₆, b₆, hf6, h₆⟩ := Runs.bind_inv h₅
  clear h₅
  have := runs_keep Machine.keep_fuelLeft hf6; subst this
  obtain ⟨_, s₇, b₇, hfix, h₇⟩ := Runs.bind_inv h₆
  clear h₆
  obtain ⟨-, hs7⟩ := runs_inv_eval h₇ fun _ => rfl
  clear h₇
  rcases f with _ | k
  · unfold checkFix at hfix; simp only [Machine.runs_exhausted_iff] at hfix
  unfold checkFix at hfix
  have hHO : headOnly (fun d p => p.root == d + [Term.nat].length) 0 bodyL = true := by decide
  have hFO : (bodyL.freeOccs.any (·.1 == [Term.nat].length)) = false := by decide
  have hbp : borrowParamCheck [Term.nat] codL = pure () := rfl
  simp only [hbp, Option.isNone_none, Bool.true_and, Bool.false_and, hFO, Bool.false_eq_true, if_false,
    if_true, ite_true, Machine.runs_get_bind, Machine.runs_modify_bind, bind_assoc, runs_pure_bind', pure_bind, hHO,
    Bool.and_false, Bool.not_true, Bool.and_true] at hfix
  obtain ⟨pf, s₈, b₈, hpf, h₈⟩ := Runs.bind_inv hfix
  clear hfix
  obtain ⟨rfl, rfl⟩ := Machine.runs_paramFlags_nat hpf
  obtain ⟨pd, s₉, b₉, hpd, h₉⟩ := Runs.bind_inv h₈
  clear h₈
  obtain ⟨rfl, rfl⟩ := runs_paramDecls_L hpd
  simp only [pushFrame, Machine.runs_modify_bind, bind_assoc] at h₉
  obtain ⟨_, s₁₀, b₁₀, hpc, h₁₀⟩ := Runs.bind_inv h₉
  clear h₉
  have := Machine.runs_pushCaps_nil hpc; subst this
  simp only [List.zip_cons_cons, List.zip_nil_left, List.zip_nil_right, List.forIn_cons, List.forIn_nil, bind_assoc] at h₁₀
  obtain ⟨A, s₁₁, b₁₁, hA, h₁₁⟩ := Runs.bind_inv h₁₀
  clear h₁₀
  obtain ⟨rfl, nr₁, rfl⟩ := runs_evalType_nat_nil hA rfl rfl rfl
  simp only [bind_assoc] at h₁₁
  obtain ⟨p₁, s₁₂, b₁₂, hp1, h₁₂⟩ := Runs.bind_inv h₁₁
  clear h₁₁
  obtain ⟨rfl, rfl⟩ := Machine.runs_isPropV_nat hp1
  simp only [Bool.false_eq_true, if_false, bind_assoc] at h₁₂
  obtain ⟨c, s₁₃, b₁₃, hc, h₁₃⟩ := Runs.bind_inv h₁₂
  clear h₁₂
  obtain ⟨rfl, rfl⟩ := runs_absAt_nat hc
  obtain ⟨_, s₁₄, b₁₄, hra, h₁₄⟩ := Runs.bind_inv h₁₃
  clear h₁₃
  have := runs_readingAgrees_nat (by intro e; cases e) hra; subst this
  obtain ⟨rd, s₁₅, b₁₅, hrd, h₁₅⟩ := Runs.bind_inv h₁₄
  clear h₁₄
  obtain ⟨rfl, rfl⟩ := runs_refineDecl_other hrd
  -- main's D148: no `by`, so the own-name slot is `()` (`pushSelf … none`), unmarked, and no entry is pushed
  simp only [pushSelf, Option.isSome_none, Bool.false_eq_true, ↓reduceIte, pushBind, topIdx, modifyFrame,
    Machine.runs_get_bind, Machine.runs_modify_bind, bind_assoc, runs_pure_bind', pure_bind] at h₁₅
  clear hpc hpd hpf hA hp1 hc hra hrd hf6 hfl hdo hu hms hd hsh hr h e1 e2
  obtain ⟨g, s₁₆, b₁₆, hg, h₁₆⟩ := Runs.bind_inv h₁₅
  clear h₁₅
  obtain ⟨rfl, rfl⟩ := hgoal _ _ _ _ _ _ hg
  obtain ⟨_, s₁₇, b₁₇, htr, h₁₇⟩ := Runs.bind_inv h₁₆
  clear h₁₆
  obtain ⟨-, rfl⟩ := runs_inv_eval htr fun _ => rfl
  obtain ⟨F1, s₁₈, b₁₈, hpop, h₁₈⟩ := Runs.bind_inv h₁₇
  clear h₁₇
  obtain ⟨rfl, rfl⟩ := runs_inv_eval hpop fun _ => rfl
  simp only [Machine.runs_get_bind, Machine.runs_modify_bind, bind_assoc] at h₁₈
  rcases k with _ | k
  · obtain ⟨_, _, _, hx, -⟩ := Runs.bind_inv h₁₈
    unfold pushCaps at hx; simp only [Machine.runs_exhausted_iff] at hx
  obtain ⟨_, s₁₉, b₁₉, hpc2, h₁₉⟩ := Runs.bind_inv h₁₈
  clear h₁₈
  have := Machine.runs_pushCaps_nil hpc2; subst this
  obtain ⟨_, s₂₀, b₂₀, hmc, h₂₀⟩ := Runs.bind_inv h₁₉
  clear h₁₉
  obtain ⟨-, rfl⟩ := runs_inv_eval hmc fun _ => rfl
  simp only [Machine.runs_get_bind, Machine.runs_modify_bind, bind_assoc] at h₂₀
  obtain ⟨_, s₂₂, b₂₂, hfor, h₂₂⟩ := Runs.bind_inv h₂₀
  clear h₂₀
  obtain ⟨-, rfl⟩ := runs_inv_eval hfor fun _ => rfl
  simp only [Machine.runs_modify_bind, bind_assoc] at h₂₂
  obtain ⟨cl, s₂₃, b₂₃, hcl, h₂₃⟩ := Runs.bind_inv h₂₂
  clear h₂₂
  obtain ⟨rfl, rfl⟩ := runs_fnClass_piL hcl
  -- main's D142: `L` returns proofs (class `2`), so the body's start environment is kept for the pop, and the body
  -- is checked as an erased term (D53: `withErased`)
  simp only [withErasedIf, show ((2 : Nat) != 0) = true from rfl, if_true, ↓reduceIte, Machine.runs_get_bind,
    runs_pure_bind', pure_bind, bind_assoc] at h₂₃
  obtain ⟨_, st₁e, b₂₄, hct, hrk⟩ := Runs.bind_inv h₂₃
  clear h₂₃
  -- merge2 (D188): `checkFix` discards `checkTail`'s list of the paths' types and flags
  obtain ⟨_, hct⟩ := runs_discard_inv hct
  obtain ⟨b', st₁, hS0, rfl⟩ := Runs.withErased_inv hct
  have hg0 : TablesGrow (st0L I nr₁) st₁ :=
    Runs.grows (Machine.growsM_of_growsIn fun G => (Machine.machineGrows (k + 1)).checkTail bodyL _
      fun v T => Machine.growsIn_of_growsM (grows_fixCont (k + 1) "L" _ v T)) hS0
  have hsv : TablesGrow { globals := [], inds := I } { st₁ with erasedDepth := st₁.erasedDepth - 1 } :=
    TablesGrow.trans (show TablesGrow { globals := [], inds := I } (st0L I nr₁) from
      ⟨rfl, rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _), Nat.zero_le _, Nat.le_refl _⟩)
      ⟨hg0.globals, hg0.inds, hg0.size, hg0.old, hg0.nextAbs, hg0.nextLoan⟩
  have h1 := restoreKeep_grows hsv hrk
  refine ⟨k + 1, b', nr₁, st₁, _, hS0, by rw [hg0.globals]; rfl, by rw [hg0.inds]; rfl, ?_, ?_⟩
  · rw [hs7]; show s₇.globals ++ [gL] = [gL]; rw [h1.globals]; show st₁.globals ++ [gL] = [gL]; rw [hg0.globals]; rfl
  · rw [hs7]; show s₇.inds = I; rw [h1.inds]; show st₁.inds = I; rw [hg0.inds]; rfl

end Ochr.Meaning.Steps.Form.Top.LT
