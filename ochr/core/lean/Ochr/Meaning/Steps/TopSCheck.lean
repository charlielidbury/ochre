import Ochr.Meaning.Steps.TopS

/-!
# The acceptance test at `Sn`: `Sn`'s check inverted (`FixNCheckAt`'s witness; lead51, docs/31 D298 on; copied for `Sn` by lead52, docs/31 D304)

`checkDef`'s function branch WITHOUT `by` and `checkFix`'s prefix, inverted at `def Sn` from the stage's Σ (no
global, the stage's declarations `I`), down to the body's tail check. Since main's D147 the entry is appended AFTER
the check (`if d.dec.isNone`), so the generic state's Σ is the stage's (empty), its [Rec] stack is empty (no entry is
pushed without `by`), and its own-name slot is `()` at `Unit`, unnamed, unmarked (D148, `pushSelf … none`): the state
is the column's `stI` with the stage's declarations, the check's mode and the mark counter `u + 1` (`st0I I u`). The
state after the check is the state `restoreKeep` leaves with `Sn`'s entry appended.
-/

namespace Ochr.Meaning.Steps.Form.Top.ST

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master
open Ochr.Meaning.Steps.Machine Ochr.Meaning.Steps.Slice
open Ochr.Meaning.Steps.Form.Top.RT (runs_inv_eval runs_false_eval runs_modelSignature_R runs_absAt_nat
  runs_readingAgrees_nat runs_refineDecl_other grows_fixCont)
open Ochr.Meaning.Steps.Form.ColumnI (psI outI nB unitB piNat stI)

/-- `Sn`'s entry in Σ, as `checkDef` appends it after the check (`model` false). -/
abbrev gSn : GDef := fnEntry defSn false

/-- **The state `checkFix` checks `Sn`'s body from**, at the stage's declarations `I` and the mark counter: the
column's `stI` (frame 1 holds the slot `()` and `n ↦ σ0`, the goal `Nat`, Σ empty, no [Rec] entry) in the check's
mode. -/
def st0I (I : List IndDecl) (u : Nat) : MState := { stI with inds := I, typing := true, nextRecUid := u + 1 }

/-- Its kernel. -/
def stII (I : List IndDecl) : MState := { stI with inds := I }

theorem norm_st0I (I : List IndDecl) (u : Nat) : (st0I I u).norm = stII I := by
  simp [st0I, stII, stI, MState.norm, Env.erase, Frame.erase, unitB, nB]

set_option maxHeartbeats 8000000 in
/-- **`Sn`'s check, inverted to its body's tail check** (PROVED, from any declarations `I` and the empty Σ): an
accepted `def Sn` checked the body by `checkTail` with `checkFix`'s continuation from the generic state `st0I I u`,
and then appended its entry (`model` false) to the state `restoreKeep` left; Σ after is `Sn`'s entry, the
declarations `I`; the state the body's check ends in keeps Σ empty and the declarations `I`. -/
theorem I_check_inv {I : List IndDecl} {fuel : Nat} {st' : MState}
    (hr : (runMachine (checkItem (.defn defSn)) { globals := [], inds := I } fuel).1 = .ok () st') :
    ∃ (n bh u : Nat) (st₁ : MState) (pt : List (Value × Bool)), Runs (Ochr.checkTail n bodySn (fixCont n "Sn" none)) (st0I I u) bh pt st₁ ∧
      st₁.globals = [] ∧ st₁.inds = I ∧ st'.globals = [gSn] ∧ st'.inds = I := by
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
  have e1 : ((defSn.cod :: defSn.doms).any (Term.mentionsConst defSn.name)) = false := rfl
  have e2 : (!((defSn.cod :: defSn.doms).all Term.refTopOk && defSn.body.refsOk)) = false := rfl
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
  rw [if_neg (show ¬ defSn.doms.isEmpty = true by decide)] at h₄
  rw [if_neg (show ¬ (Term.fix ⟨defSn.name⟩ defSn.hs defSn.doms defSn.cod defSn.dec defSn.body).hasLoanOrMark = true by
    decide)] at h₄
  simp only [defSn, Bool.false_eq_true, if_false, Option.isSome_none] at h₄
  obtain ⟨model, s₅, b₅, hms, h₅⟩ := Runs.bind_inv h₄
  clear h₄
  obtain ⟨rfl, rfl⟩ := runs_modelSignature_R hms
  -- main's D147: `Sn` declares no `by`, so its global is appended after its check, not before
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
  have hHO : headOnly (fun d p => p.root == d + [Term.nat].length) 0 bodySn = true := by decide
  have hFO : (bodySn.freeOccs.any (·.1 == [Term.nat].length)) = false := by decide
  simp only [borrowParamCheck, Option.isNone_none, Bool.true_and, Bool.false_and, hFO, Bool.false_eq_true, if_false,
    if_true, ite_true, Machine.runs_get_bind, Machine.runs_modify_bind, bind_assoc, runs_pure_bind', pure_bind, hHO,
    Bool.and_false, Bool.not_true, Bool.and_true] at hfix
  obtain ⟨pf, s₈, b₈, hpf, h₈⟩ := Runs.bind_inv hfix
  clear hfix
  obtain ⟨rfl, rfl⟩ := Machine.runs_paramFlags_nat hpf
  obtain ⟨pd, s₉, b₉, hpd, h₉⟩ := Runs.bind_inv h₈
  clear h₈
  obtain ⟨rfl, rfl⟩ := Machine.runs_paramDecls_nat hpd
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
  obtain ⟨rfl, nr₂, rfl⟩ := runs_evalType_nat_nil hg rfl rfl rfl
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
  obtain ⟨rfl, rfl⟩ := Machine.runs_fnClass_piNat hcl
  -- main's D142: `Sn` returns data, so no start environment is kept for the pop (`start = none`)
  simp only [withErasedIf, bne_self_eq_false, Bool.false_eq_true, if_false, runs_pure_bind', pure_bind] at h₂₃
  obtain ⟨_, st₁, b₂₄, hct, hrk⟩ := Runs.bind_inv h₂₃
  clear h₂₃
  -- merge2 (D188): `checkFix` discards `checkTail`'s list of the paths' types and flags
  obtain ⟨_, hS0⟩ := runs_discard_inv hct
  have hg0 : TablesGrow (st0I I nr₂) st₁ :=
    Runs.grows (Machine.growsM_of_growsIn fun G => (Machine.machineGrows (k + 1)).checkTail bodySn _
      fun v T => Machine.growsIn_of_growsM (grows_fixCont (k + 1) "Sn" none v T)) hS0
  have hsv : TablesGrow { globals := [], inds := I } st₁ :=
    TablesGrow.trans (show TablesGrow { globals := [], inds := I } (st0I I nr₂) from
      ⟨rfl, rfl, Nat.zero_le _, fun _ h => absurd h (Nat.not_lt_zero _), Nat.zero_le _, Nat.le_refl _⟩) hg0
  have h1 := restoreKeep_grows hsv hrk
  refine ⟨k + 1, b₂₃, nr₂, st₁, _, hS0, by rw [hg0.globals]; rfl, by rw [hg0.inds]; rfl, ?_, ?_⟩
  · rw [hs7]; show s₇.globals ++ [gSn] = [gSn]; rw [h1.globals, hg0.globals]; rfl
  · rw [hs7]; show s₇.inds = I; rw [h1.inds, hg0.inds]; rfl

end Ochr.Meaning.Steps.Form.Top.ST
