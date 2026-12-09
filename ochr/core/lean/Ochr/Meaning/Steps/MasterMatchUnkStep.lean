import Ochr.Meaning.Steps.MasterMatchOneStep
import Ochr.Meaning.Steps.MasterMatchInd

/-!
# The one-constructor match not at tail on an UNKNOWN: the η in place, then the match again (lead91, job 2; RULING-91-3)

`evalMatchInd` at an unknown `σ` in a typed run reads the scrutinee's declaration (`scrutType`: the UNIFORM form, the
declaration it returns), refines `σ` in place at one constructor (`etaInPlace`) and re-enters one fuel down, where the
access ends at a constructor value (`EtaReaccessG`) and the constructor-value path runs (`matchOneVal_mi`). The class
is syntactic beyond the content: `scrutType`'s declaration is the match's own named one whenever the name is not `""`
(`runs_scrutType_decl`, PROVED by unfolding its own name test), so `oneCtor` of a non-empty name ties it.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

set_option pp.deepTerms false
set_option pp.deepTerms.threshold 6

/-- **`scrutType` returns the match's own declaration at a non-empty name** (PROVED, by unfolding: the stored type's
head must be the name, else an error; then `lookupInd` of it). At `""` it skips that test (`Regress/MatchOneEmptyName`). -/
theorem runs_scrutType_decl {n : Nat} {p : Place} {ty : String} {st st' : MState} {b : Nat} {d : IndDecl}
    {ps : List Value} (hty : ty ≠ "") (h : Runs (Ochr.scrutType n p ty) st b (d, ps) st') :
    st.inds.find? (·.name == ty) = some d := by
  cases n with
  | zero => unfold Ochr.scrutType at h; simp only [Machine.runs_exhausted_iff] at h
  | succ n =>
    unfold Ochr.scrutType at h
    obtain ⟨T, s₁, b₁, hpt, h₁⟩ := Runs.bind_inv h
    have hg : TablesGrow st s₁ := Machine.growsM_of_growsIn (fun _ => (Machine.machineGrows n).placeType p) st _ T s₁ hpt
    rw [← hg.inds]
    split at h₁
    · rename_i m ps'
      dsimp only at h₁
      rcases Machine.ite_inv h₁ with ⟨-, h₂⟩ | ⟨hc, h₂⟩
      · obtain ⟨_, _, _, -, h₃⟩ := Runs.bind_inv h₂
        exact (Machine.runs_err_bind_false h₃).elim
      have hm : m = ty := by
        rcases Classical.em (m = ty) with e | hne
        · exact e
        · exact absurd (by simp [hty, hne]) hc
      subst hm
      obtain ⟨d', s₂, b₂, hlk, h₃⟩ := Runs.bind_inv h₂
      obtain ⟨rfl, hd'⟩ := runs_lookupInd_inv hlk
      rcases Machine.ite_inv h₃ with ⟨-, h₄⟩ | ⟨-, h₄⟩
      · obtain ⟨_, _, _, -, h₅⟩ := Runs.bind_inv h₄
        exact (Machine.runs_err_bind_false h₅).elim
      · obtain ⟨he, -⟩ := runs_pure_inv h₄
        cases he
        exact hd'
    · obtain ⟨_, _, _, -, h₂⟩ := Runs.bind_inv h₁
      exact (runs_err_false h₂).elim

/-- `byTypeMatch` answers `false` wherever the name's declaration is not a proposition and there are arms. -/
theorem byTypeMatch_false_of {ty : String} {arms : List (Hint × Term)} {st : MState} {d : IndDecl}
    (hd : st.inds.find? (·.name == ty) = some d) (hs : d.sort ≠ 0) (harms : arms ≠ []) :
    ∀ b st₁ r, Runs (Ochr.byTypeMatch ty arms) st b r st₁ → r = false := by
  intro b st₁ r h
  unfold Ochr.byTypeMatch at h
  have hne : arms.isEmpty = false := by cases arms with | nil => exact absurd rfl harms | cons _ _ => rfl
  rw [hne] at h
  simp only [Bool.false_eq_true, if_false] at h
  obtain ⟨d', s₂, b₂, hlk, h₂⟩ := Runs.bind_inv h
  obtain ⟨rfl, hd'⟩ := runs_lookupInd_inv hlk
  rw [hd] at hd'
  cases hd'
  obtain ⟨rfl, -⟩ := runs_pure_inv h₂
  simpa using hs

/-- **After the η in place, the re-access ends at a constructor value** (CHECKER, NEW, lead91, RULING-91-3 (3); the
other lane's; row MI04): from a state where a direct scrutinee holds the unknown `σ`, `etaInPlace` (`σ := C(σ̄)` through
Ω, `refine`'s `substEnv`, and `renormAll` where a record mentions `σ`), then the match's access, ends with the scrutinee
holding a constructor value. ATTEMPTED BY UNFOLDING (RULING-91-3 (3)): not a short proof on this side; it is the content
of one place through `substEnv`'s walk of every position (`mapState`), `renormAll`'s re-runs of sealed programs, and the
access's two functions (ends of borrowers, `movedPlace`'s η-refinements), for none of which a content lemma exists. -/
def EtaReaccessG : Prop :=
  ∀ (n m : Nat) (p : Place) (ty : String) (σ : Nat) (d : IndDecl) (ps : List Value) (r : Value) (stS stE stA : MState)
    (bE bA : Nat), p.Direct → ckContent stS.env p = some (.abs σ) → d.ctors.length = 1 →
    Runs (Ochr.etaInPlace n σ d ps) stS bE r stE →
    Runs (do Ochr.abstractMatchCheck p ty; Ochr.accessPath m p; Ochr.accessNeutralHead m p) stE bA () stA →
    ∃ t c h ps' fs, ckContent stA.env p = some (.ind t c h ps' fs)

/-- **The class of the derived step**: not by type, and the access ends at an UNKNOWN, at every state with the same
kernel (MI00's "an unknown"; a premise about the run's content, as `MatchValAt`'s). The several-constructor branch
is excluded by the syntax (`ty ≠ ""`, `oneCtor`), not by a premise about a run. -/
def MatchUnkAt (p : Place) (ty : String) (arms : List (Hint × Term)) (st : MState) : Prop :=
  ∀ st₀, Kern st st₀ →
    (∀ b st₁ r, Runs (Ochr.byTypeMatch ty arms) st₀ b r st₁ → r = false) ∧
    ∀ m bA stA, Runs (do Ochr.abstractMatchCheck p ty; Ochr.accessPath m p; Ochr.accessNeutralHead m p) st₀ bA () stA →
      ∃ σ, ckContent stA.env p = some (.abs σ)

theorem MatchUnkAt.of_kern {p : Place} {ty : String} {arms : List (Hint × Term)} {a b : MState} (hk : Kern a b)
    (h : MatchUnkAt p ty arms a) : MatchUnkAt p ty arms b :=
  fun st₀ hk₀ => h st₀ (hk.trans hk₀)

end Ochr.Meaning.Steps.Form.Master
