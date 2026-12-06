import Ochr.Meaning.Steps.Machine.Inv
import Ochr.Meaning.Steps.Machine.EvalInv
import Ochr.Meaning.Steps.ColumnC

/-!
# The decision procedure's reading at a run's start (lead82, step 4; RULING-81-CTOR's form (A))

`ReadsAt st t`: the procedure's reading of `t` SUCCEEDS at the scope of `st`'s top readings. `EvalAt` asks it where a
reading is handed down (an entry condition, proved by the step that hands the reading down); `eval_reads` (lead81,
moved here from `TableFacts.lean`) gives it where none is (the pre-pass computes it).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-- **The decision procedure's reading of `t` succeeds at the scope of `st`'s top readings.** -/
def ReadsAt (st : MState) (t : Term) : Prop :=
  ∃ (f b : Nat) (d : DeclInfo) (s' : MState),
    Runs (withLive true (Ochr.declOf f false [] [] t)) (scopeState st (DecideScope.topReadings st)) b d s'

/-- The reading reads only what `EnvRel` keeps, which `Kern` keeps (with the top readings). -/
theorem ReadsAt.of_kern {st st₀ : MState} {t : Term} (hk : Kern st st₀) (h : ReadsAt st t) : ReadsAt st₀ t := by
  obtain ⟨f, b, d, s', hr⟩ := h
  have htop : DecideScope.topReadings st₀ = DecideScope.topReadings st := (ColumnC.topReadings_kern hk).symm
  obtain ⟨s₂', hr'⟩ := runs_envRel (s₁ := scopeState st (DecideScope.topReadings st))
    (s₂ := scopeState st₀ (DecideScope.topReadings st₀))
    (DecideScope.sim_withLive true ((DecideScope.decideSim _).2.2.2.2.2.2.2.2.1 false [] [] t))
    ⟨hk.globals, hk.inds, hk.absDecl, hk.liveScope, fun i => by rw [htop]; rfl⟩ hr
  exact ⟨f, b, d, s₂', hr'⟩

open Ochr.Meaning.DecideScope Ochr.Meaning.Steps.Machine in
set_option maxHeartbeats 4000000 in
/-- **The inversion of `eval`'s reading pre-pass** (lead81, RULING-81-T1; CHECKER alone; PROVED): where the context hands
the term no reading (`tailDecl = none`), the run is not a head's and the term is not an embedded value, a successful run
of `eval` ran the decision procedure's reading of the term, and that reading SUCCEEDED; it succeeds alike at the start's
own scope (`scopeState st (topReadings st)`, by `runs_envRel`: the reading reads only what `EnvRel` keeps). Where a
reading IS handed down (`tailDecl = some d`), the run uses `d` and computes none: nothing to invert (that case is the
parent's). Row F12p: the reading at the start scope never fails at a covered unchecked run (0 in 873,153). -/
theorem eval_reads {n : Nat} {typed : Bool} {t : Term} {hint given : Option Value} {st st' : MState} {bh : Nat}
    {r : Value × Option Value} (hh : st.headEval = false) (hv : ∀ w, t ≠ .val w) (htd : st.tailDecl = none)
    (h : Runs (Ochr.eval n typed t hint given) st bh r st') :
    ∃ f b d s', Runs (withLive true (Ochr.declOf f false [] [] t)) (scopeState st (DecideScope.topReadings st)) b d s' := by
  cases n with
  | zero =>
    exfalso; obtain ⟨L, left, log, h⟩ := h
    unfold Ochr.eval at h; simp only [runMachineL_exhausted] at h; cases h
  | succ n =>
  rw [Ochr.eval.eq_1] at h
  obtain ⟨sa, ba, sb, hla, hna, hlb⟩ := Runs.located_inv h
  obtain ⟨ba', hat⟩ := Runs.noteValue_inv hna
  obtain ⟨hhe, htde, -⟩ := hla.tail
  cases n with
  | zero =>
    exfalso; obtain ⟨L, left, log, hat⟩ := hat
    unfold Ochr.evalAt at hat; simp only [runMachineL_exhausted] at hat; cases hat
  | succ n =>
  unfold Ochr.evalAt at hat
  peel hat
  rw [if_pos] at hat
  rotate_left
  · rw [← hhe, hh]; cases t <;> first | rfl | exact absurd rfl (hv _)
  rw [← htde, htd] at hat
  obtain ⟨d?, s₁, b₁, hd, -⟩ := Runs.bind_inv hat
  obtain ⟨d, hd', rfl⟩ := Runs.map_inv hd
  refine (runs_envRel (s₂ := scopeState st (DecideScope.topReadings st))
    (sim_withLive true ((decideSim _).2.2.2.2.2.2.2.2.1 false [] [] t)) ?_ hd').elim fun s' hr => ⟨_, _, _, _, hr⟩
  refine EnvRel.trans ?_ (envRel_scopeState st).symm
  unfold LocsEq at hla; rw [← hla]; exact ⟨rfl, rfl, rfl, rfl, fun i => rfl⟩


/-- `eval_reads` as `ReadsAt`. -/
theorem readsAt_of_eval {n : Nat} {typed : Bool} {t : Term} {hint given : Option Value} {st st' : MState} {bh : Nat}
    {r : Value × Option Value} (hh : st.headEval = false) (hv : ∀ w, t ≠ .val w) (htd : st.tailDecl = none)
    (h : Runs (Ochr.eval n typed t hint given) st bh r st') : ReadsAt st t :=
  let ⟨f, b, d, s', hr⟩ := eval_reads hh hv htd h
  ⟨f, b, d, s', hr⟩

end Ochr.Meaning.Steps.Form.Master
