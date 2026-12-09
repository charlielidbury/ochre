import Ochr.Meaning.Steps.Machine.MatchOneInv
import Ochr.Meaning.Steps.Machine.StaticJoinKeep

/-!
# The match on several constructors, on a constructor value: `joinEnds` and `joinDrop` unfolded (lead86, part 2)

At several constructors the arm runs inside `joinEnds` (`matchValInv_gen`): in tail position the join's drops only
(`joinDrop`); out of it the entry first (`blockEntry`: the block's captures accessed), the declared type read (a borrow
lends after the join: the lending path, `MatchLend.lean`), then `joinDrop`. `joinDrop` computes the static join (which
keeps the state: `runs_staticJoin_keep`), runs the arm, and drops nothing if the join's list is empty; else it holds the
arm's value as a temporary across the drops and returns the value it pops (`joinTail`): the WAITING VALUE.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-- `joinEnds`' marking before the arm (after `blockEntry`), at a match whose declared type is a borrow (moved here from
`MatchLend.lean` by lead91, so that `joinEnds`' inversion exposes it: `Machine.runs_joinEnds_inv`). -/
def markReserved (m : Nat) (caps : Array (Place × Nat)) : M Nat := do
  let g ← Ochr.freshLoan
  for (q, mode) in caps do
    if mode == 2 then
      if let some (.borrow j _) ← Ochr.content? q then Ochr.lendEnv m (.mark j g)
  pure g

/-- `joinEnds`' lending after the arm and the drops, the result `v : T` held as a temporary. -/
def lendResult (m g : Nat) (caps : Array (Place × Nat)) (v : Value) (T : Option Value) : M (Value × Option Value) := do
  Ochr.pushTemp v T "joinEnds"
  match v with
  | .borrow k _ =>
    for (q, mode) in caps do
      if mode == 1 then
        if let some w ← Ochr.content? q then Ochr.setPlace q (Ochr.lentTo [k] w)
    Ochr.lendEnv m (.ended g [k])
  | _ => Ochr.lendEnv m (.ended g [])
  pure (← Ochr.popTemp, T)

end Ochr.Meaning.Steps.Form.Master

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

set_option pp.deepTerms false
set_option pp.deepTerms.threshold 6

/-- **`joinDrop`, inverted** (PROVED): the static join from the entry (keeping it), the arm from the same state, then the
checker's own lines after the arm (`Master.joinAfter`: nothing at an empty list, else the drops with the value waiting,
the popped value returned). -/
theorem runs_joinDrop_inv {j : Nat} {mt : Term} {run : M (Value × Option Value)} {st st' : MState} {b : Nat}
    {v : Value} {T? : Option Value} (h : Runs (Ochr.joinDrop (j + 1) mt run) st b (v, T?) st') :
    ∃ (drops net : List Place) (bJ : Nat) (v₀ : Value) (T₀ : Option Value) (st₁ : MState) (b₁ : Nat),
      Runs (Ochr.staticJoin j mt) st bJ (drops, net) st ∧ Runs run st b₁ (v₀, T₀) st₁ ∧
      ∃ b₂, Runs (Master.joinAfter j drops v₀ T₀) st₁ b₂ (v, T?) st' := by
  unfold Ochr.joinDrop at h
  obtain ⟨⟨drops, net⟩, s₁, bJ, hsj, h₁⟩ := Runs.bind_inv h
  clear h
  have hs₁ := runs_staticJoin_keep hsj
  subst hs₁
  obtain ⟨⟨v₀, T₀⟩, st₁, b₁, hrun, h₂⟩ := Runs.bind_inv h₁
  clear h₁
  simp only at h₂
  exact ⟨drops, net, b, v₀, T₀, st₁, bJ, hsj, hrun, b₁, h₂⟩

/-- **`joinEnds`, inverted** (PROVED): in tail position the join's drops only; out of it the entry (`blockEntry`), the
declared type read (keeping the state), then the join's drops unless it is a borrow; if it is (THE LENDING PATH, lead91):
the run at its SEGMENT BOUNDARIES, each segment the checker's code as written (`Master.markReserved`,
`Master.lendResult`, equal to `joinEnds`' lines by the monad laws alone): the marking from the entry's end `stE` to
`stM`, the arm and the drops (`joinDrop`) from `stM` to `st₂`, the lending from `st₂` to the exit. -/
theorem runs_joinEnds_inv {k : Nat} {mt : Term} {tail : Bool} {run : M (Value × Option Value)} {st st' : MState}
    {b : Nat} {v : Value} {T? : Option Value} (h : Runs (Ochr.joinEnds (k + 1) mt tail run) st b (v, T?) st') :
    (tail = true ∧ ∃ bJ, Runs (Ochr.joinDrop k mt run) st bJ (v, T?) st') ∨
    (tail = false ∧ ∃ (caps : Array (Place × Nat)) (bE : Nat) (stE : MState) (dd : DeclInfo) (bD : Nat),
      Runs (Ochr.blockEntry k mt) st bE caps stE ∧
      Runs (withLive true (Ochr.declOf k false [] [] mt)) stE bD dd stE ∧
      (((∀ x, dd ≠ .ref x) ∧ ∃ bJ, Runs (Ochr.joinDrop k mt run) stE bJ (v, T?) st') ∨
       (∃ x, dd = .ref x) ∧ ∃ (g : Nat) (stM : MState) (bM : Nat) (v₁ : Value) (T₁ : Option Value) (st₂ : MState)
         (bJ bL : Nat), Runs (Master.markReserved k caps) stE bM g stM ∧
         Runs (Ochr.joinDrop k mt run) stM bJ (v₁, T₁) st₂ ∧
         Runs (Master.lendResult k g caps v₁ T₁) st₂ bL (v, T?) st')) := by
  unfold Ochr.joinEnds at h
  simp only at h
  cases tail with
  | true =>
    simp only [if_true] at h
    exact .inl ⟨rfl, _, h⟩
  | false =>
    simp only [Bool.false_eq_true, if_false] at h
    obtain ⟨caps, stE, bE, hbe, h₁⟩ := Runs.bind_inv h
    clear h
    obtain ⟨dd, s₂, bD, hdo, h₂⟩ := Runs.bind_inv h₁
    clear h₁
    have hs₂ : s₂ = stE := Slice.runs_keep (Slice.keep_withLive _ ((Slice.decideKeep _).2.2.2.2.2.2.2.2.1 _ _ _ _)) hdo
    subst hs₂
    refine .inr ⟨rfl, caps, _, s₂, dd, _, hbe, hdo, ?_⟩
    cases dd with
    | ref x =>
      refine .inr ⟨⟨x, rfl⟩, ?_⟩
      have h₃ : Runs (Master.markReserved k caps >>= fun g => Ochr.joinDrop k mt run >>= fun p =>
          Master.lendResult k g caps p.1 p.2) s₂ bD (v, T?) st' := by
        rw [if_pos rfl] at h₂
        simp only [Master.markReserved, Master.lendResult, bind_assoc, pure_bind]
        exact h₂
      obtain ⟨g, stM, bM, hm, h₄⟩ := Runs.bind_inv h₃
      obtain ⟨⟨v₁, T₁⟩, st₂, bJ, hj, hl⟩ := Runs.bind_inv h₄
      exact ⟨g, stM, _, v₁, T₁, st₂, _, _, hm, hj, hl⟩
    | _ => exact .inl ⟨fun x e => (by cases e), _, by simpa using h₂⟩

/-- The join's run with nothing to drop (the shape `JoinDropG` runs): the value pushed and popped again, the state as
it was. -/
theorem runs_pushDropsNil (m : Nat) (v : Value) (T : Option Value) (st : MState) (b : Nat) (hne : 0 < st.env.size) :
    Runs (do Ochr.pushTemp v T "joinDrop"
             for q in ([] : List Place) do Ochr.dropAtJoin m (← Ochr.movedPlace m q)
             discard Ochr.popTemp) st b () st := by
  obtain ⟨L, left, log, e⟩ := runs_pushTemp v T "joinDrop" st b
  refine ⟨L, left, log, ?_⟩
  rw [runMachineL_bind, e]
  simp only
  rw [runMachineL_bind]
  simp only [List.forIn_nil, runMachineL_pure]
  have hs : (Env.pushTempTyE st.env v T).size = st.env.size := by simp [Env.pushTempTyE]
  have htop : (Env.pushTempTyE st.env v T)[(Env.pushTempTyE st.env v T).size - 1]!.temps.back? = some v := by
    rw [hs, getElem!_pos _ _ (by rw [hs]; omega)]
    simp only [Env.pushTempTyE, Array.getElem_modify, if_true, Array.back?_push]
  rw [show (discard Ochr.popTemp : M PUnit) = Ochr.popTemp >>= fun _ => pure PUnit.unit from by
    simp only [discard, Functor.mapConst, Function.comp_def]; rfl]
  unfold Ochr.popTemp Ochr.topIdx Ochr.modifyFrame
  simp only [bind_assoc, pure_bind, runMachineL_bind, runMachineL_get, runMachineL_pure]
  rw [htop]
  simp only [runMachineL_bind, runMachineL_modify, runMachineL_pure]
  have henv := popTempE_pushTempTyE st.env v T
  unfold Env.popTempE at henv
  rw [henv]

end Ochr.Meaning.Steps.Machine