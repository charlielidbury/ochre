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

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

set_option pp.deepTerms false
set_option pp.deepTerms.threshold 6

/-- The join's drops with the arm's value waiting: `joinDrop`'s lines after a non-empty list. -/
def joinTail (j : Nat) (drops : List Place) (v : Value) (T : Option Value) : M (Value × Option Value) := do
  let fl ← Ochr.getFlags
  Ochr.pushTemp v T "joinDrop"
  for q in drops do Ochr.dropAtJoin j (← Ochr.movedPlace j q)
  let v ← Ochr.popTemp
  Ochr.setFlags fl
  pure (v, T)

/-- **`joinDrop`, inverted** (PROVED): the static join from the entry (keeping it), the arm from the same state, then
nothing at an empty list, else the drops with the value waiting (`joinTail`). -/
theorem runs_joinDrop_inv {j : Nat} {mt : Term} {run : M (Value × Option Value)} {st st' : MState} {b : Nat}
    {v : Value} {T? : Option Value} (h : Runs (Ochr.joinDrop (j + 1) mt run) st b (v, T?) st') :
    ∃ (drops net : List Place) (bJ : Nat) (v₀ : Value) (T₀ : Option Value) (st₁ : MState) (b₁ : Nat),
      Runs (Ochr.staticJoin j mt) st bJ (drops, net) st ∧ Runs run st b₁ (v₀, T₀) st₁ ∧
      ((drops = [] ∧ v = v₀ ∧ T? = T₀ ∧ st' = st₁) ∨
       (drops ≠ [] ∧ ∃ b₂, Runs (joinTail j drops v₀ T₀) st₁ b₂ (v, T?) st')) := by
  unfold Ochr.joinDrop at h
  obtain ⟨⟨drops, net⟩, s₁, bJ, hsj, h₁⟩ := Runs.bind_inv h
  clear h
  have hs₁ := runs_staticJoin_keep hsj
  subst hs₁
  obtain ⟨⟨v₀, T₀⟩, st₁, b₁, hrun, h₂⟩ := Runs.bind_inv h₁
  clear h₁
  refine ⟨drops, net, _, v₀, T₀, st₁, _, hsj, hrun, ?_⟩
  simp only at h₂
  rcases ite_inv h₂ with ⟨he, h₃⟩ | ⟨he, h₃⟩
  · obtain ⟨e, rfl⟩ := runs_pure_inv h₃
    simp only [Prod.mk.injEq] at e
    exact .inl ⟨List.isEmpty_iff.mp he, e.1, e.2, rfl⟩
  · exact .inr ⟨fun e => he (by simp [e]), _, h₃⟩

/-- **`joinEnds`, inverted** (PROVED): in tail position the join's drops only; out of it the entry (`blockEntry`), the
declared type read (keeping the state), then the join's drops unless it is a borrow (the lending path). -/
theorem runs_joinEnds_inv {k : Nat} {mt : Term} {tail : Bool} {run : M (Value × Option Value)} {st st' : MState}
    {b : Nat} {v : Value} {T? : Option Value} (h : Runs (Ochr.joinEnds (k + 1) mt tail run) st b (v, T?) st') :
    (tail = true ∧ ∃ bJ, Runs (Ochr.joinDrop k mt run) st bJ (v, T?) st') ∨
    (tail = false ∧ ∃ (caps : Array (Place × Nat)) (bE : Nat) (stE : MState) (dd : DeclInfo) (bD : Nat),
      Runs (Ochr.blockEntry k mt) st bE caps stE ∧
      Runs (withLive true (Ochr.declOf k false [] [] mt)) stE bD dd stE ∧
      (((∀ x, dd ≠ .ref x) ∧ ∃ bJ, Runs (Ochr.joinDrop k mt run) stE bJ (v, T?) st') ∨ ∃ x, dd = .ref x)) := by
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
    | ref x => exact .inr ⟨x, rfl⟩
    | _ => exact .inl ⟨fun x e => (by cases e), _, by simpa using h₂⟩

end Ochr.Meaning.Steps.Machine