import Ochr.Meaning.Steps.Statements
import Ochr.Meaning.Steps.Slice.Keep

/-!
# A run of the decision procedures leaves the state as it was (the slice)

Main's D95: the decision procedures write no cache; the one field they set, `liveScope`, is set
only inside `withLive`, which restores it. So a run of any function of `Decide.lean`'s mutual
block that the decisions reach ends in the state it started from (`Keep`). The proof is the
induction of `DecideScope.decideSim` with a unary property in place of its relation: `Keep x` says
every successful run of `x` returns its start state.

Used by `copyRead_aligned` (the copy decision leaves the state unchanged) and
`runs_valTypeDecl_keep` (the reading `freshAbsR` freezes, D96).
-/

namespace Ochr.Meaning.Steps.Slice

open Ochr Ochr.Meaning Ochr.Meaning.DecideScope

/-- A run of a computation that keeps the state ends where it started. -/
theorem runs_keep {α : Type} {x : M α} (hk : Keep x) {st st' : MState} {b : Nat} {a : α}
    (h : Runs x st b a st') : st' = st := by
  obtain ⟨L, left, log, h⟩ := h
  have key : runMachineL x st b L = (match runAll x st ⟨b⟩ L with
      | ((r, fl), log) => ((match r with
        | .error e => Outcome.exhausted e.msg
        | .ok (.error f) => .fail f
        | .ok (.ok (a, st')) => .ok a st'), fl.left, log)) := rfl
  rw [key] at h
  rcases e : runAll x st ⟨b⟩ L with ⟨⟨e₁ | e₁ | ⟨a', s₁⟩, f₁⟩, l₁⟩ <;> rw [e] at h
  · simp at h
  · simp at h
  · simp only [Prod.mk.injEq, Outcome.ok.injEq] at h
    obtain ⟨⟨-, rfl⟩, -⟩ := h
    exact hk st ⟨b⟩ L a' s₁ f₁ l₁ e

/-- **`valTypeDecl` leaves the state as it was** (the reading `freshAbsR` freezes, D96). -/
theorem runs_valTypeDecl_keep' {fuel : Nat} {T : Value} {st st' : MState} {b : Nat} {d : DeclInfo}
    (h : Runs (Ochr.valTypeDecl fuel T) st b d st') : st' = st :=
  runs_keep ((decideKeep fuel).2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 T) h

/-- `withLive true (placeDecl …)`, the declared reading of a place as the machine asks it, leaves
the state as it was. -/
theorem runs_placeDecl_keep {fuel : Nat} {sc : List DeclInfo} {p : Place} {st st' : MState} {b : Nat} {d : DeclInfo}
    (h : Runs (withLive true (Ochr.placeDecl fuel sc p)) st b d st') : st' = st :=
  runs_keep (keep_withLive _ ((decideKeep fuel).1 sc p)) h

/-- `declCopy` leaves the state as it was. -/
theorem runs_declCopy_keep {fuel : Nat} {r : DeclInfo} {st st' : MState} {b : Nat} {c : Bool}
    (h : Runs (Ochr.declCopy fuel r) st b c st') : st' = st :=
  runs_keep ((decideKeep fuel).2.2.2.1 r) h

end Ochr.Meaning.Steps.Slice
