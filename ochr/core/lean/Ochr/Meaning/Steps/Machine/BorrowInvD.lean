import Ochr.Meaning.Steps.Machine.PlaceInv
import Ochr.Meaning.Steps.MasterBorrow

/-!
# `BorrowInvD` by unfolding: the prefix (lead83; rule 3, attempted before believing)

`evalCore (m + 1)` of a borrow of a direct place runs its `.borrow` clause from the same state: `tick` touches only the
budget, `wanted` reads `wantHere`, `projIn` of a direct place is `none` and writes nothing (`runs_projIn_direct`). What
is left of `BorrowInvD` is the clause itself: the type part against the read's `placeTyPart` (D66's two tests keep the
state; [Repack]'s `what` reaches only its messages), `borrowPlace`'s lines, the push, `openWrite`, and that the pop
returns the pushed borrow (`openWrite` ends no borrow of the fresh label: the counter premise).
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.DecideScope Ochr.Meaning.Steps.Slice
open Ochr.Meaning.Steps.Form

/-- The `.borrow` clause of `evalCore`, as the run of a computation from the entry state (the clause's own lines). -/
theorem runs_evalCore_borrow {m : Nat} {typed : Bool} {p : Place} {hint given : Option Value} {st st' : MState}
    {bh : Nat} {r : Value × Option Value} (hd : p.Direct)
    (h : Runs (Ochr.evalCore (m + 1) typed (.borrow p) hint given) st bh r st') :
    ∃ (x : M (Value × Option Value)) (b : Nat), Runs x st b r st' ∧
      x = (do
        let T ← if typed then some <$> placeType m p else if st.wantHere then placeType? m p else pure none
        if typed then if let some T := T then
          if T.typeHasRef then err s!"&{← ppPlace p}: a borrow of a borrow-typed place"
          if !(← isBorrowable m T) then
            err s!"[D66] &{← ppPlace p}: its type {T} is not in Type₀ (only runtime types are borrowed: never a proposition, Prop, a universe, or a type not known to be in Type₀)"
          repackAt m p T "borrowed whole"
        let b ← Ochr.borrowPlace m p
        pushTemp b (T.map .tRef) "borrow"
        openWrite m p
        pure (← popTemp, T.map .tRef)) := by
  unfold Ochr.evalCore at h
  obtain ⟨b₁, h⟩ := Runs.tick_bind h
  obtain ⟨want, s₁, b₂, hw, h⟩ := Runs.bind_inv (runs_get_bind.mp h)
  obtain ⟨hw1, hw2⟩ := runs_wanted_inv hw
  subst hw1
  rw [hw2] at h
  simp only [Term.placeOperand?] at h
  obtain ⟨o, s₂, b₃, hp, h₁⟩ := Runs.bind_inv h
  clear h
  obtain ⟨rfl, hs₂⟩ := runs_projIn_direct hd hp
  rw [hs₂] at h₁
  exact ⟨_, _, h₁, rfl⟩

end Ochr.Meaning.Steps.Machine
