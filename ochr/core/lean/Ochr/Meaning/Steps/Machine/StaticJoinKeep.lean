import Ochr.Meaning.Steps.Slice.DecideKeep

/-!
# `staticJoin` keeps the state (lead86, part 2)

The join's syntactic readers (`jdMoves`, `jdMovesList`, `jdMatch`, `jdAssigns`, `jdAssignsList`, `jdGrain`, `jdFns`)
call only the decision procedures (`declOf`, `placeDecl`, `declCopy`, `preFlags`, `lookupInd`), which keep the state
(`Slice.decideKeep`); so every successful run of `staticJoin` ends where it started (`runs_staticJoin_keep`). The match's
join runs the arm from the state `staticJoin` leaves (`Machine.joinDrop`): this makes it the join's entry.
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Slice

set_option hygiene false in
macro "keep_jd" : tactic => `(tactic| repeat (any_goals first
  | exact (Slice.decideKeep _).1 _ _
  | exact (Slice.decideKeep _).2.2.2.1 _
  | exact (Slice.decideKeep _).2.2.2.2.2.2.2.2.1 _ _ _ _
  | with_reducible exact Slice.keep_preFlags _ _
  | with_reducible exact keepJ_jdGrain _ _
  | with_reducible exact keepJ_jdFns _ _ _ _
  | with_reducible exact ih.jdMoves _ _ _ _
  | with_reducible exact ih.jdMovesList _ _ _ _
  | with_reducible exact ih.jdMatch _ _ _ _ _
  | with_reducible exact ih.jdAssigns _ _ _
  | with_reducible exact ih.jdAssignsList _ _ _
  | keep_step))

theorem keepJ_jdGrain (fuel : Nat) (m : Place) : Keep (Ochr.jdGrain fuel m) := by
  cases fuel <;> (unfold Ochr.jdGrain; keep_jd)

theorem keepJ_jdFns (fuel : Nat) (sc : List DeclInfo) (t : Term) (acc : List Place) : Keep (Ochr.jdFns fuel sc t acc) := by
  cases fuel <;> (unfold Ochr.jdFns; keep_jd)

/-- The join's syntactic readers keep the state, at one fuel. -/
structure JdKeep (n : Nat) : Prop where
  jdMoves : ∀ sc al t acc, Keep (Ochr.jdMoves n sc al t acc)
  jdMovesList : ∀ sc al ts acc, Keep (Ochr.jdMovesList n sc al ts acc)
  jdMatch : ∀ sc al t arms acc, Keep (Ochr.jdMatch n sc al t arms acc)
  jdAssigns : ∀ sc t acc, Keep (Ochr.jdAssigns n sc t acc)
  jdAssignsList : ∀ sc ts acc, Keep (Ochr.jdAssignsList n sc ts acc)

set_option maxHeartbeats 4000000 in
theorem jdKeep : ∀ n, JdKeep n
  | 0 => by
    constructor <;> intros <;>
      first
      | (unfold Ochr.jdMoves; keep_step) | (unfold Ochr.jdMatch; keep_step) | (unfold Ochr.jdAssigns; keep_step)
      | (rename_i ts _; cases ts <;> (unfold Ochr.jdMovesList; keep_step))
      | (rename_i ts _; cases ts <;> (unfold Ochr.jdAssignsList; keep_step))
  | n + 1 => by
    have ih := jdKeep n
    constructor <;> intros <;>
      first
      | (unfold Ochr.jdMoves; keep_jd) | (unfold Ochr.jdMatch; keep_jd) | (unfold Ochr.jdAssigns; keep_jd)
      | (rename_i ts _; cases ts <;> (unfold Ochr.jdMovesList; keep_jd))
      | (rename_i ts _; cases ts <;> (unfold Ochr.jdAssignsList; keep_jd))

/-- **`staticJoin` keeps the state.** -/
theorem keep_staticJoin (fuel : Nat) (mt : Term) : Keep (Ochr.staticJoin fuel mt) := by
  cases fuel with
  | zero => unfold Ochr.staticJoin; keep_step
  | succ n =>
    have ih := jdKeep n
    unfold Ochr.staticJoin Ochr.topIdx; keep_jd

theorem runs_staticJoin_keep {fuel : Nat} {mt : Term} {st st' : MState} {b : Nat} {r : List Place × List Place}
    (h : Runs (Ochr.staticJoin fuel mt) st b r st') : st' = st :=
  Slice.runs_keep (keep_staticJoin fuel mt) h

end Ochr.Meaning.Steps.Machine
