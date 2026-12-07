import Ochr.Machine

/-!
# D112's invalidation: `openWrite` as a loop over the decision (lead83, RULING-83-1, -4; main's D165)

The decision `Ochr.invalidated` (`Decide.lean`, main's D165: the places a write or a borrow of `p` invalidates, with the
leaf flag and the index field written through) is what the table reads (`DecTab.invalidated`, `checkerDecisionsFF`).
`openWriteFold` is `openWrite`'s loop over its answer, one fuel down (`Steps/Invalidate.lean`, `openWriteFoldG`, PROVED by
unfolding). Until D165 landed the proof line carried the decision here as `invalidatedM`, with the body the checker got.
-/

namespace Ochr

/-- **`openWrite` as a loop over the decision's answer** (D165): where the place exists, the inside access of a leaf
([Access]: its borrows end, as a write to it would end them), the trace line, `⊥`. -/
def openWriteFold (fuel : Nat) (xs : List (Place × Bool × FieldRef)) : M Unit := do
  for (fp, leaf, g) in xs do
    if (← content? fp).isSome then
      if leaf then accessInside fuel fp
      fire .Open fun _ => s!"a write through {g.name} invalidates the {if leaf then "leaf" else "proof"} field {fp.lastFieldName}"
      setPlace fp .bot

end Ochr
