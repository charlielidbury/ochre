import Ochr.Machine

/-!
# D112's invalidation as a decision (lead83, RULING-83-1; main's D165, proposed)

Which places a write or a borrow of `p` invalidates is decided from the declarations alone: `Machine.openWrite`
chooses them from the tables (`inds`), `IndDecl.indexFields`, `IndDecl.fieldRefs`, `Decide.fieldTermIsProp` and
`Decide.fieldIsLeaf`, and reads off the state only whether each place exists. Until main's D165 moves the choice into
`Decide.lean` (`Decide.invalidated`, with `openWrite` a loop over its answer), the proof line carries the decision here
with EXACTLY the body the checker is to get (`invalidatedM`; the merge is a rename), and the loop over its answer
(`openWriteFold`). The table reads the decision (`Decisions.invalidated`, `DecTab.invalidated`, the chain's
`checkerDecisionsFF`), as it reads `jdMoves` for `joinMoves`.

The one difference from `openWrite` as it stands: the two decisions (`fieldTermIsProp`, `fieldIsLeaf`) are evaluated
for every candidate field UP FRONT, where `openWrite` evaluates them between its writes. That the two agree is the
named fact `OpenWriteFoldG` (`Steps/Invalidate.lean`, swept), true by unfolding once D165 lands.
-/

namespace Ochr

/-- **The places a write or a borrow of `p` invalidates** (D64 [Open], D112; D165): for each field step `(q, g)` of
`p` (`Place.fieldPrefixes`, innermost first) whose field `g` is an index field of its constructor, every sibling
`q.j` (in field order) whose declared type mentions `g` and that is a proof field or a LEAF field (`fieldIsLeaf`). Each
with whether it is a leaf (else a proof field, which holds `⋆`) and the index field written through (for the trace
line). From the declarations alone. -/
def invalidatedM (fuel : Nat) (p : Place) : M (List (Place × Bool × FieldRef)) := do
  let inds := (← get).inds
  let per ← p.fieldPrefixes.mapM fun (q, g) => do
    let some d := inds.find? (·.name == g.ty) | pure []
    if !(d.indexFields g.ctor).contains g.idx then pure [] else
    let cands ← ((d.ctors[g.ctor]!).2.zipIdx).mapM fun ((fname, FT), j) => do
      if j != g.idx && (d.fieldRefs g.ctor FT).contains g.idx then
        let proof ← fieldTermIsProp d FT
        let leaf ← if proof then pure false else fieldIsLeaf fuel d g.ctor j
        pure (if proof || leaf then some (Place.field ⟨g.ty, g.ctor, j, fname⟩ q, leaf, g) else none)
      else pure none
    pure (cands.filterMap id)
  pure per.flatten

/-- The name of a place's last field step (the invalidated field's, for the trace line). -/
def Place.lastFieldName : Place → String
  | .field f _ => f.name
  | _ => ""

/-- **`openWrite` as a loop over the decision's answer** (D165): where the place exists, the inside access of a leaf
([Access]: its borrows end, as a write to it would end them), the trace line, `⊥`. -/
def openWriteFold (fuel : Nat) (xs : List (Place × Bool × FieldRef)) : M Unit := do
  for (fp, leaf, g) in xs do
    if (← content? fp).isSome then
      if leaf then accessInside fuel fp
      fire .Open fun _ => s!"a write through {g.name} invalidates the {if leaf then "leaf" else "proof"} field {fp.lastFieldName}"
      setPlace fp .bot

end Ochr
