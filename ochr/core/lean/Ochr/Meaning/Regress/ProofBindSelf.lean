import Ochr.Test
import Ochr.Meaning.Steps.ErasedWrap

/-!
# A binding read as a proof that holds no `⋆`: the own-name slot of a recursive lemma (lead79, RULING-79-PBV; docs/31 D401)

The named fact `ProofBindValG` (E2 of the step at a read of a proof variable) said every binding the table reads as a
proof holds `⋆`. Found FALSE by `lake exe sweep --evalat` (row F15) at every recursive lemma with `by`: its own-name slot
is read `pi(prop)` (`DeclInfo.isProof (.pi r) = r.isProof`) and holds the global itself. Replaced by its true form at the
state (`ProofBindShapeG`: `⋆`, or a global at a Π reading) and the fact about the read (`ProofReadSelfFreeG`: the checker
reads the own-name slot only as a call's head, `checkFix`'s `headOnly` pass). Here: the program, the recorded states of
`L`'s check, the old conclusion's failure there (kernel-checked at the binding), and the new shape at every state.

Main's D162 (merged by lead80, 2026-12-03): the slot now holds `⋆`, flagged a proof; the recorded states changed, and
the old conclusion's failure there is kept below as a record of main before D162. Both named facts are now deleted: the
state's half is the invariant's clause (P⋆) (`ShapeFacts.proofBinds`, `Erased.proofBindShape`), the read's `⊥` half a
conjunct of E1 (docs/31 D409).
-/

namespace Ochr.Meaning.Regress.ProofBindSelf

open Ochr Ochr.Test Ochr.Surface Ochr.Meaning

ochr PBSelf uses Nats {
  def L (n : Nat) : Eq(Nat, n, n) by n := match n { Z => refl, S m => L(m) }
  reject def L2 (n : Nat) : Eq(Nat, n, n) by n := match n { Z => refl, S m => (let f = L2; f(m)) }
}

#guard (Ochr.Test.runWith (some Prelude) "PBSelf" PBSelf {} (located := false)).allAsExpected

/-- **Kernel-checked**: at a binding read as a proof that holds a global function, `ProofBindValG`'s conclusion fails. -/
theorem not_oldConcl_of_selfSlot (b : Binding) (g : String) (hv : b.val = .gfn g) : ¬ b.val = .proof := by
  rw [hv]; intro h; cases h

/-- The bindings of every frame of a state. -/
def bindsOf (st : MState) : List Binding := st.env.toList.flatMap fun fr => fr.binds.toList

/-- `L`'s recorded states at call depth 0. -/
def lStates : List MState := Id.run do
  let r := Ochr.Test.runWith (some Prelude) "PBSelf" PBSelf { recordStates := true } (located := true)
  let mut out := []
  for row in r.rows do
    if row.name == "L" then
      for e in row.trace do
        if let .state _ _ none st := e then out := out ++ [st]
  return out

/-- The old conclusion fails at a binding of `st`: read as a proof, holding no `⋆`. -/
def oldFailsB (st : MState) : Bool := (bindsOf st).any fun b => b.decl.isProof && !(b.val matches .proof)

/-- `ProofBindShapeG`'s conclusion at every binding of `st`. -/
def newShapeB (st : MState) : Bool := (bindsOf st).all fun b =>
  !b.decl.isProof || (b.val matches .proof) || ((b.val matches .gfn _) && (b.decl matches .pi _))

-- RECORD of main before D162 (the checker of the proof line up to `spine` 5bfd4a8f9): the old conclusion FAILED at a
-- recorded state of `L`'s check, the own-name slot `L : pi(prop)` holding the global `L`. The guard was
--   `lStates.any fun st => oldFailsB st && (bindsOf st).any fun b => b.decl.isProof && b.val matches .gfn "L"`.
-- Since main's D162 (merged by lead80) the slot holds `⋆`, flagged a proof, and the function it stands for is read off
-- its [Rec] mark (`recHead`): the old conclusion holds at every recorded state, and no binding read as a proof holds a
-- global function
#guard !lStates.isEmpty && lStates.all fun st => !oldFailsB st
#guard lStates.all fun st => (bindsOf st).all fun b => !b.decl.isProof || !(b.val matches .gfn _)
-- the slot itself, at every recorded state that has it (7 of the 12): `L = ⋆`, read `pi(prop)`, flagged a proof, marked
#guard (lStates.filter fun st => (bindsOf st).any (·.hint.name == "L")).length == 7
#guard lStates.all fun st => (bindsOf st).all fun b => b.hint.name != "L" ||
  ((b.val matches .proof) && b.proof && (b.decl matches .pi _) && b.recUid.isSome)
-- the form the deleted `ProofBindShapeG` stated (it admitted a global at a Π reading) holds at every recorded state; the
-- invariant's clause (P⋆) (`ShapeFacts.proofBinds`, lead80), "`⋆` or `⊥`", is the guard above
#guard lStates.all newShapeB

end Ochr.Meaning.Regress.ProofBindSelf
