import Ochr.Meaning.Steps.Machine.Clean.Gen
import Ochr.Meaning.Steps.JoinSegs

/-!
# `joinEnds`' marking of the places taken by `&`: the stand-in for `joinEnds`' step (mc14, RULING-mc14-1)

`joinEnds`, at a match whose declared type is a borrow and whose arm returned `borrow_k`, marks each capture by `&`
(`(q, 1)`) as lent to `k`: `setPlace q (lentTo [k] w)` with `w ← content? q` (the segment `lendResult`,
`Steps/JoinSegs.lean`, lead91). A capture by `&` whose content is a BORROW is then `lent_k (borrow_j c)`: a borrow below a
root, "clean"'s clause on Ω false. FALSE of the checker at 900da8327 at a clean state and from the surface (an accepted
program; another stopped by the checker's own D111 assertion): `Clean/Attack.lean`, section "mc14".

RULED (RULING-mc14-1): the repair is the CHECKER's, at this loop (main's D180, to come): a capture by `&` whose content is a
borrow is marked THROUGH the borrow, `borrow_j (lent_k c)`, as a capture of `*q` is. Until it is merged, `joinEnds`' step
carries ONE named stand-in, `JoinMarkCleanG`: the marking loop keeps "clean". It is stated on `markLent`, the loop's text,
verbatim TODAY's checker's (the `for` of `joinEnds`' `.borrow k _` arm and of the lead lane's `lendResult`; an equation
`lendResult = pushTemp; markLent; …` is not `rfl`: the do-block's join point and a `pure ()` differ, and the monad laws
close it only up to the `for`'s elaborated match, not attempted); at the merge of D180 `markLent` takes the new branch, and
the stand-in is proved by `setPlace`'s clean lemma
(`cleanInA_setPlace`: a mark around a content with no borrow, or inside a borrow's content).

ALSO OWED AT THAT MERGE: the four join facts proved against the loop's text (`quietLendResultG`, `lendKeepsG`, both in
`Temps/Quiet/JoinDischarge.lean`, and the segment `lendResult` itself) take the new branch.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr

/-- `joinEnds`' marking loop, exactly TODAY's text (main 900da8327): each capture by `&` marked as lent to `k`. -/
def markLent (k : Nat) (caps : Array (Place × Nat)) : M Unit := do
  for (q, mode) in caps do
    if mode == 1 then
      if let some w ← Ochr.content? q then Ochr.setPlace q (Ochr.lentTo [k] w)

/-- **STAND-IN (mc14, RULING-mc14-1; NAMED, NOT proved; FALSE of the checker at 900da8327)**: `joinEnds`' marking loop
keeps "clean", from every clean state. FALSE today at `Clean/Attack.lean`'s state (A) (`q := borrow_1 0` captured by `&`
in an arm the run does not take: after the loop `q := lent_6 (borrow_1 0)`) and (B) (an arm assigning a borrow into a
capture by `&`). True once D180's branch (marking THROUGH a borrow) is in `markLent`; then proved and deleted as a
hypothesis. Its only consumer is `joinEnds`' step (open). -/
def JoinMarkCleanG : Prop :=
  ∀ (k : Nat) (caps : Array (Place × Nat)) (S₀ : MState), CleanInA S₀ (markLent k caps)

end Ochr.Meaning.Steps.Form.Master
