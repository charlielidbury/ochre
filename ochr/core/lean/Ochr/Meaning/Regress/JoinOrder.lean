import Ochr.Test
import Ochr.Meaning.Steps.MasterMatch
import Ochr.Meaning.Steps.FrameMatch

/-!
# The static join's list before and after an arm differs in order (lead79, RULING-79-SJS; docs/31 D402)

`StaticJoinStableG` (lead75) asked the list of places `Machine.staticJoin` returns to be the same before and after a
match's arm runs: the seam between `JoinDropG`, which recomputed the list after the arm, and `Machine.joinDrop`, which
computes it at the arm's entry. Found FALSE by `lake exe sweep --evalat` (row B02): after the arm moves a place, the
place is in `staticJoin`'s entry set and `jdMoves` lists it elsewhere; the same set, another order. The fact is deleted:
`JoinDropG` now drops the entry-time list, the one the checker drops. Here: the program, the arm's recorded entry and
exit at `F`'s run in place, and the two lists there.
-/

namespace Ochr.Meaning.Regress.JoinOrder

open Ochr Ochr.Test Ochr.Surface Ochr.Meaning

ochr JOrder {
  def F (n : Nat) (a : &Nat) (b : &Nat) : Nat := (let r = match n { Z => a, S _ => b }; clone(*r))
  def C2 : Nat := (let p = 1; let q = 2; F(1, &p, &q))
}

#guard (Ochr.Test.runWith (some Prelude) "JOrder" JOrder {} (located := false)).allAsExpected

/-- `C2`'s trace: the evaluated match in `F`'s body run in place (call depth 1), and its arm `S`'s entry and exit. -/
def armStates : Option (Term × MState × MState) := Id.run do
  let r := Ochr.Test.runWith (some Prelude) "JOrder" JOrder { recordEvals := true } (located := true)
  for row in r.rows do
    if row.name == "C2" then
      let mut mt : Option Term := none
      let mut stA : Option MState := none
      for e in row.trace do
        match e, mt, stA with
        | .evalRec false t@(.matchNat _ _ _) (some false) _ _ st, none, _ => if st.depth == 1 then mt := some t
        | .evalRec false a _ _ _ st, some (.matchNat _ _ u), none => if a == u && st.depth == 1 then stA := some st
        | .evalRec true a _ _ _ st, some t@(.matchNat _ _ u), some s0 =>
          if a == u && st.depth == 1 then return some (t, s0, st)
        | _, _, _ => pure ()
  return none

/-- `staticJoin`'s list at a state. -/
def joinAt (t : Term) (st : MState) : Option (List Place) :=
  match runMachine (Ochr.staticJoin 1000 t) st 200000 with
  | (.ok (d, _) _, _, _) => some d
  | _ => none

-- the arm's entry and exit were recorded; the lists differ, as lists, and agree as sets
#guard match armStates with
  | some (t, a, x) => match joinAt t a, joinAt t x with
    | some d, some d' => d.length == 2 && d != d' && d.all d'.contains && d'.all d.contains
    | _, _ => false
  | none => false

end Ochr.Meaning.Regress.JoinOrder
