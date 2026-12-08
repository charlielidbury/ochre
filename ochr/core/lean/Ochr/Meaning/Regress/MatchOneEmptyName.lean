import Ochr.Meaning.Steps.MasterMatchOne

/-!
# The one-constructor match at the empty name (built; lead86, RULING-86-1)

`MatchOneInvD` as lead85 stated it went on, in its second disjunct, to say that an unknown scrutinee of a typed run is
refined in place (`matchOneRefine`) and the match run again. Its hypothesis ties the declaration to the match's
constructor name (`st.inds.find? (·.name == ty)`), but the checker's typed branch takes the declaration `scrutType`
returns, and `scrutType` skips its name test when `ty = ""`. At `S` (a declaration named `""` with one constructor, not a
proposition; `x : Two` holding the unknown `σ0`, `Two` with two constructors) the checker's run SUCCEEDS and closes off
(a sealed program: `closes`), while the re-run the old disjunct claimed FAILS (`rerun_fails`: refined to `Two`'s first
constructor, the match on `""` rejects a value of `Two`). The resolver never makes such a match (it names `""` only for
a match with no arms, which is by type), but the fact is claimed of every state. The disjunct is weakened in
`MatchOneInvD`; part 3 states the re-run on the declaration `scrutType` returns (the uniform form). This guard keeps the
weakened disjunct from being strengthened back silently.
-/

namespace Ochr.Meaning.Regress.MatchOneEmptyName
open Ochr Ochr.Meaning Ochr.Meaning.Steps

/-- A declaration named `""` with one constructor; `Two` with two; `x : Two ↦ σ0`. -/
def S : MState :=
  { inds := [{ name := "", ctors := [("C", [])] }, { name := "Two", ctors := [("A", []), ("B", [])] }]
    absTy := #[.tInd "Two" []]
    env := #[{ binds := #[{ hint := ⟨"x"⟩, ty := some (.tInd "Two" []), val := .abs 0 }] }] }

def arms : List (Hint × Term) := [(⟨"a"⟩, .zero), (⟨"b"⟩, .zero)]

/-- The run's value is a sealed program (the match closed off). -/
def sealedOut {β : Type} (x : M (Value × β)) (st : MState) (fuel : Nat) : Bool :=
  match runMachine x st fuel with
  | (.ok (.sealed _, _) _, _, _) => true
  | _ => false

def isOk {α : Type} (x : M α) (st : MState) (fuel : Nat) : Bool :=
  match runMachine x st fuel with
  | (.ok _ _, _, _) => true
  | _ => false

/-- `MatchOneInvD`'s hypotheses hold at `S`: the declaration named `""` has one constructor, the match is not by type. -/
theorem decl : ((S.inds.find? (·.name == "")).map fun d => (d.ctors.length, d.sort)) = some (1, 1) := by decide +kernel
theorem notByType : (match runMachine (Ochr.byTypeMatch "" arms) S 100 with
    | (.ok b _, _, _) => b == false | _ => false) = true := by decide +kernel

/-- The checker's typed run succeeds and closes off. -/
theorem closes : sealedOut (Ochr.evalMatchInd 20 true (.var 0) "" arms none false) S 100 = true := by decide +kernel

/-- The re-run the old second disjunct claimed fails. -/
theorem rerun_fails : isOk (do
    let E' ← Form.Master.matchOneRefine 19 (.var 0) "" arms (.abs 0) none
    Ochr.evalMatchInd 19 true (.var 0) "" arms E' false) S 100 = false := by decide +kernel

end Ochr.Meaning.Regress.MatchOneEmptyName
