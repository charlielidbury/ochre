import Ochr.Meaning.Conv.CodeAt
import Ochr.Meaning.Conv.AccConvAt
import Ochr.Meaning.Steps.CleanAttack

/-!
# The class `Q` of `CodeAt.convAt_merged`, instantiated and swept (conv3, 2026-12-01; RULING-C3-T4, task 2)

The rules trial's [Close]-shape invariant (`Rules/ShapeSweep.lean`) is on the unmerged `rules-trial` branch, written
against the checker of that time; it is not ported here. Instead the SMALLEST definition made of what the proof line
already names, per value (`QB`): every constructor value inside records its parameters (WF10, `bareCtor`: what
`ReflQ`'s recorded-parameter half needs, with the position's type determining them, `AttackRec.lean`), every sealed
program inside ends in a read (WF16, `topHintFree`: what `SealedQ` and the unit laws need, a sealed proposition's
meaning not reading its hint), and no `&` is misplaced (WF8). `anyAtom` reaches into sealed programs' texts, closures'
code and captures, so the class is plausibly closed under the parts conversion compares (`CodeClass`), not proved.
It does NOT say [Close]'s full shape (principle 7's "rebuilds the call exactly"), which `SealedQ`'s readings argument
uses: that half stays in `SealedQ`'s debt.

**Tested before anything is proved about it**: at every state recorded over the 47 blocks `CleanAttack` sweeps (the
lead lane's ~60,000 states), every value the state holds is in `Q` (Ω's values and temporaries, the bindings' stored
types, the unknowns' types, the goal, the records, the globals' types and values, the comparison stack's pairs: the
values a [Conv-fun] or [Conv-pi] comparison is handed while it runs), and at `ERC` the generic observations (closures)
are in `Q` (`ObsQG` at the one program where the first-order class fails it).
-/

namespace Ochr.Meaning.Conv.ClassQ
open Ochr Ochr.Meaning Ochr.Test
open Ochr.Meaning.Steps.TabInvAtk (recorded block)

/-- The class, decided at one value, against the declarations `Γ`. -/
def QB (Γ : List IndDecl) (v : Value) : Bool :=
  !(v.anyAtom (Value.bareCtor Γ)) && !(v.anyAtom fun a => a.isSealed && !a.topHintFree Γ) && !v.refMisplaced

/-- The class as a predicate (the parameter `Q` of `convAt_merged`, at the program's declarations). -/
def Q (Γ : List IndDecl) (v : Value) : Prop := QB Γ v = true

/-- The parts of a state holding a value outside the class. -/
def outside (st : MState) : List String :=
  let Γ := st.inds
  let binds := st.env.toList.flatMap (·.binds.toList)
  let temps := st.env.toList.flatMap (·.temps.toList)
  let chk (nm : String) (b : Bool) : List String := if b then [] else [nm]
  chk "omega.vals" (binds.all (fun b => QB Γ b.val) && temps.all (QB Γ)) ++
  chk "bind.ty" (binds.all fun b => b.ty.all (QB Γ)) ++
  chk "absTy" (st.absTy.toList.all (QB Γ)) ++
  chk "goal" (st.goal.all (QB Γ)) ++
  chk "refs" (st.refs.all fun (_, r) => QB Γ r) ++
  chk "globals" (st.globals.all fun g => QB Γ g.ty && QB Γ g.val) ++
  chk "convStack" (st.convStack.all fun (a, b) => QB Γ a && QB Γ b)

def allIn (b : Surface.Block) : Bool :=
  let sts := recorded b
  !sts.isEmpty && sts.all fun st => (outside st).isEmpty

#guard allIn (block "MatchRd")
#guard ["CaseSplits", "ArmEta", "DepFields", "ClosingOff", "FieldHints", "Splitting", "ConvModel"].all
  fun nm => allIn (block nm)
#guard ["Borrows", "Drops", "Moves", "MovedBorrows", "ReturnedBorrows", "Reborrows", "StaticEnds", "HoleSites",
  "ObsMoved", "BlockCaptures", "CloseOffModel", "InFlight", "StuckBlocks", "LentIndex", "ScaffoldLoans", "MarkedFields",
  "MarkedNested", "EarlyEnd", "FnBorrows", "BorrowTypes", "CloneCaptured", "SplitJoinLent", "Snapshots", "Rewriting",
  "Equality", "RenormPi", "GenType", "JoinDeref", "SplitJoin", "SplitJoinInd", "Recursion", "UnderCheck", "LocalRec",
  "GlobalRecords", "ArmRecords", "CallUnknown", "ErasedLets", "Subsingletons", "Destructuring"].all
  fun nm => allIn (block nm)

-- `ObsQG` at `ERC` (the generic observations are closures): in the class
#guard match Acc.obsOf "RC1" "RC2" "RC1", Acc.obsOf "RC1" "RC2" "RC2" with
  | some (o, cs), some (o', cs') => QB Acc.stT.inds o && QB Acc.stT.inds o' && cs.all (QB Acc.stT.inds) &&
      cs'.all (QB Acc.stT.inds)
  | _, _ => false

-- the class is not every value: a constructor value of a parameterised declaration recording no parameter is outside
#guard !(QB Acc.stT.inds (.ind "Li" 0 ⟨"Nil"⟩ [] [])) && QB Acc.stT.inds (.ind "Li" 0 ⟨"Nil"⟩ [.tNat] [])

end Ochr.Meaning.Conv.ClassQ
