import Ochr.Machine

/-!
# The lending path's two segments, as the checker writes them (lead91)

`Machine.joinEnds`' lines around the arm at a match whose declared type is a borrow: the MARKING (`markReserved`) and
the LENDING (`lendResult`). `Machine.runs_joinEnds_inv` (`Steps/Machine/MatchSevInv.lean`) exposes a run of `joinEnds`
at these definitions (equal to its lines by the monad laws), so a fact about them applies to exactly that sub-run. They
import only the checker, so the sweep runs them too (rows JM01 to JM03, JL01, JL02).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr

/-- `joinEnds`' marking before the arm (after `blockEntry`), at a match whose declared type is a borrow (lead91: `joinEnds`'
own lines, which `Machine.runs_joinEnds_inv` exposes). -/
def markReserved (m : Nat) (caps : Array (Place × Nat)) : M Nat := do
  let g ← Ochr.freshLoan
  for (q, mode) in caps do
    if mode == 2 then
      if let some (.borrow j _) ← Ochr.content? q then Ochr.lendEnv m (.mark j g)
  pure g

/-- `joinEnds`' lending after the arm and the drops, the result `v : T` held as a temporary. -/
def lendResult (m g : Nat) (caps : Array (Place × Nat)) (v : Value) (T : Option Value) : M (Value × Option Value) := do
  Ochr.pushTemp v T "joinEnds"
  match v with
  | .borrow k _ =>
    for (q, mode) in caps do
      if mode == 1 then
        if let some w ← Ochr.content? q then Ochr.setPlace q (Ochr.lentTo [k] w)
    Ochr.lendEnv m (.ended g [k])
  | _ => Ochr.lendEnv m (.ended g [])
  pure (← Ochr.popTemp, T)

end Ochr.Meaning.Steps.Form.Master
