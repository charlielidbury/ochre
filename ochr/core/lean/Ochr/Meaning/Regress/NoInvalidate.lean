import Ochr.Meaning.Steps.Invalidate
import Ochr.Meaning.Steps.Machine.DecideFuelFF
import Ochr.Examples.Nat

/-!
# The table must invalidate (lead83's finding, RULING-83-1; `DependentFields.LentIndexEnded`)

Until RULING-83-1 the decision table had no invalidation: `Decisions.invalidated` was at its default `[]` in the top
theorem's decisions (`chainDecisions`), and `DecTab` said nothing of it. The checker's [Open] (`openWrite`, D112)
invalidates the leaf and proof fields whose type reads an index field a write or a borrow passes through, so there the
reference and the checker parted, and THE BORROW STEP WAS FALSE, at the accepted

  `def LentIndexEnded : Nat := (let c = MkDV(B0, 3); match c { MkDV(b, x) => ((let r = &b; *r := B0; ()); x := 4; let y = x; y), })`

with `NV(b) := match b { B0 => Nat, B1 => Void }`, `inductive DV := MkDV(b : Bit, x : NV(b))`: at the checked run of
`&c.b` the checker turns `c = MkDV(loan_0, 3)` into `MkDV(loan_0, ⊥)`; a reference invalidating nothing keeps `x = 3`,
and its `lentOk` at a field path (`StateOk`) then fails at the typed future `0 ↦ B1` (`3` is no member of
`NV(B1) = Void`): the reference's run fails where the checker's succeeds (`EvalAt`'s conclusion false).

The pin, so that the table can never silently invalidate nothing again:
* the checker invalidates `c.x` there (`#guard`, from the state recorded at a hole where the borrow runs);
* the decision the table reads (`invalidatedM`, at the scope state, as `DecTab.invalidated` and the chain read it)
  answers `[c.x]` there, a leaf (`#guard`);
* the chain's `invalidated` IS that decision's fuel-free reading (`chain_invalidated_reads`, by `rfl`: breaks if the
  field goes back to its default), so at that state it answers `[c.x]` (`readDecisionFF_of_runs`, `decide_fuel_agree'`).
-/

open Ochr.Test

#guard_msgs (drop warning) in
ochr NoInvalidateAt uses Nats {
  inductive Void : Type
  inductive Bit := B0 | B1
  def NV (b : Bit) : Type := match b { B0 => Nat, B1 => Void, }
  inductive DV := MkDV(b : Bit, x : NV(b))
  def LentIndexAt : Nat := (let c = MkDV(B0, 3); match c { MkDV(b, x) => (? : Nat), })
}

namespace Ochr.Meaning.Regress.NoInvalidate
open Ochr Ochr.Meaning Ochr.Meaning.Steps

/-- The checker's whole state at the hole of `LentIndexAt` (where `LentIndexEnded` borrows `c.b`), on entry: the last
located term entered with `c` bound (the run's later entries check the result's type, after `c` is dropped). -/
def stL : MState :=
  let r := Ochr.Test.runWith (some Prelude) "NoInvalidateAt" NoInvalidateAt { recordStates := true } (located := true)
  match r.rows.find? (·.name == "LentIndexAt") with
  | some row => (row.trace.toList.filterMap fun
      | .state _ false _ st => if (st.env.back!.binds.map (·.hint.name)).toList == ["c"] then some st else none
      | _ => none).getLast?.getD default
  | none => default

/-- The match binds `b` and `x` as the places `c.b`, `c.x` (variable 0 is `c`). -/
def fb : FieldRef := ⟨"DV", 0, 0, "b"⟩
def fx : FieldRef := ⟨"DV", 0, 1, "x"⟩
def pb : Place := .field fb (.var 0)
def px : Place := .field fx (.var 0)

-- `c` holds `MkDV(B0, 3)` at the hole.
#guard match (runMachine (Ochr.content pb) stL 100000).1 with
  | .ok v _ => (v matches .ind "Bit" 0 ..) | _ => false
#guard match (runMachine (Ochr.content px) stL 100000).1 with
  | .ok v _ => (v matches .succ _) | _ => false

-- **The checker invalidates `c.x` at `&c.b`**: after `evalCore`'s `.borrow` clause, `c.x` holds `⊥`.
#guard match (runMachine (do let _ ← Ochr.eval 100000 true (.borrow pb); Ochr.content? px) stL 1000000).1 with
  | .ok (some .bot) _ => true | _ => false

-- **The decision the table reads answers `[c.x]`, a leaf**, at the scope state of the hole's readings (as
-- `DecTab.invalidated` and `checkerDecisionsFF` read it), and at the hole's own state (as `openWrite` runs it).
#guard match (runMachine (withLive true (Ochr.invalidatedM 100000 pb))
    (scopeState stL (DecideScope.topReadings stL)) 1000000).1 with
  | .ok [(q, true, g)] _ => q == px && g.idx == 0 | _ => false
#guard match (runMachine (withLive true (Ochr.invalidatedM 100000 pb)) stL 1000000).1 with
  | .ok [(q, true, _)] _ => q == px | _ => false

/-- **The chain's `invalidated` is the decision's fuel-free reading** (breaks by `rfl` if the field goes back to the
default `[]`, under which the borrow step is false at `LentIndexEnded`). -/
theorem chain_invalidated_reads (fuel : Nat) (st : MState) (sc : List DeclInfo) (p : Place) :
    (chainDecisions fuel st).invalidated sc p = (readDecisionFF (scopeState st sc) [] (invalidatedD p)).map (·.1) :=
  rfl

/-- So wherever the decision succeeds, the chain's table gives its answer's places. -/
theorem chain_invalidated_of_runs (fuel : Nat) (st : MState) (sc : List DeclInfo) (p : Place) {f b : Nat}
    {xs : List (Place × Bool × FieldRef)} {st' : MState}
    (h : Runs (withLive true (Ochr.invalidatedM f p)) (scopeState st sc) b xs st') :
    (chainDecisions fuel st).invalidated sc p = xs.map (·.1) :=
  (decTab_ff st _ (fun _ => Machine.decide_fuel_agree' _) (Machine.decide_fuel_agree' st)).invalidated f sc p xs b st' h

end Ochr.Meaning.Regress.NoInvalidate
