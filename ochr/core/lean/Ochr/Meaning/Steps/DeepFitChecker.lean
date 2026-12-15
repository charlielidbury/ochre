import Ochr.Meaning.Steps.MasterUntyped
import Ochr.Meaning.DecisionsInst

/-!
# The deep fit: its table facts at the checker's own decisions, and the parameters of a body run in place (lead78,
docs/31 D397)

`DeepFitG`'s (T2) is PROVED at the checker's decisions (`checkerDecisions`, at any positive fuel): `declCopy` answers
`true` at a reading of a proof before anything else. (T1) is the `.var` clause of `placeDecl` read in `scopeState`
(`runAll_placeDecl_var`), not proved here.

The second unchecked push, a parameter of a body run in place (`runBodyCore`'s loop: `readingAgrees … false` then
`pushBind`), is stated as a named fact (`ParamRootFitG`): no lemma takes that loop apart yet. Its consequence, wider
(every binding of the top frame at every recorded evaluation passes the root test), is the sweep's row V06.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-- **(T2) at the checker's decisions** (PROVED): a reading of a proof is a copy. -/
theorem copyProof_checker (st : MState) (k : Nat) : CopyProofG (checkerDecisions st (k + 1)) := by
  intro d hd
  simp [checkerDecisions, checkerDecisions₀, readDecision, Ochr.declCopy, hd, pure, bind]
  rfl

/-- (P) **The parameters of a body run in place pass the root test** (a fact about the CHECKER; the inversion of
`runBodyCore`'s parameter loop, which binds each argument `w` at its reading `pd'` after `readingAgrees … false`, D159):
where `runBodyCore` succeeds, there is a state at which the frame it pushed ends in one binding per argument, each
passing the root test against its reading (`RootFit`). STATED; no consumer yet (the in-place call's frame start);
its consequence swept as V06. -/
def ParamRootFitG : Prop :=
  ∀ (fuel : Nat) (fv : Value) (cs : List Value) (t : Term) (rd : List (DeclInfo × Value)) (ws : Array Value)
    (B : Option Value) (self : Hint) (hs : List Hint) (ds : List Term) (c : Term) (dec : Option Nat) (body : Term)
    (st st' : MState) (bh : Nat) (v : Value)
    -- merge1 (D183): `runBodyCore` takes `blockRun` and returns the body's type too; merge2 (D188): and `blockHint`
    (blockRun : Option (Bool × Option Value)) (blockHint : Option (Option Value)) (T? : Option Value),
    Runs (Ochr.runBodyCore fuel fv cs t rd ws B self hs ds c dec body blockRun blockHint) st bh (v, T?) st' →
    ∃ (stB : MState) (fr : Frame), stB.env[stB.env.size - 1]? = some fr ∧ ws.size ≤ fr.binds.size ∧
      ∀ b ∈ fr.binds.toList.drop (fr.binds.size - ws.size), Machine.RootFit stB b.decl b.val

end Ochr.Meaning.Steps.Form.Master
