import Ochr.Meaning.Steps.MasterMatch

/-!
# A join's drop that REWRITES the waiting value: the instance of `JoinDropG`'s content (lead87, RULING-87-2)

The restated `JoinDropG` (RULING-86-5) concludes for the value the join POPS. No accepted program makes it differ from the
value pushed (row B03d: 0 in 127,040 joins on the suite, 0 in 79 in `JoinDropAttacks87`, SweepProbes): the match's entry
already runs `movedPlace` on every place of the join (`blockEntry` → `blockCaptures`, K1(a)), and an arm that makes a
prefix of one stop existing again uses it whole, so `jdMatch` (K1(g)) drops the prefix whole. The fact is claimed of
EVERY state meeting its hypotheses, which say nothing of the arm having run from the entry; at this one, unreachable after
an entry, its content is real.

`E`: `PQ := MkPQ(a : Nat, b : Nat)` (one constructor); `p : PQ ↦ σ0`, unrefined (the arm's exit, had the arm written an
unknown into `p` without using `p` whole). The join drops `p.a` (an arm moved it, at the field's grain), the arm's value
`σ0` waiting. `movedPlace p.a` finds no field (`p` holds `σ0`), η-refines `σ0 := MkPQ(σ1, σ2)` in place (`etaInPlace`,
a substitution through Ω: `TStep.subst`), and the drop moves `p.a` out. The value POPPED is `MkPQ(σ1, σ2)` (`popped`),
not the `σ0` pushed (`differs`); the refinement is recorded (`recorded`), which the assignment's `eta` clause reads:
`ρ σ0` means `MkPQ(ρ σ1, ρ σ2)`, so the popped value means what the pushed one did under the extension. This is the
first test of the meaning half for the `subst` rewrite (job 3: instantiate it HERE first).
"Popped = pushed" as a fact is REFUSED (RULING-87-2): this state meets its hypotheses' shape and falsifies it.
-/

namespace Ochr.Meaning.Regress.JoinDropEta
open Ochr Ochr.Meaning Ochr.Meaning.Steps

def pqDecl : IndDecl := { name := "PQ", ctors := [("MkPQ", [("a", .nat), ("b", .nat)])] }

/-- `p : PQ ↦ σ0`, unrefined; the arm's value `σ0` not yet pushed. -/
def E : MState :=
  { inds := [pqDecl]
    absTy := #[.tInd "PQ" []]
    absDecl := #[.ind "PQ" []]
    nextAbs := 1
    env := #[{ binds := #[{ hint := ⟨"p"⟩, ty := some (.tInd "PQ" []), val := .abs 0 }] }] }

/-- The dropped place: `p.a`, the field at the declared type's grain. -/
def pa : Place := .field ⟨"PQ", 0, 0, "a"⟩ (.var 0)

/-- The join's lines after the arm (`joinAfter`), the arm's value `σ0` at `PQ`. -/
def run : M (Value × Option Value) := Form.Master.joinAfter 20 [pa] (.abs 0) (some (.tInd "PQ" []))

def outVal? (st : MState) : Option (Value × Option Value) :=
  match runMachine run st 1000 with
  | (.ok r _, _, _) => some r
  | _ => none

def outSt? (st : MState) : Option MState :=
  match runMachine run st 1000 with
  | (.ok _ s, _, _) => some s
  | _ => none

/-- The value popped: `MkPQ(σ1, σ2)`, at `PQ`. -/
theorem popped : (outVal? E).map (fun r => r.1.pp) = some "MkPQ(σ1, σ2)" := by decide +kernel

/-- It differs from the value pushed. -/
theorem differs : ((outVal? E).map fun r => r.1 != .abs 0) = some true := by decide +kernel

/-- The refinement `σ0 := MkPQ(σ1, σ2)` is recorded (`etaRefs`), and `p` holds it with `p.a` moved out. -/
theorem recorded : ((outSt? E).map fun s => (s.etaRefs.map fun (σ, r) => (σ, r.pp),
    (s.env[0]!.binds[0]!.val).pp)) = some ([(0, "MkPQ(σ1, σ2)")], "MkPQ(⊥, σ2)") := by decide +kernel

end Ochr.Meaning.Regress.JoinDropEta
