import Ochr.Meaning.Steps.Machine.Clean.Loops
import Ochr.Meaning.Steps.Machine.HintKeep

/-!
# Read-only leaves the walk meets (mc7)

The `@[cleanA]` lemmas of functions that only read the state (each a `Slice.Keep`), which the role generator's leaf
table drops (`gen/lgen.drop`: their generated proofs did not close) and the walk's own fallback (`unfold; keep_go` at a
small budget) does not close: `fieldIsLeaf` (D168's decision: its telescope and the field's declared reading),
`fieldIsProof`, `fuelLeft`, `readsHint`, `strongUpdate`, `declOf`. Imported by the induction hypothesis's module, so the
generated steps and the hand-written arms see them. First needed by `evalCore`'s assignment arm (`Clean/EvalCore3.lean`).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Machine

@[cleanA] theorem cleanInA_readsHint {A : MState} (n : Nat) (tl tr : Bool) (t : Term) : CleanInA A (readsHint n tl tr t) :=
  cleanInA_of_keep (keep_readsHint n tl tr t) fun _ _ _ => trivial

theorem keep_fieldIsLeaf (fuel : Nat) (d : IndDecl) (c i : Nat) : Slice.Keep (fieldIsLeaf fuel d c i) := by
  cases fuel <;> (unfold fieldIsLeaf; keep_go)
  all_goals first
    | exact Slice.keep_pure _
    | exact Slice.keep_exhausted _
    | (refine Slice.keep_bind (Slice.keep_fieldTermIsProp _ _) fun _ => ?_
       split
       · exact Slice.keep_pure _
       · exact Slice.keep_bind ((Slice.decideKeep _).2.2.2.2.2.2.2.2.2.2.2.2.1 _ _ _ _ _) fun _ =>
           Slice.keep_bind ((Slice.decideKeep _).2.2.2.2.2.2.2.2.2.1 _ _ _ _ _ _) fun _ => Slice.keep_pure _)

@[cleanA] theorem cleanInA_fieldIsLeaf {A : MState} (fuel : Nat) (d : IndDecl) (c i : Nat) : CleanInA A (fieldIsLeaf fuel d c i) :=
  cleanInA_of_keep (keep_fieldIsLeaf fuel d c i) fun _ _ _ => trivial

@[cleanA] theorem cleanInA_fieldIsProof {A : MState} (g : FieldRef) : CleanInA A (fieldIsProof g) :=
  cleanInA_of_keep (Slice.keep_fieldIsProof g) fun _ _ _ => trivial

@[cleanA] theorem cleanInA_fuelLeft {A : MState} : CleanInA A fuelLeft :=
  cleanInA_of_keep keep_fuelLeft' fun _ _ _ => trivial

@[cleanA] theorem cleanInA_strongUpdate {A : MState} (p : Place) : CleanInA A (strongUpdate p) := by
  unfold strongUpdate; clean_walk

@[cleanA] theorem cleanInA_declOf {A : MState} (n : Nat) (chk : Bool) (sc : List DeclInfo) (ns : List String) (t : Term) :
    CleanInA A (declOf n chk sc ns t) :=
  cleanInA_of_keep ((Slice.decideKeep n).2.2.2.2.2.2.2.2.1 _ _ _ _) fun _ _ _ => trivial

/-! mc14 (job 5 (iii)): the declared-reading deciders the call's front meets (`paramFlags`, `fnClass`): read-only. -/

@[cleanA] theorem cleanInA_fnClass {A : MState} (fuel : Nat) (T : Value) : CleanInA A (fnClass fuel T) :=
  cleanInA_of_keep ((Slice.decideKeep fuel).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.2 T) fun _ _ _ => trivial

@[cleanA] theorem cleanInA_capReadings {A : MState} (cs : List Value) (rd : List (DeclInfo × Value)) :
    CleanInA A (capReadings cs rd) := by
  unfold capReadings; clean_walk

@[cleanA] theorem cleanInA_telescope {A : MState} (fuel : Nat) (chk : Bool) (sc : List DeclInfo) (ns : List String)
    (hs : List Hint) (ds : List Term) : CleanInA A (telescope fuel chk sc ns hs ds) :=
  cleanInA_of_keep ((Slice.decideKeep fuel).2.2.2.2.2.2.2.2.2.2.2.2.1 chk sc ns hs ds) fun _ _ _ => trivial

@[cleanA] theorem cleanInA_paramFlags {A : MState} (fuel : Nat) (cs : List Value) (rd : List (DeclInfo × Value))
    (ds : List Term) : CleanInA A (paramFlags fuel cs rd ds) := by
  cases fuel <;> (unfold paramFlags; clean_walk)

end Ochr.Meaning.Steps.Form.Master
