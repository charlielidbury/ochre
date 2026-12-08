import Ochr.Meaning.Steps.Machine.Temps.Moves
import Ochr.Meaning.Steps.Machine.EnvLeaves

/-!
# `TIn` for the state's own operations (lead53, docs/31 D308; ported from `EnvLeaves.lean`) (`Env.lean`, `Rules.lean`, `Located.lean`)

Frames, bindings, temporaries, the flags, the log: none writes a table.
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.DecideScope

variable {s₀ : MState} {F₀ P₀ : List Nat}

@[temps] theorem tin_absType (σ : Nat) : TIn s₀ F₀ P₀ F₀ P₀ (absType σ) := by unfold absType; tin_go
@[temps] theorem tin_lookupInd (n : String) : TIn s₀ F₀ P₀ F₀ P₀ (lookupInd n) := by unfold lookupInd; tin_go
@[temps] theorem tin_lookupGlobal (n : String) : TIn s₀ F₀ P₀ F₀ P₀ (lookupGlobal n) := by unfold lookupGlobal; tin_go
@[temps] theorem tin_topIdx : TIn s₀ F₀ P₀ F₀ P₀ topIdx := by unfold topIdx; tin_go
@[temps] theorem tin_varPos (i : Nat) : TIn s₀ F₀ P₀ F₀ P₀ (varPos i) := by unfold varPos; tin_go
@[temps] theorem tin_tyAt (p : Pos) : TIn s₀ F₀ P₀ F₀ P₀ (tyAt p) := by unfold tyAt; tin_go
@[temps] theorem tin_demand (b : Bool) : TIn s₀ F₀ P₀ F₀ P₀ (demand b) := by unfold demand; tin_go
@[temps] theorem tin_wanted : TIn s₀ F₀ P₀ F₀ P₀ wanted := by unfold wanted; tin_go
@[temps] theorem tin_getFlags : TIn s₀ F₀ P₀ F₀ P₀ getFlags := by unfold getFlags; tin_go
@[temps] theorem tin_setFlags (f : Bool × Bool) : TIn s₀ F₀ P₀ F₀ P₀ (setFlags f) := by unfold setFlags; tin_go
@[temps] theorem tin_trace (msg : Unit → String) : TIn s₀ F₀ P₀ F₀ P₀ (trace msg) := by unfold trace; tin_go

@[temps] theorem tin_topTemps (n : Nat) : TIn s₀ F₀ P₀ F₀ P₀ (topTemps n) := by unfold topTemps; tin_go
@[temps] theorem tin_callTemps (f n : Nat) : TIn s₀ F₀ P₀ F₀ P₀ (callTemps f n) := by unfold callTemps; tin_go
@[temps] theorem tin_callArgPos (f n i : Nat) : TIn s₀ F₀ P₀ F₀ P₀ (callArgPos f n i) := by unfold callArgPos; tin_go
@[temps] theorem tin_fire (r : Rule) (msg : Unit → String) : TIn s₀ F₀ P₀ F₀ P₀ (fire r msg) := by unfold fire; tin_go
@[temps] theorem tin_fireExt (e : Ext) (msg : Unit → String) : TIn s₀ F₀ P₀ F₀ P₀ (fireExt e msg) := by
  unfold fireExt; tin_go
@[temps] theorem tin_atLoc {α : Type} (l : Option Loc) {x : M α} (hx : TIn s₀ F₀ P₀ F₀ P₀ x) : TIn s₀ F₀ P₀ F₀ P₀ (atLoc l x) := by
  unfold atLoc; tin_go
@[temps] theorem tin_unlocated {α : Type} {x : M α} (hx : TIn s₀ F₀ P₀ F₀ P₀ x) : TIn s₀ F₀ P₀ F₀ P₀ (unlocated x) := by
  unfold unlocated; tin_go
@[temps] theorem tin_noteLoc (l : Option Loc) (n : Note) : TIn s₀ F₀ P₀ F₀ P₀ (noteLoc l n) := by unfold noteLoc; tin_go
@[temps] theorem tin_noteAt (t : Term) (n : Note) : TIn s₀ F₀ P₀ F₀ P₀ (noteAt t n) := by unfold noteAt; tin_go
@[temps] theorem tin_noteValue (t : Term) {x : M (Value × Option Value)} (hx : TIn s₀ F₀ P₀ F₀ P₀ x) :
    TIn s₀ F₀ P₀ F₀ P₀ (noteValue t x) := by unfold noteValue; tin_go
@[temps] theorem tin_noteEnders (e : Array (Option Nat)) (ws : Array Value) : TIn s₀ F₀ P₀ F₀ P₀ (noteEnders e ws) := by
  unfold noteEnders; tin_go
@[temps] theorem tin_enderLoc (e : Array (Option Nat)) (ws : Array Value) : TIn s₀ F₀ P₀ F₀ P₀ (enderLoc e ws) := by
  unfold enderLoc; tin_go
@[temps] theorem tin_placeContent? (p : Place) : TIn s₀ F₀ P₀ F₀ P₀ (placeContent? p) := by unfold placeContent?; tin_go
@[temps] theorem tin_noteHole (t : Term) (g : Value) : TIn s₀ F₀ P₀ F₀ P₀ (noteHole t g) := by unfold noteHole; tin_go
/-- A borrow's remainder written where it was (`takeArgBorrow`, `endBorrow`): one rewrite of what the state read held. -/
theorem tsteps_remainder {s : MState} (hs : Anc s₀ F₀ P₀ s) {f i l : Nat} {c rest : Value}
    (hc : (valAt s.env (.temp f i)).takeBorrow l = some (c, rest)) :
    i < F₀.getD f 0 → ∀ w, tempAt s₀ f i = some w → TSteps w rest := by
  intro hi w hw
  obtain ⟨v₁, hv₁, hst⟩ := hs.2.2.1 f i w hi hw
  obtain ⟨fr, hfr, hi₁⟩ := tempAt_some hv₁
  have e : valAt s.env (.temp f i) = v₁ := by simp [valAt, getElem!_def, hfr, hi₁]
  rw [e] at hc
  exact hst.tail (.remainder l hc)

@[temps] theorem tin_takeArgBorrow (w : Value) : TIn s₀ F₀ P₀ F₀ P₀ (takeArgBorrow w) := by
  unfold takeArgBorrow
  split
  · refine tin_get_bind fun s hs => ?_
    simp only []
    split
    · rename_i p _
      split
      · rename_i c rest hc
        cases p with
        | bind f i => exact tin_setAt_bind f i rest
        | temp f i => exact tin_setAt_temp f i rest (tsteps_remainder hs hc)
      · exact tin_err _
    · exact tin_pure_eq _ rfl rfl
  · exact tin_pure_eq _ rfl rfl
@[temps] theorem tin_relocate (o n : Term) : TIn s₀ F₀ P₀ F₀ P₀ (relocate o n) := by unfold relocate; tin_go

end Ochr.Meaning.Steps.Machine
