import Ochr.Meaning.Steps.Machine.Temps.Quiet.Moves
import Ochr.Meaning.Steps.Machine.EnvLeaves

/-!
# `QIn` for the state's own operations (lead53, docs/31 D308; ported from `EnvLeaves.lean`) (`Env.lean`, `Rules.lean`, `Located.lean`)

Frames, bindings, temporaries, the flags, the log: none writes a table.
-/

namespace Ochr.Meaning.Steps.Machine.Quiet

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.DecideScope

variable {s₀ : MState} {F₀ P₀ : List Nat}

@[quiet] theorem qin_absType (σ : Nat) : QIn s₀ F₀ P₀ F₀ P₀ (absType σ) := by unfold absType; qin_go
@[quiet] theorem qin_lookupInd (n : String) : QIn s₀ F₀ P₀ F₀ P₀ (lookupInd n) := by unfold lookupInd; qin_go
@[quiet] theorem qin_lookupGlobal (n : String) : QIn s₀ F₀ P₀ F₀ P₀ (lookupGlobal n) := by unfold lookupGlobal; qin_go
@[quiet] theorem qin_topIdx : QIn s₀ F₀ P₀ F₀ P₀ topIdx := by unfold topIdx; qin_go
@[quiet] theorem qin_varPos (i : Nat) : QIn s₀ F₀ P₀ F₀ P₀ (varPos i) := by unfold varPos; qin_go
@[quiet] theorem qin_tyAt (p : Pos) : QIn s₀ F₀ P₀ F₀ P₀ (tyAt p) := by unfold tyAt; qin_go
@[quiet] theorem qin_demand (b : Bool) : QIn s₀ F₀ P₀ F₀ P₀ (demand b) := by unfold demand; qin_go
@[quiet] theorem qin_wanted : QIn s₀ F₀ P₀ F₀ P₀ wanted := by unfold wanted; qin_go
@[quiet] theorem qin_getFlags : QIn s₀ F₀ P₀ F₀ P₀ getFlags := by unfold getFlags; qin_go
@[quiet] theorem qin_setFlags (f : Bool × Bool) : QIn s₀ F₀ P₀ F₀ P₀ (setFlags f) := by unfold setFlags; qin_go
@[quiet] theorem qin_trace (msg : Unit → String) : QIn s₀ F₀ P₀ F₀ P₀ (trace msg) := by unfold trace; qin_go

@[quiet] theorem qin_topTemps (n : Nat) : QIn s₀ F₀ P₀ F₀ P₀ (topTemps n) := by unfold topTemps; qin_go
@[quiet] theorem qin_callTemps (f n : Nat) : QIn s₀ F₀ P₀ F₀ P₀ (callTemps f n) := by unfold callTemps; qin_go
@[quiet] theorem qin_callArgPos (f n i : Nat) : QIn s₀ F₀ P₀ F₀ P₀ (callArgPos f n i) := by unfold callArgPos; qin_go
@[quiet] theorem qin_fire (r : Rule) (msg : Unit → String) : QIn s₀ F₀ P₀ F₀ P₀ (fire r msg) := by unfold fire; qin_go
@[quiet] theorem qin_fireExt (e : Ext) (msg : Unit → String) : QIn s₀ F₀ P₀ F₀ P₀ (fireExt e msg) := by
  unfold fireExt; qin_go
@[quiet] theorem qin_atLoc {α : Type} (l : Option Loc) {x : M α} (hx : QIn s₀ F₀ P₀ F₀ P₀ x) : QIn s₀ F₀ P₀ F₀ P₀ (atLoc l x) := by
  unfold atLoc; qin_go
@[quiet] theorem qin_unlocated {α : Type} {x : M α} (hx : QIn s₀ F₀ P₀ F₀ P₀ x) : QIn s₀ F₀ P₀ F₀ P₀ (unlocated x) := by
  unfold unlocated; qin_go
@[quiet] theorem qin_noteLoc (l : Option Loc) (n : Note) : QIn s₀ F₀ P₀ F₀ P₀ (noteLoc l n) := by unfold noteLoc; qin_go
@[quiet] theorem qin_noteAt (t : Term) (n : Note) : QIn s₀ F₀ P₀ F₀ P₀ (noteAt t n) := by unfold noteAt; qin_go
@[quiet] theorem qin_noteValue (t : Term) {x : M (Value × Option Value)} (hx : QIn s₀ F₀ P₀ F₀ P₀ x) :
    QIn s₀ F₀ P₀ F₀ P₀ (noteValue t x) := by unfold noteValue; qin_go
@[quiet] theorem qin_noteEnders (e : Array (Option Nat)) (ws : Array Value) : QIn s₀ F₀ P₀ F₀ P₀ (noteEnders e ws) := by
  unfold noteEnders; qin_go
@[quiet] theorem qin_enderLoc (e : Array (Option Nat)) (ws : Array Value) : QIn s₀ F₀ P₀ F₀ P₀ (enderLoc e ws) := by
  unfold enderLoc; qin_go
@[quiet] theorem qin_placeContent? (p : Place) : QIn s₀ F₀ P₀ F₀ P₀ (placeContent? p) := by unfold placeContent?; qin_go
@[quiet] theorem qin_noteHole (t : Term) (g : Value) : QIn s₀ F₀ P₀ F₀ P₀ (noteHole t g) := by unfold noteHole; qin_go
/-- A borrow's remainder written where it was (`takeArgBorrow`, `endBorrow`): one rewrite of what the state read held. -/
theorem tsteps_remainder {s : MState} (hs : QAnc s₀ F₀ P₀ s) {f i l : Nat} {c rest : Value}
    (hc : (valAt s.env (.temp f i)).takeBorrow l = some (c, rest)) :
    i < F₀.getD f 0 → ∀ w, tempAt s₀ f i = some w → KE w rest := by
  intro hi w hw
  obtain ⟨v₁, hv₁, hst⟩ := hs.2.2.1 f i w hi hw
  obtain ⟨fr, hfr, hi₁⟩ := tempAt_some hv₁
  have e : valAt s.env (.temp f i) = v₁ := by simp [valAt, getElem!_def, hfr, hi₁]
  rw [e] at hc
  exact hst.remainder hc

@[quiet] theorem qin_takeArgBorrow (w : Value) : QIn s₀ F₀ P₀ F₀ P₀ (takeArgBorrow w) := by
  unfold takeArgBorrow
  split
  · refine qin_get_bind fun s hs => ?_
    simp only []
    split
    · rename_i p _
      split
      · rename_i c rest hc
        cases p with
        | bind f i => exact qin_setAt_bind f i rest
        | temp f i => exact qin_setAt_temp f i rest (tsteps_remainder hs hc)
      · exact qin_err _
    · exact qin_pure_eq _ rfl rfl
  · exact qin_pure_eq _ rfl rfl
@[quiet] theorem qin_relocate (o n : Term) : QIn s₀ F₀ P₀ F₀ P₀ (relocate o n) := by unfold relocate; qin_go

end Ochr.Meaning.Steps.Machine.Quiet
