import Ochr.Meaning.Steps.Machine.Keeps.Tactic
import Ochr.Meaning.Steps.Machine.EnvLeaves

/-!
# `KeepsIn` for the state's own operations (lead53, docs/31 D308; ported from `EnvLeaves.lean`) (`Env.lean`, `Rules.lean`, `Located.lean`)

Frames, bindings, temporaries, the flags, the log: none writes a table.
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.DecideScope

variable {A : MState}

@[keeps] theorem keepsIn_absType (σ : Nat) : KeepsIn A (absType σ) := by unfold absType; keeps_go
@[keeps] theorem keepsIn_lookupInd (n : String) : KeepsIn A (lookupInd n) := by unfold lookupInd; keeps_go
@[keeps] theorem keepsIn_lookupGlobal (n : String) : KeepsIn A (lookupGlobal n) := by unfold lookupGlobal; keeps_go
@[keeps] theorem keepsIn_topIdx : KeepsIn A topIdx := by unfold topIdx; keeps_go
@[keeps] theorem keepsIn_modifyFrame (f : Nat) (g : Frame → Frame) : KeepsIn A (modifyFrame f g) := by
  unfold modifyFrame; keeps_go
@[keeps] theorem keepsIn_pushFrame (fr : Frame) : KeepsIn A (pushFrame fr) := by unfold pushFrame; keeps_go
@[keeps] theorem keepsIn_pushBind (h : Hint) (ty : Option Value) (v : Value) (proof : Bool) (decl : DeclInfo) :
    KeepsIn A (pushBind h ty v proof decl) := by unfold pushBind; keeps_go
@[keeps] theorem keepsIn_notePush (site : String) (v : Value) (T : Option Value) : KeepsIn A (notePush site v T) := by
  unfold notePush; keeps_go
@[keeps] theorem keepsIn_pushTemp (v : Value) (T : Option Value) (site : String) : KeepsIn A (pushTemp v T site) := by
  unfold pushTemp; keeps_go
@[keeps] theorem keepsIn_pushTempAt (f : Nat) (v : Value) (T : Option Value) (site : String) :
    KeepsIn A (pushTempAt f v T site) := by unfold pushTempAt; keeps_go
@[keeps] theorem keepsIn_popTemp : KeepsIn A popTemp := by unfold popTemp; keeps_go
@[keeps] theorem keepsIn_varPos (i : Nat) : KeepsIn A (varPos i) := by unfold varPos; keeps_go
@[keeps] theorem keepsIn_getAt (p : Pos) : KeepsIn A (getAt p) := by unfold getAt; keeps_go
@[keeps] theorem keepsIn_setAt (p : Pos) (v : Value) : KeepsIn A (setAt p v) := by unfold setAt; keeps_go
@[keeps] theorem keepsIn_tyAt (p : Pos) : KeepsIn A (tyAt p) := by unfold tyAt; keeps_go
@[keeps] theorem keepsIn_demand (b : Bool) : KeepsIn A (demand b) := by unfold demand; keeps_go
@[keeps] theorem keepsIn_wanted : KeepsIn A wanted := by unfold wanted; keeps_go
@[keeps] theorem keepsIn_getFlags : KeepsIn A getFlags := by unfold getFlags; keeps_go
@[keeps] theorem keepsIn_setFlags (f : Bool × Bool) : KeepsIn A (setFlags f) := by unfold setFlags; keeps_go
@[keeps] theorem keepsIn_trace (msg : Unit → String) : KeepsIn A (trace msg) := by unfold trace; keeps_go

@[keeps] theorem keepsIn_popTemps (n : Nat) : KeepsIn A (popTemps n) := by unfold popTemps; keeps_go
-- D115 (main 226dcdd6): a call's temporaries read in place, and taken off
@[keeps] theorem keepsIn_topTemps (n : Nat) : KeepsIn A (topTemps n) := by unfold topTemps; keeps_go
@[keeps] theorem keepsIn_callTemps (f n : Nat) : KeepsIn A (callTemps f n) := by unfold callTemps; keeps_go
@[keeps] theorem keepsIn_callArgPos (f n i : Nat) : KeepsIn A (callArgPos f n i) := by unfold callArgPos; keeps_go
@[keeps] theorem keepsIn_takeCallTemps (f n : Nat) : KeepsIn A (takeCallTemps f n) := by
  unfold takeCallTemps; keeps_go
@[keeps] theorem keepsIn_fire (r : Rule) (msg : Unit → String) : KeepsIn A (fire r msg) := by unfold fire; keeps_go
@[keeps] theorem keepsIn_fireExt (e : Ext) (msg : Unit → String) : KeepsIn A (fireExt e msg) := by
  unfold fireExt; keeps_go
@[keeps] theorem keepsIn_atLoc {α : Type} (l : Option Loc) {x : M α} (hx : ∀ A, KeepsIn A x) : KeepsIn A (atLoc l x) := by
  unfold atLoc; keeps_go
@[keeps] theorem keepsIn_unlocated {α : Type} {x : M α} (hx : ∀ A, KeepsIn A x) : KeepsIn A (unlocated x) := by
  unfold unlocated; keeps_go
@[keeps] theorem keepsIn_noteLoc (l : Option Loc) (n : Note) : KeepsIn A (noteLoc l n) := by unfold noteLoc; keeps_go
@[keeps] theorem keepsIn_noteAt (t : Term) (n : Note) : KeepsIn A (noteAt t n) := by unfold noteAt; keeps_go
@[keeps] theorem keepsIn_noteValue (t : Term) {x : M (Value × Option Value)} (hx : ∀ A, KeepsIn A x) :
    KeepsIn A (noteValue t x) := by unfold noteValue; keeps_go
@[keeps] theorem keepsIn_noteEnders (e : Array (Option Nat)) (ws : Array Value) : KeepsIn A (noteEnders e ws) := by
  unfold noteEnders; keeps_go
@[keeps] theorem keepsIn_enderLoc (e : Array (Option Nat)) (ws : Array Value) : KeepsIn A (enderLoc e ws) := by
  unfold enderLoc; keeps_go
@[keeps] theorem keepsIn_placeContent? (p : Place) : KeepsIn A (placeContent? p) := by unfold placeContent?; keeps_go
@[keeps] theorem keepsIn_noteHole (t : Term) (g : Value) : KeepsIn A (noteHole t g) := by unfold noteHole; keeps_go
@[keeps] theorem keepsIn_takeArgBorrow (w : Value) : KeepsIn A (takeArgBorrow w) := by
  unfold takeArgBorrow; keeps_go
@[keeps] theorem keepsIn_relocate (o n : Term) : KeepsIn A (relocate o n) := by unfold relocate; keeps_go

@[keeps] theorem keepsIn_popFrameRaw : KeepsIn A popFrameRaw := by unfold popFrameRaw; keeps_go

/-! ## `mapState`: the substitution into every stored type (the delicate leaf, docs/31 D308)

With `types`, `mapState f` rewrites the type of every unknown in place (`absTy.set! i (f absTy[i])`): the shape is kept
when `f` returns a sort at that sort (an unknown read as a sort keeps its type), the one side condition, which
`substEnv`'s callers meet (they substitute an unknown, a loan or a sealed program, never a sort: `substV (Sort l) r
(Sort l) = r`) and `renormV` meets at every argument. -/

theorem keepsIn_forIn_range_mem {β : Type} (r : Std.Legacy.Range) (b : β) {body : Nat → β → M (ForInStep β)}
    (hb : ∀ a ∈ List.range' r.start r.size r.step, ∀ b, KeepsIn A (body a b)) : KeepsIn A (forIn r b body) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact keepsIn_forIn_list_mem _ _ hb

/-- A substitution of the absTy entry `i` by what `f` returns at it keeps the shape, when `f` returns a sort at that
sort and `i` is an unknown of the loop's anchor. -/
theorem keepsIn_absTyStep (f : Value → M Value) (hf : ∀ v A, KeepsIn A (f v))
    (hs : ∀ v, RetK (f v) (fun T' => ∀ l, v = .sort l → T' = .sort l)) (i : Nat) (hi : i < A.absTy.size) (hA : TabOk A)
    {k : PUnit → M (ForInStep PUnit)} (hk : ∀ u A, KeepsIn A (k u)) :
    KeepsIn A (get >>= fun s1 => f s1.absTy[i]! >>= fun T' => modify (fun s => { s with absTy := s.absTy.set! i T' }) >>= k) := by
  refine keepsIn_get_bind fun s1 h1 => ?_
  have hi1 : i < s1.absDecl.size := by
    have := h1.1.nextAbs; have := h1.2.2.1; have := hA.1; omega
  refine keepsIn_bind_ret (hf _ _) (hs _) fun T' hT' => keepsIn_bind (keepsIn_modify fun s2 h2 => ?_) fun u => ?_
  · obtain ⟨g1, g2, g3, g4⟩ := h2.2
    refine ⟨h2.1.of_eqs rfl rfl rfl rfl rfl, ?_, g2, ?_, fun σ l hσ => ?_⟩
    · show (s2.absTy.setIfInBounds i T').size = _; rw [Array.size_setIfInBounds]; exact g1
    · show s2.absDecl.size = (s2.absTy.setIfInBounds i T').size; rw [Array.size_setIfInBounds]; exact g3
    · show (s2.absTy.setIfInBounds i T')[σ]? = _
      rw [Array.getElem?_setIfInBounds]
      by_cases e : i = σ
      · subst e
        have hlt : i < s2.absTy.size := by have := h2.1.size; omega
        rw [if_pos rfl, if_pos hlt]
        have h1σ : s1.absDecl[i]? = some (.sort l) := by rw [← h2.1.old i hi1]; exact hσ
        have := h1.2.2.2.2 i l h1σ
        rw [hT' l (by rw [Array.getElem!_eq_getD, Array.getD_eq_getD_getElem?, this]; rfl)]
      · rw [if_neg e]; exact g4 σ l hσ
  · exact hk u _

@[keeps] theorem keepsIn_mapState (f : Value → M Value) (types : Bool) (hf : ∀ v A, KeepsIn A (f v))
    (hs : types = true → ∀ v, RetK (f v) (fun T' => ∀ l, v = .sort l → T' = .sort l)) :
    KeepsIn A (mapState f types) := by
  unfold mapState
  refine keepsIn_get_bind fun s0 h0 => ?_
  split
  · rename_i ht
    refine keepsIn_bind (by keeps_go) fun _ => keepsIn_withErased fun A' => keepsIn_get_bind fun sN hN => ?_
    dsimp only
    refine keepsIn_bind (keepsIn_forIn_range_mem _ _ fun i hi _ => ?_) fun _ => by keeps_go
    have hi' : i < sN.absTy.size := by
      simp only [List.mem_range'_1] at hi
      simpa [Std.Legacy.Range.size] using hi.2
    exact keepsIn_absTyStep f hf (hs ht) i hi' hN.2 fun _ _ => keepsIn_pure _
  · keeps_go

end Ochr.Meaning.Steps.Machine
