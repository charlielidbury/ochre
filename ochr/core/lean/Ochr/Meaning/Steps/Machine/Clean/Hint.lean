import Ochr.Meaning.Steps.Machine.Clean.D167

/-!
# Forcing a hint; a stuck block's result type (mc10, job 1)

`forceHint` turns a hint the evaluator was handed into a type: a deferred hint (D124, `hintLater piTy ws`, the text
`⋄hint` with the function's Π-type and the argument VALUES embedded) is forced by `declCallType` at those values; any
other hint is returned as it is. Its step takes `HintClean` (RULING-mc9-8: a clean TYPE, or a deferred hint whose Π-type
is a clean TYPE and whose arguments are clean VALUES) to a clean TYPE, from `declCallType`'s role at clean values.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-- The codomain at which a stuck block's call holds its result (`evalCall`'s `resTy`, D104: `given` is the function type
`closeBlock` assembled, `.tPi [] (.pi hs ds (.val B)) rd`, and its domains). -/
def givenCod (given : Option (Value × List Value)) : Option Value :=
  given.bind fun (T, _) => match T with | .tPi _ (.pi _ _ (.val B)) _ => some B | _ => none

theorem termClean_prim {n : Nat} {s : String} {ts : List Term} :
    TermClean n (.prim s ts) ↔ ∀ t ∈ ts, TermClean n t :=
  termClean_list (C := Term.prim s) (fun _ _ => by simp only [Term.anyAtom])

theorem cmono_optTy : CMono (fun (r : Option Value) (s : MState) => OptTyClean s.absTy.size r) :=
  fun _ _ _ hn h => h.mono hn

/-- What a deferred hint's text embeds, read back by a selector that keeps only embedded values. -/
theorem mem_of_filterMap_val {g : Term → Option Value} (hg : ∀ t v, g t = some v → t = .val v) {as : List Term}
    {w : Value} (hw : w ∈ (as.filterMap g).toArray.toList) : Term.val w ∈ as := by
  rw [List.toList_toArray] at hw
  obtain ⟨t, ht, e⟩ := List.mem_filterMap.1 hw
  rw [hg t w e] at ht; exact ht

/-- **A clean hint in the forced shape embeds a clean Π-type and clean values**: either the hint is a clean TYPE (its
text clean, so every value it embeds is), or it is `hintLater P ws` with `P` a clean TYPE and `ws` clean VALUES. -/
theorem hintClean_forced {n : Nat} {P : Value} {as : List Term}
    (h : HintClean n (some (.sealed (.prim "⋄hint" (.val P :: as))))) :
    ValClean n P ∧ ∀ w, Term.val w ∈ as → ValClean n w ∧ w.anyAtom borrowAtom = false := by
  rcases h with h | ⟨P', ws, e, hP, hws⟩
  · have hT := valClean_sealed.1 (h _ rfl).1
    -- mc13: a clean TYPE holds no borrow, so neither does any value its text embeds
    have hnb : Term.anyAtomList borrowAtom (Term.val P :: as) = false := by
      have := (h _ rfl).2.2
      simpa only [hasBorrow_eq, Value.anyAtom, borrowAtom, Term.anyAtom, Bool.false_or] using this
    have hl := Term.anyAtomList_false_iff.1 hnb
    have hT' : TermClean n (.prim "⋄hint" (.val P :: as)) :=
      ⟨hT.1, hT.2, termAnyAtom_bbr_of_nb (by simpa only [Term.anyAtom] using hnb)⟩
    rw [termClean_prim] at hT'
    exact ⟨(termClean_val.1 (hT' _ (List.mem_cons_self ..))).1,
      fun w hw => ⟨(termClean_val.1 (hT' _ (List.mem_cons_of_mem _ hw))).1,
        by simpa only [Term.anyAtom] using hl _ (List.mem_cons_of_mem _ hw)⟩⟩
  · simp only [hintLater, Option.some.injEq, Value.sealed.injEq, Term.prim.injEq, List.cons.injEq,
      Term.val.injEq, true_and] at e
    obtain ⟨rfl, rfl⟩ := e
    refine ⟨hP.1, fun w hw => ?_⟩
    obtain ⟨w', hw', ⟨⟩⟩ := List.mem_map.1 hw
    exact hws _ hw'

/-- **`forceHint`'s step**: a clean hint (`HintClean`) forced is a clean TYPE, if any (`declCallType`'s role at the clean
values the deferred hint embeds); any other hint is returned unchanged, and is then a clean TYPE (a hint of the deferred
shape is forced, so the other branch never sees one). -/
theorem forceHint_step {n : Nat}
    (hD : ∀ (piTy : Value) (ws : Array Value), ∀ S₀ : MState, ValClean S₀.absTy.size piTy →
      (∀ w ∈ ws.toList, ValClean S₀.absTy.size w) →
      CleanInA S₀ (Ochr.declCallType n piTy ws) (fun r s' => TyClean s'.absTy.size r)) :
    ∀ (hint : Option Value), ∀ S₀ : MState, HintClean S₀.absTy.size hint →
      CleanInA S₀ (Ochr.forceHint (n + 1) hint) (fun r s' => OptTyClean s'.absTy.size r) := by
  intro hint A hh
  unfold Ochr.forceHint
  split
  · rename_i P as
    obtain ⟨hP, has⟩ := hintClean_forced hh
    refine cleanInA_map some cmono_optTy ?_
    refine CleanInA.post' (hD P _ A hP fun w hw => (has w (mem_of_filterMap_val ?_ hw)).1) ?_
    · intro t v e; cases t <;> simp at e; cases e; rfl
    · intro r s hr T e; cases e; exact hr
  · rename_i h hne
    refine cleanInA_pure _ fun s hs => ?_
    rcases hh with hh | ⟨P, ws, rfl, -, -⟩
    · exact hh.mono hs.le
    · exact (hne P (ws.toList.map Term.val) rfl).elim

/-! ## The call's leaves (mc10, job 1: what `evalCall`'s walk meets) -/

section CallLeaves
variable {A : MState}
open Ochr.Meaning.Steps.Slice Ochr.Meaning.Steps.Machine

@[cleanA] theorem cleanInA_argTakesHint (fuel : Nat) (typed byRef : Bool) (a : Term) :
    CleanInA A (argTakesHint fuel typed byRef a) :=
  cleanInA_of_keep (keep_argTakesHint fuel typed byRef a) fun _ _ _ => trivial

@[cleanA] theorem cleanInA_topIdx : CleanInA A topIdx := cleanInA_of_keep keep_topIdx fun _ _ _ => trivial

@[cleanA] theorem cleanInA_callTemps (f n : Nat) : CleanInA A (callTemps f n) :=
  cleanInA_of_keep (by unfold callTemps; keep_go) fun _ _ _ => trivial

@[cleanA] theorem cleanInA_wanted : CleanInA A wanted :=
  cleanInA_of_keep (by unfold wanted; keep_go) fun _ _ _ => trivial

@[cleanA] theorem cleanInA_callRecUid (f : Term) : CleanInA A (callRecUid f) :=
  cleanInA_of_keep (by unfold callRecUid; keep_go; all_goals exact keep_varPos _) fun _ _ _ => trivial

@[cleanA] theorem cleanInA_noteEnders (e : Array (Option Nat)) (ws : Array Value) : CleanInA A (noteEnders e ws) :=
  cleanInA_of_keep (by
    unfold noteEnders; keep_go
    all_goals (rw [Std.Legacy.Range.forIn_eq_forIn_range']; exact keep_forIn _ _ fun _ _ => by keep_go))
    fun _ _ _ => trivial

@[cleanA] theorem cleanInA_enderLoc (e : Array (Option Nat)) (ws : Array Value) : CleanInA A (enderLoc e ws) :=
  cleanInA_of_keep (by unfold enderLoc; keep_go) fun _ _ _ => trivial

/-- The declared readings of a call's arguments (`evalCall`'s `argDecls`): reads only. -/
@[cleanA] theorem cleanInA_mapM_declOf (n : Nat) (chk : Bool) (sc : List DeclInfo) (ns : List String) (ts : List Term) :
    CleanInA A (ts.toArray.mapM fun a => withLive true (declOf n chk sc ns a)) := by
  refine cleanInA_of_keep ?_ fun _ _ _ => trivial
  rw [List.mapM_toArray]
  exact Slice.keep_map _ (Slice.keep_mapM _ fun a => Slice.keep_withLive _ ((Slice.decideKeep n).2.2.2.2.2.2.2.2.1 _ _ _ _))

/-- A location wrapper (`atLoc`: errors relocated, never caught) keeps what its body keeps. -/
@[cleanA] theorem cleanInA_atLoc {α : Type} {l : Option Loc} {x : M α} {Q : α → MState → Prop} (hx : CleanInA A x Q) :
    CleanInA A (atLoc l x) Q := by
  unfold atLoc
  split
  · exact hx
  · unfold locateErrors tryCatchThe
    refine cleanInA_tryCatch hx fun e => ?_
    intro s f l' a s' f' l'' _ h
    split at h <;> cases h

/-- **`recHead`** (D162): the head a [Rec]-marked binding's call runs is the [Rec] entry's function (clean by the
state's clause, mc10) or the head value itself. -/
theorem cleanInA_recHead {fv : Value} {uid? : Option Nat} (hv : ValClean A.absTy.size fv) :
    CleanInA A (recHead fv uid?) (fun r s => ValClean s.absTy.size r) := by
  unfold recHead
  split
  · refine cleanInA_get_bind fun s hs => ?_
    split
    · rename_i ctx hc
      exact cleanInA_pure _ fun s' hs' =>
        ((hs.clean.2.2.2.2.2.2.2.2 ctx (List.mem_of_find?_eq_some hc)).1).mono hs'.le
    · exact cleanInA_err _
  · exact cleanInA_pure _ fun s hs => hv.mono hs.le

/-- The head keeps the root clause (mc13): the value itself, or a [Rec] entry's function, which holds no borrow at all
(door G, `StClean`'s [Rec] clause). -/
theorem cleanInA_recHead' {fv : Value} {uid? : Option Nat} (hv : ValClean A.absTy.size fv)
    (hvr : fv.borrowBelowRoot = false) :
    CleanInA A (recHead fv uid?) (fun r s => ValClean s.absTy.size r ∧ r.borrowBelowRoot = false) := by
  unfold recHead
  split
  · refine cleanInA_get_bind fun s hs => ?_
    split
    · rename_i ctx hc
      have h := hs.clean.2.2.2.2.2.2.2.2 ctx (List.mem_of_find?_eq_some hc)
      exact cleanInA_pure _ fun s' hs' => ⟨h.1.mono hs'.le, bbr_of_noBorrow h.2.1⟩
    · exact cleanInA_err _
  · exact cleanInA_pure _ fun s hs => ⟨hv.mono hs.le, hvr⟩

/-- **A statement position's argument** (`stmtArgIf`: an argument of a call that is a statement runs on its own copy,
`inStatement`, unless it runs in place): what its evaluation keeps, at any anchor grown from the call's. -/
@[cleanA] theorem cleanInA_stmtArgIf {fuel : Nat} {b : Bool} {a : Term} {x : M (Value × Option Value)}
    {Q : Value × Option Value → MState → Prop} (hQ : CMono Q)
    (hx : ∀ B, A.absTy.size ≤ B.absTy.size → CleanInA B x Q) : CleanInA A (stmtArgIf fuel b a x) Q := by
  unfold stmtArgIf
  split
  · first | exact hx A (Nat.le_refl _) | (simp only [bind_pure]; exact hx A (Nat.le_refl _))
  · refine cleanInA_bind (cleanInA_of_keep (by
        unfold stmtArgInPlace; keep_go
        all_goals exact (Slice.decideKeep _).2.2.2.2.2.2.2.2.1 _ _ _ _) fun _ _ _ => (trivial : True))
      fun c B hB _ => ?_
    split
    · exact hx B hB.le
    · exact cleanInA_inStatement hQ fun C hC => hx C (Nat.le_trans hB.le hC)

end CallLeaves

end Ochr.Meaning.Steps.Form.Master
