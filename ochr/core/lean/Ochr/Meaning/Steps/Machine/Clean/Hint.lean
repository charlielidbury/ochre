import Ochr.Meaning.Steps.Machine.Clean.D167

/-!
# Forcing a hint (mc10, job 1)

`forceHint` turns a hint the evaluator was handed into a type: a deferred hint (D124, `hintLater piTy ws`, the text
`⋄hint` with the function's Π-type and the argument VALUES embedded) is forced by `declCallType` at those values; any
other hint is returned as it is. Its step takes `HintClean` (RULING-mc9-8: a clean TYPE, or a deferred hint whose Π-type
is a clean TYPE and whose arguments are clean VALUES) to a clean TYPE, from `declCallType`'s role at clean values.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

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
    ValClean n P ∧ ∀ w, Term.val w ∈ as → ValClean n w := by
  rcases h with h | ⟨P', ws, e, hP, hws⟩
  · have hT := valClean_sealed.1 (h _ rfl).1
    rw [termClean_prim] at hT
    exact ⟨termClean_val.1 (hT _ (List.mem_cons_self ..)),
      fun w hw => termClean_val.1 (hT _ (List.mem_cons_of_mem _ hw))⟩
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
    refine CleanInA.post' (hD P _ A hP fun w hw => has w (mem_of_filterMap_val ?_ hw)) ?_
    · intro t v e; cases t <;> simp at e; cases e; rfl
    · intro r s hr T e; cases e; exact hr
  · rename_i h hne
    refine cleanInA_pure _ fun s hs => ?_
    rcases hh with hh | ⟨P, ws, rfl, -, -⟩
    · exact hh.mono hs.le
    · exact (hne P (ws.toList.map Term.val) rfl).elim

end Ochr.Meaning.Steps.Form.Master
