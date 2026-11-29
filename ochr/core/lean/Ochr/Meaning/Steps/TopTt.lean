import Ochr.Meaning.Steps.TopOne

/-!
# The acceptance test of the top at a PROOF CONSTANT: `def tt : True := refl` (lead55, 2026-11-29; docs/31 D316, D317)

`consistency_of_master`'s links (`hlinks`) at the library and one proof constant, by `hlinks_one`'s template. A closed
definition of `False` would be a proof constant; this is the first of the class the top has been tested at.

**The program.** `refl` is notation for `True`'s constructor (`.ctor "True" 0 I [] []`, `Surface`); the type `True`
resolves to `.tind "True" []`. The checker's constant branch: the goal `⊤` (`.tInd "True" []`), the body erased (a
constructor of a `Prop` inductive, D42: `evalAt` runs it on a private copy, `inStatement`) to `(⋆, ⊤)`, `conv ⊤ ⊤`,
[Return], the entry `tt : ⊤ := ⋆` (`isPropV`).
-/

namespace Ochr.Meaning.Steps.Form.Top.Tt

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master
open Ochr.Consistency Ochr.Surface Ochr.Meaning.Assembly
open Ochr.Meaning.DecideScope Ochr.Meaning.Steps.Slice
open Ochr.Meaning.Steps.Form.Top.One (isIndItem ind_of stB)

open Ochr.Test in
ochr TopTtP {
  def tt : True := refl
}

/-- The program `q`. -/
def q : Program := TopTtP.decls

/-- The whole program the checker checks: the library, then `q`. -/
def pq : Program := Prelude.decls ++ q

/-- The fuel of the test. -/
def F : Nat := 100000

/-- The resolution of the `i`-th declaration. -/
def resAt (i : Nat) : Except Exhausted (Except String Item) := (runResolve pq (pq.getD i default) F false).1

/-- `tt` as resolved. -/
def ttDef : Def := ⟨"tt", [], [], .tind "True" [], none, .ctor "True" 0 ⟨"I"⟩ [] [], none⟩

/-- The item `def tt : True := refl` as resolved. -/
def isTtItem : Except Exhausted (Except String Item) → Bool
  | .ok (.ok (.defn ⟨n, [], [], .tind "True" [], none, .ctor "True" 0 ⟨"I"⟩ [] [], none⟩)) => n == "tt"
  | _ => false

theorem pq_length : pq.length = 5 := by decide +kernel

set_option maxRecDepth 100000 in
theorem res_ind : isIndItem (resAt 0) = true ∧ isIndItem (resAt 1) = true ∧ isIndItem (resAt 2) = true ∧
    isIndItem (resAt 3) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem res_tt : isTtItem (resAt 4) = true := by decide +kernel

theorem ttDef_of {x : Except Exhausted (Except String Item)} (h : isTtItem x = true) :
    x = .ok (.ok (.defn ttDef)) := by
  unfold isTtItem at h; split at h
  · simp only [beq_iff_eq] at h; subst h; rfl
  · cases h


/-- Every item of a resolution of `pq` is the resolution of its declaration. -/
theorem items_at {items : List Item} (hr : ResolvesTo pq F items) (i : Nat) (it : Item) (hi : items[i]? = some it) :
    resAt i = .ok (.ok it) := by
  have hlt : i < pq.length := by rw [← hr.1]; exact (List.getElem?_eq_some_iff.1 hi).1
  obtain ⟨_, h, -⟩ := hr.2 i (pq.getD i default) it (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl) hi
  exact h

/-- **The resolved items**: four inductive declarations, then `tt`. -/
theorem items_shape {items : List Item} (hr : ResolvesTo pq F items) :
    items.length = 5 ∧ (∀ i, i < 4 → ∀ it, items[i]? = some it → ∃ d, it = .ind d) ∧
      items[4]? = some (.defn ttDef) := by
  have hl : items.length = 5 := by rw [hr.1, pq_length]
  obtain ⟨h0, h1, h2, h3⟩ := res_ind
  refine ⟨hl, fun i hi it hit => ?_, ?_⟩
  · have e := items_at hr i it hit
    have hind : isIndItem (resAt i) = true := by
      match i, hi with
      | 0, _ => exact h0
      | 1, _ => exact h1
      | 2, _ => exact h2
      | 3, _ => exact h3
    rw [e] at hind
    obtain ⟨d, hd⟩ := ind_of hind
    exact ⟨d, by cases hd; rfl⟩
  · have h4 : items[4]? = some items[4] := List.getElem?_eq_getElem (by omega)
    have e := items_at hr 4 _ h4
    have h1 := ttDef_of res_tt
    rw [e] at h1
    rw [h4]
    injection h1 with h1
    injection h1 with h1
    rw [h1]

/-- **A stage of `tt`'s program at an item that is a definition**: the item is `tt`, at the stage after the library,
whose Σ has no global, whose meanings are none, and whose declarations are the library's. -/
theorem atStage_tt {dm : DataModel} {D : MState → Decisions} {Γ : List IndDecl} {items : List Item}
    (hr : ResolvesTo pq F items) {P : ProgState} {d : Def} (hin : AtStage dm D Γ F items P (.defn d)) :
    d = ttDef ∧ P.globals = [] ∧ P.means = [] ∧ P.inds = indsOf {} F (items.take 4) := by
  obtain ⟨hl, hind, h4⟩ := items_shape hr
  obtain ⟨k, hk, rfl⟩ := hin
  have hk5 : k < 5 := hl ▸ (List.getElem?_eq_some_iff.1 hk).1
  have hk4 : k = 4 := by
    rcases Nat.lt_or_ge k 4 with h | h
    · obtain ⟨d', hd'⟩ := hind k h _ hk
      cases hd'
    · omega
  subst hk4
  rw [h4] at hk
  injection hk with hk
  injection hk with hk
  subst hk
  have htake : ∀ it ∈ items.take 4, ∃ d, it = .ind d := by
    intro it hit
    obtain ⟨i, hi, e⟩ := List.getElem_of_mem hit
    rw [List.getElem_take] at e
    simp only [List.length_take] at hi
    exact hind i (by omega) it (by rw [← e]; exact List.getElem?_eq_getElem _)
  have h := progMeaningFrom_sigAfter dm D Γ (fun _ => .err) {} F {} (items.take 4)
  simp only at h
  refine ⟨rfl, ?_, ?_, ?_⟩
  · unfold progMeaning
    have h1 := congrArg Prod.fst h
    simp only at h1
    rw [h1]
    exact One.sigAfterFrom_globals_ind {} F _ _ htake
  · unfold progMeaning
    exact One.progMeaningFrom_means_ind dm D Γ _ {} F _ {} htake
  · unfold progMeaning indsOf
    have h2 := congrArg Prod.snd h
    simp only at h2
    rw [h2]

end Ochr.Meaning.Steps.Form.Top.Tt
