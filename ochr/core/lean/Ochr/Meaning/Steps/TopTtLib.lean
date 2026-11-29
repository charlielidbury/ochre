import Ochr.Meaning.Steps.TopLHlinks
import Ochr.Meaning.Steps.TopTt

/-!
# The library's declarations are the same after every program of definitions (lead57, 2026-11-30)

The acceptance tests each resolve their own program `Prelude.decls ++ q`. The resolution of a declaration reads the
whole program only through its constructor table (`Tables.ofProgram`), which a definition does not extend. So at every
program whose own declarations are definitions, the library resolves exactly as in `L`'s program, and the stage after
the library has `L`'s declarations, `LT.libInds`: every fact the kernel computed about them (`libInds_facts`, the shape,
`find_true`, `trueD_inhabited`) serves every such test without being computed again.
-/

namespace Ochr.Meaning.Steps.Form.Top.Lib

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master
open Ochr.Consistency Ochr.Surface Ochr.Meaning.Assembly

theorem foldl_defs {f : Tables → SDecl → Tables} (hf : ∀ t d, d.ind? = none → f t d = t) :
    ∀ (q : List SDecl) (t : Tables), (∀ d ∈ q, d.ind? = none) → q.foldl f t = t
  | [], _, _ => rfl
  | d :: q, t, h => by
    rw [List.foldl_cons, hf t d (h d List.mem_cons_self)]
    exact foldl_defs hf q t (fun d' hd' => h d' (List.mem_cons_of_mem _ hd'))

/-- **A program's constructor table is not extended by definitions.** -/
theorem tables_append_defs (p q : List SDecl) (h : ∀ d ∈ q, d.ind? = none) :
    Tables.ofProgram (p ++ q) = Tables.ofProgram p := by
  unfold Tables.ofProgram
  rw [List.foldl_append]
  exact foldl_defs (fun t d hd => by simp only [hd]) q _ h

theorem prelude_length : Prelude.decls.length = 4 := by decide +kernel

/-- The library's declarations of `L`'s program are definitions only after the library. -/
theorem lq_defs : ∀ d ∈ LT.q, d.ind? = none := by
  have h : LT.q.all (fun d => d.ind?.isNone) = true := by decide +kernel
  intro d hd
  exact Option.isNone_iff_eq_none.1 (List.all_eq_true.1 h d hd)

/-- **The library resolves alike in every program of definitions after it**: its `i`-th declaration's resolution is the
one in `L`'s program. -/
theorem resAt_lib (q : List SDecl) (hq : ∀ d ∈ q, d.ind? = none) (i : Nat) (hi : i < 4) :
    (runResolve (Prelude.decls ++ q) ((Prelude.decls ++ q).getD i default) LT.F false).1 = LT.resAt i := by
  unfold LT.resAt LT.pq runResolve
  have hg : ∀ r : List SDecl, (Prelude.decls ++ r).getD i default = Prelude.decls.getD i default := fun r => by
    rw [List.getD_eq_getElem?_getD, List.getD_eq_getElem?_getD, List.getElem?_append_left (by rw [prelude_length]; exact hi)]
  rw [hg, hg, tables_append_defs _ _ hq, tables_append_defs _ _ lq_defs]

end Ochr.Meaning.Steps.Form.Top.Lib

namespace Ochr.Meaning.Steps.Form.Top.Tt

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master
open Ochr.Consistency Ochr.Surface Ochr.Meaning.Assembly

theorem q_defs : ∀ d ∈ q, d.ind? = none := by
  have h : q.all (fun d => d.ind?.isNone) = true := by decide +kernel
  intro d hd
  exact Option.isNone_iff_eq_none.1 (List.all_eq_true.1 h d hd)

theorem resAt_eq (i : Nat) (hi : i < 4) : resAt i = LT.resAt i := Lib.resAt_lib q q_defs i hi

/-- **The library's items in `tt`'s program are `L`'s.** -/
theorem items_take {items : List Item} (hr : ResolvesTo pq F items) : items.take 4 = LT.libItems := by
  have hl : items.length = 5 := (items_shape hr).1
  have hat' : ∀ i, i < 5 → resAt i = .ok (.ok items[i]!) := fun i hi =>
    items_at hr i _ (by rw [List.getElem?_eq_getElem (by omega), getElem!_pos items i (by omega)])
  have hat : ∀ i, i < 4 → LT.libItem i = items[i]! := fun i hi => by
    unfold LT.libItem
    rw [← resAt_eq i hi, hat' i (by omega)]
  match items, hl with
  | [a0, a1, a2, a3, _], _ =>
    simp only [List.take_succ_cons, List.take_zero, LT.libItems, hat 0 (by omega), hat 1 (by omega), hat 2 (by omega),
      hat 3 (by omega)]
    rfl

/-- **A stage of `tt`'s program at a definition**: `tt`, Σ empty, no meaning, the library's declarations `LT.libInds`. -/
theorem atStage_tt' {dm : DataModel} {D : MState → Decisions} {Γ : List IndDecl} {items : List Item}
    (hr : ResolvesTo pq F items) {P : ProgState} {d : Def} (hin : AtStage dm D Γ F items P (.defn d)) :
    d = ttDef ∧ P.globals = [] ∧ P.means = [] ∧ P.inds = LT.libInds := by
  obtain ⟨h1, h2, h3, h4⟩ := atStage_tt hr hin
  exact ⟨h1, h2, h3, by rw [h4, items_take hr]; rfl⟩

end Ochr.Meaning.Steps.Form.Top.Tt
