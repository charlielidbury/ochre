import Ochr.Meaning.Steps.TopOne

/-!
# The acceptance test at the brief's `def one : Nat := S(Z)` (lead52, 2026-11-29; docs/31 D303)

Since main's D150 the surface's `S(Z)` is the constructor applied: the brief's program (`TopOne.TopOneS`, the library
then `def one : Nat := S(Z)`) resolves to the SAME items as `def one : Nat := 1` (`TopOne.pq`). So `hlinks_one`
is the test at the brief's program too (`hlinks_oneS`): a resolution of the brief's program is a resolution of `pq`
(`resolvesTo_S`), since the constructor table is built from the inductive declarations only (`Tables.ofProgram`, which a
definition does not touch), the library's declarations are the same, and the last item is `ProgSanity.oneDef` on both
sides (`resS_one`, `res_one`).
-/

namespace Ochr.Meaning.Steps.Form.Top.One

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master
open Ochr.Consistency Ochr.Surface Ochr.Meaning.Assembly

/-- The brief's program: the library, then `def one : Nat := S(Z)`. -/
def pqS : Program := Prelude.decls ++ TopOneS.decls

/-- A definition at the end of a program adds nothing to its constructor table. -/
theorem tables_def_end (A : List SDecl) (x : SDecl) (hx : x.ind? = none) :
    Tables.ofProgram (A ++ [x]) = Tables.ofProgram A := by
  simp [Tables.ofProgram, List.foldl_append, hx]

theorem decls_P : TopOneP.decls = [TopOneP.decls.getD 0 default] := rfl
theorem decls_S : TopOneS.decls = [TopOneS.decls.getD 0 default] := rfl
theorem ind_P : (TopOneP.decls.getD 0 default).ind? = none := by decide +kernel
theorem ind_S : (TopOneS.decls.getD 0 default).ind? = none := by decide +kernel

/-- The two programs have one constructor table. -/
theorem tables_S : Tables.ofProgram pqS = Tables.ofProgram pq := by
  unfold pqS pq q
  rw [decls_S, decls_P, tables_def_end _ _ ind_S, tables_def_end _ _ ind_P]

/-- So every declaration resolves alike in the two programs. -/
theorem runResolve_S (d : SDecl) (fuel : Nat) (r : Bool) : runResolve pqS d fuel r = runResolve pq d fuel r := by
  unfold runResolve; rw [tables_S]

theorem pqS_length : pqS.length = 5 := by decide +kernel
theorem prelude_length : Prelude.decls.length = 4 := by decide +kernel

/-- The library's declarations are the same in the two programs. -/
theorem pqS_getElem? {i : Nat} (hi : i < 4) : pqS[i]? = pq[i]? := by
  unfold pqS pq
  rw [List.getElem?_append_left (by rw [prelude_length]; exact hi),
    List.getElem?_append_left (by rw [prelude_length]; exact hi)]

/-- **A resolution of the brief's program is a resolution of `pq`** (main's D150: the same items). -/
theorem resolvesTo_S {items : List Item} (h : ResolvesTo pqS F items) : ResolvesTo pq F items := by
  refine ⟨by rw [h.1, pqS_length, pq_length], fun i d it hd hit => ?_⟩
  have hl : i < 5 := by
    have := (List.getElem?_eq_some_iff.1 hd).1; rw [pq_length] at this; exact this
  by_cases hi : i < 4
  · obtain ⟨st, h1, -⟩ := h.2 i d it (by rw [pqS_getElem? hi]; exact hd) hit
    exact ⟨_, by rw [← runResolve_S]; exact h1, rfl⟩
  · obtain rfl : i = 4 := by omega
    have hdS : pqS[4]? = some (pqS.getD 4 default) := by
      rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem (by rw [pqS_length]; omega)]; rfl
    obtain ⟨st, h1, -⟩ := h.2 4 _ it hdS hit
    have hs := oneDef_of resS_one
    rw [show (Prelude.decls ++ TopOneS.decls) = pqS from rfl] at hs
    rw [hs] at h1
    injection h1 with h1; injection h1 with h1
    subst h1
    have hd4 : d = pq.getD 4 default := by
      rw [List.getD_eq_getElem?_getD, hd]; rfl
    subst hd4
    exact ⟨_, oneDef_of res_one, rfl⟩

/-- **The acceptance test at the brief's `def one : Nat := S(Z)`**: `hlinks_one`'s links, at every resolution of the
brief's program (they are `pq`'s items). Assumes what `hlinks_one` assumes (no fact). -/
theorem hlinks_oneS : ∀ items, ResolvesTo pqS F items →
    ∀ dm, (∀ d' ∈ indsOf {} F items, dm.covers d') →
      (∀ k, k ≤ items.length → DataFaithful dm (chainDecisions F) (indsOf {} F items)
        (progMeaning dm (chainDecisions F) (indsOf {} F items) (fun _ => .err) {} F (items.take k))) →
      TopLinks dm (chainDecisions F) (indsOf {} F items) F items :=
  fun items hr => hlinks_one items (resolvesTo_S hr)

end Ochr.Meaning.Steps.Form.Top.One
