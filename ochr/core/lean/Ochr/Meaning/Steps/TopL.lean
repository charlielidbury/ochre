import Ochr.Meaning.Steps.TopI
import Ochr.Meaning.Steps.TopLeafE

/-!
# The acceptance test of the top at a LEMMA: `def L (n : Nat) : Eq(Nat, n, n) := refl` (lead56, 2026-11-29; docs/31 D317 on)

`consistency_of_master`'s links at the library and one function whose calls are ERASED (its class returns proofs),
without `by`: the route of `Steps/TopFixN.lean`, the leaf the erased one (`TopLeafE`). This file: the program, its
resolution (kernel), the stage at which `L` is checked, and the stage's declarations, which the kernel computes (the
library's `checkInd` runs in the kernel since main's structural place functions, D299: the trap of handoff section
fifty-five is out of date).

Resolved: `L`'s codomain is `.eq .nat #0 #0`, its body `refl`, i.e. `True`'s constructor `.ctor "True" 0 I [] []`. The
checker (traced, `[Def] L: goal ⊤`, `path ends with type ⊤ against goal ⊤`): the goal `Eq(Nat, σ0, σ0)` COMPUTES to `⊤`
when it is evaluated at the generic state (`mkEqM`: `conv σ0 σ0`, [Eq-refl]), so the leaf compares `⊤` with `⊤`.
-/

namespace Ochr.Meaning.Steps.Form.Top.LT

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master
open Ochr.Consistency Ochr.Surface Ochr.Meaning.Assembly
open Ochr.Meaning.DecideScope Ochr.Meaning.Steps.Slice

-- The program of the acceptance test: one lemma without `by` after the library.
open Ochr.Test in
ochr TopLP {
  def L (n : Nat) : Eq(Nat, n, n) := refl
}

/-- The program `q`. -/
def q : Program := TopLP.decls

/-- The whole program the checker checks: the library, then `q`. -/
def pq : Program := Prelude.decls ++ q

/-- The fuel of the test. -/
def F : Nat := 100000

/-- The resolution of the `i`-th declaration. -/
def resAt (i : Nat) : Except Exhausted (Except String Item) := (runResolve pq (pq.getD i default) F false).1

/-- `L`'s codomain: `Eq(Nat, n, n)`. -/
def codL : Term := .eq .nat (.place (.var 0)) (.place (.var 0))

/-- `L`'s body: `refl`, `True`'s constructor. -/
def bodyL : Term := .ctor "True" 0 ⟨"I"⟩ [] []

/-- `L`, as resolved. -/
def defL : Def := { name := "L", hs := [⟨"n"⟩], doms := [.nat], cod := codL, body := bodyL }

/-- `L`'s `fix` term. -/
def fixL : Term := .fix ⟨"L"⟩ [⟨"n"⟩] [.nat] codL none bodyL

/-- The item `L`, as resolved. -/
def isLItem : Except Exhausted (Except String Item) → Bool
  | .ok (.ok (.defn ⟨n, [h], [.nat], .eq .nat (.place (.var 0)) (.place (.var 0)), none, .ctor "True" 0 c [] [], none⟩)) =>
      n == "L" && h.name == "n" && c.name == "I"
  | _ => false

theorem pq_length : pq.length = 5 := by decide +kernel

set_option maxRecDepth 100000 in
theorem res_ind : One.isIndItem (resAt 0) = true ∧ One.isIndItem (resAt 1) = true ∧ One.isIndItem (resAt 2) = true ∧
    One.isIndItem (resAt 3) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem res_L : isLItem (resAt 4) = true := by decide +kernel

theorem defL_of {x : Except Exhausted (Except String Item)} (h : isLItem x = true) : x = .ok (.ok (.defn defL)) := by
  unfold isLItem at h; split at h
  · rename_i n hh c
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨⟨rfl, hn⟩, hc⟩ := h
    cases hh; cases c; simp only at hn hc; subst hn; subst hc; rfl
  · cases h

/-- The library's `i`-th item as resolved in `pq`. -/
def libItem (i : Nat) : Item := match resAt i with
  | .ok (.ok it) => it
  | _ => default

/-- The library's four items, as resolved. -/
def libItems : List Item := [libItem 0, libItem 1, libItem 2, libItem 3]

/-- **The stage's declarations after the library** (the kernel runs the library's `checkInd`): `Pair`, `False`, `True`
(sort `0`, no parameter, one constructor `I` with no field), `And`. -/
def libInds : List IndDecl := indsOf {} F libItems

/-- Every item of a resolution of `pq` is the resolution of its declaration. -/
theorem items_at {items : List Item} (hr : ResolvesTo pq F items) (i : Nat) (it : Item) (hi : items[i]? = some it) :
    resAt i = .ok (.ok it) := by
  have hlt : i < pq.length := by rw [← hr.1]; exact (List.getElem?_eq_some_iff.1 hi).1
  obtain ⟨_, h, -⟩ := hr.2 i (pq.getD i default) it (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl) hi
  exact h

/-- **The resolved items**: four inductive declarations (the library's, `libItems`), then `L`. -/
theorem items_shape {items : List Item} (hr : ResolvesTo pq F items) :
    items.length = 5 ∧ (∀ i, i < 4 → ∀ it, items[i]? = some it → ∃ d, it = .ind d) ∧
      items[4]? = some (.defn defL) ∧ items.take 4 = libItems := by
  have hl : items.length = 5 := by rw [hr.1, pq_length]
  obtain ⟨h0, h1, h2, h3⟩ := res_ind
  have hat : ∀ i, i < 5 → resAt i = .ok (.ok items[i]!) := fun i hi =>
    items_at hr i _ (by rw [List.getElem?_eq_getElem (by omega), getElem!_pos items i (by omega)])
  refine ⟨hl, fun i hi it hit => ?_, ?_, ?_⟩
  · have e := items_at hr i it hit
    have hind : One.isIndItem (resAt i) = true := by
      match i, hi with
      | 0, _ => exact h0
      | 1, _ => exact h1
      | 2, _ => exact h2
      | 3, _ => exact h3
    rw [e] at hind
    obtain ⟨d, hd⟩ := One.ind_of hind
    exact ⟨d, by cases hd; rfl⟩
  · have h4 : items[4]? = some items[4] := List.getElem?_eq_getElem (by omega)
    have e := items_at hr 4 _ h4
    have h1 := defL_of res_L
    rw [e] at h1
    rw [h4]
    injection h1 with h1
    injection h1 with h1
    rw [h1]
  · have hi : ∀ i, i < 4 → libItem i = items[i]! := fun i hi => by
      unfold libItem; rw [hat i (by omega)]
    match items, hl with
    | [a0, a1, a2, a3, _], _ =>
      simp only [List.take_succ_cons, List.take_zero, libItems, hi 0 (by omega), hi 1 (by omega), hi 2 (by omega),
        hi 3 (by omega)]
      rfl

/-- **A stage of `L`'s program at an item that is a definition**: the item is `L`, at the stage after the library,
whose Σ has no global, whose meanings are none, and whose declarations are the library's (`libInds`). -/
theorem atStage_L {dm : DataModel} {D : MState → Decisions} {Γ : List IndDecl} {items : List Item}
    (hr : ResolvesTo pq F items) {P : ProgState} {d : Def} (hin : AtStage dm D Γ F items P (.defn d)) :
    d = defL ∧ P.globals = [] ∧ P.means = [] ∧ P.inds = libInds := by
  obtain ⟨hl, hind, h4, htk⟩ := items_shape hr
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
  · unfold progMeaning
    have h2 := congrArg Prod.snd h
    simp only at h2
    rw [h2, htk]
    rfl

/-! ## The decisions at `L`'s code -/

/-- The readings of the body's frame: the parameter (`.other`), then the own-name slot `()` (`.unit`). -/
abbrev RIu : List DeclInfo := [.other, .unit]

/-- The readings of a frame holding the slot alone (the closure applied to no argument). -/
abbrev RU : List DeclInfo := [.unit]

def isPropD : DeclInfo → Bool
  | .prop => true
  | _ => false

theorem isPropD_eq {d : DeclInfo} (h : isPropD d = true) : d = .prop := by
  cases d <;> first | rfl | cases h

/-- **The shape of the library's declarations** that the decisions at `L`'s code read: four declarations named
`Pair`, `False`, `True`, `And`, `True` of sort `0` with no parameter and one constructor `I` with no field. -/
def indsShape (l0 l1 l2 l3 : IndDecl) : List IndDecl :=
  [{ l0 with name := "Pair" }, { l1 with name := "False" },
    { l2 with name := "True", sort := 0, params := [], ctors := [("I", [])] }, { l3 with name := "And" }]

set_option maxRecDepth 100000 in
theorem libInds_facts : libInds.length = 4 ∧ (libInds[0]!).name = "Pair" ∧ (libInds[1]!).name = "False" ∧
    (libInds[2]!).name = "True" ∧ (libInds[2]!).sort = 0 ∧ (libInds[2]!).params.isEmpty = true ∧
    (libInds[2]!).ctors.map (fun c => (c.1, c.2.length)) = [("I", 0)] ∧ (libInds[3]!).name = "And" := by
  decide +kernel

/-- **The library's declarations have the shape** (kernel: the library's `checkInd` run). -/
theorem libInds_shape : libInds = indsShape libInds[0]! libInds[1]! libInds[2]! libInds[3]! := by
  obtain ⟨hl, h0, h1, h2, h2s, h2p, h2c, h3⟩ := libInds_facts
  generalize libInds = I at hl h0 h1 h2 h2s h2p h2c h3 ⊢
  match I, hl with
  | [a0, a1, a2, a3], _ =>
    change a0.name = "Pair" at h0
    change a1.name = "False" at h1
    change a2.name = "True" at h2
    change a2.sort = 0 at h2s
    change a2.params.isEmpty = true at h2p
    change a2.ctors.map (fun c => (c.1, c.2.length)) = [("I", 0)] at h2c
    change a3.name = "And" at h3
    show [a0, a1, a2, a3] = indsShape a0 a1 a2 a3
    unfold indsShape
    have e2p : a2.params = [] := List.isEmpty_iff.1 h2p
    have e2c : a2.ctors = [("I", [])] := by
      generalize a2.ctors = cs at h2c
      rcases cs with _ | ⟨⟨n, fs⟩, _ | ⟨c, cs⟩⟩
      · cases h2c
      · simp only [List.map_cons, List.map_nil, List.cons.injEq, Prod.mk.injEq, List.length_eq_zero_iff,
          and_true] at h2c
        rw [h2c.1, h2c.2]
      · simp at h2c
    cases a0; cases a1; cases a2; cases a3
    simp_all

namespace Aux

open Ochr.Meaning.Regress.GenNeutralContent (isOk outVal)
open Ochr.Meaning.Steps.Form.ColumnC.Aux (flagsRun isOther)
open Ochr.Meaning.Steps.Form.ColumnI.Aux (typeDeclRun piSortRun)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

-- at every state: the domain, the codomain's reading, the sort, the `fix` term's flags
theorem ok_td_cod (st : MState) : isOk (typeDeclRun codL) (scopeState st [.other]) 1000 = true := by rfl
theorem val_td_cod (st : MState) : isPropD (outVal (typeDeclRun codL) (scopeState st [.other]) 1000) = true := by rfl
theorem ok_piSort (st : MState) : isOk (piSortRun (.pi [⟨"n"⟩] [.nat] codL)) (scopeState st []) 1000 = true := by rfl
theorem val_piSort (st : MState) : outVal (piSortRun (.pi [⟨"n"⟩] [.nat] codL)) (scopeState st []) 1000 = 0 := by rfl
theorem ok_flags_fix (st : MState) : isOk (flagsRun fixL) (scopeState st []) 1000 = true := by rfl
theorem val_flags_fix (st : MState) : outVal (flagsRun fixL) (scopeState st []) 1000 = (true, true) := by rfl

-- at a state whose declarations have the library's shape (`indsShape`): the body is a proof
theorem ok_flags_body (st : MState) (l0 l1 l2 l3 : IndDecl) (sc : List DeclInfo) :
    isOk (flagsRun bodyL) (scopeState { st with inds := indsShape l0 l1 l2 l3 } sc) 1000 = true := by rfl
theorem val_flags_body (st : MState) (l0 l1 l2 l3 : IndDecl) (sc : List DeclInfo) :
    outVal (flagsRun bodyL) (scopeState { st with inds := indsShape l0 l1 l2 l3 } sc) 1000 = (true, true) := by rfl

-- the codomain's sides: the read of `#0` at the parameter's frame
theorem ok_flags_side (st : MState) : isOk (flagsRun (.place (.var 0))) (scopeState st [.other]) 1000 = true := by rfl
theorem val_flags_side (st : MState) :
    outVal (flagsRun (.place (.var 0))) (scopeState st [.other]) 1000 = (false, false) := by rfl
theorem ok_pd_side (st : MState) : isOk (ColumnR.Aux.pdRun (.var 0)) (scopeState st [.other]) 1000 = true := by rfl
theorem val_pd_side (st : MState) : isOther (outVal (ColumnR.Aux.pdRun (.var 0)) (scopeState st [.other]) 1000) = true := by rfl

-- the codomain's sides at the empty frame (the closure's codomain read at no argument)
theorem ok_flags_side0 (st : MState) : isOk (flagsRun (.place (.var 0))) (scopeState st []) 1000 = true := by rfl
theorem val_flags_side0 (st : MState) :
    outVal (flagsRun (.place (.var 0))) (scopeState st []) 1000 = (false, false) := by rfl
theorem ok_pd_side0 (st : MState) : isOk (ColumnR.Aux.pdRun (.var 0)) (scopeState st []) 1000 = true := by rfl
theorem val_pd_side0 (st : MState) : isOther (outVal (ColumnR.Aux.pdRun (.var 0)) (scopeState st []) 1000) = true := by rfl

end Aux

/-- **What every link reads of a decision table at `L`'s code, at every state**: the domain `Nat` read `.other`, the
codomain `Eq(Nat, n, n)` read as a proposition (so `L`'s calls are erased), the type's sort `0`, the `fix` term a proof,
and the read of the parameter in the codomain's sides decided data, a move. -/
def DecL (D : Decisions) : Prop :=
  D.typeDecl [] .nat = .other ∧ D.typeDecl [.other] codL = .prop ∧ D.piSort [] (.pi [⟨"n"⟩] [.nat] codL) = 0 ∧
    D.flags [] fixL = (true, true) ∧ D.flags [.other] (.place (.var 0)) = (false, false) ∧
    D.placeDecl [.other] (.var 0) = .other ∧ D.copy .other = false

/-- **What a table reads of `L`'s body at a state with the library's declarations**: a proof, at both frames the
closure can run it in. -/
def DecLB (D : Decisions) : Prop := D.flags RIu bodyL = (true, true) ∧ D.flags RU bodyL = (true, true)

/-- **`DecL` at every table aligned with the checker, at EVERY state** (PROVED, kernel). -/
theorem decL_of {D : Decisions} {st : MState} (hd : DecTab D st) : DecL D := by
  open Ochr.Meaning.Regress.GenNeutralContent in
  open Ochr.Meaning.Steps.Form.ColumnC.Aux in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd.typeDecl 100 [] .nat _ 1000 _
      (runs_out (ColumnI.Aux.typeDeclRun .nat) _ 1000 (IT.Aux.ok_td_nat st [] (.inl rfl)))]
    exact isOther_eq (IT.Aux.val_td_nat st [] (.inl rfl))
  · rw [hd.typeDecl 100 [.other] codL _ 1000 _ (runs_out (ColumnI.Aux.typeDeclRun codL) _ 1000 (Aux.ok_td_cod st))]
    exact isPropD_eq (Aux.val_td_cod st)
  · rw [hd.piSort 100 [] _ _ 1000 _ (runs_out (ColumnI.Aux.piSortRun _) _ 1000 (Aux.ok_piSort st)), Aux.val_piSort]
  · rw [hd.flags 100 [] fixL _ 1000 _ (runs_out (flagsRun fixL) _ 1000 (Aux.ok_flags_fix st)), Aux.val_flags_fix]
  · rw [hd.flags 100 [.other] _ _ 1000 _ (runs_out (flagsRun _) _ 1000 (Aux.ok_flags_side st)), Aux.val_flags_side]
  · exact (hd.placeDecl 100 [.other] (.var 0) _ 1000 _
      (runs_out (ColumnR.Aux.pdRun (.var 0)) _ 1000 (Aux.ok_pd_side st))).trans (isOther_eq (Aux.val_pd_side st))
  · rw [hd.copy 100 .other _ 1000 _ (runs_out ColumnR.Aux.cpRun _ 1000 (IT.Aux.ok_cp st)), IT.Aux.val_cp]

/-- A state whose declarations are the library's is one at the library's shape. -/
theorem st_shape {st : MState} (hI : st.inds = libInds) :
    st = { st with inds := indsShape libInds[0]! libInds[1]! libInds[2]! libInds[3]! } := by
  rw [← libInds_shape, ← hI]

/-- **`DecLB` at every table aligned with the checker at a state with the library's declarations** (PROVED: the
decision at the shape, kernel; the shape, kernel). -/
theorem decLB_of {D : Decisions} {st : MState} (hd : DecTab D st) (hI : st.inds = libInds) : DecLB D := by
  open Ochr.Meaning.Regress.GenNeutralContent in
  open Ochr.Meaning.Steps.Form.ColumnC.Aux in
  rw [st_shape hI] at hd
  refine ⟨?_, ?_⟩
  · rw [hd.flags 100 RIu bodyL _ 1000 _ (runs_out (flagsRun bodyL) _ 1000 (Aux.ok_flags_body st _ _ _ _ RIu)),
      Aux.val_flags_body]
  · rw [hd.flags 100 RU bodyL _ 1000 _ (runs_out (flagsRun bodyL) _ 1000 (Aux.ok_flags_body st _ _ _ _ RU)),
      Aux.val_flags_body]

/-- **`DecL` at the chain's decisions of every state.** -/
theorem decL_chain (st : MState) : DecL (chainDecisions F st) := decL_of (One.decTab_chain F st)

/-- **`DecLB` at the chain's decisions of every state with the library's declarations.** -/
theorem decLB_chain {st : MState} (hI : st.inds = libInds) : DecLB (chainDecisions F st) :=
  decLB_of (One.decTab_chain F st) hI

/-- **The read of `#0` at the empty frame** (where the codomain is read at no argument): decided data, read `.other`. -/
def DecL0 (D : Decisions) : Prop := D.flags [] (.place (.var 0)) = (false, false) ∧ D.placeDecl [] (.var 0) = .other

theorem decL0_of {D : Decisions} {st : MState} (hd : DecTab D st) : DecL0 D := by
  open Ochr.Meaning.Regress.GenNeutralContent in
  open Ochr.Meaning.Steps.Form.ColumnC.Aux in
  refine ⟨?_, ?_⟩
  · rw [hd.flags 100 [] _ _ 1000 _ (runs_out (flagsRun _) _ 1000 (Aux.ok_flags_side0 st)), Aux.val_flags_side0]
  · exact (hd.placeDecl 100 [] (.var 0) _ 1000 _
      (runs_out (ColumnR.Aux.pdRun (.var 0)) _ 1000 (Aux.ok_pd_side0 st))).trans (isOther_eq (Aux.val_pd_side0 st))

theorem decL0_chain (st : MState) : DecL0 (chainDecisions F st) := decL0_of (One.decTab_chain F st)

end Ochr.Meaning.Steps.Form.Top.LT
