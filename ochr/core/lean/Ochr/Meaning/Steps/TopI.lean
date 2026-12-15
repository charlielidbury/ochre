import Ochr.Meaning.Steps.TopRRet
import Ochr.Meaning.Steps.TopLeaf

/-!
# The acceptance test of the top at a function WITHOUT `by`: the program and its decisions (lead51, 2026-11-28; docs/31 D298 on)

`consistency_of_master`'s links at the program `def Idn (n : Nat) : Nat := n` after the library (the brief's `I`, renamed:
the library declares `I`, `True`'s constructor): the route of a function
without `by` through the top (`Steps/TopFixN.lean`, R-dec, docs/31 D296), the constant's way with no knot. (The column
`I`'s function is `S(n)`, whose surface form is a call of the closure `succFn`, docs/31 D124; the test is made at the
identity, whose body is one read of its parameter, `.place (.var 0)`, and whose start state is the column's `stI` with
the stage's declarations.) This file: the program, its resolution (kernel), the stage at which `I` is checked, and the
decisions every link reads at `I`'s code, at EVERY state (computed by `rfl`: the checker's decision procedures at those
terms read neither the declarations nor Σ, so the kernel evaluates them with the rest of the state free).
-/

namespace Ochr.Meaning.Steps.Form.Top.IT

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master
open Ochr.Consistency Ochr.Surface Ochr.Meaning.Assembly
open Ochr.Meaning.DecideScope Ochr.Meaning.Steps.Slice
open Ochr.Meaning.Steps.Form.FixEqDesc
open Ochr.Meaning.Steps.Form.ColumnI (psI outI piNat)

-- The program of the acceptance test: one function without `by` after the library.
open Ochr.Test in
ochr TopIP {
  def Idn (n : Nat) : Nat := n
}

/-- The program `q`. -/
def q : Program := TopIP.decls

/-- The whole program the checker checks: the library, then `q`. -/
def pq : Program := Prelude.decls ++ q

/-- The fuel of the test. -/
def F : Nat := 100000

/-- The resolution of the `i`-th declaration. -/
def resAt (i : Nat) : Except Exhausted (Except String Item) := (runResolve pq (pq.getD i default) F false).1

/-- `I`'s body: the read of its parameter. -/
def bodyId : Term := .place (.var 0)

/-- `I`, as resolved. -/
def defId : Def := { name := "Idn", hs := [⟨"n"⟩], doms := [.nat], cod := .nat, body := bodyId }

/-- `I`'s `fix` term. -/
def fixId : Term := .fix ⟨"Idn"⟩ [⟨"n"⟩] [.nat] .nat none bodyId

/-- The item `I`, as resolved. -/
def isIItem : Except Exhausted (Except String Item) → Bool
  | .ok (.ok (.defn ⟨n, [h], [.nat], .nat, none, .place (.var 0), none⟩)) => n == "Idn" && h.name == "n"
  | _ => false

theorem pq_length : pq.length = 5 := by decide +kernel

set_option maxRecDepth 100000 in
theorem res_ind : One.isIndItem (resAt 0) = true ∧ One.isIndItem (resAt 1) = true ∧ One.isIndItem (resAt 2) = true ∧
    One.isIndItem (resAt 3) = true := by decide +kernel

set_option maxRecDepth 100000 in
theorem res_I : isIItem (resAt 4) = true := by decide +kernel

theorem defId_of {x : Except Exhausted (Except String Item)} (h : isIItem x = true) : x = .ok (.ok (.defn defId)) := by
  unfold isIItem at h; split at h
  · rename_i n hh
    simp only [Bool.and_eq_true, beq_iff_eq] at h
    obtain ⟨rfl, hn⟩ := h
    cases hh; simp only at hn; subst hn; rfl
  · cases h

/-- Every item of a resolution of `pq` is the resolution of its declaration. -/
theorem items_at {items : List Item} (hr : ResolvesTo pq F items) (i : Nat) (it : Item) (hi : items[i]? = some it) :
    resAt i = .ok (.ok it) := by
  have hlt : i < pq.length := by rw [← hr.1]; exact (List.getElem?_eq_some_iff.1 hi).1
  obtain ⟨_, h, -⟩ := hr.2 i (pq.getD i default) it (by rw [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hlt]; rfl) hi
  exact h

/-- **The resolved items**: four inductive declarations, then `I`. -/
theorem items_shape {items : List Item} (hr : ResolvesTo pq F items) :
    items.length = 5 ∧ (∀ i, i < 4 → ∀ it, items[i]? = some it → ∃ d, it = .ind d) ∧
      items[4]? = some (.defn defId) := by
  have hl : items.length = 5 := by rw [hr.1, pq_length]
  obtain ⟨h0, h1, h2, h3⟩ := res_ind
  refine ⟨hl, fun i hi it hit => ?_, ?_⟩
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
    have h1 := defId_of res_I
    rw [e] at h1
    rw [h4]
    injection h1 with h1
    injection h1 with h1
    rw [h1]

/-- **A stage of `I`'s program at an item that is a definition**: the item is `I`, at the stage after the library,
whose Σ has no global and whose meanings are none. -/
theorem atStage_I {dm : DataModel} {D : MState → Decisions} {Γ : List IndDecl} {items : List Item}
    (hr : ResolvesTo pq F items) {P : ProgState} {d : Def} (hin : AtStage dm D Γ F items P (.defn d)) :
    d = defId ∧ P.globals = [] ∧ P.means = [] := by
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
  refine ⟨rfl, ?_, ?_⟩
  · have h := progMeaningFrom_sigAfter dm D Γ (fun _ => .err) {} F {} (items.take 4)
    simp only at h
    unfold progMeaning
    have h1 := congrArg Prod.fst h
    simp only at h1
    rw [h1]
    exact One.sigAfterFrom_globals_ind {} F _ _ htake
  · unfold progMeaning
    exact One.progMeaningFrom_means_ind dm D Γ _ {} F _ {} htake

/-! ## The decisions at `Idn`'s code, at every state -/

/-- The readings of the body's frame: the parameter (`.other`), then the own-name slot `()` (`.unit`). -/
abbrev RIu : List DeclInfo := [.other, .unit]

/-- The readings of a frame holding the slot alone (the closure applied to no argument). -/
abbrev RU : List DeclInfo := [.unit]

namespace Aux

open Ochr.Meaning.Regress.GenNeutralContent (isOk outVal)
open Ochr.Meaning.Steps.Form.ColumnC.Aux (flagsRun isOther)
open Ochr.Meaning.Steps.Form.ColumnI.Aux (typeDeclRun piSortRun)
open Ochr.Meaning.Steps.Form.ColumnR.Aux (pdRun cpRun)

set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem ok_flags_body (st : MState) : isOk (flagsRun bodyId) (scopeState st RIu) 1000 = true := by rfl
theorem val_flags_body (st : MState) : outVal (flagsRun bodyId) (scopeState st RIu) 1000 = (false, false) := by rfl
theorem ok_pd_body (st : MState) : isOk (pdRun (.var 0)) (scopeState st RIu) 1000 = true := by rfl
theorem val_pd_body (st : MState) : isOther (outVal (pdRun (.var 0)) (scopeState st RIu) 1000) = true := by rfl
theorem ok_flags_bodyU (st : MState) : isOk (flagsRun bodyId) (scopeState st RU) 1000 = true := by rfl
theorem val_flags_bodyU (st : MState) : outVal (flagsRun bodyId) (scopeState st RU) 1000 = (false, false) := by rfl
theorem ok_pd_bodyU (st : MState) : isOk (pdRun (.var 0)) (scopeState st RU) 1000 = true := by rfl
theorem val_pd_bodyU (st : MState) : outVal (pdRun (.var 0)) (scopeState st RU) 1000 = .unit := by rfl
theorem ok_pd_slot (st : MState) : isOk (pdRun (.var 1)) (scopeState st RIu) 1000 = true := by rfl
theorem val_pd_slot (st : MState) : outVal (pdRun (.var 1)) (scopeState st RIu) 1000 = .unit := by rfl
theorem ok_cp (st : MState) : isOk cpRun st 1000 = true := by rfl
theorem val_cp (st : MState) : outVal cpRun st 1000 = false := by rfl
theorem ok_cpU (st : MState) : isOk (Ochr.declCopy 100 .unit) st 1000 = true := by rfl
theorem val_cpU (st : MState) : outVal (Ochr.declCopy 100 .unit) st 1000 = true := by rfl
theorem ok_td_nat (st : MState) (sc : List DeclInfo) (hsc : sc = [] ∨ sc = [.other]) :
    isOk (typeDeclRun .nat) (scopeState st sc) 1000 = true := by
  rcases hsc with rfl | rfl <;> rfl
theorem val_td_nat (st : MState) (sc : List DeclInfo) (hsc : sc = [] ∨ sc = [.other]) :
    isOther (outVal (typeDeclRun .nat) (scopeState st sc) 1000) = true := by
  rcases hsc with rfl | rfl <;> rfl
theorem ok_piSort (st : MState) : isOk (piSortRun (.pi [⟨"n"⟩] [.nat] .nat)) (scopeState st []) 1000 = true := by rfl
theorem val_piSort (st : MState) : outVal (piSortRun (.pi [⟨"n"⟩] [.nat] .nat)) (scopeState st []) 1000 = 1 := by rfl
theorem ok_flags_fix (st : MState) : isOk (flagsRun fixId) (scopeState st []) 1000 = true := by rfl
theorem val_flags_fix (st : MState) : outVal (flagsRun fixId) (scopeState st []) 1000 = (false, false) := by rfl

end Aux

/-- **What every link reads of a decision table at `Idn`'s code**: the domain and codomain `Nat` read `.other`, the
type's sort `1`, the `fix` term data, and the body (the read of `#0`) data at both frames the closure can run it in
(the slot and the parameter, `RIu`; the slot alone, `RU`, at an empty argument list), with the read's decisions. -/
def DecI (D : Decisions) : Prop :=
  D.typeDecl [] .nat = .other ∧ D.typeDecl [.other] .nat = .other ∧
    D.piSort [] (.pi [⟨"n"⟩] [.nat] .nat) = 1 ∧ D.flags [] fixId = (false, false) ∧
    D.flags RIu bodyId = (false, false) ∧ D.placeDecl RIu (.var 0) = .other ∧ D.copy .other = false ∧
    D.flags RU bodyId = (false, false) ∧ D.placeDecl RU (.var 0) = .unit ∧ D.copy .unit = true

/-- **`DecI` at every table aligned with the checker, at EVERY state** (PROVED: the decision procedures at `Idn`'s code,
run by the kernel with the state free). So the tables of the state the check ends in and of the item's final state
decide `Idn`'s code alike: the stability link's content. -/
theorem decI_of {D : Decisions} {st : MState} (hd : DecTab D st) : DecI D := by
  open Ochr.Meaning.Regress.GenNeutralContent in
  open Ochr.Meaning.Steps.Form.ColumnC.Aux in
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [hd.typeDecl 100 [] .nat _ 1000 _ (runs_out (ColumnI.Aux.typeDeclRun .nat) _ 1000 (Aux.ok_td_nat st [] (.inl rfl)))]
    exact isOther_eq (Aux.val_td_nat st [] (.inl rfl))
  · rw [hd.typeDecl 100 [.other] .nat _ 1000 _
      (runs_out (ColumnI.Aux.typeDeclRun .nat) _ 1000 (Aux.ok_td_nat st [.other] (.inr rfl)))]
    exact isOther_eq (Aux.val_td_nat st [.other] (.inr rfl))
  · rw [hd.piSort 100 [] _ _ 1000 _ (runs_out (ColumnI.Aux.piSortRun _) _ 1000 (Aux.ok_piSort st)), Aux.val_piSort]
  · rw [hd.flags 100 [] fixId _ 1000 _ (runs_out (flagsRun fixId) _ 1000 (Aux.ok_flags_fix st)), Aux.val_flags_fix]
  · rw [hd.flags 100 RIu bodyId _ 1000 _ (runs_out (flagsRun bodyId) _ 1000 (Aux.ok_flags_body st)), Aux.val_flags_body]
  · exact (hd.placeDecl 100 RIu (.var 0) _ 1000 _ (runs_out (ColumnR.Aux.pdRun (.var 0)) _ 1000 (Aux.ok_pd_body st))).trans
      (isOther_eq (Aux.val_pd_body st))
  · rw [hd.copy 100 .other _ 1000 _ (runs_out ColumnR.Aux.cpRun _ 1000 (Aux.ok_cp st)), Aux.val_cp]
  · rw [hd.flags 100 RU bodyId _ 1000 _ (runs_out (flagsRun bodyId) _ 1000 (Aux.ok_flags_bodyU st)), Aux.val_flags_bodyU]
  · rw [hd.placeDecl 100 RU (.var 0) _ 1000 _ (runs_out (ColumnR.Aux.pdRun (.var 0)) _ 1000 (Aux.ok_pd_bodyU st)),
      Aux.val_pd_bodyU]
  · rw [hd.copy 100 .unit _ 1000 _ (runs_out (Ochr.declCopy 100 .unit) _ 1000 (Aux.ok_cpU st)), Aux.val_cpU]

/-- An aligned table reads the own-name slot `()` as `.unit`, at every state. -/
theorem pd_slot {D : Decisions} {st : MState} (hd : DecTab D st) : D.placeDecl RIu (.var 1) = .unit := by
  open Ochr.Meaning.Regress.GenNeutralContent in
  rw [hd.placeDecl 100 RIu (.var 1) _ 1000 _ (runs_out (ColumnR.Aux.pdRun (.var 1)) _ 1000 (Aux.ok_pd_slot st)),
    Aux.val_pd_slot]

/-- **`DecI` at the chain's decisions of every state.** -/
theorem decI_chain (st : MState) : DecI (chainDecisions F st) := decI_of (One.decTab_chain F st)

/-! ## The vocabulary at `Idn`'s code -/

/-- The closure's binders, body hint and codomain reading at `Idn`'s code. -/
noncomputable def fbI : List PBind × (List Sem → TyS) × DeclInfo :=
  ([(fun _ => .plain TyM.nat, .other)], fun _ => .plain TyM.nat, .other)

section
variable (K : RunCtx) (ρ : Assignment) (φ : Future)

theorem paramDecls_I (h : DecI K.D) : K.D.paramDecls (scopeOf formG) [.nat] = [.other] := by
  show K.D.paramDecls [] [.nat] = [.other]
  simp [Decisions.paramDecls, Decisions.teleDecls, h.1]

theorem psG_I (h : DecI K.D) : psG K ρ φ [.nat] = psI := ColumnI.runDoms_nat K ρ φ formG (paramDecls_I K h)

theorem outG_I : outG K ρ φ [.nat] .nat = outI := ColumnI.codOf_nat K ρ φ formG _ _

theorem lG_I (h : DecI K.D) : lG K [⟨"n"⟩] [.nat] .nat = 1 := h.2.2.1

theorem fbG_I (h : DecI K.D) : fbG K ρ φ [.nat] .nat = fbI := by
  unfold fbG fbI
  rw [ColumnI.bindsOf_nat K ρ φ formG (paramDecls_I K h)]
  have e2 : K.D.typeDecl (K.D.teleDecls (scopeOf formG) [.nat]) .nat = .other := by
    show K.D.typeDecl (K.D.teleDecls [] [.nat]) .nat = .other
    simp [Decisions.teleDecls, h.1, h.2.1]
  rw [e2]
  congr 2
  -- REFOUND (lead99): the closure's codomain by codOf_nat (computed before)
  unfold fixCod; rw [ColumnI.codOf_nat]; rfl

end

/-! ## The stability link's content: the closure's function is the same at every two tables deciding `Idn`'s code alike -/

/-- The frames the closure runs `Idn`'s body in, at any argument list: the slot alone, or the slot and the parameter. -/
theorem scopeOf_startI (args : List Sem) :
    scopeOf ((args.zip psI).foldl (fixStep fbI) (formG.under.pushBind unitSlot, [], [])).1 = RIu ∨
      scopeOf ((args.zip psI).foldl (fixStep fbI) (formG.under.pushBind unitSlot, [], [])).1 = RU := by
  rcases args with _ | ⟨x, rest⟩
  · exact .inr rfl
  · left
    simp only [psI, List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil]
    rfl

/-- The body's run decided alike: at a frame read `RIu` or `RU`, the run of `#0` at two tables meeting `DecI` is the
same (the read's decisions agree, and the read's guard and content read the data model alone). -/
theorem runT_bodyId_D (K : RunCtx) (D' : Decisions) (h : DecI K.D) (h' : DecI D') (ρ : Assignment) (φ : Future)
    (hint : TyS) (s : SState) (hs : scopeOf s = RIu ∨ scopeOf s = RU) :
    runT K ρ φ true hint bodyId s = runT { K with D := D' } ρ φ true hint bodyId s := by
  obtain ⟨-, -, -, -, f1, p1, c1, f2, p2, c2⟩ := h
  obtain ⟨-, -, -, -, f1', p1', c1', f2', p2', c2'⟩ := h'
  unfold bodyId at f1 f2 f1' f2' ⊢
  rcases hs with hs | hs
  · rw [runT_place K ρ φ true hint (.var 0) s (by rw [hs]; exact f1),
      runT_place { K with D := D' } ρ φ true hint (.var 0) s (by rw [hs]; exact f1')]
    show SM.guarded _ (readPlace K φ (.var 0) (K.D.copy (K.D.placeDecl (scopeOf s) (.var 0)))) s =
      SM.guarded _ (readPlace { K with D := D' } φ (.var 0) (D'.copy (D'.placeDecl (scopeOf s) (.var 0)))) s
    rw [hs, p1, p1', c1, c1']
    rfl
  · rw [runT_place K ρ φ true hint (.var 0) s (by rw [hs]; exact f2),
      runT_place { K with D := D' } ρ φ true hint (.var 0) s (by rw [hs]; exact f2')]
    show SM.guarded _ (readPlace K φ (.var 0) (K.D.copy (K.D.placeDecl (scopeOf s) (.var 0)))) s =
      SM.guarded _ (readPlace { K with D := D' } φ (.var 0) (D'.copy (D'.placeDecl (scopeOf s) (.var 0)))) s
    rw [hs, p2, p2', c2, c2']
    rfl

/-- **`Idn`'s closure function is the same at every two tables deciding its code alike** (PROVED): the vocabulary is
`fbI`, `psI`, `outI` at both, and the body's run at every argument list is (`runT_bodyId_D`); the pop's strict ends read
the data model alone. -/
theorem GG_I_D (K : RunCtx) (D' : Decisions) (h : DecI K.D) (h' : DecI D') (ρ : Assignment) (φ : Future) :
    GG K ρ φ [⟨"n"⟩] [.nat] .nat none bodyId = GG { K with D := D' } ρ φ [⟨"n"⟩] [.nat] .nat none bodyId := by
  unfold GG
  rw [fixG_none, fixG_none, fbG_I K ρ φ h, fbG_I { K with D := D' } ρ φ h', psG_I K ρ φ h,
    psG_I { K with D := D' } ρ φ h', outG_I, outG_I]
  funext args
  unfold fixBodyU fixBodyWith
  dsimp only
  rw [show fnErasedD fbI.2.2 = false from rfl, SM.bodyRun_false]
  rw [runT_bodyId_D K D' h h' ρ φ _ _ (scopeOf_startI args)]
  rfl

end Ochr.Meaning.Steps.Form.Top.IT
