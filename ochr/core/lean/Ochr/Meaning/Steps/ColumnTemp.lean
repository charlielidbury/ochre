import Ochr.Meaning.Steps.FormKern
import Ochr.Meaning.Steps.JoinDropLib
import Ochr.Meaning.SitesFollow

/-!
# A number in flight (lead7, the column of `Steps/Form.lean`)

A value built of `Z` and `S` (`Value.Num`) holds no loan, no borrow, no unknown and no code: counting
it as a temporary of the checker's state changes nothing the relation, the context or the assignment
reads (`Rel.withTempT_num`, `Pre.withTempT_num`).
-/

namespace Ochr.Meaning.Steps.Form

open Ochr Ochr.Meaning Ochr.Meaning.Steps

/-- A value built of `Z` and `S`. -/
inductive _root_.Ochr.Value.Num : Value → Prop
  | zero : Value.Num .zero
  | succ {v : Value} : Value.Num v → Value.Num (.succ v)

/-- A number is not the token (lead64: the value side of the agreement's guard, `AgreeOwed`). -/
theorem _root_.Ochr.Value.Num.tokThru_false {v : Value} (h : v.Num) : tokThru v = false := by cases h <;> rfl

theorem _root_.Ochr.Value.Num.agree {K : RunCtx} {v : Value} (h : v.Num) : AgreeOwed K v := .inr h.tokThru_false

theorem _root_.Ochr.Value.Num.anyAtom {v : Value} (h : v.Num) {P : Value → Bool} (h0 : P .zero = false)
    (hs : ∀ w, P (.succ w) = false) : v.anyAtom P = false := by
  induction h with
  | zero => simp [Value.anyAtom, h0]
  | succ _ ih => simp [Value.anyAtom, hs, ih]

theorem _root_.Ochr.Value.Num.hasAbs {v : Value} (h : v.Num) (σ : Nat) : v.hasAbs σ = false :=
  h.anyAtom (P := (· == .abs σ)) rfl fun _ => rfl

theorem _root_.Ochr.Value.Num.holdsBorrow {v : Value} (h : v.Num) (l : Nat) : v.holdsBorrow l = false := by
  induction h with
  | zero => rfl
  | succ _ ih => simpa [Value.holdsBorrow] using ih

theorem _root_.Ochr.Value.Num.sitesOf {v : Value} (h : v.Num) (l : Nat) (pos : Pos) (path : List Step) :
    v.sitesOf l pos path = [] := by
  induction h generalizing path with
  | zero => simp [Value.sitesOf]
  | succ _ ih => simp [Value.sitesOf, ih]

theorem _root_.Ochr.Value.Num.not_borrow {v : Value} (h : v.Num) : ∀ l w, v ≠ .borrow l w := by
  intro l w e; subst e; cases h

/-- **A value the relation tracks nothing of**: no unknown, no borrow held or named, no site, no
holder shape. Numbers (`Value.Num.inert`) and `()` (`Value.inert_unit`): what a step leaves in
flight without touching the relation's bookkeeping. -/
structure _root_.Ochr.Value.Inert (v : Value) : Prop where
  anyAtom : ∀ P : Value → Bool, P .zero = false → P .unit = false → P .bot = false → (∀ w, P (.succ w) = false) →
    v.anyAtom P = false
  hasAbs : ∀ σ, v.hasAbs σ = false
  holdsBorrow : ∀ l, v.holdsBorrow l = false
  sitesOf : ∀ l pos path, v.sitesOf l pos path = []
  shape : shapeOf v = none

/-- **A value holding no borrow, loan or holder, unknowns allowed** (lead13): `Value.Inert` but for
`hasAbs`; what parking a value as a temporary needs of it on the relation's side. -/
structure _root_.Ochr.Value.InertA (v : Value) : Prop where
  anyAtom : ∀ P : Value → Bool, P .zero = false → P .unit = false → P .bot = false → (∀ w, P (.succ w) = false) →
    (∀ σ, P (.abs σ) = false) → v.anyAtom P = false
  holdsBorrow : ∀ l, v.holdsBorrow l = false
  sitesOf : ∀ l pos path, v.sitesOf l pos path = []
  shape : shapeOf v = none

/-- A value holding no borrow, unknowns allowed, is not the token through its wrappers (lead120). -/
theorem _root_.Ochr.Value.InertA.tokThru_false {v : Value} (h : v.InertA) : tokThru v = false := by
  have := h.anyAtom tokThru rfl rfl rfl (fun _ => rfl) (fun _ => rfl)
  unfold Value.anyAtom at this
  exact (Bool.or_eq_false_iff.mp this).1

/-- **A value in which no label occurs, holding no borrow and no holder** (lead17, docs/31 D134): `InertA` with its
`anyAtom` field cut to the one predicate parking a value reads (`MState.Occurs`), so that a sealed program, whose
own atom no predicate on numbers and unknowns rules out, qualifies (`⌈R(σ1)⌉`, the value of a recursive call). -/
structure _root_.Ochr.Value.InertO (v : Value) : Prop where
  occurs : ∀ l, v.anyAtom (fun a => a == .loan l || (match a with | .borrow l' _ => l' == l | _ => false)) = false
  holdsBorrow : ∀ l, v.holdsBorrow l = false
  sitesOf : ∀ l pos path, v.sitesOf l pos path = []
  shape : shapeOf v = none

/-- A value holding no borrow, unknowns allowed, holds no loan and no mark (lead134: `Rel.tempBorrow`'s WF-T). -/
theorem _root_.Ochr.Value.InertA.lf {v : Value} (h : v.InertA) : v.hasLoanOrMark = false :=
  h.anyAtom _ (by rfl) (by rfl) (by rfl) (fun _ => by rfl) (fun _ => by rfl)

/-- A value holding no borrow, unknowns allowed, holds no borrow anywhere (lead134: `Rel.tempBorrow`). -/
theorem _root_.Ochr.Value.InertA.nb {v : Value} (h : v.InertA) : v.hasBorrow = false :=
  h.anyAtom _ (by rfl) (by rfl) (by rfl) (fun _ => by rfl) (fun _ => by rfl)

theorem _root_.Ochr.Value.InertA.toO {v : Value} (h : v.InertA) : v.InertO :=
  ⟨fun _ => h.anyAtom _ (by rfl) (by rfl) (by rfl) (fun _ => by rfl) (fun _ => by rfl), h.holdsBorrow, h.sitesOf, h.shape⟩

theorem _root_.Ochr.Value.Inert.toA {v : Value} (h : v.Inert) : v.InertA :=
  ⟨fun P h0 hu hb hs _ => h.anyAtom P h0 hu hb hs, h.holdsBorrow, h.sitesOf, h.shape⟩

theorem _root_.Ochr.Value.Num.inert {v : Value} (h : v.Num) : v.Inert :=
  ⟨fun _ h0 _ _ hs => h.anyAtom h0 hs, h.hasAbs, h.holdsBorrow, h.sitesOf, by cases h <;> rfl⟩

theorem _root_.Ochr.Value.inert_unit : Value.Inert .unit :=
  ⟨fun _ _ hu _ _ => by simp [Value.anyAtom, hu], fun _ => rfl, fun _ => rfl, fun _ _ _ => by simp [Value.sitesOf], rfl⟩

/-- `⊥` is inert (lead12: a borrow ended in flight leaves `⊥` there, which `;` then pops). -/
theorem _root_.Ochr.Value.inert_bot : Value.Inert .bot :=
  ⟨fun _ _ _ hb _ => by simp [Value.anyAtom, hb], fun _ => rfl, fun _ => rfl, fun _ _ _ => by simp [Value.sitesOf], rfl⟩

/-! ## The checker's environment with a temporary pushed -/

/-- `withTemp` and `withTempT` have one environment up to the temporaries' types. -/
theorem erase_withTemp (st : MState) (v : Value) (T? : Option Value) :
    (st.withTemp v).env.erase = (st.withTempT v T?).env.erase := by
  rw [erase_withTempT]
  apply Array.ext_getElem?
  intro f
  simp only [MState.withTemp, Env.erase_get?, Array.getElem?_modify, Env.erase_size]
  split <;> cases st.env[f]? <;> rfl

theorem valAt_pushTempE_bind (env : Env) (v : Value) (f i : Nat) :
    valAt (Env.pushTempE env v) (.bind f i) = valAt env (.bind f i) := by
  rw [valAt_bind_eq, valAt_bind_eq]
  simp only [Env.pushTempE, Array.getElem?_modify]
  split <;> cases env[f]? <;> rfl

theorem valAt_pushTempE_old (env : Env) (v : Value) (fr : Frame) (hfr : env[env.size - 1]? = some fr)
    (f i : Nat) (hq : Pos.temp f i ≠ .temp (env.size - 1) fr.temps.size) :
    valAt (Env.pushTempE env v) (.temp f i) = valAt env (.temp f i) := by
  rw [valAt_temp_eq, valAt_temp_eq]
  simp only [Env.pushTempE, Array.getElem?_modify]
  by_cases hf : env.size - 1 = f
  · subst hf
    simp only [if_true, hfr, Option.map_some, Option.getD_some]
    have hi : i ≠ fr.temps.size := fun h => hq (by subst h; rfl)
    rw [Array.getElem?_push]; simp only [hi, if_false]
  · simp only [hf, if_false]

theorem valAt_pushTempE_new (env : Env) (v : Value) (fr : Frame) (hfr : env[env.size - 1]? = some fr) :
    valAt (Env.pushTempE env v) (.temp (env.size - 1) fr.temps.size) = v := by
  rw [valAt_temp_eq]
  simp only [Env.pushTempE, Array.getElem?_modify, if_true, hfr, Option.map_some, Option.getD_some]
  simp

theorem values_pushTempE (env : Env) (v : Value) (fr : Frame) (hfr : env[env.size - 1]? = some fr)
    (hne : 0 < env.size) : Env.values (Env.pushTempE env v) = Env.values env ++ [v] := by
  simp only [Env.values]
  rw [allPos_pushTempE env v fr hfr hne, List.map_append, List.map_singleton, valAt_pushTempE_new env v fr hfr]
  congr 1
  apply List.map_congr_left
  intro q hq
  cases q with
  | bind f i => exact valAt_pushTempE_bind env v f i
  | temp f i =>
    apply valAt_pushTempE_old env v fr hfr f i
    intro e
    cases e
    obtain ⟨fr', hf', hi⟩ := mem_allPos_temp env _ _ hq
    rw [hfr] at hf'; cases hf'
    exact absurd hi (Nat.lt_irrefl _)

theorem shape_pushTempE_bind (env : Env) (v : Value) (f i : Nat) :
    Env.shape (Env.pushTempE env v) (.bind f i) = Env.shape env (.bind f i) := by
  simp only [Env.shape, valAt_pushTempE_bind]

theorem find?_congr_mem {α : Type _} {p q : α → Bool} :
    ∀ (l : List α), (∀ x ∈ l, p x = q x) → l.find? p = l.find? q
  | [], _ => rfl
  | a :: l, h => by
    have ha := h a (List.mem_cons_self ..)
    have ih := find?_congr_mem l (fun x hx => h x (List.mem_cons_of_mem _ hx))
    cases hp : p a <;> simp [List.find?_cons, hp, ← ha, ih]

theorem findBorrow_pushTempE (env : Env) (v : Value) (fr : Frame) (hfr : env[env.size - 1]? = some fr)
    (hne : 0 < env.size) (l : Nat) (hv : v.holdsBorrow l = false) :
    findBorrow (Env.pushTempE env v) l = findBorrow env l := by
  simp only [findBorrow]
  rw [allPos_pushTempE env v fr hfr hne, List.find?_append]
  have e : (allPos env).find? (fun p => (valAt (Env.pushTempE env v) p).holdsBorrow l) =
      (allPos env).find? (fun p => (valAt env p).holdsBorrow l) := by
    apply find?_congr_mem
    intro q hq
    cases q with
    | bind f i => rw [valAt_pushTempE_bind]
    | temp f i =>
      rw [valAt_pushTempE_old env v fr hfr f i]
      intro e; cases e
      obtain ⟨fr', hf', hi⟩ := mem_allPos_temp env _ _ hq
      rw [hfr] at hf'; cases hf'
      exact absurd hi (Nat.lt_irrefl _)
  rw [e]
  cases (allPos env).find? (fun p => (valAt env p).holdsBorrow l) with
  | some p => rfl
  | none => simp [valAt_pushTempE_new env v fr hfr, hv]

theorem sitesOf_pushTempEA (env : Env) (v : Value) (fr : Frame) (hfr : env[env.size - 1]? = some fr)
    (hne : 0 < env.size) (hv : v.InertO) (l : Nat) : Env.sitesOf (Env.pushTempE env v) l = Env.sitesOf env l := by
  simp only [Env.sitesOf]
  rw [allPos_pushTempE env v fr hfr hne, List.flatMap_append, List.flatMap_singleton,
    valAt_pushTempE_new env v fr hfr, hv.sitesOf, List.append_nil]
  apply flatMap_congr_mem
  intro q hq
  cases q with
  | bind f i => rw [valAt_pushTempE_bind]
  | temp f i =>
    rw [valAt_pushTempE_old env v fr hfr f i]
    intro e; cases e
    obtain ⟨fr', hf', hi⟩ := mem_allPos_temp env _ _ hq
    rw [hfr] at hf'; cases hf'
    exact absurd hi (Nat.lt_irrefl _)

section
variable (K : RunCtx) (ρ : Assignment)

/-- A temporary pushed keeps every binding, so every token position. -/
theorem tokSame_pushTempE (u : Option Nat) (env : Env) (v : Value) : TokSame u env (Env.pushTempE env v) :=
  TokSame.of_binds fun f q => by
    unfold Env.pushTempE; rw [Array.getElem?_modify]; split <;> (cases env[f]? <;> rfl)

/-- The skeleton of the checker's state read as a reference state is unchanged by a temporary. -/
theorem skel_pushTempE (st : MState) (v : Value) :
    (SM' K ρ { st with env := Env.pushTempE st.env v }).env.map (fun fr => fr.binds.map bindSkel) =
      (SM' K ρ st).env.map (fun fr => fr.binds.map bindSkel) := by
  apply List.ext_getElem?
  intro f'
  simp only [SM', MState.sstate, Binding.refTy, List.getElem?_map, List.getElem?_zipIdx, Option.map_map,
    Array.getElem?_toList, hintAt_pushTempE]
  simp only [Env.pushTempE, Array.getElem?_modify]
  by_cases hf : st.env.size - 1 = f'
  · subst hf
    rcases st.env[st.env.size - 1]? with _ | fr
    · simp
    · simp only [if_true, Option.map_some, Function.comp_apply, List.map_map]; rfl
  · simp only [hf, if_false]
    rcases st.env[f']? with _ | fr
    · rfl
    · simp only [Option.map_some, Function.comp_apply, List.map_map]; rfl

end

/-- A number means a number, at every context, assignment, future and hint. -/
theorem _root_.Ochr.Value.Num.mean {v : Value} (hv : v.Num) :
    ∃ m : Nat, ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (hint : TyS), meanV K ρ φ hint v = .el0 Nat m := by
  induction hv with
  | zero => exact ⟨0, fun _ _ _ _ => by rw [meanV]⟩
  | succ _ ih =>
    obtain ⟨m, hm⟩ := ih
    refine ⟨m + 1, fun K ρ φ hint => ?_⟩
    rw [meanV]
    show (meanV K ρ φ (.plain TyM.nat) _).succ = _
    rw [hm, Sem.succ, Sem.asNat_el0]


/-- A number is sound, at every reading and future (lead127: its closed reading asks a number, `Num.mean`). -/
theorem _root_.Ochr.Value.Num.vok {v : Value} (hv : v.Num) (K : RunCtx) (ρ : Assignment) (ψ : Future) (cl : Bool) :
    Strict.VOk K ρ ψ cl v := by
  induction hv with
  | zero => simp [Strict.VOk]
  | @succ w hw ih =>
    simp only [Strict.VOk]
    refine ⟨ih, fun _ => ?_⟩
    obtain ⟨m, hm⟩ := (Value.Num.succ hw).mean
    rw [hm K ρ ψ]; exact ⟨m, rfl⟩

/-! ### `Rel.vok` across a push and a pop of a temporary (lead127) -/

/-- **An unknown the state references is sound** (lead127): `Asg`'s typed assignment, read at `Δ` (`DeltaOk`). -/
theorem Asg.vok_abs {K : RunCtx} {ρ : Assignment} {st : MState} (ha : Asg K ρ st) {σ : Nat} (hR : st.Refd σ)
    {T : Value} (hT : st.absTy[σ]? = some T) (ψ : Future) (cl : Bool) : Strict.VOk K ρ ψ cl (.abs σ) := by
  have hlt : σ < st.absTy.size := by
    rcases Nat.lt_or_ge σ st.absTy.size with h | h
    · exact h
    · rw [Array.getElem?_eq_none h] at hT; cases hT
  have hm := ha.asg.mem σ hR hlt
  simp only [Strict.VOk]
  rw [ha.delta σ hR hlt]
  simp only [MState.absTyM, hT] at hm
  simp only [deltaOf, hT]
  exact hm

/-- A held value is the value at a position of Ω (lead127). -/
theorem _root_.Ochr.Meaning.Steps.HeldAt.pos {st : MState} {cl : Bool} {v : Value} (h : HeldAt st cl v) :
    ∃ p ∈ allPos st.env, valAt st.env p = v := by
  cases h with
  | @bind f i fr b hf hb =>
    have hf' : f < st.env.size := by
      rcases Nat.lt_or_ge f st.env.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at hf; cases hf
    have hi : i < fr.binds.size := by
      rcases Nat.lt_or_ge i fr.binds.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at hb; cases hb
    refine ⟨.bind f i, ?_, by rw [valAt_bind_eq, hf]; simp [hb]⟩
    rw [allPos_eq]; simp only [List.mem_flatMap, List.mem_range]
    exact ⟨f, hf', by simp [hf, frameAllPos, hi]⟩
  | @temp f i fr u hf ht =>
    have hf' : f < st.env.size := by
      rcases Nat.lt_or_ge f st.env.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at hf; cases hf
    have hi : i < fr.temps.size := by
      rcases Nat.lt_or_ge i fr.temps.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at ht; cases ht
    refine ⟨.temp f i, ?_, by rw [valAt_temp_eq, hf]; simp [ht]⟩
    rw [allPos_eq]; simp only [List.mem_flatMap, List.mem_range]
    exact ⟨f, hf', by simp [hf, frameAllPos, hi]⟩

/-- The value pushed in flight is held, closed. -/
theorem _root_.Ochr.Meaning.Steps.HeldAt.withTempT_new {st : MState} (v : Value) (T? : Option Value)
    (hne : 0 < st.env.size) : HeldAt (st.withTempT v T?) true v := by
  obtain ⟨fr, hfr⟩ : ∃ fr, st.env[st.env.size - 1]? = some fr := ⟨_, Array.getElem?_eq_getElem (by omega)⟩
  refine .temp (f := st.env.size - 1) (i := fr.temps.size)
    (fr := { fr with temps := fr.temps.push v, tempTys := fr.tempTys.push T? }) ?_ ?_
  · simp [MState.withTempT, Array.getElem?_modify, hfr]
  · simp


/-- A temporary of the state with `v` pushed is a temporary before, or `v`. -/
theorem temp_of_withTemp {st : MState} {v : Value} {f i : Nat} {fr : Frame} {u : Value}
    (hf : (st.withTemp v).env[f]? = some fr) (ht : fr.temps[i]? = some u) :
    (∃ fr0, st.env[f]? = some fr0 ∧ fr0.temps[i]? = some u) ∨ u = v := by
  simp only [MState.withTemp, Array.getElem?_modify] at hf
  split at hf
  · next e =>
    subst e
    cases hfr : st.env[st.env.size - 1]? with
    | none => rw [hfr] at hf; cases hf
    | some fr0 =>
      rw [hfr] at hf; cases hf
      simp only [Array.getElem?_push] at ht
      split at ht
      · cases ht; exact .inr rfl
      · exact .inl ⟨fr0, rfl, ht⟩
  · exact .inl ⟨fr, hf, ht⟩

/-- A binding of the state with `v` pushed is a binding before. -/
theorem bind_of_withTemp {st : MState} {v : Value} {f i : Nat} {fr : Frame} {b : Binding}
    (hf : (st.withTemp v).env[f]? = some fr) (hb : fr.binds[i]? = some b) :
    ∃ fr0, st.env[f]? = some fr0 ∧ fr0.binds[i]? = some b := by
  simp only [MState.withTemp, Array.getElem?_modify] at hf
  split at hf
  · next e =>
    subst e
    cases hfr : st.env[st.env.size - 1]? with
    | none => rw [hfr] at hf; cases hf
    | some fr0 => rw [hfr] at hf; cases hf; exact ⟨fr0, rfl, hb⟩
  · exact ⟨fr, hf, hb⟩

/-- A frame of the state is a frame after a push, its bindings kept and its temporaries extended. -/
theorem frame_to_withTemp {st : MState} (v : Value) {f : Nat} {fr : Frame} (hf : st.env[f]? = some fr) :
    ∃ fr', (st.withTemp v).env[f]? = some fr' ∧ fr'.binds = fr.binds ∧
      ∀ (i : Nat) (u : Value), fr.temps[i]? = some u → fr'.temps[i]? = some u := by
  simp only [MState.withTemp, Array.getElem?_modify, hf]
  split
  · refine ⟨_, rfl, rfl, fun i u ht => ?_⟩
    have hi : i < fr.temps.size := by
      rcases Nat.lt_or_ge i fr.temps.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at ht; cases ht
    simp only [Array.getElem?_push, Nat.ne_of_lt hi, if_false]; exact ht
  · exact ⟨fr, rfl, rfl, fun _ _ h => h⟩

/-- A held value of the state with `v` pushed is held before, or it is `v`, closed. -/
theorem _root_.Ochr.Meaning.Steps.HeldAt.of_withTemp {st : MState} {v : Value} {cl : Bool} {w : Value} (h : HeldAt (st.withTemp v) cl w) :
    HeldAt st cl w ∨ (cl = true ∧ w = v) := by
  cases h with
  | bind hf hb => obtain ⟨fr0, h0, hb0⟩ := bind_of_withTemp hf hb; exact .inl (.bind h0 hb0)
  | temp hf ht =>
    rcases temp_of_withTemp hf ht with ⟨fr0, h0, ht0⟩ | e
    · exact .inl (.temp h0 ht0)
    · exact .inr ⟨rfl, e⟩

/-- A held value of the state is held after a push. -/
theorem _root_.Ochr.Meaning.Steps.HeldAt.to_withTemp {st : MState} (v : Value) {cl : Bool} {w : Value} (h : HeldAt st cl w) :
    HeldAt (st.withTemp v) cl w := by
  cases h with
  | bind hf hb => obtain ⟨fr', h', eb, -⟩ := frame_to_withTemp v hf; exact .bind h' (by rw [eb]; exact hb)
  | temp hf ht => obtain ⟨fr', h', -, et⟩ := frame_to_withTemp v hf; exact .temp h' (et _ _ ht)

/-- **A value in which no label occurs, in flight, keeps the relation.** -/
theorem rel_withTemp_inertO {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st : MState} {s : SState}
    (hr : Rel K ρ φ π st s) {v : Value} (hv : v.InertO) (hvok : VokAt K ρ φ π s true v)
    (hlf : v.hasLoanOrMark = false) (hnb : v.hasBorrow = false) :
    Rel K ρ φ π (st.withTemp v) s := by
  rcases hfr : st.env[st.env.size - 1]? with _ | fr
  · -- no frame: nothing is pushed
    have he : (st.withTemp v).env = st.env := by
      simp only [MState.withTemp]
      apply Array.ext_getElem?
      intro f
      rw [Array.getElem?_modify]
      split
      · next h => subst h; rw [hfr]; rfl
      · rfl
    exact hr.of_env he rfl
  have hne : 0 < st.env.size := by
    rcases Nat.eq_zero_or_pos st.env.size with h | h
    · have : st.env[st.env.size - 1]? = none := Array.getElem?_eq_none (by omega)
      rw [this] at hfr; cases hfr
    · exact h
  have henv : (st.withTemp v).env = Env.pushTempE st.env v := rfl
  have hnew : ∀ f i, Pos.temp f i = .temp (st.env.size - 1) fr.temps.size → Env.shape (st.withTemp v).env (.temp f i) = none := by
    intro f i e; cases e
    simp only [henv, Env.shape, valAt_pushTempE_new st.env v fr hfr]
    exact hv.shape
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, hr.holders, hr.records,
    -- lead127 (`Rel.vok`): a held value is held before, or it is the pushed value, sound by `hvok`
    fun ψ hψ cl w hw => (HeldAt.of_withTemp hw).elim (hr.vok ψ hψ cl w)
      (fun hp => by obtain ⟨rfl, rfl⟩ := hp; exact hvok ψ hψ),
    -- the pushed value holds no borrow (`InertO`)
    fun f i fr w hf ht => (temp_of_withTemp hf ht).elim (fun ⟨fr0, hf0, ht0⟩ => hr.tempBorrow f i fr0 w hf0 ht0)
      (fun e => e ▸ TempOk.of_lf hlf hnb fun l w' eb => absurd (hv.holdsBorrow l) (by rw [eb]; simp [Value.holdsBorrow]))⟩
  · exact skelAt_trans_of_eq (skel_pushTempE K ρ st v) (tokSame_pushTempE _ _ _) hr.skel
  · intro l hl ho
    apply hr.fresh l hl
    obtain ⟨w, hw, ha⟩ := ho
    rw [henv, values_pushTempE st.env v fr hfr hne, List.mem_append] at hw
    rcases hw with hw | hw
    · exact ⟨w, hw, ha⟩
    · simp only [List.mem_singleton] at hw; subst hw
      exact absurd ha (by rw [Bool.not_eq_true]; exact hv.occurs l)
  · intro ψ hψ p hp
    cases p with
    | temp => exact absurd trivial hp
    | bind f i =>
      show Env.mean K.dm K.M K.Γ ρ _ (st.withTemp v).env (.bind f i) = _
      rw [henv, mean_pushTempE_other K.dm K.M K.Γ ρ st.env v fr hfr _ _ (by intro e; cases e)]
      exact hr.sim.1 ψ hψ (.bind f i) hp
  · intro p l hp h
    cases p with
    | temp => exact absurd trivial hp
    | bind f i =>
      have h' : Env.shape st.env (.bind f i) = some l := by rw [← shape_pushTempE_bind st.env v]; exact h
      exact hr.sim.2.1 _ l hp h'
  · intro p l' hp h
    cases p with
    | temp => exact absurd trivial hp
    | bind f i =>
      obtain ⟨l, h1, h2⟩ := hr.sim.2.2.1 _ l' hp h
      exact ⟨l, by show Env.shape (Env.pushTempE st.env v) _ = _; rw [shape_pushTempE_bind]; exact h1, h2⟩
  · intro f i l h
    by_cases e : Pos.temp f i = .temp (st.env.size - 1) fr.temps.size
    · change Env.shape (st.withTemp v).env (.temp f i) = some l at h
      rw [hnew f i e] at h; cases h
    · have h' : Env.shape st.env (.temp f i) = some l := by
        have : Env.shape (Env.pushTempE st.env v) (.temp f i) = some l := h
        simp only [Env.shape, valAt_pushTempE_old st.env v fr hfr f i e] at this
        exact this
      obtain ⟨j, hj, hjv⟩ := hr.sim.2.2.2.1 f i l h'
      refine ⟨j, hj, fun ψ hψ => ?_⟩
      show Env.mean K.dm K.M K.Γ ρ _ (Env.pushTempE st.env v) (.temp f i) = _
      rw [mean_pushTempE_other K.dm K.M K.Γ ρ st.env v fr hfr _ _ e]
      exact hjv ψ hψ
  · intro f j l' h
    obtain ⟨i, l, h1, h2⟩ := hr.sim.2.2.2.2 f j l' h
    refine ⟨i, l, ?_, h2⟩
    have e : Pos.temp f i ≠ .temp (st.env.size - 1) fr.temps.size := by
      intro e
      have := mem_allPos_of_shape h1
      cases e
      obtain ⟨fr', hf', hi⟩ := mem_allPos_temp st.env _ _ this
      rw [hfr] at hf'; cases hf'
      exact absurd hi (Nat.lt_irrefl _)
    show Env.shape (Env.pushTempE st.env v) _ = _
    simp only [Env.shape, valAt_pushTempE_old st.env v fr hfr f i e]
    exact h1
  · intro l l' hl hl' hπ
    rw [henv] at hl hl'
    simp only [liveLoan, findBorrow_pushTempE st.env v fr hfr hne _ (hv.holdsBorrow _)] at hl hl'
    exact hr.inj l l' hl hl' hπ
  · intro l hl x
    rw [henv] at hl ⊢
    simp only [liveLoan, findBorrow_pushTempE st.env v fr hfr hne _ (hv.holdsBorrow _)] at hl
    rw [sitesOf_pushTempEA st.env v fr hfr hne hv]
    exact hr.sites l hl x

/-- **An inert value in flight keeps the relation.** -/
theorem rel_withTemp_inertA {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st : MState} {s : SState}
    (hr : Rel K ρ φ π st s) {v : Value} (hv : v.InertA) (hvok : VokAt K ρ φ π s true v) :
    Rel K ρ φ π (st.withTemp v) s :=
  rel_withTemp_inertO hr hv.toO hvok hv.lf hv.nb

/-- `withTemp` and `withTempT` of one state have one kernel. -/
theorem kern_withTemp (st : MState) (v : Value) (T? : Option Value) : Kern (st.withTemp v) (st.withTempT v T?) :=
  ⟨erase_withTemp st v T?, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

theorem rel_withTemp_num {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st : MState} {s : SState}
    (hr : Rel K ρ φ π st s) {v : Value} (hv : v.Num) : Rel K ρ φ π (st.withTemp v) s :=
  rel_withTemp_inertA hr hv.inert.toA (VokAt.of_all fun ψ => hv.vok K ρ ψ true)

theorem rel_withTempT_inert {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st : MState} {s : SState}
    (hr : Rel K ρ φ π st s) {v : Value} (hv : v.Inert) (T? : Option Value) (hvok : VokAt K ρ φ π s true v) :
    Rel K ρ φ π (st.withTempT v T?) s :=
  Rel.of_kern (kern_withTemp st v T?) (rel_withTemp_inertA hr hv.toA hvok)

theorem rel_withTempT_num {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st : MState} {s : SState}
    (hr : Rel K ρ φ π st s) {v : Value} (hv : v.Num) (T? : Option Value) : Rel K ρ φ π (st.withTempT v T?) s :=
  rel_withTempT_inert hr hv.inert T? (VokAt.of_all fun ψ => hv.vok K ρ ψ true)

/-! ## The context and the assignment -/

/-- The context's part a step does not change reads only Σ and the declarations. -/
theorem CtxS.of_eq {K : RunCtx} {st st' : MState} (h : CtxS K st) (hi : st'.inds = st.inds)
    (hg : st'.globals = st.globals) : CtxS K st' :=
  ⟨hi ▸ h.inds, h.covers, hi ▸ h.faithful, h.noLabel, h.globals.of_globals hg, hi ▸ h.noRefField, h.closed, h.progTable, hi ▸ h.sortLe⟩

/-- The assignment's facts carry to a state with the same Δ, records and goal that names no more
unknowns. -/
theorem Asg.of_refd {K : RunCtx} {ρ : Assignment} {st st' : MState} (h : Asg K ρ st)
    (ha : st'.absTy = st.absTy) (hn : st'.neutrals = st.neutrals) (he : st'.etaRefs = st.etaRefs)
    (hr : st'.refs = st.refs) (hg : st'.goal = st.goal) (hR : ∀ σ, st'.Refd σ → st.Refd σ) : Asg K ρ st' := by
  have eA : ∀ σ, MState.absTyM K.dm K.M K.Γ ρ st' σ = MState.absTyM K.dm K.M K.Γ ρ st σ := fun σ => by
    simp only [MState.absTyM, ha]
  have eG : MState.goalM K.dm K.M K.Γ ρ st' = MState.goalM K.dm K.M K.Γ ρ st := by simp only [MState.goalM, hg]
  have eD : deltaOf K ρ st' = deltaOf K ρ st := by funext σ; simp only [deltaOf, ha]
  obtain ⟨⟨hm, hne, het, hrf⟩, hlv, hglv, hd⟩ := h
  refine ⟨⟨fun σ hσ hlt => ?_, fun n σ hmem => ?_, fun σ w hmem => ?_, fun σ r hmem => ?_⟩,
    fun σ hσ hlt => ?_, fun G hG => ?_, fun σ hσ hlt => ?_⟩
  · rw [eA]; rw [ha] at hlt; exact hm σ (hR σ hσ) hlt
  · rw [eA]; rw [hn] at hmem; exact hne n σ hmem
  · rw [eA]; rw [he] at hmem; exact het σ w hmem
  · rw [eA]; rw [hr] at hmem; exact hrf σ r hmem
  · rw [eA]; rw [ha] at hlt; exact hlv σ (hR σ hσ) hlt
  · rw [eG] at hG; exact hglv G hG
  · rw [eD]; rw [ha] at hlt; exact hd σ (hR σ hσ) hlt

theorem binds_withTempT_norm (st : MState) (v : Value) (T? : Option Value) (f i : Nat) :
    (st.withTempT v T?).norm.env[f]?.bind (·.binds[i]?) = st.norm.env[f]?.bind (·.binds[i]?) := by
  simp only [MState.norm, MState.withTempT, Env.erase_get?, Array.getElem?_modify]
  split <;> cases st.env[f]? <;> rfl

theorem values_withTempT_norm (st : MState) (v : Value) (T? : Option Value) (w : Value)
    (hw : w ∈ Env.values (st.withTempT v T?).norm.env) : w ∈ Env.values st.norm.env ∨ w = v := by
  have e1 : Env.values (st.withTempT v T?).norm.env = Env.values (Env.pushTempE st.env v) := by
    show Env.values (st.withTempT v T?).env.erase = _
    rw [← erase_withTemp st v T?, values_erase]; rfl
  have e2 : Env.values st.norm.env = Env.values st.env := values_erase st.env
  rw [e1] at hw; rw [e2]
  rcases hfr : st.env[st.env.size - 1]? with _ | fr
  · left
    have he : Env.pushTempE st.env v = st.env := by
      simp only [Env.pushTempE]
      apply Array.ext_getElem?
      intro f
      rw [Array.getElem?_modify]
      split
      · next h => subst h; rw [hfr]; rfl
      · rfl
    rw [he] at hw; exact hw
  · have hne : 0 < st.env.size := by
      rcases Nat.eq_zero_or_pos st.env.size with h | h
      · have : st.env[st.env.size - 1]? = none := Array.getElem?_eq_none (by omega)
        rw [this] at hfr; cases hfr
      · exact h
    rw [values_pushTempE st.env v fr hfr hne, List.mem_append, List.mem_singleton] at hw
    exact hw

/-- A number in flight names no unknown. -/
theorem refd_withTempT_inert {st : MState} {v : Value} (hv : v.Inert) (T? : Option Value) :
    ∀ σ, (st.withTempT v T?).norm.Refd σ → st.norm.Refd σ := by
  intro σ h
  induction h with
  | val w hw hab =>
    rcases values_withTempT_norm st v T? w hw with hw | rfl
    · exact .val w hw hab
    · rw [hv.hasAbs] at hab; cases hab
  | ty f i b T hb hT hab =>
    rw [binds_withTempT_norm] at hb
    exact .ty f i b T hb hT hab
  | lazyTy f i b P ws j hb hT hab =>
    rw [binds_withTempT_norm] at hb
    exact .lazyTy f i b P ws j hb hT hab
  | goal G hG hab => exact .goal G hG hab
  | neutral n σ' hn hab => exact .neutral n σ' hn hab
  | eta σ' w he hab => exact .eta σ' w he hab
  | dep σ' T _ hT hab ih => exact .dep σ' T ih hT hab

/-- **A number in flight keeps the assignment's facts.** -/
theorem refd_withTempT_num {st : MState} {v : Value} (hv : v.Num) (T? : Option Value) :
    ∀ σ, (st.withTempT v T?).norm.Refd σ → st.norm.Refd σ :=
  refd_withTempT_inert hv.inert T?

theorem asg_withTempT_inert {K : RunCtx} {ρ : Assignment} {st : MState} (h : Asg K ρ st.norm) {v : Value}
    (hv : v.Inert) (T? : Option Value) : Asg K ρ (st.withTempT v T?).norm :=
  h.of_refd rfl rfl rfl rfl rfl (refd_withTempT_inert hv T?)

theorem asg_withTempT_num {K : RunCtx} {ρ : Assignment} {st : MState} (h : Asg K ρ st.norm) {v : Value}
    (hv : v.Num) (T? : Option Value) : Asg K ρ (st.withTempT v T?).norm :=
  asg_withTempT_inert h hv.inert T?

/-- **Removing a number in flight keeps the relation** (the converse of `rel_withTemp_num`). -/
theorem rel_of_withTemp_inertA {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st : MState} {s : SState}
    {v : Value} (hv : v.InertA) (hr : Rel K ρ φ π (st.withTemp v) s) : Rel K ρ φ π st s := by
  rcases hfr : st.env[st.env.size - 1]? with _ | fr
  · have he : (st.withTemp v).env = st.env := by
      simp only [MState.withTemp]
      apply Array.ext_getElem?
      intro f
      rw [Array.getElem?_modify]
      split
      · next h => subst h; rw [hfr]; rfl
      · rfl
    exact hr.of_env he.symm rfl
  have hne : 0 < st.env.size := by
    rcases Nat.eq_zero_or_pos st.env.size with h | h
    · have : st.env[st.env.size - 1]? = none := Array.getElem?_eq_none (by omega)
      rw [this] at hfr; cases hfr
    · exact h
  have henv : (st.withTemp v).env = Env.pushTempE st.env v := rfl
  have hold : ∀ f i, Pos.temp f i ∈ allPos st.env → Pos.temp f i ≠ .temp (st.env.size - 1) fr.temps.size := by
    intro f i hq e; cases e
    obtain ⟨fr', hf', hi⟩ := mem_allPos_temp st.env _ _ hq
    rw [hfr] at hf'; cases hf'
    exact absurd hi (Nat.lt_irrefl _)
  have hsk := hr.skel
  have hsim := hr.sim
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, hr.holders, hr.records,
    -- lead127 (`Rel.vok`): a held value is held after the push
    fun ψ hψ cl w hw => hr.vok ψ hψ cl w (hw.to_withTemp v),
    fun f i fr w hf ht => by
      obtain ⟨fr', hf', -, et⟩ := frame_to_withTemp v hf
      exact hr.tempBorrow f i fr' w hf' (et _ _ ht)⟩
  · exact skelAt_trans_of_eq (skel_pushTempE K ρ st v).symm (tokSame_pushTempE _ _ _).symm hsk
  · intro l hl ho
    apply hr.fresh l hl
    obtain ⟨w, hw, ha⟩ := ho
    exact ⟨w, by rw [henv, values_pushTempE st.env v fr hfr hne]; exact List.mem_append_left _ hw, ha⟩
  · intro ψ hψ p hp
    cases p with
    | temp => exact absurd trivial hp
    | bind f i =>
      have := hsim.1 ψ hψ (.bind f i) hp
      show Env.mean K.dm K.M K.Γ ρ _ st.env (.bind f i) = _
      rw [← this]
      show _ = Env.mean K.dm K.M K.Γ ρ _ (Env.pushTempE st.env v) (.bind f i)
      rw [mean_pushTempE_other K.dm K.M K.Γ ρ st.env v fr hfr _ _ (by intro e; cases e)]
  · intro p l hp h
    cases p with
    | temp => exact absurd trivial hp
    | bind f i =>
      apply hsim.2.1 _ l hp
      show Env.shape (Env.pushTempE st.env v) _ = _
      rw [shape_pushTempE_bind]; exact h
  · intro p l' hp h
    cases p with
    | temp => exact absurd trivial hp
    | bind f i =>
      obtain ⟨l, h1, h2⟩ := hsim.2.2.1 _ l' hp h
      refine ⟨l, ?_, h2⟩
      have : Env.shape (Env.pushTempE st.env v) (.bind f i) = some l := h1
      rw [shape_pushTempE_bind] at this; exact this
  · intro f i l h
    have hq := mem_allPos_of_shape h
    have e := hold f i hq
    have h' : Env.shape (Env.pushTempE st.env v) (.temp f i) = some l := by
      simp only [Env.shape, valAt_pushTempE_old st.env v fr hfr f i e]; exact h
    obtain ⟨j, hj, hjv⟩ := hsim.2.2.2.1 f i l h'
    refine ⟨j, hj, fun ψ hψ => ?_⟩
    rw [← hjv ψ hψ]
    show Env.mean K.dm K.M K.Γ ρ _ st.env (.temp f i) = Env.mean K.dm K.M K.Γ ρ _ (Env.pushTempE st.env v) (.temp f i)
    rw [mean_pushTempE_other K.dm K.M K.Γ ρ st.env v fr hfr _ _ e]
  · intro f j l' h
    obtain ⟨i, l, h1, h2⟩ := hsim.2.2.2.2 f j l' h
    refine ⟨i, l, ?_, h2⟩
    have h1' : Env.shape (Env.pushTempE st.env v) (.temp f i) = some l := h1
    by_cases e : Pos.temp f i = .temp (st.env.size - 1) fr.temps.size
    · cases e
      simp only [Env.shape, valAt_pushTempE_new st.env v fr hfr] at h1'
      cases (h1'.symm.trans hv.shape)
    · simp only [Env.shape, valAt_pushTempE_old st.env v fr hfr f i e] at h1'
      exact h1'
  · intro l l' hl hl' hπ
    apply hr.inj l l'
    · show liveLoan (Env.pushTempE st.env v) l = true
      simp only [liveLoan, findBorrow_pushTempE st.env v fr hfr hne _ (hv.holdsBorrow _)]; exact hl
    · show liveLoan (Env.pushTempE st.env v) l' = true
      simp only [liveLoan, findBorrow_pushTempE st.env v fr hfr hne _ (hv.holdsBorrow _)]; exact hl'
    · exact hπ
  · intro l hl x
    have hl' : liveLoan (Env.pushTempE st.env v) l = true := by
      simp only [liveLoan, findBorrow_pushTempE st.env v fr hfr hne _ (hv.holdsBorrow _)]; exact hl
    have := hr.sites l hl' x
    rw [show Env.sitesOf (st.withTemp v).env l = Env.sitesOf st.env l from sitesOf_pushTempEA st.env v fr hfr hne hv.toO l] at this
    exact this

theorem rel_of_withTemp_num {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st : MState} {s : SState}
    {v : Value} (hv : v.Num) (hr : Rel K ρ φ π (st.withTemp v) s) : Rel K ρ φ π st s :=
  rel_of_withTemp_inertA hv.inert.toA hr

theorem rel_of_withTempT_inert {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st : MState} {s : SState}
    {v : Value} (hv : v.Inert) {T? : Option Value} (hr : Rel K ρ φ π (st.withTempT v T?) s) : Rel K ρ φ π st s :=
  rel_of_withTemp_inertA hv.toA (Rel.of_kern (kern_withTemp st v T?).symm hr)

theorem rel_of_withTempT_num {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st : MState} {s : SState}
    {v : Value} (hv : v.Num) {T? : Option Value} (hr : Rel K ρ φ π (st.withTempT v T?) s) : Rel K ρ φ π st s :=
  rel_of_withTempT_inert hv.inert hr

theorem sitesOf_pushTempE (env : Env) (v : Value) (fr : Frame) (hfr : env[env.size - 1]? = some fr)
    (hne : 0 < env.size) (hv : v.Inert) (l : Nat) : Env.sitesOf (Env.pushTempE env v) l = Env.sitesOf env l :=
  sitesOf_pushTempEA env v fr hfr hne hv.toA.toO l

theorem rel_withTemp_inert {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st : MState} {s : SState}
    (hr : Rel K ρ φ π st s) {v : Value} (hv : v.Inert) (hvok : VokAt K ρ φ π s true v) :
    Rel K ρ φ π (st.withTemp v) s :=
  rel_withTemp_inertA hr hv.toA hvok

theorem rel_of_withTemp_inert {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st : MState} {s : SState}
    {v : Value} (hv : v.Inert) (hr : Rel K ρ φ π (st.withTemp v) s) : Rel K ρ φ π st s :=
  rel_of_withTemp_inertA hv.toA hr

/-- A parked value holding no borrow, unknowns allowed (lead13). -/
theorem rel_withTempT_inertO {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st : MState} {s : SState}
    (hr : Rel K ρ φ π st s) {v : Value} (hv : v.InertO) (T? : Option Value) (hvok : VokAt K ρ φ π s true v)
    (hlf : v.hasLoanOrMark = false) (hnb : v.hasBorrow = false) :
    Rel K ρ φ π (st.withTempT v T?) s :=
  Rel.of_kern (kern_withTemp st v T?) (rel_withTemp_inertO hr hv hvok hlf hnb)

theorem rel_withTempT_inertA {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st : MState} {s : SState}
    (hr : Rel K ρ φ π st s) {v : Value} (hv : v.InertA) (T? : Option Value) (hvok : VokAt K ρ φ π s true v) :
    Rel K ρ φ π (st.withTempT v T?) s :=
  Rel.of_kern (kern_withTemp st v T?) (rel_withTemp_inertA hr hv hvok)

theorem rel_of_withTempT_inertA {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st : MState} {s : SState}
    {v : Value} (hv : v.InertA) {T? : Option Value} (hr : Rel K ρ φ π (st.withTempT v T?) s) : Rel K ρ φ π st s :=
  rel_of_withTemp_inertA hv (Rel.of_kern (kern_withTemp st v T?).symm hr)

end Ochr.Meaning.Steps.Form
