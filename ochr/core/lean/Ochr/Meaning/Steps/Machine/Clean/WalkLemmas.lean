import Ochr.Meaning.Steps.Machine.Clean.Walk

/-!
# Hand lemmas for `clean_walk`: the state's writes and reads outside the block (mc4, 2026-12-06)

The leaves `Clean/gen/lgen.py` cannot close by `unfold; clean_walk`: a frame's temporaries and bindings pushed and
popped, the log written, a fresh loan. Each `@[cleanA]`.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

attribute [cleanA] cleanInA_modify

section
variable {A : MState}

@[cleanA] theorem cleanInA_modifyThe_log (g : Array LogEntry → Array LogEntry) :
    CleanInA A (modifyThe (Array LogEntry) g : M Unit) :=
  cleanInA_of_keep (Machine.keep_modifyThe_log _) fun _ _ _ => trivial

@[cleanA] theorem cleanInA_modifyFrame (f : Nat) {g : Frame → Frame}
    (hg : ∀ n fr, A.absTy.size ≤ n → FrClean n fr → FrClean n (g fr)) : CleanInA A (modifyFrame f g) := by
  unfold modifyFrame
  exact cleanInA_modify fun s hs => hs.modifyFrame f fun fr hfr => hg _ fr hs.le hfr

theorem FrClean.pushTemp {n : Nat} {fr : Frame} {v : Value} {T : Option Value} (h : FrClean n fr) (hv : ValClean n v)
    (hvr : v.borrowBelowRoot = false) :
    FrClean n { fr with temps := fr.temps.push v, tempTys := fr.tempTys.push T } := by
  refine ⟨fun w hw => ?_, h.2⟩
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hw
  rcases hw with hw | rfl
  · exact h.1 w hw
  · exact ⟨hv, hvr⟩

theorem FrClean.popTemp {n : Nat} {fr : Frame} (h : FrClean n fr) :
    FrClean n { fr with temps := fr.temps.pop, tempTys := fr.tempTys.pop } := by
  refine ⟨fun w hw => h.1 w ?_, h.2⟩
  simp only [Array.toList_pop] at hw
  exact (List.dropLast_sublist _).subset hw

theorem FrClean.extractTemps {n : Nat} {fr : Frame} (h : FrClean n fr) (base : Nat) :
    FrClean n { fr with temps := fr.temps.extract 0 base, tempTys := fr.tempTys.extract 0 base } := by
  refine ⟨fun w hw => h.1 w ?_, h.2⟩
  simp only [Array.toList_extract, List.extract_eq_drop_take] at hw
  exact List.mem_of_mem_drop (List.mem_of_mem_take hw)

theorem FrClean.pushBind {n : Nat} {fr : Frame} {b : Binding} (h : FrClean n fr) (hv : ValClean n b.val)
    (hvr : b.val.borrowBelowRoot = false) (hT : ∀ T, b.ty = some T → TyClean n T) (hL : b.lazyTy = none) :
    FrClean n { fr with binds := fr.binds.push b } := by
  refine ⟨h.1, fun b' hb' => ?_⟩
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hb'
  rcases hb' with hb' | rfl
  · exact h.2 b' hb'
  · exact ⟨⟨hv, hvr⟩, hT, fun P ws j e => by rw [hL] at e; cases e⟩

@[cleanA] theorem cleanInA_notePush (site : String) (v : Value) (T : Option Value) : CleanInA A (notePush site v T) := by
  unfold notePush; clean_walk

@[cleanA] theorem cleanInA_pushTemp (v : Value) (T : Option Value) (site : String) (hv : ValClean A.absTy.size v)
    (hvr : v.borrowBelowRoot = false) : CleanInA A (pushTemp v T site) := by
  unfold pushTemp
  refine cleanInA_bind (cleanInA_notePush _ _ _) fun _ s₁ hs₁ _ => ?_
  unfold topIdx
  refine cleanInA_get_bind fun s₂ hs₂ => ?_
  exact cleanInA_modifyFrame _ fun n fr hn hfr => hfr.pushTemp (hv.mono (by clean_facts; omega)) hvr

@[cleanA] theorem cleanInA_pushTempAt (f : Nat) (v : Value) (T : Option Value) (site : String)
    (hv : ValClean A.absTy.size v) (hvr : v.borrowBelowRoot = false) : CleanInA A (pushTempAt f v T site) := by
  unfold pushTempAt
  refine cleanInA_bind (cleanInA_notePush _ _ _) fun _ s₁ hs₁ _ => ?_
  exact cleanInA_modifyFrame _ fun n fr hn hfr => hfr.pushTemp (hv.mono (by clean_facts; omega)) hvr

@[cleanA] theorem cleanInA_popTemp : CleanInA A popTemp (fun v s => ValClean s.absTy.size v) := by
  unfold popTemp topIdx
  refine cleanInA_get_bind fun s₁ hs₁ => ?_
  refine cleanInA_get_bind fun s₂ hs₂ => ?_
  split
  · rename_i v hv
    have hfr : FrClean s₂.absTy.size s₂.env[s₁.env.size - 1]! := by
      by_cases hf : s₁.env.size - 1 < s₂.env.size
      · rw [getElem!_pos s₂.env _ hf]; exact hs₂.clean.frame (Array.getElem_mem_toList ..)
      · rw [getElem!_neg s₂.env _ hf]; exact FrClean.default _
    have hvc : ValClean s₂.absTy.size v := (hfr.1 v (by
      rw [Array.back?_eq_getElem?] at hv
      exact Array.mem_toList_iff.2 (Array.mem_of_getElem? hv))).1
    exact cleanInA_bind (cleanInA_modifyFrame _ fun n fr hn hfr => hfr.popTemp) fun _ s₃ hs₃ _ =>
      cleanInA_pure _ fun s hs => hvc.mono (by clean_facts; omega)
  · exact cleanInA_err _

@[cleanA] theorem cleanInA_onFail {α : Type} {x : M α} {c : M Unit} {Q : α → MState → Prop}
    (hx : ∀ B, A.absTy.size ≤ B.absTy.size → CleanInA B x Q) : CleanInA A (onFail x c) Q :=
  cleanInA_iff.2 (CleanIn.of_at fun s hs => cleanAt_onFail ((hx s hs.le).cleanIn.at hs.clean))

/-- **`withLive`**: the body at the state with the flag set; the flag's writes keep the anchor and the counter. -/
@[cleanA] theorem cleanInA_withLive {α : Type} (b : Bool) {x : M α} {Q : α → MState → Prop} (hQ : CMono Q)
    (hx : ∀ B, A.absTy.size ≤ B.absTy.size → CleanInA B x Q) : CleanInA A (withLive b x) Q := by
  unfold withLive
  refine cleanInA_get_bind fun s₀ hs₀ => ?_
  refine cleanInA_bind (cleanInA_modify fun s hs =>
    OnAnchorC.trans hs (OnAnchorC.of_eqs hs.clean rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)) fun _ s₁ hs₁ _ => ?_
  refine cleanInA_bind (cleanInA_onFail fun B hB => hx B (by clean_facts; omega)) fun r s₂ hs₂ hr => ?_
  refine cleanInA_bind (cleanInA_modify fun s hs =>
    OnAnchorC.trans hs (OnAnchorC.of_eqs hs.clean rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl)) fun _ s₃ hs₃ _ => ?_
  exact cleanInA_pure _ fun s hs => hQ _ _ _ (by clean_facts; omega) hr

/-- An unknown's type in a clean state is a clean type. -/
@[cleanA] theorem cleanInA_absType (σ : Nat) : CleanInA A (absType σ) (fun T s => TyClean s.absTy.size T) := by
  unfold absType
  refine cleanInA_get_bind fun s hs => ?_
  split
  · rename_i T hT
    exact cleanInA_pure _ fun s' hs' => (hs.clean.2.1 T (Array.mem_toList_iff.2 (Array.mem_of_getElem? hT))).mono hs'.le
  · exact cleanInA_err _

attribute [cleanA] cleanInA_forIn_list cleanInA_forIn_array cleanInA_forIn_range

/-- **`privately`**: the body at every anchor above (the private flag is not read by "clean"). -/
@[cleanA] theorem cleanInA_privately {α : Type} {x : M α} {Q : α → MState → Prop} (hQ : CMono Q)
    (hx : ∀ B, A.absTy.size ≤ B.absTy.size → CleanInA B x Q) : CleanInA A (privately x) Q :=
  cleanInA_iff.2 (CleanIn.of_at fun s hs => cleanAt_privately hs.clean hQ
    ((hx { s with privateDepth := s.privateDepth + 1 } hs.le).cleanIn.at hs.clean))

/-- **`inStatement`**: the body at every anchor above (erased and private). -/
@[cleanA] theorem cleanInA_inStatement {α : Type} {x : M α} {Q : α → MState → Prop} (hQ : CMono Q)
    (hx : ∀ B, A.absTy.size ≤ B.absTy.size → CleanInA B x Q) : CleanInA A (inStatement x) Q :=
  cleanInA_iff.2 (CleanIn.of_at fun s hs => cleanAt_inStatement hs.clean hQ
    ((hx { { s with privateDepth := s.privateDepth + 1 } with erasedDepth := s.erasedDepth + 1 } hs.le).cleanIn.at
      hs.clean))

/-- `inStatement`, its body anchored where the erased flag is raised (mc5, job 2: `eval`'s second clause applies inside). -/
theorem cleanInA_inStatement' {α : Type} {x : M α} {Q : α → MState → Prop} (hQ : CMono Q)
    (hx : ∀ B, A.absTy.size ≤ B.absTy.size → 0 < B.erasedDepth → CleanInA B x Q) : CleanInA A (inStatement x) Q :=
  cleanInA_iff.2 (CleanIn.of_at fun s hs => cleanAt_inStatement hs.clean hQ
    ((hx { { s with privateDepth := s.privateDepth + 1 } with erasedDepth := s.erasedDepth + 1 } hs.le
      (Nat.succ_pos _)).cleanIn.at hs.clean))

theorem FrClean.empty (n : Nat) : FrClean n ({} : Frame) := FrClean.default n

theorem FrClean.popBind {n : Nat} {fr : Frame} (h : FrClean n fr) :
    FrClean n { fr with binds := fr.binds.pop } := by
  refine ⟨h.1, fun b hb => h.2 b ?_⟩
  simp only [Array.toList_pop] at hb
  exact (List.dropLast_sublist _).subset hb

end

end Ochr.Meaning.Steps.Form.Master
