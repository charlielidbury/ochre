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

theorem FrClean.pushTemp {n : Nat} {fr : Frame} {v : Value} {T : Option Value} (h : FrClean n fr) (hv : ValClean n v) :
    FrClean n { fr with temps := fr.temps.push v, tempTys := fr.tempTys.push T } := by
  refine ⟨fun w hw => ?_, h.2⟩
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hw
  rcases hw with hw | rfl
  · exact h.1 w hw
  · exact hv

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
    (hT : ∀ T, b.ty = some T → TyClean n T) (hL : b.lazyTy = none) :
    FrClean n { fr with binds := fr.binds.push b } := by
  refine ⟨h.1, fun b' hb' => ?_⟩
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hb'
  rcases hb' with hb' | rfl
  · exact h.2 b' hb'
  · exact ⟨hv, hT, fun P ws j e => by rw [hL] at e; cases e⟩

@[cleanA] theorem cleanInA_notePush (site : String) (v : Value) (T : Option Value) : CleanInA A (notePush site v T) := by
  unfold notePush; clean_walk

@[cleanA] theorem cleanInA_pushTemp (v : Value) (T : Option Value) (site : String) (hv : ValClean A.absTy.size v) :
    CleanInA A (pushTemp v T site) := by
  unfold pushTemp
  refine cleanInA_bind (cleanInA_notePush _ _ _) fun _ s₁ hs₁ _ => ?_
  unfold topIdx
  refine cleanInA_get_bind fun s₂ hs₂ => ?_
  exact cleanInA_modifyFrame _ fun n fr hn hfr => hfr.pushTemp (hv.mono (by clean_facts; omega))

@[cleanA] theorem cleanInA_pushTempAt (f : Nat) (v : Value) (T : Option Value) (site : String)
    (hv : ValClean A.absTy.size v) : CleanInA A (pushTempAt f v T site) := by
  unfold pushTempAt
  refine cleanInA_bind (cleanInA_notePush _ _ _) fun _ s₁ hs₁ _ => ?_
  exact cleanInA_modifyFrame _ fun n fr hn hfr => hfr.pushTemp (hv.mono (by clean_facts; omega))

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
    have hvc : ValClean s₂.absTy.size v := hfr.1 v (by
      rw [Array.back?_eq_getElem?] at hv
      exact Array.mem_toList_iff.2 (Array.mem_of_getElem? hv))
    exact cleanInA_bind (cleanInA_modifyFrame _ fun n fr hn hfr => hfr.popTemp) fun _ s₃ hs₃ _ =>
      cleanInA_pure _ fun s hs => hvc.mono (by clean_facts; omega)
  · exact cleanInA_err _

end

end Ochr.Meaning.Steps.Form.Master
