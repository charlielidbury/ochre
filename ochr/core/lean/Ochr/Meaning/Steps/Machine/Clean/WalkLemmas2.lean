import Ochr.Meaning.Steps.Machine.Clean.Leaves
import Ochr.Meaning.Steps.Machine.ContentCheck

/-!
# Hand lemmas for `clean_walk`, second layer: bindings, frames, a place's content (mc4, 2026-12-06)
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.DecideScope

section
variable {A : MState}

@[cleanA] theorem cleanInA_pushBind (h : Hint) (ty : Option Value) (v : Value) (proof : Bool) (decl : DeclInfo)
    (hv : ValClean A.absTy.size v) (hvr : v.borrowBelowRoot = false) (hT : OptTyClean A.absTy.size ty) :
    CleanInA A (pushBind h ty v proof decl) := by
  unfold pushBind topIdx
  refine cleanInA_get_bind fun s₁ hs₁ => ?_
  exact cleanInA_modifyFrame _ fun n fr hn hfr =>
    hfr.pushBind (hv.mono (Nat.le_trans hs₁.le hn)) hvr (fun T e => (hT T e).mono (Nat.le_trans hs₁.le hn)) rfl

/-- A state with its environment replaced by one whose frames are old ones or clean ones keeps the anchor. -/
theorem OnAnchorC.setEnv {B s : MState} (h : OnAnchorC B s) {E : Env}
    (hE : ∀ fr ∈ E.toList, fr ∈ s.env.toList ∨ FrClean s.absTy.size fr) : OnAnchorC B { s with env := E } :=
  ⟨⟨h.grows.globals, h.grows.inds, h.grows.size, h.grows.old, h.grows.nextAbs, h.grows.nextLoan⟩, h.le, h.anchorClean,
    by have h' := StClean.of_env h.clean hE; unfold StClean CounterAligned at h' ⊢; exact h', h.erased⟩

/-- The environment replaced by one clean at the anchor (an erased body's start environment, `popBody`). -/
theorem OnAnchorC.withEnv {B s : MState} {E : Env} (h : OnAnchorC B s) (hE : StClean { B with env := E }) :
    OnAnchorC B { s with env := E } :=
  h.setEnv fun fr hf => Or.inr ((hE.frame (st := { B with env := E }) hf).mono h.le)

@[cleanA] theorem cleanInA_pushFrame (fr : Frame) (hfr : FrClean A.absTy.size fr) : CleanInA A (pushFrame fr) := by
  unfold pushFrame
  refine cleanInA_modify fun s hs => hs.setEnv fun f hf => ?_
  simp only [Array.toList_push, List.mem_append, List.mem_singleton] at hf
  rcases hf with hf | rfl
  · exact Or.inl hf
  · exact Or.inr (hfr.mono hs.le)

/-- A write of the whole state by one anchored at the anchor. -/
@[cleanA] theorem cleanInA_set {t : MState} (h : OnAnchorC A t) : CleanInA A (set t : M Unit) := by
  intro s f l b s' f' l' hs e
  cases e; exact ⟨h, trivial⟩

/-- A run that ends in an error after any computation never succeeds. -/
@[cleanA] theorem cleanInA_bind_err {α β : Type} {x : M α} {m : α → String} {Q : β → MState → Prop} :
    CleanInA A (x >>= fun a => (err (m a) : M β)) Q := by
  intro s f l b s' f' l' hs h
  rw [runAll_bind] at h
  revert h
  rcases runAll x s f l with ⟨⟨e₁ | e₁ | ⟨a, s₁⟩, f₁⟩, l₁⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

@[cleanA] theorem cleanInA_popFrameRaw : CleanInA A popFrameRaw := by
  unfold popFrameRaw
  refine cleanInA_get_bind fun s hs => ?_
  split
  · refine cleanInA_bind (cleanInA_set ((OnAnchorC.refl hs.clean).setEnv fun fr hf => Or.inl ?_))
      fun _ _ _ _ => cleanInA_pure _ fun _ _ => trivial
    simp only [Array.toList_pop] at hf
    exact (List.dropLast_sublist _).subset hf
  · exact cleanInA_err _

@[cleanA] theorem cleanInA_oneCtorField (d : IndDecl) (i : Nat) (shown many : String) :
    CleanInA A (oneCtorField d i shown many) :=
  cleanInA_of_keep (Machine.keep_oneCtorField d i shown many) fun _ _ _ => trivial

@[cleanA] theorem cleanInA_proofField (g : FieldRef) (shown : String) : CleanInA A (proofField g shown) := by
  unfold proofField; clean_walk

@[cleanA] theorem cleanInA_contentQ (p : Place) :
    CleanInA A (content? p) (fun r s => ∀ v, r = some v → ValClean s.absTy.size v) := by
  unfold content?
  refine cleanInA_bind (cleanInA_leaf_varPos _) fun pos s₁ hs₁ _ => ?_
  refine cleanInA_bind (cleanInA_getAt pos) fun v s₂ hs₂ hv => ?_
  exact cleanInA_pure _ fun s hs w hw => (hv.follow hw).mono hs.le

@[cleanA] theorem cleanInA_content (p : Place) : CleanInA A (content p) (fun r s => ValClean s.absTy.size r) := by
  unfold content
  refine cleanInA_bind (cleanInA_leaf_varPos _) fun pos s₁ hs₁ _ => ?_
  refine cleanInA_bind (cleanInA_getAt pos) fun v s₂ hs₂ hv => ?_
  split
  · rename_i w hw
    have hwc := hv.follow hw
    simp only
    split
    · exact cleanInA_bind (P := fun _ _ => True) (cleanInA_forIn_list _ _ fun g _ b => by clean_walk)
        fun _ s₃ hs₃ _ => cleanInA_pure _ fun s hs => hwc.mono (by clean_facts; omega)
    · exact cleanInA_pure _ fun s hs => hwc.mono (by clean_facts; omega)
  · exact cleanInA_bind_err

/-- **The borrow type's one constructor (D166, merged by mc5)**: at a clean TYPE it returns a clean TYPE, `&T` with `T` no
borrow type (its test), and writes nothing. -/
@[cleanA] theorem cleanInA_refTy {T : Value} (hT : TyClean A.absTy.size T) :
    CleanInA A (Ochr.refTy T) (fun R s => TyClean s.absTy.size R) := by
  unfold Ochr.refTy
  split <;> simp only [↓reduceIte]
  · exact cleanInA_bind (cleanInA_err (Q := fun _ _ => False) _) fun _ _ _ h => h.elim
  · rename_i hm
    refine cleanInA_pure _ fun s hs => ?_
    have hT' := hT.mono hs.le
    have hnr : T.isRefV = false := by cases T <;> first | rfl | exact absurd rfl (hm _)
    have hnl : NoLoan T := (tyClean_iff.1 hT').2.1
    exact tyClean_iff.2 ⟨valClean_tRef.2 ⟨(tyClean_iff.1 hT').1, hnr, hnl⟩,
      by simpa [NoLoan, Value.anyAtom, loanAtom] using hnl,
      by simpa only [hasBorrow_eq, Value.anyAtom, borrowAtom, Bool.false_or] using (tyClean_iff.1 hT').2.2⟩

end

end Ochr.Meaning.Steps.Form.Master
