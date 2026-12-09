import Ochr.Meaning.Steps.Machine.Temps.Quiet.MachineLeaves

/-!
# The temporaries' fact: a recorded neutral's value holds no loan (mc8)

`substEnv n r true` at a recorded neutral (`recordedNeutral`) substitutes `expandRefs refs (σ)`: the unknown `σ` with
the refinements made so far put in. The records hold no loan (`RefsLF`, the anchor's fourth clause), so neither does
what is substituted: `substEnv`'s side condition at those sites.
-/

namespace Ochr.Meaning.Steps.Machine.Quiet

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.DecideScope

/-- The loan-free predicate the anchor's records use. -/
abbrev LF (v : Value) : Prop := v.hasLoanOrMark = false

theorem LF.succ {w : Value} : LF (.succ w) ↔ LF w := by
  simp [LF, Value.hasLoanOrMark, Value.anyAtom]

theorem anyAtomList_false {P : Value → Bool} {xs : List Value} :
    Value.anyAtomList P xs = false ↔ ∀ x ∈ xs, x.anyAtom P = false := by
  induction xs with
  | nil => simp [Value.anyAtomList]
  | cons a as ih => simp [Value.anyAtomList, ih]

theorem LF.ind {t : String} {c : Nat} {h : Hint} {ps fs : List Value} :
    LF (.ind t c h ps fs) ↔ (∀ x ∈ ps, LF x) ∧ ∀ x ∈ fs, LF x := by
  simp only [LF, Value.hasLoanOrMark, Value.anyAtom, Bool.false_or, Bool.or_eq_false_iff, anyAtomList_false]

theorem retK_mapM_all {α β : Type} {xs : List α} {f : α → M β} {Q : β → Prop} (hf : ∀ x ∈ xs, RetK (f x) Q) :
    RetK (xs.mapM f) (fun ys => ∀ y ∈ ys, Q y) := by
  induction xs with
  | nil => exact RetK.pure' (by simp)
  | cons a as ih =>
    rw [List.mapM_cons]
    exact RetK.bind_of (hf a (List.mem_cons_self ..)) fun b hb =>
      RetK.bind_of (ih fun x h => hf x (List.mem_cons_of_mem _ h)) fun bs hbs =>
        RetK.pure' (by
          intro y hy
          rcases List.mem_cons.mp hy with e | hy'
          · rw [e]; exact hb
          · exact hbs y hy')

theorem mem_of_lookup {refs : List (Nat × Value)} {σ : Nat} {r : Value} (e : refs.lookup σ = some r) : (σ, r) ∈ refs := by
  induction refs with
  | nil => simp at e
  | cons p ps ih =>
    obtain ⟨a, b⟩ := p
    simp only [List.lookup_cons] at e
    split at e
    · rename_i h; cases e; have : σ = a := by simpa using h
      subst this; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih e)

theorem retK_expandRefsF_lf (refs : List (Nat × Value)) (hr : ∀ p ∈ refs, LF p.2) :
    ∀ fuel v, LF v → RetK (expandRefsF refs fuel v) LF := by
  intro fuel
  induction fuel with
  | zero => intro v _; unfold expandRefsF; exact RetK.exhausted'
  | succ n ih =>
    intro v hv
    cases v with
    | abs σ =>
      unfold expandRefsF
      split
      · rename_i r e
        exact ih r (hr (σ, r) (mem_of_lookup e))
      · exact RetK.pure' rfl
    | succ w =>
      unfold expandRefsF
      exact RetK.bind_of (ih w (LF.succ.mp hv)) fun w' hw' => RetK.pure' (LF.succ.mpr hw')
    | ind t c h ps fs =>
      unfold expandRefsF
      exact RetK.bind_of (retK_mapM_all fun x hx => ih x ((LF.ind.mp hv).2 x hx)) fun ys hys =>
        RetK.pure' (LF.ind.mpr ⟨(LF.ind.mp hv).1, hys⟩)
    | _ => unfold expandRefsF; exact RetK.pure' hv

theorem retK_expandRefs_lf (refs : List (Nat × Value)) (hr : ∀ p ∈ refs, LF p.2) {v : Value} (hv : LF v) :
    RetK (expandRefs refs v) LF := by
  unfold expandRefs
  exact RetK.bind' fun fl => retK_expandRefsF_lf refs hr fl v hv

/-- Every successful run of `x` from a state at the anchor ends at the anchor `(s₀, F', P')` and returns a value
meeting `Q`. -/
def TInR (s₀ : MState) (F P F' P' : List Nat) {α : Type} (x : M α) (Q : α → Prop) : Prop :=
  ∀ s f l a s' f' l', QAnc s₀ F P s → runAll x s f l = ((.ok (.ok (a, s')), f'), l') → QAnc s₀ F' P' s' ∧ Q a

variable {s₀ : MState} {F P F' P' : List Nat}

theorem TInR.of {α : Type} {x : M α} {Q : α → Prop} (h : QIn s₀ F P F' P' x) (hr : RetK x Q) : TInR s₀ F P F' P' x Q :=
  fun s f l a s' f' l' hs e => ⟨h s f l a s' f' l' hs e, hr.run s f l a s' f' l' e⟩

theorem qin_bind_r {α β : Type} {F₁ P₁ : List Nat} {x : M α} {k : α → M β} {Q : α → Prop}
    (hx : TInR s₀ F P F₁ P₁ x Q) (hk : ∀ a, Q a → QIn s₀ F₁ P₁ F' P' (k a)) : QIn s₀ F P F' P' (x >>= k) := by
  intro s f l b s' f' l' hs h
  rw [runAll_bind] at h
  revert h
  rcases e : runAll x s f l with ⟨⟨e₁ | e₁ | ⟨a, s₁⟩, f₁⟩, l₁⟩
  · intro h; cases h
  · intro h; cases h
  · intro h
    obtain ⟨h₁, h₂⟩ := hx s f l a s₁ f₁ l₁ hs e
    exact hk a h₂ s₁ f₁ l₁ b s' f' l' h₁ h

theorem tinr_bind {α β : Type} {F₁ P₁ : List Nat} {x : M α} {k : α → M β} {Q : α → Prop} {R : β → Prop}
    (hx : TInR s₀ F P F₁ P₁ x Q) (hk : ∀ a, Q a → TInR s₀ F₁ P₁ F' P' (k a) R) : TInR s₀ F P F' P' (x >>= k) R := by
  intro s f l b s' f' l' hs h
  rw [runAll_bind] at h
  revert h
  rcases e : runAll x s f l with ⟨⟨e₁ | e₁ | ⟨a, s₁⟩, f₁⟩, l₁⟩
  · intro h; cases h
  · intro h; cases h
  · intro h
    obtain ⟨h₁, h₂⟩ := hx s f l a s₁ f₁ l₁ hs e
    exact hk a h₂ s₁ f₁ l₁ b s' f' l' h₁ h

theorem tinr_pure {α : Type} {a : α} {Q : α → Prop} (h : Q a) : TInR s₀ F P F P (pure a : M α) Q :=
  TInR.of (qin_pure a) (RetK.pure' h)

theorem tinr_get_bind {α : Type} {k : MState → M α} {Q : α → Prop} (hk : ∀ s, QAnc s₀ F P s → TInR s₀ F P F' P' (k s) Q) :
    TInR s₀ F P F' P' (get >>= k) Q := fun s f l a s' f' l' hs h => hk s hs s f l a s' f' l' hs h

/-- **A recorded neutral's value holds no loan**, from a state whose records hold none. -/
theorem tinr_recordedNeutral (v : Value) :
    TInR s₀ F P F P (recordedNeutral v) (fun o => ∀ r, o = some r → LF r) := by
  unfold recordedNeutral
  split
  · refine tinr_bind (TInR.of (by unfold neutralLookup; qin_go) (Q := fun _ => True) (RetK.bind' fun _ => RetK.pure' trivial)) fun o _ => ?_
    split
    · exact tinr_get_bind fun s hs => tinr_bind (TInR.of (qin_expandRefs _ _) (retK_expandRefs_lf _ hs.2.2.2 rfl))
        fun w hw => tinr_pure fun r e => by cases e; exact hw
    · exact tinr_pure fun r e => by cases e
  · exact tinr_pure fun r e => by cases e

theorem qin_recordedNeutral_bind {α : Type} {v : Value} {k : Option Value → M α}
    (hk : ∀ o, (∀ r, o = some r → LF r) → QIn s₀ F P F' P' (k o)) : QIn s₀ F P F' P' (recordedNeutral v >>= k) :=
  qin_bind_r (tinr_recordedNeutral v) hk

attribute [quiet] qin_recordedNeutral_bind

end Ochr.Meaning.Steps.Machine.Quiet
