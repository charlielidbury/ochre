import Ochr.Meaning.Steps.Machine.Temps.Defs

/-!
# The temporaries' fact: the profile's algebra and the closure lemmas (mc8)

`TIn s₀ F P F' P' x` (`Temps/Defs.lean`) follows the monad as `KeepsIn` does (`Keeps/Core.lean`), with the anchor's
profile and floor carried from step to step: a bind's middle anchor is the callee's exit anchor; `pure` closes when the
profile reached is the one promised (`tin_pure_eq`: an equation of profiles, closed by `simp [prof_simps]`); a read of
the state (`get`) records the anchor of the state read, which a restore of it needs.
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.DecideScope

/-! ## The profile's algebra -/

@[simp] theorem topOf_modify (f : Nat) (g : Nat → Nat) (P : List Nat) : topOf (P.modify f g) = topOf P := by
  simp [topOf, List.length_modify]

@[simp] theorem length_bumpAt (f k : Nat) (P : List Nat) : (bumpAt f k P).length = P.length := by simp [bumpAt]
@[simp] theorem length_subAt (f k : Nat) (P : List Nat) : (subAt f k P).length = P.length := by simp [subAt]

theorem getD_modify (P : List Nat) (f j : Nat) (g : Nat → Nat) :
    (P.modify f g).getD j 0 = if j = f ∧ j < P.length then g (P.getD j 0) else P.getD j 0 := by
  simp only [List.getD_eq_getElem?_getD, List.getElem?_modify]
  by_cases h : j < P.length
  · rw [List.getElem?_eq_getElem h]; by_cases e : f = j <;> simp [e, h] <;> omega
  · rw [List.getElem?_eq_none (by omega)]; simp [h]

theorem modify_modify' (P : List Nat) (f : Nat) (g h : Nat → Nat) : (P.modify f g).modify f h = P.modify f (h ∘ g) := by
  apply List.ext_getElem?; intro j
  simp only [List.getElem?_modify]; by_cases e : f = j <;> simp [e, Function.comp_def]

theorem modify_id' (P : List Nat) (f : Nat) (g : Nat → Nat) (hg : ∀ x, g x = x) : P.modify f g = P := by
  apply List.ext_getElem?; intro j
  simp only [List.getElem?_modify]; by_cases e : f = j <;> simp [e, hg]

@[simp] theorem subAt_bumpAt (f k : Nat) (P : List Nat) : subAt f k (bumpAt f k P) = P := by
  simp only [subAt, bumpAt, modify_modify']; exact modify_id' _ _ _ fun x => by simp

@[simp] theorem subTop_bumpTop (k : Nat) (P : List Nat) : subTop k (bumpTop k P) = P := by
  simp only [subTop, bumpTop, bumpAt, topOf_modify]; exact subAt_bumpAt _ _ _

theorem bumpAt_bumpAt (f j k : Nat) (P : List Nat) : bumpAt f j (bumpAt f k P) = bumpAt f (k + j) P := by
  simp only [bumpAt, modify_modify']; congr 1; funext x; simp; omega

@[simp] theorem bumpTop_bumpTop (j k : Nat) (P : List Nat) : bumpTop j (bumpTop k P) = bumpTop (k + j) P := by
  simp only [bumpTop, bumpAt, topOf_modify]; exact bumpAt_bumpAt _ _ _ _

@[simp] theorem bumpTop_zero (P : List Nat) : bumpTop 0 P = P := modify_id' _ _ _ fun _ => rfl

@[simp] theorem subTop_zero (P : List Nat) : subTop 0 P = P := modify_id' _ _ _ fun _ => rfl

/-- Taking `j` then `k` off the top is taking `j + k`. -/
@[simp] theorem subTop_subTop (j k : Nat) (P : List Nat) : subTop j (subTop k P) = subTop (k + j) P := by
  simp only [subTop, subAt, topOf_modify, modify_modify']; congr 1; funext x; simp; omega

/-- Taking `j + k` off after adding `k`: taking `j`. -/
theorem subTop_add_bumpTop (j k : Nat) (P : List Nat) : subTop (k + j) (bumpTop k P) = subTop j P := by
  rw [← subTop_subTop, subTop_bumpTop]

/-- One more taken off than added: one fewer taken. -/
@[simp] theorem subTop_succ_bumpTop (k : Nat) (P : List Nat) : subTop (k + 1) (bumpTop 1 P) = subTop k P := by
  rw [show k + 1 = 1 + k from Nat.add_comm _ _, ← subTop_subTop, subTop_bumpTop]

theorem PLe.nil (P : List Nat) : PLe [] P := ⟨Nat.zero_le _, fun f => by simp⟩

theorem PLe.trans {F G P : List Nat} (h₁ : PLe F G) (h₂ : PLe G P) : PLe F P :=
  ⟨Nat.le_trans h₁.1 h₂.1, fun f => Nat.le_trans (h₁.2 f) (h₂.2 f)⟩

theorem PLe.bumpAt {F P : List Nat} (h : PLe F P) (f k : Nat) : PLe F (bumpAt f k P) := by
  refine ⟨by simp [h.1], fun j => ?_⟩
  simp only [Machine.bumpAt, getD_modify]; have := h.2 j; split <;> omega

theorem PLe.bumpTop {F P : List Nat} (h : PLe F P) (k : Nat) : PLe F (bumpTop k P) := h.bumpAt _ _

/-! ## The anchor reads only Ω and the records -/

theorem prof_of_env {s s' : MState} (e : s'.env = s.env) : prof s' = prof s := by simp [prof, e]

theorem tempAt_of_env {s s' : MState} (e : s'.env = s.env) (f i : Nat) : tempAt s' f i = tempAt s f i := by
  simp [tempAt, e]

theorem Anc.of_eqs {s₀ s s' : MState} {F P : List Nat} (h : Anc s₀ F P s) (e₁ : s'.env = s.env)
    (e₂ : s'.refs = s.refs) : Anc s₀ F P s' := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨by rw [prof_of_env e₁, h₁], h₂, fun f i v hi hv => ?_, fun p hp => h₄ p (e₂ ▸ hp)⟩
  obtain ⟨v', h', hs⟩ := h₃ f i v hi hv
  exact ⟨v', by rw [tempAt_of_env e₁]; exact h', hs⟩

/-- The same Ω, other records that hold no loan. -/
theorem Anc.of_eqs' {s₀ s s' : MState} {F P : List Nat} (h : Anc s₀ F P s) (e₁ : s'.env = s.env) (hr : RefsLF s') :
    Anc s₀ F P s' := by
  obtain ⟨h₁, h₂, h₃, -⟩ := h
  refine ⟨by rw [prof_of_env e₁, h₁], h₂, fun f i v hi hv => ?_, hr⟩
  obtain ⟨v', h', hs⟩ := h₃ f i v hi hv
  exact ⟨v', by rw [tempAt_of_env e₁]; exact h', hs⟩

theorem modify_append_lt : ∀ (l₁ l₂ : List Nat) (i : Nat) (f : Nat → Nat), i < l₁.length →
    (l₁ ++ l₂).modify i f = l₁.modify i f ++ l₂
  | [], _, _, _, h => absurd h (Nat.not_lt_zero _)
  | a :: as, l₂, 0, f, _ => by simp [List.modify_zero_cons]
  | a :: as, l₂, i + 1, f, h => by
    simp only [List.cons_append, List.modify_succ_cons]
    rw [modify_append_lt as l₂ i f (by simp at h; omega)]

theorem subAt_concat {P : List Nat} (hP : P ≠ []) (k m : Nat) : subAt (topOf P) k (P ++ [m]) = subTop k P ++ [m] := by
  have : topOf P < P.length := by
    unfold topOf; have := List.length_pos_iff.mpr hP; omega
  exact modify_append_lt P [m] _ _ this

/-- The frame pushed above, the caller's temporaries taken: the profile after the body's frame is popped. -/
theorem dropLast_subAt_concat (P : List Nat) (k m : Nat) : (subAt (topOf P) k (P ++ [m])).dropLast = subTop k P := by
  by_cases hP : P = []
  · subst hP; simp [subAt, topOf, subTop, List.modify]
  · rw [subAt_concat hP, List.dropLast_concat]

/-- A cleared Ω (a private copy's start, `env := #[{}]`): the floor `[]`, one empty frame. -/
theorem Anc.clear {s₀ s s' : MState} {F P : List Nat} (h : Anc s₀ F P s) (e₁ : s'.env = #[{}])
    (e₂ : s'.refs = s.refs) : Anc s₀ [] [0] s' := by
  refine ⟨by simp [prof, e₁], ⟨by simp, fun f => by simp⟩, fun f i v hi _ => by simp at hi, fun p hp => h.2.2.2 p (e₂ ▸ hp)⟩

/-- One state's Ω and another's records. -/
theorem Anc.of_env {s₀ a b s' : MState} {F P F₁ P₁ : List Nat} (h : Anc s₀ F P a) (hb : Anc s₀ F₁ P₁ b)
    (e₁ : s'.env = a.env) (e₂ : s'.refs = b.refs) : Anc s₀ F P s' := by
  obtain ⟨h₁, h₂, h₃, -⟩ := h
  refine ⟨by rw [prof_of_env e₁, h₁], h₂, fun f i v hi hv => ?_, fun p hp => hb.2.2.2 p (e₂ ▸ hp)⟩
  obtain ⟨v', h', hs⟩ := h₃ f i v hi hv
  exact ⟨v', by rw [tempAt_of_env e₁]; exact h', hs⟩

theorem PLe.concat {F P : List Nat} (h : PLe F P) (k : Nat) : PLe F (P ++ [k]) := by
  refine ⟨by simp; have := h.1; omega, fun f => ?_⟩
  have := h.2 f
  by_cases hf : f < P.length
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_append_left hf] at this ⊢; exact this
  · have : F.getD f 0 = 0 := by
      simp only [List.getD_eq_getElem?_getD]; rw [List.getElem?_eq_none (by have := h.1; omega)]; rfl
    omega

theorem ple_subAt_concat {F P : List Nat} {k m : Nat} (h : PLe F (subTop k P)) : PLe F (subAt (topOf P) k (P ++ [m])) := by
  by_cases hP : P = []
  · subst hP
    have h1 : F.length ≤ 0 := by have := h.1; simpa [subTop, subAt, List.modify] using this
    have : F = [] := List.eq_nil_of_length_eq_zero (by omega)
    subst this; exact PLe.nil _
  · rw [subAt_concat hP]; exact PLe.concat h m

/-! ## The monad -/

variable {s₀ : MState} {F P F' P' F₁ P₁ : List Nat}

/-- Every successful run of `x`, from ANY state, ends at the anchor `(s₀, F', P')` (a restore of a recorded state). -/
def TFrom (s₀ : MState) (F' P' : List Nat) {α : Type} (x : M α) : Prop :=
  ∀ s f l a s' f' l', runAll x s f l = ((.ok (.ok (a, s')), f'), l') → Anc s₀ F' P' s'

theorem tin_bind {α β : Type} {x : M α} {k : α → M β} (hx : TIn s₀ F P F₁ P₁ x) (hk : ∀ a, TIn s₀ F₁ P₁ F' P' (k a)) :
    TIn s₀ F P F' P' (x >>= k) := by
  intro s f l b s' f' l' hs h
  rw [runAll_bind] at h
  revert h
  rcases e : runAll x s f l with ⟨⟨e₁ | e₁ | ⟨a, s₁⟩, f₁⟩, l₁⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; exact hk a s₁ f₁ l₁ b s' f' l' (hx s f l a s₁ f₁ l₁ hs e) h

/-- A bind whose continuation ends at the anchor from any state: what `x` does is not needed (a private copy's run
before its restore). -/
theorem tin_bind_from {α β : Type} {x : M α} {k : α → M β} (hk : ∀ a, TFrom s₀ F' P' (k a)) :
    TIn s₀ F P F' P' (x >>= k) := by
  intro s f l b s' f' l' _ h
  rw [runAll_bind] at h
  revert h
  rcases e : runAll x s f l with ⟨⟨e₁ | e₁ | ⟨a, s₁⟩, f₁⟩, l₁⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; exact hk a s₁ f₁ l₁ b s' f' l' h

theorem tfrom_bind {α β : Type} {x : M α} {k : α → M β} (hk : ∀ a, TFrom s₀ F' P' (k a)) : TFrom s₀ F' P' (x >>= k) := by
  intro s f l b s' f' l' h
  rw [runAll_bind] at h
  revert h
  rcases e : runAll x s f l with ⟨⟨e₁ | e₁ | ⟨a, s₁⟩, f₁⟩, l₁⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; exact hk a s₁ f₁ l₁ b s' f' l' h

theorem tfrom_bind_tin {α β : Type} {x : M α} {k : α → M β} (hx : TFrom s₀ F₁ P₁ x)
    (hk : ∀ a, TIn s₀ F₁ P₁ F' P' (k a)) : TFrom s₀ F' P' (x >>= k) := by
  intro s f l b s' f' l' h
  rw [runAll_bind] at h
  revert h
  rcases e : runAll x s f l with ⟨⟨e₁ | e₁ | ⟨a, s₁⟩, f₁⟩, l₁⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; exact hk a s₁ f₁ l₁ b s' f' l' (hx s f l a s₁ f₁ l₁ e) h

/-- The floor lies within the profile at the start (`Anc`'s second clause), for the take's side conditions. -/
theorem TIn.of_ple {α : Type} {x : M α} (h : PLe F P → TIn s₀ F P F' P' x) : TIn s₀ F P F' P' x :=
  fun s f l a s' f' l' hs e => h hs.2.1 s f l a s' f' l' hs e

/-- A computation's exit anchor, equal to the one promised. -/
theorem TIn.post_eq {α : Type} {x : M α} {F₁ P₁ : List Nat} (h : TIn s₀ F P F₁ P₁ x) (hF : F₁ = F') (hP : P₁ = P') :
    TIn s₀ F P F' P' x := by subst hF hP; exact h

/-- A value, then a continuation: the continuation at the value (kept, not forgotten). -/
theorem tin_pure_bind {α β : Type} {a : α} {k : α → M β} (h : TIn s₀ F P F' P' (k a)) :
    TIn s₀ F P F' P' (pure a >>= k) := by rw [pure_bind]; exact h

/-- A choice between two values, then a continuation: the continuation at each (the value kept). -/
theorem tin_ite_pure_bind {α β : Type} {c : Prop} [Decidable c] {a b : α} {k : α → M β}
    (h : TIn s₀ F P F' P' (if c then k a else k b)) : TIn s₀ F P F' P' ((if c then pure a else pure b) >>= k) := by
  split <;> (rename_i hc; simp only [hc, if_true, if_false, pure_bind] at h ⊢; exact h)

theorem AncEnv.of_anc {x : MState} (h : Anc s₀ F P x) : AncEnv s₀ F P x.env := fun _ ht => h.of_eqs' rfl ht

theorem TFrom.tin {α : Type} {x : M α} (h : TFrom s₀ F' P' x) : TIn s₀ F P F' P' x :=
  fun s f l a s' f' l' _ e => h s f l a s' f' l' e

/-- `pure` ends where it started: the promised anchor is the one reached (an equation of profiles). -/
theorem tin_pure_eq {α : Type} (a : α) (hF : F' = F) (hP : P' = P) : TIn s₀ F P F' P' (pure a : M α) := by
  subst hF hP
  intro s f l b s' f' l' hs h
  simp only [runAll, pure, StateT.pure, ExceptT.pure, ExceptT.mk] at h
  cases h; exact hs

theorem tin_pure {α : Type} (a : α) : TIn s₀ F P F P (pure a : M α) := tin_pure_eq a rfl rfl

theorem tin_throw {α : Type} (e : Fail) : TIn s₀ F P F' P' (throw e : M α) := by
  intro s f l b s' f' l' _ h; cases h
theorem tin_throwThe {α : Type} (e : Fail) : TIn s₀ F P F' P' (throwThe Fail e : M α) := by
  intro s f l b s' f' l' _ h; cases h
theorem tin_err {α : Type} (m : String) : TIn s₀ F P F' P' (err m : M α) := by
  intro s f l b s' f' l' _ h; cases h
theorem tin_exhausted {α : Type} (m : String) : TIn s₀ F P F' P' (exhausted m : M α) := by
  intro s f l b s' f' l' _ h; cases h
theorem tin_stuckNow {α : Type} : TIn s₀ F P F' P' (stuckNow : M α) := by
  intro s f l b s' f' l' _ h; cases h
theorem tin_stuckOn {α : Type} (v : Value) : TIn s₀ F P F' P' (stuckOn v : M α) := by
  intro s f l b s' f' l' _ h; cases h
theorem tin_err_bind {α β : Type} (m : String) (k : α → M β) : TIn s₀ F P F' P' (err m >>= k) := by
  intro s f l b s' f' l' _ h; cases h
theorem tin_exhausted_bind {α β : Type} (m : String) (k : α → M β) : TIn s₀ F P F' P' (exhausted m >>= k) := by
  intro s f l b s' f' l' _ h; cases h
theorem tin_throw_bind {α β : Type} (e : Fail) (k : α → M β) : TIn s₀ F P F' P' (throw e >>= k) := by
  intro s f l b s' f' l' _ h; cases h
theorem tin_stuckNow_bind {α β : Type} (k : α → M β) : TIn s₀ F P F' P' (stuckNow >>= k) := by
  intro s f l b s' f' l' _ h; cases h
theorem tin_stuckOn_bind {α β : Type} (v : Value) (k : α → M β) : TIn s₀ F P F' P' (stuckOn v >>= k) := by
  intro s f l b s' f' l' _ h; cases h
theorem tfrom_exhausted {α : Type} (m : String) : TFrom s₀ F' P' (exhausted m : M α) := by
  intro s f l b s' f' l' h; cases h
theorem tfrom_throw {α : Type} (e : Fail) : TFrom s₀ F' P' (throw e : M α) := by
  intro s f l b s' f' l' h; cases h

/-- A read of the state whose continuation ends by restoring it, whatever it runs between (`checkFix`). -/
theorem tin_get_bind_from {α : Type} {k : MState → M α} (hk : ∀ s, Anc s₀ F P s → TFrom s₀ F P (k s)) :
    TIn s₀ F P F P (get >>= k) := fun s f l b s' f' l' hs h => hk s hs s f l b s' f' l' h

theorem tfrom_ite {α : Type} {c : Prop} [Decidable c] {x y : M α} (hx : TFrom s₀ F' P' x) (hy : TFrom s₀ F' P' y) :
    TFrom s₀ F' P' (if c then x else y) := by
  split <;> assumption

theorem tfrom_err {α : Type} (m : String) : TFrom s₀ F' P' (err m : M α) := by
  intro s f l b s' f' l' h; cases h

/-- **A read of the state records its anchor** (a restore of it later needs it). -/
theorem tin_get_bind {α : Type} {k : MState → M α} (hk : ∀ s, Anc s₀ F P s → TIn s₀ F P F' P' (k s)) :
    TIn s₀ F P F' P' (get >>= k) := by
  intro s f l b s' f' l' hs h
  exact hk s hs s f l b s' f' l' hs h

theorem tin_get : TIn s₀ F P F P (get : M MState) := by
  intro s f l b s' f' l' hs h
  cases h; exact hs

theorem tin_modify {g : MState → MState} (hg : ∀ s, Anc s₀ F P s → Anc s₀ F' P' (g s)) :
    TIn s₀ F P F' P' (modify g : M Unit) := by
  intro s f l b s' f' l' hs h
  cases h; exact hg s hs

theorem tin_set {t : MState} (h : Anc s₀ F' P' t) : TIn s₀ F P F' P' (set t : M Unit) := by
  intro s f l b s' f' l' _ h'
  cases h'; exact h

theorem tfrom_modify {g : MState → MState} (hg : ∀ s, Anc s₀ F' P' (g s)) : TFrom s₀ F' P' (modify g : M Unit) := by
  intro s f l b s' f' l' h
  cases h; exact hg s

theorem tin_ite {α : Type} {c : Prop} [Decidable c] {x y : M α} (hx : TIn s₀ F P F' P' x) (hy : TIn s₀ F P F' P' y) :
    TIn s₀ F P F' P' (if c then x else y) := by
  split <;> assumption

theorem tin_dite {α : Type} {c : Prop} [Decidable c] {x : c → M α} {y : ¬ c → M α}
    (hx : ∀ h, TIn s₀ F P F' P' (x h)) (hy : ∀ h, TIn s₀ F P F' P' (y h)) :
    TIn s₀ F P F' P' (if h : c then x h else y h) := by
  split
  · exact hx _
  · exact hy _

theorem tin_map {α β : Type} (g : α → β) {x : M α} (hx : TIn s₀ F P F' P' x) : TIn s₀ F P F' P' (g <$> x) := by
  rw [map_eq_pure_bind]
  exact tin_bind hx fun a => tin_pure _

theorem tin_discard {α : Type} {x : M α} (hx : TIn s₀ F P F' P' x) : TIn s₀ F P F' P' (discard x) := by
  show TIn s₀ F P F' P' (Functor.mapConst PUnit.unit x)
  rw [LawfulFunctor.map_const]
  exact tin_map _ hx

/-- A computation that keeps the state keeps the anchor. -/
theorem tin_of_keep {α : Type} {x : M α} (h : Slice.Keep x) : TIn s₀ F P F P x := by
  intro s f l b s' f' l' hs e
  rw [h s f l b s' f' l' e]; exact hs

/-! ## Loops (a body of the uniform role) -/

theorem tin_forIn_list {α β : Type} (xs : List α) (b : β) {body : α → β → M (ForInStep β)}
    (hb : ∀ a b, TIn s₀ F P F P (body a b)) : TIn s₀ F P F P (forIn xs b body) := by
  induction xs generalizing b with
  | nil => exact tin_pure b
  | cons a as ih =>
    rw [List.forIn_cons]
    exact tin_bind (hb a b) fun r => by cases r with
      | done b' => exact tin_pure b'
      | yield b' => exact ih b'

theorem tin_forIn_list_mem {α β : Type} (xs : List α) (b : β) {body : α → β → M (ForInStep β)}
    (hb : ∀ a ∈ xs, ∀ b, TIn s₀ F P F P (body a b)) : TIn s₀ F P F P (forIn xs b body) := by
  induction xs generalizing b with
  | nil => exact tin_pure b
  | cons a as ih =>
    rw [List.forIn_cons]
    exact tin_bind (hb a (List.mem_cons_self ..) b) fun r => by cases r with
      | done b' => exact tin_pure b'
      | yield b' => exact ih b' (fun a h => hb a (List.mem_cons_of_mem _ h))

theorem tin_mapM_list_mem {α β : Type} (xs : List α) {f : α → M β} (hf : ∀ a ∈ xs, TIn s₀ F P F P (f a)) :
    TIn s₀ F P F P (xs.mapM f) := by
  induction xs with
  | nil => exact tin_pure []
  | cons a as ih =>
    rw [List.mapM_cons]
    exact tin_bind (hf a (List.mem_cons_self ..)) fun b =>
      tin_bind (ih fun a h => hf a (List.mem_cons_of_mem _ h)) fun bs => tin_pure _

theorem tin_mapM_option {α β : Type} (o : Option α) {f : α → M β} (hf : ∀ a, TIn s₀ F P F P (f a)) :
    TIn s₀ F P F P (o.mapM f) := by
  cases o with
  | none => exact tin_pure _
  | some a => exact tin_bind (hf a) fun _ => tin_pure _

theorem tin_forIn_array {α β : Type} (xs : Array α) (b : β) {body : α → β → M (ForInStep β)}
    (hb : ∀ a b, TIn s₀ F P F P (body a b)) : TIn s₀ F P F P (forIn xs b body) := by
  rw [← Array.forIn_toList]
  exact tin_forIn_list _ _ hb

theorem tin_forIn_range {β : Type} (r : Std.Legacy.Range) (b : β) {body : Nat → β → M (ForInStep β)}
    (hb : ∀ a b, TIn s₀ F P F P (body a b)) : TIn s₀ F P F P (forIn r b body) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact tin_forIn_list _ _ hb

theorem tin_mapM_list {α β : Type} (xs : List α) {f : α → M β} (hf : ∀ a, TIn s₀ F P F P (f a)) :
    TIn s₀ F P F P (xs.mapM f) := tin_mapM_list_mem xs fun a _ => hf a

theorem tin_mapM_array {α β : Type} (xs : Array α) {f : α → M β} (hf : ∀ a, TIn s₀ F P F P (f a)) :
    TIn s₀ F P F P (xs.mapM f) := by
  rw [Array.mapM_eq_mapM_toList]
  exact tin_map _ (tin_mapM_list _ hf)

theorem tin_anyM_list {α : Type} (xs : List α) {f : α → M Bool} (hf : ∀ a, TIn s₀ F P F P (f a)) :
    TIn s₀ F P F P (xs.anyM f) := by
  induction xs with
  | nil => exact tin_pure _
  | cons a as ih =>
    unfold List.anyM
    exact tin_bind (hf a) fun b => by cases b <;> first | exact ih | exact tin_pure _

theorem tin_allM_list {α : Type} (xs : List α) {f : α → M Bool} (hf : ∀ a, TIn s₀ F P F P (f a)) :
    TIn s₀ F P F P (xs.allM f) := by
  induction xs with
  | nil => exact tin_pure _
  | cons a as ih =>
    unfold List.allM
    exact tin_bind (hf a) fun b => by cases b <;> first | exact ih | exact tin_pure _

theorem tin_foldlM_list {α β : Type} (xs : List α) (b : β) {f : β → α → M β}
    (hf : ∀ b a, TIn s₀ F P F P (f b a)) : TIn s₀ F P F P (xs.foldlM f b) := by
  induction xs generalizing b with
  | nil => exact tin_pure _
  | cons a as ih =>
    rw [List.foldlM_cons]
    exact tin_bind (hf b a) fun b' => ih b'

/-! ## Handlers -/

theorem tin_tryCatch {α : Type} {x : M α} {h : Fail → M α} (hx : TIn s₀ F P F' P' x)
    (hh : ∀ e, TIn s₀ F P F' P' (h e)) : TIn s₀ F P F' P' (tryCatch x h) := by
  intro s f l a s' f' l' hs e
  rw [runAll_tryCatch] at e
  revert e
  rcases e₀ : runAll x s f l with ⟨⟨e₁ | e₁ | ⟨b, s₁⟩, f₁⟩, l₁⟩
  · intro e; cases e
  · intro e; exact hh e₁ s f₁ l₁ a s' f' l' hs e
  · intro e
    simp only [Prod.mk.injEq, Except.ok.injEq] at e
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := e
    exact hx s f l _ _ _ _ hs e₀

theorem tin_tryCatchThe {α : Type} {x : M α} {h : Fail → M α} (hx : TIn s₀ F P F' P' x)
    (hh : ∀ e, TIn s₀ F P F' P' (h e)) : TIn s₀ F P F' P' (tryCatchThe Fail x h) :=
  tin_tryCatch hx hh

theorem tin_onFail {α : Type} {x : M α} {c : M Unit} (hx : TIn s₀ F P F' P' x) : TIn s₀ F P F' P' (onFail x c) := by
  unfold onFail
  refine tin_tryCatch hx fun e => ?_
  intro s f l a s' f' l' hs h
  rw [runAll_bind] at h
  revert h
  rcases runAll c s f l with ⟨⟨e₁ | e₁ | ⟨u, s₁⟩, f₁⟩, l₁⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

theorem tin_catchStuck {α : Type} {x : M α} {h : Option Value → M α} (hx : TIn s₀ F P F' P' x)
    (hh : ∀ on, TIn s₀ F P F' P' (h on)) : TIn s₀ F P F' P' (catchStuck x h) := by
  unfold catchStuck
  refine tin_tryCatchThe hx fun e => ?_
  cases e with
  | stuck on => exact hh on
  | error m l => exact tin_throwThe _

theorem tin_locateErrors {α : Type} (l : Loc) {x : M α} (hx : TIn s₀ F P F' P' x) :
    TIn s₀ F P F' P' (locateErrors l x) := by
  unfold locateErrors
  refine tin_tryCatchThe hx fun e => ?_
  cases e with
  | stuck on => exact tin_throwThe _
  | error m at? => cases at? <;> exact tin_throwThe _

/-! ## The fuel and the log (below the state) -/

theorem tin_tick : TIn s₀ F P F P tick := by
  intro s ⟨n⟩ l a s' f' l' hs h
  rw [runAll_tick] at h
  cases n with
  | zero => cases h
  | succ k => cases h; exact hs

theorem tin_modifyThe_log (g : Array LogEntry → Array LogEntry) :
    TIn s₀ F P F P (modifyThe (Array LogEntry) g : M Unit) := by
  intro s f l a s' f' l' hs h
  cases h; exact hs

theorem tin_getThe_fuel : TIn s₀ F P F P (getThe Fuel : M Fuel) := by
  intro s f l a s' f' l' hs h
  cases h; exact hs

/-! ## Brackets that restore a flag: the role of what they run -/

theorem tin_withLive {α : Type} (b : Bool) {x : M α} (hx : TIn s₀ F P F' P' x) : TIn s₀ F P F' P' (withLive b x) := by
  unfold withLive
  refine tin_get_bind fun s _ => tin_bind (tin_modify fun s h => h.of_eqs rfl rfl)
    fun _ => tin_bind (tin_onFail hx) fun _ =>
    tin_bind (tin_modify fun s h => h.of_eqs rfl rfl) fun _ => tin_pure _

theorem tin_withErased {α : Type} {x : M α} (hx : TIn s₀ F P F' P' x) : TIn s₀ F P F' P' (withErased x) := by
  unfold withErased
  refine tin_bind (tin_modify fun s h => h.of_eqs rfl rfl) fun _ =>
    tin_bind (tin_onFail hx) fun _ =>
    tin_bind (tin_modify fun s h => h.of_eqs rfl rfl) fun _ => tin_pure _

theorem tin_withErasedIf {α : Type} (b : Bool) {x : M α} (hx : TIn s₀ F P F' P' x) :
    TIn s₀ F P F' P' (withErasedIf b x) := by
  unfold withErasedIf
  split
  · exact tin_withErased hx
  · exact hx

theorem tin_withRuntime {α : Type} {x : M α} (hx : TIn s₀ F P F' P' x) : TIn s₀ F P F' P' (withRuntime x) := by
  unfold withRuntime
  refine tin_get_bind fun _ _ => tin_get_bind fun _ _ =>
    tin_bind (tin_modify fun s h => h.of_eqs rfl rfl) fun _ =>
    tin_bind (tin_onFail hx) fun _ =>
    tin_bind (tin_modify fun s h => h.of_eqs rfl rfl) fun _ => tin_pure _

theorem tin_withCopying {α : Type} {x : M α} (hx : TIn s₀ F P F' P' x) : TIn s₀ F P F' P' (withCopying x) := by
  unfold withCopying
  refine tin_get_bind fun _ _ => tin_bind (tin_modify fun s h => h.of_eqs rfl rfl)
    fun _ => tin_bind (tin_onFail hx) fun _ =>
    tin_bind (tin_modify fun s h => h.of_eqs rfl rfl) fun _ => tin_pure _

/-! ## Private copies and worlds: the exit puts back the saved Ω and records -/

theorem tfrom_restoreKeep {saved : MState} (h : Anc s₀ F' P' saved) : TFrom s₀ F' P' (restoreKeep saved) := by
  intro s f l b s' f' l' e
  cases e; exact h.of_eqs rfl rfl
theorem tfrom_restoreNames {saved : MState} (h : Anc s₀ F' P' saved) : TFrom s₀ F' P' (restoreNames saved) := by
  intro s f l b s' f' l' e
  cases e; exact h.of_eqs rfl rfl
theorem tfrom_exitWorld {w : World} (h : Anc s₀ F' P' w.saved) : TFrom s₀ F' P' (exitWorld w) := by
  intro s f l b s' f' l' e
  cases e; exact h.of_eqs rfl rfl

theorem tin_restoreKeep {saved : MState} (h : Anc s₀ F' P' saved) : TIn s₀ F P F' P' (restoreKeep saved) :=
  (tfrom_restoreKeep h).tin
theorem tin_restoreNames {saved : MState} (h : Anc s₀ F' P' saved) : TIn s₀ F P F' P' (restoreNames saved) :=
  (tfrom_restoreNames h).tin
theorem tin_exitWorld {w : World} (h : Anc s₀ F' P' w.saved) : TIn s₀ F P F' P' (exitWorld w) :=
  (tfrom_exitWorld h).tin

/-- An arm in a world: whatever it does, its exit puts back the world's snapshot. -/
theorem tin_inWorld {α : Type} {w : World} (h : Anc s₀ F' P' w.saved) {x : M α} : TIn s₀ F P F' P' (inWorld w x) := by
  unfold inWorld
  exact tin_bind_from fun _ => tfrom_bind_tin (tfrom_exitWorld h) fun _ => tin_pure _

/-- `enterWorld` reads the state: its snapshot's anchor is recorded. -/
theorem tin_enterWorld_bind {α : Type} {k : World → M α}
    (hk : ∀ w, Anc s₀ F P w.saved → TIn s₀ F P F' P' (k w)) : TIn s₀ F P F' P' (enterWorld >>= k) := by
  intro s f l b s' f' l' hs h
  exact hk ⟨s⟩ hs s f l b s' f' l' hs h

/-- **A private copy is of the uniform role, whatever it runs.** -/
theorem tin_privately {α : Type} {x : M α} : TIn s₀ F P F P (privately x) := by
  have e : privately x = (do
      let saved ← get
      modify fun s => { s with privateDepth := s.privateDepth + 1 }
      let r ← onFail x (restoreKeep saved)
      restoreKeep saved
      pure r) := rfl
  rw [e]
  exact tin_get_bind fun saved hs => tin_bind (tin_modify fun s h => h.of_eqs rfl rfl)
    fun _ => tin_bind_from fun _ => tfrom_bind_tin (tfrom_restoreKeep hs) fun _ => tin_pure _

theorem tin_inStatement {α : Type} {x : M α} : TIn s₀ F P F P (inStatement x) := tin_privately

/-! ## Fresh names -/

theorem tin_freshLoan : TIn s₀ F P F P freshLoan := by
  intro s f l a s' f' l' hs h
  have e : runAll freshLoan s f l = ((.ok (.ok (s.nextLoan, { s with nextLoan := s.nextLoan + 1 })), f), l) := rfl
  rw [e] at h
  cases h
  exact hs.of_eqs rfl rfl

theorem tin_freshAbs (ty : Value) (d : DeclInfo) : TIn s₀ F P F P (freshAbs ty d) := by
  intro s f l a s' f' l' hs h
  have e : runAll (freshAbs ty d) s f l =
      ((.ok (.ok (s.nextAbs, { s with nextAbs := s.nextAbs + 1, absTy := s.absTy.push ty, absDecl := s.absDecl.push d })), f), l) := rfl
  rw [e] at h
  cases h
  exact hs.of_eqs rfl rfl

theorem tin_underCheck (fv : Value) : TIn s₀ F P F P (Ochr.underCheck fv) := by
  intro s f l a s' f' l' hs h
  have e : runAll (Ochr.underCheck fv) s f l = ((.ok (.ok (s.recStack.any (·.fn == fv), s)), f), l) := rfl
  rw [e] at h
  cases h
  exact hs

/-- A read of the state `cur`, any computation, then a write of `cur` back (`closeBlock`'s check at each arm's end). -/
theorem tin_get_restore {α β : Type} {x : MState → M α} {k : MState → PUnit → M β}
    (hk : ∀ s, Anc s₀ F P s → ∀ u, TIn s₀ F P F' P' (k s u)) :
    TIn s₀ F P F' P' (get >>= fun cur => x cur >>= fun _ => set cur >>= k cur) := by
  refine tin_get_bind fun cur hs => tin_bind_from fun _ => ?_
  intro s f l b s' f' l' e
  rw [runAll_bind] at e
  revert e
  rcases e₀ : runAll (set cur : M PUnit) s f l with ⟨⟨e₁ | e₁ | ⟨u, s₁⟩, f₁⟩, l₁⟩
  · intro e; cases e
  · intro e; cases e
  · intro e
    have : s₁ = cur := by cases e₀; rfl
    subst this
    exact hk s₁ hs u s₁ f₁ l₁ b s' f' l' hs e

/-- A bind whose computation returns a computation: what it returns has its role (`joinCont`'s continuation). -/
theorem tin_bind_ret {α β : Type} {x : M α} {k : α → M β} {Q : α → Prop} (hx : TIn s₀ F P F₁ P₁ x)
    (hr : RetK x Q) (hk : ∀ a, Q a → TIn s₀ F₁ P₁ F' P' (k a)) : TIn s₀ F P F' P' (x >>= k) := by
  intro s f l b s' f' l' hs h
  rw [runAll_bind] at h
  revert h
  rcases e : runAll x s f l with ⟨⟨e₁ | e₁ | ⟨a, s₁⟩, f₁⟩, l₁⟩
  · intro h; cases h
  · intro h; cases h
  · intro h
    exact hk a (hr.run s f l a s₁ f₁ l₁ e) s₁ f₁ l₁ b s' f' l' (hx s f l a s₁ f₁ l₁ hs e) h

end Ochr.Meaning.Steps.Machine
