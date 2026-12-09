import Ochr.Meaning.Steps.Machine.Temps.Quiet.Defs

/-!
# The quiet operations' fact: the closure lemmas (mc11; `Temps/Core.lean`'s, with `QAnc`/`QIn` for `Anc`/`TIn`)

Copied from `Temps/Core.lean` (its monad part) by `gen/rename.py`; the profile algebra is imported, not copied:
nothing here reads the relation beyond its reflexivity, so the lemmas are the temporaries' verbatim.
-/

namespace Ochr.Meaning.Steps.Machine.Quiet

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.DecideScope

theorem QAnc.of_eqs {s₀ s s' : MState} {F P : List Nat} (h : QAnc s₀ F P s) (e₁ : s'.env = s.env)
    (e₂ : s'.refs = s.refs) : QAnc s₀ F P s' := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨by rw [prof_of_env e₁, h₁], h₂, fun f i v hi hv => ?_, fun p hp => h₄ p (e₂ ▸ hp)⟩
  obtain ⟨v', h', hs⟩ := h₃ f i v hi hv
  exact ⟨v', by rw [tempAt_of_env e₁]; exact h', hs⟩

/-- The same Ω, other records that hold no loan. -/
theorem QAnc.of_eqs' {s₀ s s' : MState} {F P : List Nat} (h : QAnc s₀ F P s) (e₁ : s'.env = s.env) (hr : RefsLF s') :
    QAnc s₀ F P s' := by
  obtain ⟨h₁, h₂, h₃, -⟩ := h
  refine ⟨by rw [prof_of_env e₁, h₁], h₂, fun f i v hi hv => ?_, hr⟩
  obtain ⟨v', h', hs⟩ := h₃ f i v hi hv
  exact ⟨v', by rw [tempAt_of_env e₁]; exact h', hs⟩

theorem QAnc.clear {s₀ s s' : MState} {F P : List Nat} (h : QAnc s₀ F P s) (e₁ : s'.env = #[{}])
    (e₂ : s'.refs = s.refs) : QAnc s₀ [] [0] s' := by
  refine ⟨by simp [prof, e₁], ⟨by simp, fun f => by simp⟩, fun f i v hi _ => by simp at hi, fun p hp => h.2.2.2 p (e₂ ▸ hp)⟩

/-- One state's Ω and another's records. -/
theorem QAnc.of_env {s₀ a b s' : MState} {F P F₁ P₁ : List Nat} (h : QAnc s₀ F P a) (hb : QAnc s₀ F₁ P₁ b)
    (e₁ : s'.env = a.env) (e₂ : s'.refs = b.refs) : QAnc s₀ F P s' := by
  obtain ⟨h₁, h₂, h₃, -⟩ := h
  refine ⟨by rw [prof_of_env e₁, h₁], h₂, fun f i v hi hv => ?_, fun p hp => hb.2.2.2 p (e₂ ▸ hp)⟩
  obtain ⟨v', h', hs⟩ := h₃ f i v hi hv
  exact ⟨v', by rw [tempAt_of_env e₁]; exact h', hs⟩

/-! ## The monad -/

variable {s₀ : MState} {F P F' P' F₁ P₁ : List Nat}

/-- Every successful run of `x`, from ANY state, ends at the anchor `(s₀, F', P')` (a restore of a recorded state). -/
def QFrom (s₀ : MState) (F' P' : List Nat) {α : Type} (x : M α) : Prop :=
  ∀ s f l a s' f' l', runAll x s f l = ((.ok (.ok (a, s')), f'), l') → QAnc s₀ F' P' s'

theorem qin_bind {α β : Type} {x : M α} {k : α → M β} (hx : QIn s₀ F P F₁ P₁ x) (hk : ∀ a, QIn s₀ F₁ P₁ F' P' (k a)) :
    QIn s₀ F P F' P' (x >>= k) := by
  intro s f l b s' f' l' hs h
  rw [runAll_bind] at h
  revert h
  rcases e : runAll x s f l with ⟨⟨e₁ | e₁ | ⟨a, s₁⟩, f₁⟩, l₁⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; exact hk a s₁ f₁ l₁ b s' f' l' (hx s f l a s₁ f₁ l₁ hs e) h

/-- A bind whose continuation ends at the anchor from any state: what `x` does is not needed (a private copy's run
before its restore). -/
theorem qin_bind_from {α β : Type} {x : M α} {k : α → M β} (hk : ∀ a, QFrom s₀ F' P' (k a)) :
    QIn s₀ F P F' P' (x >>= k) := by
  intro s f l b s' f' l' _ h
  rw [runAll_bind] at h
  revert h
  rcases e : runAll x s f l with ⟨⟨e₁ | e₁ | ⟨a, s₁⟩, f₁⟩, l₁⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; exact hk a s₁ f₁ l₁ b s' f' l' h

theorem qfrom_bind {α β : Type} {x : M α} {k : α → M β} (hk : ∀ a, QFrom s₀ F' P' (k a)) : QFrom s₀ F' P' (x >>= k) := by
  intro s f l b s' f' l' h
  rw [runAll_bind] at h
  revert h
  rcases e : runAll x s f l with ⟨⟨e₁ | e₁ | ⟨a, s₁⟩, f₁⟩, l₁⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; exact hk a s₁ f₁ l₁ b s' f' l' h

theorem qfrom_bind_tin {α β : Type} {x : M α} {k : α → M β} (hx : QFrom s₀ F₁ P₁ x)
    (hk : ∀ a, QIn s₀ F₁ P₁ F' P' (k a)) : QFrom s₀ F' P' (x >>= k) := by
  intro s f l b s' f' l' h
  rw [runAll_bind] at h
  revert h
  rcases e : runAll x s f l with ⟨⟨e₁ | e₁ | ⟨a, s₁⟩, f₁⟩, l₁⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; exact hk a s₁ f₁ l₁ b s' f' l' (hx s f l a s₁ f₁ l₁ e) h

/-- The floor lies within the profile at the start (`QAnc`'s second clause), for the take's side conditions. -/
theorem QIn.of_ple {α : Type} {x : M α} (h : PLe F P → QIn s₀ F P F' P' x) : QIn s₀ F P F' P' x :=
  fun s f l a s' f' l' hs e => h hs.2.1 s f l a s' f' l' hs e

/-- A computation's exit anchor, equal to the one promised. -/
theorem QIn.post_eq {α : Type} {x : M α} {F₁ P₁ : List Nat} (h : QIn s₀ F P F₁ P₁ x) (hF : F₁ = F') (hP : P₁ = P') :
    QIn s₀ F P F' P' x := by subst hF hP; exact h

/-- A value, then a continuation: the continuation at the value (kept, not forgotten). -/
theorem qin_pure_bind {α β : Type} {a : α} {k : α → M β} (h : QIn s₀ F P F' P' (k a)) :
    QIn s₀ F P F' P' (pure a >>= k) := by rw [pure_bind]; exact h

/-- A choice between two values, then a continuation: the continuation at each (the value kept). -/
theorem qin_ite_pure_bind {α β : Type} {c : Prop} [Decidable c] {a b : α} {k : α → M β}
    (h : QIn s₀ F P F' P' (if c then k a else k b)) : QIn s₀ F P F' P' ((if c then pure a else pure b) >>= k) := by
  split <;> (rename_i hc; simp only [hc, if_true, if_false, pure_bind] at h ⊢; exact h)

theorem QAncEnv.of_anc {x : MState} (h : QAnc s₀ F P x) : QAncEnv s₀ F P x.env := fun _ ht => h.of_eqs' rfl ht

theorem QFrom.tin {α : Type} {x : M α} (h : QFrom s₀ F' P' x) : QIn s₀ F P F' P' x :=
  fun s f l a s' f' l' _ e => h s f l a s' f' l' e

/-- `pure` ends where it started: the promised anchor is the one reached (an equation of profiles). -/
theorem qin_pure_eq {α : Type} (a : α) (hF : F' = F) (hP : P' = P) : QIn s₀ F P F' P' (pure a : M α) := by
  subst hF hP
  intro s f l b s' f' l' hs h
  simp only [runAll, pure, StateT.pure, ExceptT.pure, ExceptT.mk] at h
  cases h; exact hs

theorem qin_pure {α : Type} (a : α) : QIn s₀ F P F P (pure a : M α) := qin_pure_eq a rfl rfl

theorem qin_throw {α : Type} (e : Fail) : QIn s₀ F P F' P' (throw e : M α) := by
  intro s f l b s' f' l' _ h; cases h
theorem qin_throwThe {α : Type} (e : Fail) : QIn s₀ F P F' P' (throwThe Fail e : M α) := by
  intro s f l b s' f' l' _ h; cases h
theorem qin_err {α : Type} (m : String) : QIn s₀ F P F' P' (err m : M α) := by
  intro s f l b s' f' l' _ h; cases h
theorem qin_exhausted {α : Type} (m : String) : QIn s₀ F P F' P' (exhausted m : M α) := by
  intro s f l b s' f' l' _ h; cases h
theorem qin_stuckNow {α : Type} : QIn s₀ F P F' P' (stuckNow : M α) := by
  intro s f l b s' f' l' _ h; cases h
theorem qin_stuckOn {α : Type} (v : Value) : QIn s₀ F P F' P' (stuckOn v : M α) := by
  intro s f l b s' f' l' _ h; cases h
theorem qin_err_bind {α β : Type} (m : String) (k : α → M β) : QIn s₀ F P F' P' (err m >>= k) := by
  intro s f l b s' f' l' _ h; cases h
theorem qin_exhausted_bind {α β : Type} (m : String) (k : α → M β) : QIn s₀ F P F' P' (exhausted m >>= k) := by
  intro s f l b s' f' l' _ h; cases h
theorem qin_throw_bind {α β : Type} (e : Fail) (k : α → M β) : QIn s₀ F P F' P' (throw e >>= k) := by
  intro s f l b s' f' l' _ h; cases h
theorem qin_stuckNow_bind {α β : Type} (k : α → M β) : QIn s₀ F P F' P' (stuckNow >>= k) := by
  intro s f l b s' f' l' _ h; cases h
theorem qin_stuckOn_bind {α β : Type} (v : Value) (k : α → M β) : QIn s₀ F P F' P' (stuckOn v >>= k) := by
  intro s f l b s' f' l' _ h; cases h
theorem qfrom_exhausted {α : Type} (m : String) : QFrom s₀ F' P' (exhausted m : M α) := by
  intro s f l b s' f' l' h; cases h
theorem qfrom_throw {α : Type} (e : Fail) : QFrom s₀ F' P' (throw e : M α) := by
  intro s f l b s' f' l' h; cases h

/-- A read of the state whose continuation ends by restoring it, whatever it runs between (`checkFix`). -/
theorem qin_get_bind_from {α : Type} {k : MState → M α} (hk : ∀ s, QAnc s₀ F P s → QFrom s₀ F P (k s)) :
    QIn s₀ F P F P (get >>= k) := fun s f l b s' f' l' hs h => hk s hs s f l b s' f' l' h

theorem qfrom_ite {α : Type} {c : Prop} [Decidable c] {x y : M α} (hx : QFrom s₀ F' P' x) (hy : QFrom s₀ F' P' y) :
    QFrom s₀ F' P' (if c then x else y) := by
  split <;> assumption

theorem qfrom_err {α : Type} (m : String) : QFrom s₀ F' P' (err m : M α) := by
  intro s f l b s' f' l' h; cases h

/-- **A read of the state records its anchor** (a restore of it later needs it). -/
theorem qin_get_bind {α : Type} {k : MState → M α} (hk : ∀ s, QAnc s₀ F P s → QIn s₀ F P F' P' (k s)) :
    QIn s₀ F P F' P' (get >>= k) := by
  intro s f l b s' f' l' hs h
  exact hk s hs s f l b s' f' l' hs h

theorem qin_get : QIn s₀ F P F P (get : M MState) := by
  intro s f l b s' f' l' hs h
  cases h; exact hs

theorem qin_modify {g : MState → MState} (hg : ∀ s, QAnc s₀ F P s → QAnc s₀ F' P' (g s)) :
    QIn s₀ F P F' P' (modify g : M Unit) := by
  intro s f l b s' f' l' hs h
  cases h; exact hg s hs

theorem qin_set {t : MState} (h : QAnc s₀ F' P' t) : QIn s₀ F P F' P' (set t : M Unit) := by
  intro s f l b s' f' l' _ h'
  cases h'; exact h

theorem qfrom_modify {g : MState → MState} (hg : ∀ s, QAnc s₀ F' P' (g s)) : QFrom s₀ F' P' (modify g : M Unit) := by
  intro s f l b s' f' l' h
  cases h; exact hg s

theorem qin_ite {α : Type} {c : Prop} [Decidable c] {x y : M α} (hx : QIn s₀ F P F' P' x) (hy : QIn s₀ F P F' P' y) :
    QIn s₀ F P F' P' (if c then x else y) := by
  split <;> assumption

theorem qin_dite {α : Type} {c : Prop} [Decidable c] {x : c → M α} {y : ¬ c → M α}
    (hx : ∀ h, QIn s₀ F P F' P' (x h)) (hy : ∀ h, QIn s₀ F P F' P' (y h)) :
    QIn s₀ F P F' P' (if h : c then x h else y h) := by
  split
  · exact hx _
  · exact hy _

theorem qin_map {α β : Type} (g : α → β) {x : M α} (hx : QIn s₀ F P F' P' x) : QIn s₀ F P F' P' (g <$> x) := by
  rw [map_eq_pure_bind]
  exact qin_bind hx fun a => qin_pure _

theorem qin_discard {α : Type} {x : M α} (hx : QIn s₀ F P F' P' x) : QIn s₀ F P F' P' (discard x) := by
  show QIn s₀ F P F' P' (Functor.mapConst PUnit.unit x)
  rw [LawfulFunctor.map_const]
  exact qin_map _ hx

/-- A computation that keeps the state keeps the anchor. -/
theorem qin_of_keep {α : Type} {x : M α} (h : Slice.Keep x) : QIn s₀ F P F P x := by
  intro s f l b s' f' l' hs e
  rw [h s f l b s' f' l' e]; exact hs

/-! ## Loops (a body of the uniform role) -/

theorem qin_forIn_list {α β : Type} (xs : List α) (b : β) {body : α → β → M (ForInStep β)}
    (hb : ∀ a b, QIn s₀ F P F P (body a b)) : QIn s₀ F P F P (forIn xs b body) := by
  induction xs generalizing b with
  | nil => exact qin_pure b
  | cons a as ih =>
    rw [List.forIn_cons]
    exact qin_bind (hb a b) fun r => by cases r with
      | done b' => exact qin_pure b'
      | yield b' => exact ih b'

theorem qin_forIn_list_mem {α β : Type} (xs : List α) (b : β) {body : α → β → M (ForInStep β)}
    (hb : ∀ a ∈ xs, ∀ b, QIn s₀ F P F P (body a b)) : QIn s₀ F P F P (forIn xs b body) := by
  induction xs generalizing b with
  | nil => exact qin_pure b
  | cons a as ih =>
    rw [List.forIn_cons]
    exact qin_bind (hb a (List.mem_cons_self ..) b) fun r => by cases r with
      | done b' => exact qin_pure b'
      | yield b' => exact ih b' (fun a h => hb a (List.mem_cons_of_mem _ h))

theorem qin_mapM_list_mem {α β : Type} (xs : List α) {f : α → M β} (hf : ∀ a ∈ xs, QIn s₀ F P F P (f a)) :
    QIn s₀ F P F P (xs.mapM f) := by
  induction xs with
  | nil => exact qin_pure []
  | cons a as ih =>
    rw [List.mapM_cons]
    exact qin_bind (hf a (List.mem_cons_self ..)) fun b =>
      qin_bind (ih fun a h => hf a (List.mem_cons_of_mem _ h)) fun bs => qin_pure _

theorem qin_mapM_option {α β : Type} (o : Option α) {f : α → M β} (hf : ∀ a, QIn s₀ F P F P (f a)) :
    QIn s₀ F P F P (o.mapM f) := by
  cases o with
  | none => exact qin_pure _
  | some a => exact qin_bind (hf a) fun _ => qin_pure _

theorem qin_forIn_array {α β : Type} (xs : Array α) (b : β) {body : α → β → M (ForInStep β)}
    (hb : ∀ a b, QIn s₀ F P F P (body a b)) : QIn s₀ F P F P (forIn xs b body) := by
  rw [← Array.forIn_toList]
  exact qin_forIn_list _ _ hb

theorem qin_forIn_range {β : Type} (r : Std.Legacy.Range) (b : β) {body : Nat → β → M (ForInStep β)}
    (hb : ∀ a b, QIn s₀ F P F P (body a b)) : QIn s₀ F P F P (forIn r b body) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact qin_forIn_list _ _ hb

theorem qin_mapM_list {α β : Type} (xs : List α) {f : α → M β} (hf : ∀ a, QIn s₀ F P F P (f a)) :
    QIn s₀ F P F P (xs.mapM f) := qin_mapM_list_mem xs fun a _ => hf a

theorem qin_mapM_array {α β : Type} (xs : Array α) {f : α → M β} (hf : ∀ a, QIn s₀ F P F P (f a)) :
    QIn s₀ F P F P (xs.mapM f) := by
  rw [Array.mapM_eq_mapM_toList]
  exact qin_map _ (qin_mapM_list _ hf)

theorem qin_anyM_list {α : Type} (xs : List α) {f : α → M Bool} (hf : ∀ a, QIn s₀ F P F P (f a)) :
    QIn s₀ F P F P (xs.anyM f) := by
  induction xs with
  | nil => exact qin_pure _
  | cons a as ih =>
    unfold List.anyM
    exact qin_bind (hf a) fun b => by cases b <;> first | exact ih | exact qin_pure _

theorem qin_allM_list {α : Type} (xs : List α) {f : α → M Bool} (hf : ∀ a, QIn s₀ F P F P (f a)) :
    QIn s₀ F P F P (xs.allM f) := by
  induction xs with
  | nil => exact qin_pure _
  | cons a as ih =>
    unfold List.allM
    exact qin_bind (hf a) fun b => by cases b <;> first | exact ih | exact qin_pure _

theorem qin_foldlM_list {α β : Type} (xs : List α) (b : β) {f : β → α → M β}
    (hf : ∀ b a, QIn s₀ F P F P (f b a)) : QIn s₀ F P F P (xs.foldlM f b) := by
  induction xs generalizing b with
  | nil => exact qin_pure _
  | cons a as ih =>
    rw [List.foldlM_cons]
    exact qin_bind (hf b a) fun b' => ih b'

/-! ## Handlers -/

theorem qin_tryCatch {α : Type} {x : M α} {h : Fail → M α} (hx : QIn s₀ F P F' P' x)
    (hh : ∀ e, QIn s₀ F P F' P' (h e)) : QIn s₀ F P F' P' (tryCatch x h) := by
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

theorem qin_tryCatchThe {α : Type} {x : M α} {h : Fail → M α} (hx : QIn s₀ F P F' P' x)
    (hh : ∀ e, QIn s₀ F P F' P' (h e)) : QIn s₀ F P F' P' (tryCatchThe Fail x h) :=
  qin_tryCatch hx hh

theorem qin_onFail {α : Type} {x : M α} {c : M Unit} (hx : QIn s₀ F P F' P' x) : QIn s₀ F P F' P' (onFail x c) := by
  unfold onFail
  refine qin_tryCatch hx fun e => ?_
  intro s f l a s' f' l' hs h
  rw [runAll_bind] at h
  revert h
  rcases runAll c s f l with ⟨⟨e₁ | e₁ | ⟨u, s₁⟩, f₁⟩, l₁⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

theorem qin_catchStuck {α : Type} {x : M α} {h : Option Value → M α} (hx : QIn s₀ F P F' P' x)
    (hh : ∀ on, QIn s₀ F P F' P' (h on)) : QIn s₀ F P F' P' (catchStuck x h) := by
  unfold catchStuck
  refine qin_tryCatchThe hx fun e => ?_
  cases e with
  | stuck on => exact hh on
  | error m l => exact qin_throwThe _

theorem qin_locateErrors {α : Type} (l : Loc) {x : M α} (hx : QIn s₀ F P F' P' x) :
    QIn s₀ F P F' P' (locateErrors l x) := by
  unfold locateErrors
  refine qin_tryCatchThe hx fun e => ?_
  cases e with
  | stuck on => exact qin_throwThe _
  | error m at? => cases at? <;> exact qin_throwThe _

/-! ## The fuel and the log (below the state) -/

theorem qin_tick : QIn s₀ F P F P tick := by
  intro s ⟨n⟩ l a s' f' l' hs h
  rw [runAll_tick] at h
  cases n with
  | zero => cases h
  | succ k => cases h; exact hs

theorem qin_modifyThe_log (g : Array LogEntry → Array LogEntry) :
    QIn s₀ F P F P (modifyThe (Array LogEntry) g : M Unit) := by
  intro s f l a s' f' l' hs h
  cases h; exact hs

theorem qin_getThe_fuel : QIn s₀ F P F P (getThe Fuel : M Fuel) := by
  intro s f l a s' f' l' hs h
  cases h; exact hs

/-! ## Brackets that restore a flag: the role of what they run -/

theorem qin_withLive {α : Type} (b : Bool) {x : M α} (hx : QIn s₀ F P F' P' x) : QIn s₀ F P F' P' (withLive b x) := by
  unfold withLive
  refine qin_get_bind fun s _ => qin_bind (qin_modify fun s h => h.of_eqs rfl rfl)
    fun _ => qin_bind (qin_onFail hx) fun _ =>
    qin_bind (qin_modify fun s h => h.of_eqs rfl rfl) fun _ => qin_pure _

theorem qin_withErased {α : Type} {x : M α} (hx : QIn s₀ F P F' P' x) : QIn s₀ F P F' P' (withErased x) := by
  unfold withErased
  refine qin_bind (qin_modify fun s h => h.of_eqs rfl rfl) fun _ =>
    qin_bind (qin_onFail hx) fun _ =>
    qin_bind (qin_modify fun s h => h.of_eqs rfl rfl) fun _ => qin_pure _

theorem qin_withErasedIf {α : Type} (b : Bool) {x : M α} (hx : QIn s₀ F P F' P' x) :
    QIn s₀ F P F' P' (withErasedIf b x) := by
  unfold withErasedIf
  split
  · exact qin_withErased hx
  · exact hx

theorem qin_withRuntime {α : Type} {x : M α} (hx : QIn s₀ F P F' P' x) : QIn s₀ F P F' P' (withRuntime x) := by
  unfold withRuntime
  refine qin_get_bind fun _ _ => qin_get_bind fun _ _ =>
    qin_bind (qin_modify fun s h => h.of_eqs rfl rfl) fun _ =>
    qin_bind (qin_onFail hx) fun _ =>
    qin_bind (qin_modify fun s h => h.of_eqs rfl rfl) fun _ => qin_pure _

theorem qin_withCopying {α : Type} {x : M α} (hx : QIn s₀ F P F' P' x) : QIn s₀ F P F' P' (withCopying x) := by
  unfold withCopying
  refine qin_get_bind fun _ _ => qin_bind (qin_modify fun s h => h.of_eqs rfl rfl)
    fun _ => qin_bind (qin_onFail hx) fun _ =>
    qin_bind (qin_modify fun s h => h.of_eqs rfl rfl) fun _ => qin_pure _

/-! ## Private copies and worlds: the exit puts back the saved Ω and records -/

theorem qfrom_restoreKeep {saved : MState} (h : QAnc s₀ F' P' saved) : QFrom s₀ F' P' (restoreKeep saved) := by
  intro s f l b s' f' l' e
  cases e; exact h.of_eqs rfl rfl
theorem qfrom_restoreNames {saved : MState} (h : QAnc s₀ F' P' saved) : QFrom s₀ F' P' (restoreNames saved) := by
  intro s f l b s' f' l' e
  cases e; exact h.of_eqs rfl rfl
theorem qfrom_exitWorld {w : World} (h : QAnc s₀ F' P' w.saved) : QFrom s₀ F' P' (exitWorld w) := by
  intro s f l b s' f' l' e
  cases e; exact h.of_eqs rfl rfl

theorem qin_restoreKeep {saved : MState} (h : QAnc s₀ F' P' saved) : QIn s₀ F P F' P' (restoreKeep saved) :=
  (qfrom_restoreKeep h).tin
theorem qin_restoreNames {saved : MState} (h : QAnc s₀ F' P' saved) : QIn s₀ F P F' P' (restoreNames saved) :=
  (qfrom_restoreNames h).tin
theorem qin_exitWorld {w : World} (h : QAnc s₀ F' P' w.saved) : QIn s₀ F P F' P' (exitWorld w) :=
  (qfrom_exitWorld h).tin

/-- An arm in a world: whatever it does, its exit puts back the world's snapshot. -/
theorem qin_inWorld {α : Type} {w : World} (h : QAnc s₀ F' P' w.saved) {x : M α} : QIn s₀ F P F' P' (inWorld w x) := by
  unfold inWorld
  exact qin_bind_from fun _ => qfrom_bind_tin (qfrom_exitWorld h) fun _ => qin_pure _

/-- `enterWorld` reads the state: its snapshot's anchor is recorded. -/
theorem qin_enterWorld_bind {α : Type} {k : World → M α}
    (hk : ∀ w, QAnc s₀ F P w.saved → QIn s₀ F P F' P' (k w)) : QIn s₀ F P F' P' (enterWorld >>= k) := by
  intro s f l b s' f' l' hs h
  exact hk ⟨s⟩ hs s f l b s' f' l' hs h

/-- **A private copy is of the uniform role, whatever it runs.** -/
theorem qin_privately {α : Type} {x : M α} : QIn s₀ F P F P (privately x) := by
  have e : privately x = (do
      let saved ← get
      modify fun s => { s with privateDepth := s.privateDepth + 1 }
      let r ← onFail x (restoreKeep saved)
      restoreKeep saved
      pure r) := rfl
  rw [e]
  exact qin_get_bind fun saved hs => qin_bind (qin_modify fun s h => h.of_eqs rfl rfl)
    fun _ => qin_bind_from fun _ => qfrom_bind_tin (qfrom_restoreKeep hs) fun _ => qin_pure _

theorem qin_inStatement {α : Type} {x : M α} : QIn s₀ F P F P (inStatement x) := qin_privately

/-! ## Fresh names -/

theorem qin_freshLoan : QIn s₀ F P F P freshLoan := by
  intro s f l a s' f' l' hs h
  have e : runAll freshLoan s f l = ((.ok (.ok (s.nextLoan, { s with nextLoan := s.nextLoan + 1 })), f), l) := rfl
  rw [e] at h
  cases h
  exact hs.of_eqs rfl rfl

theorem qin_freshAbs (ty : Value) (d : DeclInfo) : QIn s₀ F P F P (freshAbs ty d) := by
  intro s f l a s' f' l' hs h
  have e : runAll (freshAbs ty d) s f l =
      ((.ok (.ok (s.nextAbs, { s with nextAbs := s.nextAbs + 1, absTy := s.absTy.push ty, absDecl := s.absDecl.push d })), f), l) := rfl
  rw [e] at h
  cases h
  exact hs.of_eqs rfl rfl

theorem qin_underCheck (fv : Value) : QIn s₀ F P F P (Ochr.underCheck fv) := by
  intro s f l a s' f' l' hs h
  have e : runAll (Ochr.underCheck fv) s f l = ((.ok (.ok (s.recStack.any (·.fn == fv), s)), f), l) := rfl
  rw [e] at h
  cases h
  exact hs

/-- A read of the state `cur`, any computation, then a write of `cur` back (`closeBlock`'s check at each arm's end). -/
theorem qin_get_restore {α β : Type} {x : MState → M α} {k : MState → PUnit → M β}
    (hk : ∀ s, QAnc s₀ F P s → ∀ u, QIn s₀ F P F' P' (k s u)) :
    QIn s₀ F P F' P' (get >>= fun cur => x cur >>= fun _ => set cur >>= k cur) := by
  refine qin_get_bind fun cur hs => qin_bind_from fun _ => ?_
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
theorem qin_bind_ret {α β : Type} {x : M α} {k : α → M β} {Q : α → Prop} (hx : QIn s₀ F P F₁ P₁ x)
    (hr : RetK x Q) (hk : ∀ a, Q a → QIn s₀ F₁ P₁ F' P' (k a)) : QIn s₀ F P F' P' (x >>= k) := by
  intro s f l b s' f' l' hs h
  rw [runAll_bind] at h
  revert h
  rcases e : runAll x s f l with ⟨⟨e₁ | e₁ | ⟨a, s₁⟩, f₁⟩, l₁⟩
  · intro h; cases h
  · intro h; cases h
  · intro h
    exact hk a (hr.run s f l a s₁ f₁ l₁ e) s₁ f₁ l₁ b s' f' l' (hx s f l a s₁ f₁ l₁ hs e) h

end Ochr.Meaning.Steps.Machine.Quiet
