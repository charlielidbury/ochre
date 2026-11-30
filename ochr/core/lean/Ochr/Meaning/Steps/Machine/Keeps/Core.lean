import Ochr.Meaning.Steps.Machine.Comb

/-!
# Every checker function keeps the tables' shape: the definitions and the closure lemmas (lead53, docs/31 D308)

`TabOk st` is `Master.TabInv` (docs/31 D306, the orchestrator's ruling): the counter of unknowns is the number of their
types and of their frozen readings, and an unknown read as a sort has that sort as its type. It reads no value.

The property proved of every function of the machine's block, `KeepsIn A x`, is relative to an ANCHOR `A`, a state read
earlier in the same run (as `GrowsIn` is relative to the tables): from a state that grew from `A` and meets `TabOk`,
every successful run ends in such a state (`OnAnchor A`). The anchor is what a private copy's exit needs: `restoreKeep
saved` keeps the copy's counter and readings, the saved types of the OLD unknowns and the copy's types of the new ones,
so the shape after it needs the shape at `saved` and that the current state grew from `saved` (`tabOk_merge`). A read of
the state (`get`) re-anchors the rest of the run at the state read (`keepsIn_get_bind`); a restore of an earlier state
`saved` needs `TablesGrow saved A` at the current anchor, a chain of the anchors' growth.

Nothing here mentions the model.
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.DecideScope Ochr.Meaning.Steps

/-- **The tables' shape** (`Master.TabInv`, docs/31 D306). -/
def TabOk (st : MState) : Prop :=
  CounterAligned st ∧ st.absDecl.size = st.nextAbs ∧ ReadingsSorted st

/-- `s` grew from the anchor `A` and has the tables' shape. -/
def OnAnchor (A s : MState) : Prop := TablesGrow A s ∧ TabOk s

/-- **Every successful run of `x` from a state that grew from `A` and has the tables' shape ends in one.** -/
def KeepsIn (A : MState) {α : Type} (x : M α) : Prop :=
  ∀ s f l a s' f' l', OnAnchor A s → runAll x s f l = ((.ok (.ok (a, s')), f'), l') → OnAnchor A s'

/-- Every value a successful run of `x` returns satisfies `P` (from any state). -/
structure RetK {α : Type} (x : M α) (P : α → Prop) : Prop where
  run : ∀ s f l a s' f' l', runAll x s f l = ((.ok (.ok (a, s')), f'), l') → P a

theorem TabOk.of_eqs {s s' : MState} (h : TabOk s) (e₁ : s'.absTy = s.absTy) (e₂ : s'.absDecl = s.absDecl)
    (e₃ : s'.nextAbs = s.nextAbs) : TabOk s' := by
  unfold TabOk CounterAligned ReadingsSorted at *; rw [e₁, e₂, e₃]; exact h

theorem _root_.Ochr.Meaning.Steps.TablesGrow.of_eqs {A s s' : MState} (h : TablesGrow A s) (e₁ : s'.globals = s.globals) (e₂ : s'.inds = s.inds)
    (e₃ : s'.absDecl = s.absDecl) (e₄ : s'.nextAbs = s.nextAbs) (e₅ : s'.nextLoan = s.nextLoan) : TablesGrow A s' :=
  h.trans ⟨e₁, e₂, e₃ ▸ Nat.le_refl _, fun _ _ => by rw [e₃], e₄ ▸ Nat.le_refl _, e₅ ▸ Nat.le_refl _⟩

/-- A write that keeps the tables keeps `OnAnchor`. -/
theorem OnAnchor.of_eqs {A s s' : MState} (h : OnAnchor A s) (e₁ : s'.globals = s.globals) (e₂ : s'.inds = s.inds)
    (e₃ : s'.absDecl = s.absDecl) (e₄ : s'.nextAbs = s.nextAbs) (e₅ : s'.nextLoan = s.nextLoan)
    (e₆ : s'.absTy = s.absTy) : OnAnchor A s' :=
  ⟨h.1.of_eqs e₁ e₂ e₃ e₄ e₅, h.2.of_eqs e₆ e₃ e₄⟩

theorem OnAnchor.refl {s : MState} (h : TabOk s) : OnAnchor s s := ⟨TablesGrow.refl s, h⟩

variable {A : MState}

theorem keepsIn_bind {α β : Type} {x : M α} {k : α → M β} (hx : KeepsIn A x) (hk : ∀ a, KeepsIn A (k a)) :
    KeepsIn A (x >>= k) := by
  intro s f l b s' f' l' hs h
  rw [runAll_bind] at h
  revert h
  rcases e : runAll x s f l with ⟨⟨e₁ | e₁ | ⟨a, s₁⟩, f₁⟩, l₁⟩
  · intro h; cases h
  · intro h; cases h
  · intro h
    exact hk a s₁ f₁ l₁ b s' f' l' (hx s f l a s₁ f₁ l₁ hs e) h

theorem keepsIn_pure {α : Type} (a : α) : KeepsIn A (pure a : M α) := by
  intro s f l b s' f' l' hs h
  simp only [runAll, pure, StateT.pure, ExceptT.pure, ExceptT.mk] at h
  cases h; exact hs

theorem keepsIn_throw {α : Type} (e : Fail) : KeepsIn A (throw e : M α) := by
  intro s f l b s' f' l' _ h; cases h

theorem keepsIn_throwThe {α : Type} (e : Fail) : KeepsIn A (throwThe Fail e : M α) := by
  intro s f l b s' f' l' _ h; cases h

theorem keepsIn_err {α : Type} (m : String) : KeepsIn A (err m : M α) := by
  intro s f l b s' f' l' _ h; cases h

theorem keepsIn_exhausted {α : Type} (m : String) : KeepsIn A (exhausted m : M α) := by
  intro s f l b s' f' l' _ h; cases h

theorem keepsIn_stuckNow {α : Type} : KeepsIn A (stuckNow : M α) := by
  intro s f l b s' f' l' _ h; cases h

theorem keepsIn_stuckOn {α : Type} (v : Value) : KeepsIn A (stuckOn v : M α) := by
  intro s f l b s' f' l' _ h; cases h

/-- **A read of the state re-anchors the rest of the run at the state read.** -/
theorem keepsIn_get_bind {α : Type} {k : MState → M α} (hk : ∀ s, OnAnchor A s → KeepsIn s (k s)) :
    KeepsIn A (get >>= k) := by
  intro s f l b s' f' l' hs h
  have h' := hk s hs s f l b s' f' l' (OnAnchor.refl hs.2) h
  exact ⟨hs.1.trans h'.1, h'.2⟩

theorem keepsIn_get : KeepsIn A (get : M MState) := by
  intro s f l b s' f' l' hs h
  cases h; exact hs

theorem keepsIn_modify {g : MState → MState} (hg : ∀ s, OnAnchor A s → OnAnchor A (g s)) :
    KeepsIn A (modify g : M Unit) := by
  intro s f l b s' f' l' hs h
  cases h; exact hg s hs

theorem keepsIn_set {s₀ : MState} (h : OnAnchor A s₀) : KeepsIn A (set s₀ : M Unit) := by
  intro s f l b s' f' l' _ h'
  cases h'; exact h

theorem keepsIn_ite {α : Type} {c : Prop} [Decidable c] {x y : M α} (hx : KeepsIn A x) (hy : KeepsIn A y) :
    KeepsIn A (if c then x else y) := by
  split <;> assumption

theorem keepsIn_dite {α : Type} {c : Prop} [Decidable c] {x : c → M α} {y : ¬ c → M α}
    (hx : ∀ h, KeepsIn A (x h)) (hy : ∀ h, KeepsIn A (y h)) : KeepsIn A (if h : c then x h else y h) := by
  split
  · exact hx _
  · exact hy _

theorem keepsIn_map {α β : Type} (g : α → β) {x : M α} (hx : KeepsIn A x) : KeepsIn A (g <$> x) := by
  rw [map_eq_pure_bind]
  exact keepsIn_bind hx fun a => keepsIn_pure _

theorem keepsIn_discard {α : Type} {x : M α} (hx : KeepsIn A x) : KeepsIn A (discard x) := by
  show KeepsIn A (Functor.mapConst PUnit.unit x)
  rw [LawfulFunctor.map_const]
  exact keepsIn_map _ hx

/-- A computation that keeps the state keeps the tables. -/
theorem keepsIn_of_keep {α : Type} {x : M α} (h : Slice.Keep x) : KeepsIn A x := by
  intro s f l b s' f' l' hs e
  rw [h s f l b s' f' l' e]; exact hs


/-! ## Loops -/

theorem keepsIn_forIn_list {α β : Type} (xs : List α) (b : β) {body : α → β → M (ForInStep β)}
    (hb : ∀ a b, KeepsIn A (body a b)) : KeepsIn A (forIn xs b body) := by
  induction xs generalizing b with
  | nil => exact keepsIn_pure b
  | cons a as ih =>
    rw [List.forIn_cons]
    exact keepsIn_bind (hb a b) fun r => by cases r with
      | done b' => exact keepsIn_pure b'
      | yield b' => exact ih b'

/-- A loop over a list, its body run only at the list's elements. -/
theorem keepsIn_forIn_list_mem {α β : Type} (xs : List α) (b : β) {body : α → β → M (ForInStep β)}
    (hb : ∀ a ∈ xs, ∀ b, KeepsIn A (body a b)) : KeepsIn A (forIn xs b body) := by
  induction xs generalizing b with
  | nil => exact keepsIn_pure b
  | cons a as ih =>
    rw [List.forIn_cons]
    exact keepsIn_bind (hb a (List.mem_cons_self ..) b) fun r => by cases r with
      | done b' => exact keepsIn_pure b'
      | yield b' => exact ih b' (fun a h => hb a (List.mem_cons_of_mem _ h))

theorem keepsIn_mapM_list_mem {α β : Type} (xs : List α) {f : α → M β} (hf : ∀ a ∈ xs, KeepsIn A (f a)) :
    KeepsIn A (xs.mapM f) := by
  induction xs with
  | nil => exact keepsIn_pure []
  | cons a as ih =>
    rw [List.mapM_cons]
    exact keepsIn_bind (hf a (List.mem_cons_self ..)) fun b =>
      keepsIn_bind (ih fun a h => hf a (List.mem_cons_of_mem _ h)) fun bs => keepsIn_pure _

theorem keepsIn_mapM_option {α β : Type} (o : Option α) {f : α → M β} (hf : ∀ a, KeepsIn A (f a)) :
    KeepsIn A (o.mapM f) := by
  cases o with
  | none => exact keepsIn_pure _
  | some a => exact keepsIn_bind (hf a) fun _ => keepsIn_pure _

theorem keepsIn_forIn_array {α β : Type} (xs : Array α) (b : β) {body : α → β → M (ForInStep β)}
    (hb : ∀ a b, KeepsIn A (body a b)) : KeepsIn A (forIn xs b body) := by
  rw [← Array.forIn_toList]
  exact keepsIn_forIn_list _ _ hb

theorem keepsIn_forIn_range {β : Type} (r : Std.Legacy.Range) (b : β) {body : Nat → β → M (ForInStep β)}
    (hb : ∀ a b, KeepsIn A (body a b)) : KeepsIn A (forIn r b body) := by
  rw [Std.Legacy.Range.forIn_eq_forIn_range']
  exact keepsIn_forIn_list _ _ hb

theorem keepsIn_mapM_list {α β : Type} (xs : List α) {f : α → M β} (hf : ∀ a, KeepsIn A (f a)) :
    KeepsIn A (xs.mapM f) := by
  induction xs with
  | nil => exact keepsIn_pure []
  | cons a as ih =>
    rw [List.mapM_cons]
    exact keepsIn_bind (hf a) fun b => keepsIn_bind ih fun bs => keepsIn_pure _

theorem keepsIn_mapM_array {α β : Type} (xs : Array α) {f : α → M β} (hf : ∀ a, KeepsIn A (f a)) :
    KeepsIn A (xs.mapM f) := by
  rw [Array.mapM_eq_mapM_toList]
  exact keepsIn_map _ (keepsIn_mapM_list _ hf)

theorem keepsIn_anyM_list {α : Type} (xs : List α) {f : α → M Bool} (hf : ∀ a, KeepsIn A (f a)) :
    KeepsIn A (xs.anyM f) := by
  induction xs with
  | nil => exact keepsIn_pure _
  | cons a as ih =>
    unfold List.anyM
    exact keepsIn_bind (hf a) fun b => by cases b <;> first | exact ih | exact keepsIn_pure _

theorem keepsIn_allM_list {α : Type} (xs : List α) {f : α → M Bool} (hf : ∀ a, KeepsIn A (f a)) :
    KeepsIn A (xs.allM f) := by
  induction xs with
  | nil => exact keepsIn_pure _
  | cons a as ih =>
    unfold List.allM
    exact keepsIn_bind (hf a) fun b => by cases b <;> first | exact ih | exact keepsIn_pure _

theorem keepsIn_foldlM_list {α β : Type} (xs : List α) (b : β) {f : β → α → M β}
    (hf : ∀ b a, KeepsIn A (f b a)) : KeepsIn A (xs.foldlM f b) := by
  induction xs generalizing b with
  | nil => exact keepsIn_pure _
  | cons a as ih =>
    rw [List.foldlM_cons]
    exact keepsIn_bind (hf b a) fun b' => ih b'

/-! ## Handlers -/

theorem keepsIn_tryCatch {α : Type} {x : M α} {h : Fail → M α} (hx : KeepsIn A x) (hh : ∀ e, KeepsIn A (h e)) :
    KeepsIn A (tryCatch x h) := by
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

theorem keepsIn_tryCatchThe {α : Type} {x : M α} {h : Fail → M α} (hx : KeepsIn A x) (hh : ∀ e, KeepsIn A (h e)) :
    KeepsIn A (tryCatchThe Fail x h) :=
  keepsIn_tryCatch hx hh

theorem keepsIn_onFail {α : Type} {x : M α} {c : M Unit} (hx : KeepsIn A x) : KeepsIn A (onFail x c) := by
  unfold onFail
  refine keepsIn_tryCatch hx fun e => ?_
  intro s f l a s' f' l' hs h
  rw [runAll_bind] at h
  revert h
  rcases runAll c s f l with ⟨⟨e₁ | e₁ | ⟨u, s₁⟩, f₁⟩, l₁⟩
  · intro h; cases h
  · intro h; cases h
  · intro h; cases h

theorem keepsIn_catchStuck {α : Type} {x : M α} {h : Option Value → M α} (hx : KeepsIn A x)
    (hh : ∀ on, KeepsIn A (h on)) : KeepsIn A (catchStuck x h) := by
  unfold catchStuck
  refine keepsIn_tryCatchThe hx fun e => ?_
  cases e with
  | stuck on => exact hh on
  | error m l => exact keepsIn_throwThe _

theorem keepsIn_locateErrors {α : Type} (l : Loc) {x : M α} (hx : KeepsIn A x) : KeepsIn A (locateErrors l x) := by
  unfold locateErrors
  refine keepsIn_tryCatchThe hx fun e => ?_
  cases e with
  | stuck on => exact keepsIn_throwThe _
  | error m at? => cases at? <;> exact keepsIn_throwThe _

/-! ## The fuel and the log (below the state) -/

theorem keepsIn_tick : KeepsIn A tick := by
  intro s ⟨n⟩ l a s' f' l' hs h
  rw [runAll_tick] at h
  cases n with
  | zero => cases h
  | succ k => cases h; exact hs

theorem keepsIn_modifyThe_log (g : Array LogEntry → Array LogEntry) :
    KeepsIn A (modifyThe (Array LogEntry) g : M Unit) := by
  intro s f l a s' f' l' hs h
  cases h; exact hs

theorem keepsIn_getThe_fuel : KeepsIn A (getThe Fuel : M Fuel) := by
  intro s f l a s' f' l' hs h
  cases h; exact hs


/-! ## Brackets that restore a flag -/

theorem keepsIn_withLive {α : Type} (b : Bool) {x : M α} (hx : ∀ A, KeepsIn A x) : KeepsIn A (withLive b x) := by
  unfold withLive
  refine keepsIn_get_bind fun s _ => keepsIn_bind (keepsIn_modify fun s h => h.of_eqs rfl rfl rfl rfl rfl rfl)
    fun _ => keepsIn_bind (keepsIn_onFail (hx _)) fun _ =>
    keepsIn_bind (keepsIn_modify fun s h => h.of_eqs rfl rfl rfl rfl rfl rfl) fun _ => keepsIn_pure _

theorem keepsIn_withErased {α : Type} {x : M α} (hx : ∀ A, KeepsIn A x) : KeepsIn A (withErased x) := by
  unfold withErased
  refine keepsIn_bind (keepsIn_modify fun s h => h.of_eqs rfl rfl rfl rfl rfl rfl) fun _ =>
    keepsIn_bind (keepsIn_onFail (hx _)) fun _ =>
    keepsIn_bind (keepsIn_modify fun s h => h.of_eqs rfl rfl rfl rfl rfl rfl) fun _ => keepsIn_pure _

theorem keepsIn_withErasedIf {α : Type} (b : Bool) {x : M α} (hx : ∀ A, KeepsIn A x) :
    KeepsIn A (withErasedIf b x) := by
  unfold withErasedIf
  split
  · exact keepsIn_withErased hx
  · exact hx _

theorem keepsIn_withRuntime {α : Type} {x : M α} (hx : ∀ A, KeepsIn A x) : KeepsIn A (withRuntime x) := by
  unfold withRuntime
  refine keepsIn_get_bind fun _ _ => keepsIn_get_bind fun _ _ =>
    keepsIn_bind (keepsIn_modify fun s h => h.of_eqs rfl rfl rfl rfl rfl rfl) fun _ =>
    keepsIn_bind (keepsIn_onFail (hx _)) fun _ =>
    keepsIn_bind (keepsIn_modify fun s h => h.of_eqs rfl rfl rfl rfl rfl rfl) fun _ => keepsIn_pure _

theorem keepsIn_withCopying {α : Type} {x : M α} (hx : ∀ A, KeepsIn A x) : KeepsIn A (withCopying x) := by
  unfold withCopying
  refine keepsIn_get_bind fun _ _ => keepsIn_bind (keepsIn_modify fun s h => h.of_eqs rfl rfl rfl rfl rfl rfl)
    fun _ => keepsIn_bind (keepsIn_onFail (hx _)) fun _ =>
    keepsIn_bind (keepsIn_modify fun s h => h.of_eqs rfl rfl rfl rfl rfl rfl) fun _ => keepsIn_pure _

/-! ## Private copies and worlds: the exits merge the saved state's old types with the copy's new ones -/

/-- **The shape after a copy's exit** (`restoreKeep`, `restoreNames`, `exitWorld` keep the copy's counter and readings,
the saved types of the old unknowns and the copy's types of the new ones), from the shape at the saved state and at
the copy's end, and the copy's growth from the saved state. -/
theorem tabOk_merge {saved cur s' : MState} (hs : TabOk saved) (hc : TabOk cur) (hg : TablesGrow saved cur)
    (e₁ : s'.absTy = saved.absTy ++ cur.absTy.extract saved.absTy.size cur.absTy.size)
    (e₂ : s'.absDecl = cur.absDecl) (e₃ : s'.nextAbs = cur.nextAbs) : TabOk s' := by
  obtain ⟨hs1, hs2, -, hs3⟩ := hs
  obtain ⟨hc1, hc2, -, hc3⟩ := hc
  have hle : saved.absTy.size ≤ cur.absTy.size := by have := hg.nextAbs; omega
  have hsz : s'.absTy.size = cur.absTy.size := by
    rw [e₁, Array.size_append, Array.size_extract]; omega
  refine ⟨by show s'.absTy.size = s'.nextAbs; rw [hsz, e₃]; exact hc1, by rw [e₂, e₃]; exact hc2, by rw [hsz, e₂]; omega,
    fun σ l h => ?_⟩
  rw [e₂] at h
  rw [e₁]
  by_cases hσ : σ < saved.absTy.size
  · rw [Array.getElem?_append_left hσ]
    apply hs3
    rw [← hg.old σ (by omega)]; exact h
  · rw [Array.getElem?_append_right (by omega), Array.getElem?_extract]
    have hlt : σ < cur.absTy.size := by
      rcases Nat.lt_or_ge σ cur.absDecl.size with h' | h'
      · omega
      · rw [Array.getElem?_eq_none (by omega)] at h; cases h
    rw [if_pos (by omega), show saved.absTy.size + (σ - saved.absTy.size) = σ by omega]
    exact hc3 σ l h

theorem keepsIn_restoreKeep {saved : MState} (hs : TabOk saved) (hg : TablesGrow saved A) :
    KeepsIn A (restoreKeep saved) := by
  intro s f l b s' f' l' hsA h
  cases h
  exact ⟨⟨hg.globals.symm, hg.inds.symm, hsA.1.size, hsA.1.old, hsA.1.nextAbs, hsA.1.nextLoan⟩,
    tabOk_merge hs hsA.2 (hg.trans hsA.1) rfl rfl rfl⟩
theorem keepsIn_restoreNames {saved : MState} (hs : TabOk saved) (hg : TablesGrow saved A) :
    KeepsIn A (restoreNames saved) := by
  intro s f l b s' f' l' hsA h
  cases h
  exact ⟨⟨hg.globals.symm, hg.inds.symm, hsA.1.size, hsA.1.old, hsA.1.nextAbs, hsA.1.nextLoan⟩,
    tabOk_merge hs hsA.2 (hg.trans hsA.1) rfl rfl rfl⟩

theorem keepsIn_exitWorld {w : World} (hs : TabOk w.saved) (hg : TablesGrow w.saved A) :
    KeepsIn A (exitWorld w) := by
  intro s f l b s' f' l' hsA h
  cases h
  exact ⟨⟨hg.globals.symm, hg.inds.symm, hsA.1.size, hsA.1.old, hsA.1.nextAbs, hsA.1.nextLoan⟩,
    tabOk_merge hs hsA.2 (hg.trans hsA.1) rfl rfl rfl⟩

theorem keepsIn_inWorld {α : Type} {w : World} (hs : TabOk w.saved) (hg : TablesGrow w.saved A) {x : M α}
    (hx : KeepsIn A x) : KeepsIn A (inWorld w x) := by
  unfold inWorld
  exact keepsIn_bind hx fun _ => keepsIn_bind (keepsIn_exitWorld hs hg) fun _ => keepsIn_pure _

/-- `enterWorld` reads the state: the rest is anchored at the snapshot. -/
theorem keepsIn_enterWorld_bind {α : Type} {k : World → M α}
    (hk : ∀ w, OnAnchor A w.saved → KeepsIn w.saved (k w)) : KeepsIn A (enterWorld >>= k) := by
  intro s f l b s' f' l' hs h
  have h' := hk ⟨s⟩ hs s f l b s' f' l' (OnAnchor.refl hs.2) h
  exact ⟨hs.1.trans h'.1, h'.2⟩

theorem keepsIn_privately {α : Type} {x : M α} (hx : ∀ A, KeepsIn A x) : KeepsIn A (privately x) := by
  have e : privately x = (do
      let saved ← get
      modify fun s => { s with privateDepth := s.privateDepth + 1 }
      let r ← onFail x (restoreKeep saved)
      restoreKeep saved
      pure r) := rfl
  rw [e]
  exact keepsIn_get_bind fun saved hs => keepsIn_bind (keepsIn_modify fun s h => h.of_eqs rfl rfl rfl rfl rfl rfl)
    fun _ => keepsIn_bind (keepsIn_onFail (hx _)) fun _ =>
    keepsIn_bind (keepsIn_restoreKeep hs.2 (TablesGrow.refl _)) fun _ => keepsIn_pure _

theorem keepsIn_inStatement {α : Type} {x : M α} (hx : ∀ A, KeepsIn A x) : KeepsIn A (inStatement x) :=
  keepsIn_privately fun _ => keepsIn_withErased hx

/-! ## Fresh names -/

/-- `freshAbs` at a reading that is a sort only at that sort's type: the counter and both tables grow together. -/
theorem keepsIn_freshAbs (ty : Value) (d : DeclInfo) (hd : ∀ l, d = .sort l → ty = .sort l) :
    KeepsIn A (freshAbs ty d) := by
  intro s f l a s' f' l' hs h
  have e : runAll (freshAbs ty d) s f l =
      ((.ok (.ok (s.nextAbs, { s with nextAbs := s.nextAbs + 1, absTy := s.absTy.push ty, absDecl := s.absDecl.push d })), f), l) := rfl
  rw [e] at h
  cases h
  obtain ⟨h1, h2, -, h3⟩ := hs.2
  refine ⟨hs.1.trans ⟨rfl, rfl, by simp, fun σ hσ => by simp [Array.getElem?_push, Nat.ne_of_lt hσ], Nat.le_succ _,
    Nat.le_refl _⟩, by simp [CounterAligned, h1], by simp [h2], by simp [h1, h2], fun σ k hσ => ?_⟩
  simp only [Array.getElem?_push] at hσ ⊢
  by_cases e₁ : σ = s.absDecl.size
  · rw [if_pos e₁] at hσ
    rw [if_pos (by omega)]
    cases hσ; rw [hd k rfl]
  · rw [if_neg e₁] at hσ
    rw [if_neg (by intro e₂; exact e₁ (by rw [e₂]; omega))]
    exact h3 σ k hσ

theorem keepsIn_freshLoan : KeepsIn A freshLoan := by
  intro s f l a s' f' l' hs h
  have e : runAll freshLoan s f l = ((.ok (.ok (s.nextLoan, { s with nextLoan := s.nextLoan + 1 })), f), l) := rfl
  rw [e] at h
  cases h
  exact ⟨hs.1.trans ⟨rfl, rfl, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, Nat.le_succ _⟩, hs.2⟩

theorem keepsIn_underCheck (fv : Value) : KeepsIn A (Ochr.underCheck fv) := by
  intro s f l a s' f' l' hs h
  have e : runAll (Ochr.underCheck fv) s f l = ((.ok (.ok (s.recStack.any (·.fn == fv), s)), f), l) := rfl
  rw [e] at h
  cases h
  exact hs

/-- A read of the state `cur`, any computation, then a write of `cur` back: the state is `cur` again, whatever the
computation did (`closeBlock`'s check at each arm's end state, `set e` … `set cur`). -/
theorem keepsIn_get_restore {α β : Type} {x : MState → M α} {k : MState → PUnit → M β}
    (hk : ∀ s, OnAnchor A s → ∀ u, KeepsIn s (k s u)) :
    KeepsIn A (get >>= fun cur => x cur >>= fun _ => set cur >>= k cur) := by
  refine keepsIn_get_bind fun cur hs => ?_
  intro s f l b s' f' l' hcur e
  rw [runAll_bind] at e
  revert e
  rcases runAll (x cur) s f l with ⟨⟨e₁ | e₁ | ⟨a, s₁⟩, f₁⟩, l₁⟩
  · intro e; cases e
  · intro e; cases e
  · intro e
    exact hk cur hs () cur f₁ l₁ b s' f' l' (OnAnchor.refl hs.2) e

/-! ## What a run returns -/

theorem RetK.pure' {α : Type} {P : α → Prop} {a : α} (h : P a) : RetK (pure a : M α) P := by
  constructor
  intro s f l b s' f' l' e
  simp only [runAll, pure, StateT.pure, ExceptT.pure, ExceptT.mk] at e
  cases e; exact h

theorem RetK.bind' {α β : Type} {x : M α} {k : α → M β} {P : β → Prop} (hk : ∀ a, RetK (k a) P) :
    RetK (x >>= k) P := by
  constructor
  intro s f l b s' f' l' e
  rw [runAll_bind] at e
  revert e
  rcases runAll x s f l with ⟨⟨e₁ | e₁ | ⟨a, s₁⟩, f₁⟩, l₁⟩
  · intro e; cases e
  · intro e; cases e
  · intro e; exact (hk a).run s₁ f₁ l₁ b s' f' l' e

theorem RetK.ite' {α : Type} {c : Prop} [Decidable c] {x y : M α} {P : α → Prop} (hx : RetK x P) (hy : RetK y P) :
    RetK (if c then x else y) P := by
  split <;> assumption

theorem RetK.err' {α : Type} {m : String} {P : α → Prop} : RetK (err m : M α) P := by
  constructor
  intro s f l b s' f' l' e; cases e

theorem RetK.exhausted' {α : Type} {m : String} {P : α → Prop} : RetK (exhausted m : M α) P := by
  constructor
  intro s f l b s' f' l' e; cases e

/-- A bind whose computation returns a computation: what it returns keeps the shape (`joinCont`'s continuation). -/
theorem keepsIn_bind_ret {α β : Type} {x : M α} {k : α → M β} {P : α → Prop} (hx : KeepsIn A x)
    (hr : RetK x P) (hk : ∀ a, P a → KeepsIn A (k a)) : KeepsIn A (x >>= k) := by
  intro s f l b s' f' l' hs h
  rw [runAll_bind] at h
  revert h
  rcases e : runAll x s f l with ⟨⟨e₁ | e₁ | ⟨a, s₁⟩, f₁⟩, l₁⟩
  · intro h; cases h
  · intro h; cases h
  · intro h
    exact hk a (hr.run s f l a s₁ f₁ l₁ e) s₁ f₁ l₁ b s' f' l' (hx s f l a s₁ f₁ l₁ hs e) h

/-- **The shape kept for every anchor gives `Master.KeepsTab`'s form**: every successful run from a state with the
tables' shape ends in one. -/
theorem KeepsIn.runs {α : Type} {x : M α} (h : ∀ A, KeepsIn A x) {st st' : MState} {b : Nat} {a : α}
    (hr : Runs x st b a st') (hs : TabOk st) : TabOk st' := by
  obtain ⟨L, left, log, hr⟩ := hr
  have key : runMachineL x st b L = (match runAll x st ⟨b⟩ L with
      | ((r, fl), log) => ((match r with
        | .error e => Outcome.exhausted e.msg
        | .ok (.error f) => .fail f
        | .ok (.ok (a, st')) => .ok a st'), fl.left, log)) := rfl
  rw [key] at hr
  rcases e : runAll x st ⟨b⟩ L with ⟨⟨e₁ | e₁ | ⟨a', s₁⟩, f₁⟩, l₁⟩ <;> rw [e] at hr
  · simp at hr
  · simp at hr
  · simp only [Prod.mk.injEq, Outcome.ok.injEq] at hr
    obtain ⟨⟨-, rfl⟩, -⟩ := hr
    exact (h st st ⟨b⟩ L a' s₁ f₁ l₁ (OnAnchor.refl hs) e).2

theorem RetK.bind_of {α β : Type} {x : M α} {k : α → M β} {Q : α → Prop} {P : β → Prop} (hx : RetK x Q)
    (hk : ∀ a, Q a → RetK (k a) P) : RetK (x >>= k) P := by
  constructor
  intro s f l b s' f' l' e
  rw [runAll_bind] at e
  revert e
  rcases e₀ : runAll x s f l with ⟨⟨e₁ | e₁ | ⟨a, s₁⟩, f₁⟩, l₁⟩
  · intro e; cases e
  · intro e; cases e
  · intro e; exact (hk a (hx.run s f l a s₁ f₁ l₁ e₀)).run s₁ f₁ l₁ b s' f' l' e

theorem RetK.tryCatch' {α : Type} {x : M α} {h : Fail → M α} {P : α → Prop} (hx : RetK x P) (hh : ∀ e, RetK (h e) P) :
    RetK (tryCatch x h) P := by
  constructor
  intro s f l a s' f' l' e
  rw [runAll_tryCatch] at e
  revert e
  rcases e₀ : runAll x s f l with ⟨⟨e₁ | e₁ | ⟨b, s₁⟩, f₁⟩, l₁⟩
  · intro e; cases e
  · intro e; exact (hh e₁).run s f₁ l₁ a s' f' l' e
  · intro e
    simp only [Prod.mk.injEq, Except.ok.injEq] at e
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := e
    exact hx.run s f l _ _ _ _ e₀

theorem RetK.onFail' {α : Type} {x : M α} {c : M Unit} {P : α → Prop} (hx : RetK x P) : RetK (onFail x c) P := by
  unfold onFail
  refine RetK.tryCatch' hx fun e => RetK.bind' fun _ => ?_
  constructor
  intro s f l a s' f' l' h; cases h

theorem RetK.withLive' {α : Type} {b : Bool} {x : M α} {P : α → Prop} (hx : RetK x P) : RetK (withLive b x) P := by
  unfold withLive
  exact RetK.bind' fun _ => RetK.bind' fun _ => RetK.bind_of (RetK.onFail' hx) fun a ha =>
    RetK.bind' fun _ => RetK.pure' ha

end Ochr.Meaning.Steps.Machine
