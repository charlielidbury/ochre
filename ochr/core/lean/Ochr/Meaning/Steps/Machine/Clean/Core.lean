import Ochr.Meaning.Steps.MachineClean
import Ochr.Meaning.Steps.Machine.Inv

/-!
# The machine-clean lane's groundwork: the point form, the brackets, the restores (mc1, 2026-11-30)

`CleanIn A x post` (`CleanDefs`) is anchored: every run from a clean state grown from `A`. A step of the induction is
proved by inverting the run from ONE state, so the working form here is the point form `CleanAt s x post`: every run
of `x` from `s` ends in a clean state grown from `s`, its result and end state meeting `post`. A field at every anchor
is the point form at every clean start (`CleanIn.of_at`, `CleanIn.at`).

The combinators follow the monad and the checker's brackets (`withErased`, `privately`, `inStatement`, the restore
`restoreKeep`). A postcondition is carried across a later step when it is MONOTONE (`CMono`: it survives growth of
the state), which every postcondition of `MachineClean` is ("clean at the end's counter", a counter grows).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Machine

/-- **The point form**: every successful run of `x` from `s` ends in a clean state grown from `s`, and its result and
end state meet `post`. -/
def CleanAt (s : MState) {α : Type} (x : M α) (post : α → MState → Prop := fun _ _ => True) : Prop :=
  ∀ b a s', Runs x s b a s' → OnAnchorC s s' ∧ post a s'

/-- A postcondition that survives growth of the state (clean at a counter stays clean at a larger one). -/
def CMono {α : Type} (Q : α → MState → Prop) : Prop := ∀ a s s', s.absTy.size ≤ s'.absTy.size → Q a s → Q a s'

variable {α β : Type} {A s : MState} {x : M α} {Q P : α → MState → Prop}

theorem CleanIn.of_at (h : ∀ s, OnAnchorC A s → CleanAt s x Q) : CleanIn A x Q :=
  fun s b a s' hs hr => let ⟨h₁, h₂⟩ := h s hs b a s' hr; ⟨hs.trans h₁, h₂⟩

theorem CleanIn.at (h : CleanIn s x Q) (hs : StClean s) : CleanAt s x Q :=
  fun b a s' hr => h s b a s' (OnAnchorC.refl hs) hr

theorem CleanAt.post (h : CleanAt s x P) (hPQ : ∀ a s', P a s' → Q a s') : CleanAt s x Q :=
  fun b a s' hr => let ⟨h₁, h₂⟩ := h b a s' hr; ⟨h₁, hPQ a s' h₂⟩

/-- A fact about every run's result, added to the postcondition. -/
theorem CleanAt.and_runs {R : α → Prop} (h : CleanAt s x P) (hR : ∀ b a s', Runs x s b a s' → R a) :
    CleanAt s x (fun a s' => P a s' ∧ R a) :=
  fun b a s' hr => let ⟨h₁, h₂⟩ := h b a s' hr; ⟨h₁, h₂, hR b a s' hr⟩

theorem cleanAt_bind {k : α → M β} {Q : β → MState → Prop} (hx : CleanAt s x P)
    (hk : ∀ a s₁, OnAnchorC s s₁ → P a s₁ → CleanAt s₁ (k a) Q) : CleanAt s (x >>= k) Q := by
  intro b c s' h
  obtain ⟨a, s₁, b₁, h₁, h₂⟩ := Runs.bind_inv h
  obtain ⟨hs₁, hP⟩ := hx b a s₁ h₁
  obtain ⟨hs', hQ⟩ := hk a s₁ hs₁ hP b₁ c s' h₂
  exact ⟨hs₁.trans hs', hQ⟩

theorem cleanAt_pure (a : α) (hs : StClean s) (hQ : Q a s) : CleanAt s (pure a : M α) Q := by
  intro b c s' h
  obtain ⟨rfl, rfl⟩ := runs_pure_inv h
  exact ⟨OnAnchorC.refl hs, hQ⟩

theorem cleanAt_err (m : String) : CleanAt s (err m : M α) Q :=
  fun _ _ _ h => (runs_err_false h).elim

theorem cleanAt_exhausted (m : String) : CleanAt s (exhausted m : M α) Q :=
  fun _ _ _ h => (runs_exhausted_iff.mp h).elim

theorem cleanAt_get_bind {k : MState → M β} {Q : β → MState → Prop} (hk : CleanAt s (k s) Q) :
    CleanAt s (get >>= k) Q :=
  fun b c s' h => hk b c s' (runs_get_bind.mp h)

theorem cleanAt_modify_bind {g : MState → MState} {k : PUnit → M β} {Q : β → MState → Prop}
    (hg : OnAnchorC s (g s)) (hk : CleanAt (g s) (k ()) Q) : CleanAt s (modify g >>= k) Q := by
  intro b c s' h
  obtain ⟨h₁, h₂⟩ := hk b c s' (runs_modify_bind.mp h)
  exact ⟨hg.trans h₁, h₂⟩

theorem cleanAt_onFail {c : M Unit} (hx : CleanAt s x Q) : CleanAt s (onFail x c) Q :=
  fun b a s' h => hx b a s' (Machine.Runs.onFail_inv h)

/-- A write of the state that keeps every field `StClean` and `OnAnchorC` read keeps the anchor (a flag's write). -/
theorem OnAnchorC.of_eqs {s s' : MState} (hs : StClean s) (e₁ : s'.env = s.env) (e₂ : s'.absTy = s.absTy)
    (e₃ : s'.goal = s.goal) (e₄ : s'.refs = s.refs) (e₅ : s'.etaRefs = s.etaRefs) (e₆ : s'.neutrals = s.neutrals)
    (e₇ : s'.globals = s.globals) (e₈ : s'.inds = s.inds) (e₉ : s'.absDecl = s.absDecl) (e₁₀ : s'.nextAbs = s.nextAbs)
    (e₁₁ : s'.nextLoan = s.nextLoan) (e₁₂ : s'.erasedDepth = s.erasedDepth) (e₁₃ : s'.recStack = s.recStack) :
    OnAnchorC s s' := by
  refine ⟨⟨e₇, e₈, e₉ ▸ Nat.le_refl _, fun _ _ => by rw [e₉], e₁₀ ▸ Nat.le_refl _, e₁₁ ▸ Nat.le_refl _⟩,
    e₂ ▸ Nat.le_refl _, hs, ?_, e₁₂⟩
  unfold StClean CounterAligned at *
  rw [e₁, e₂, e₃, e₄, e₅, e₆, e₇, e₁₀, e₁₃]
  exact hs

/-- A postcondition clean at the end's counter is monotone. -/
theorem cmono_ty {f : α → Value} : CMono (fun (a : α) (s : MState) => TyClean s.absTy.size (f a)) :=
  fun _ _ _ h hQ => hQ.mono h

theorem cmono_val {f : α → Value} : CMono (fun (a : α) (s : MState) => ValClean s.absTy.size (f a)) :=
  fun _ _ _ h hQ => hQ.mono h

theorem cmono_true : CMono (fun (_ : α) (_ : MState) => True) := fun _ _ _ _ _ => trivial

/-- **`withErased`**: the computation runs from the state with the erased flag raised; the flag's writes keep the anchor. -/
theorem cleanAt_withErased (hs : StClean s) (hQ : CMono Q)
    (hx : CleanAt { s with erasedDepth := s.erasedDepth + 1 } x Q) : CleanAt s (withErased x) Q := by
  intro b a s' h
  unfold withErased at h
  rw [runs_modify_bind] at h
  obtain ⟨r, s₁, b₁, h₁, h₂⟩ := Runs.bind_inv h
  have h₁' := Machine.Runs.onFail_inv h₁
  obtain ⟨hs₁, hq⟩ := hx b r s₁ h₁'
  rw [runs_modify_bind] at h₂
  obtain ⟨rfl, rfl⟩ := runs_pure_inv h₂
  -- the flag is raised inside and lowered at the exit: the anchor at `s` is kept, the flag back at `s`'s
  have he : s₁.erasedDepth = s.erasedDepth + 1 := hs₁.erased
  have g0 : TablesGrow s { s with erasedDepth := s.erasedDepth + 1 } :=
    ⟨rfl, rfl, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, Nat.le_refl _⟩
  have g2 : TablesGrow s₁ { s₁ with erasedDepth := s₁.erasedDepth - 1 } :=
    ⟨rfl, rfl, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, Nat.le_refl _⟩
  exact ⟨⟨(g0.trans hs₁.grows).trans g2, hs₁.le, hs, hs₁.clean, by show s₁.erasedDepth - 1 = s.erasedDepth; omega⟩,
    hQ a s₁ _ (Nat.le_refl _) hq⟩

/-! ## The restores: a private copy's exit -/

theorem GDefClean.mono {n n' : Nat} {g : GDef} (h : GDefClean n g) (hn : n ≤ n') : GDefClean n' g :=
  ⟨h.1.mono hn, h.2.1.mono hn, fun σ T hm => let ⟨h1, h2⟩ := h.2.2.1 σ T hm; ⟨Nat.lt_of_lt_of_le h1 hn, h2.mono hn⟩,
    h.2.2.2.1, h.2.2.2.2.1, fun f hf => ⟨(h.2.2.2.2.2 f hf).1.mono hn, (h.2.2.2.2.2 f hf).2⟩⟩

/-- The types kept by a copy's exit: the saved ones, then the copy's new ones. -/
theorem mem_absTy_merge {a c : Array Value} {T : Value} (h : T ∈ (a ++ c.extract a.size c.size).toList) :
    T ∈ a.toList ∨ T ∈ c.toList := by
  rw [Array.toList_append, List.mem_append] at h
  rcases h with h | h
  · exact Or.inl h
  · right
    rw [Array.toList_extract, List.extract_eq_take_drop] at h
    exact List.mem_of_mem_drop (List.mem_of_mem_take h)

theorem size_absTy_merge {a c : Array Value} (h : a.size ≤ c.size) : (a ++ c.extract a.size c.size).size = c.size := by
  rw [Array.size_append, Array.size_extract]; omega

/-- A state assembled as a copy's exit assembles it (Ω, goal, refinements, globals from the saved state; the records
and the new unknowns' types from the copy) is clean when both are. -/
theorem StClean.of_merge {saved cur s' : MState} (hsv : StClean saved) (hc : StClean cur)
    (hn : saved.absTy.size ≤ cur.absTy.size) (e₁ : s'.env = saved.env)
    (e₂ : s'.absTy = saved.absTy ++ cur.absTy.extract saved.absTy.size cur.absTy.size) (e₃ : s'.goal = saved.goal)
    (e₄ : s'.refs = saved.refs) (e₅ : s'.etaRefs = cur.etaRefs) (e₆ : s'.neutrals = cur.neutrals)
    (e₇ : s'.globals = saved.globals) (e₈ : s'.nextAbs = cur.nextAbs)
    (e₉ : ∀ r ∈ s'.recStack, ∃ r' ∈ saved.recStack, r.fn = r'.fn ∧ r.entries = r'.entries) : StClean s' := by
  have hsz : s'.absTy.size = cur.absTy.size := by rw [e₂]; exact size_absTy_merge hn
  unfold StClean CounterAligned
  rw [hsz, e₁, e₃, e₄, e₅, e₆, e₇, e₈, e₂]
  refine ⟨fun fr hfr => FrClean.mono (hsv.1 fr hfr) hn, fun T hT => ?_, fun G hG => (hsv.2.2.1 G hG).mono hn,
    fun σ r hm => ?_, hc.2.2.2.2.1, hc.2.2.2.2.2.1, fun g hg => (hsv.2.2.2.2.2.2.1 g hg).mono hn, hc.2.2.2.2.2.2.2.1,
    fun r hr => ?_⟩
  rotate_right
  · obtain ⟨r', hr', ef, ee⟩ := e₉ r hr
    obtain ⟨hf, hb, hi⟩ := hsv.2.2.2.2.2.2.2.2 r' hr'
    rw [ef, ee]
    exact ⟨hf.mono hn, hb, fun o ho i e => Nat.lt_of_lt_of_le (hi o ho i e) hn⟩
  · rcases mem_absTy_merge hT with h | h
    · exact (hsv.2.1 T h).mono hn
    · exact hc.2.1 T h
  · obtain ⟨h₁, h₂, h₃⟩ := hsv.2.2.2.1 σ r hm
    exact ⟨Nat.lt_of_lt_of_le h₁ hn, h₂.mono hn, h₃⟩

/-- **A copy's exit keeps cleanliness**: `restoreKeep saved` from a clean `cur` that grew from a clean `saved` (the
saved Ω, goal, refinements and globals, clean at the saved counter; the copy's unknowns' types and records, clean at
the copy's counter, which the exit keeps). -/
theorem cleanAt_restoreKeep {saved : MState} (hs : StClean s) (hsv : StClean saved) (hg : TablesGrow saved s)
    (hn : saved.absTy.size ≤ s.absTy.size) (he : saved.erasedDepth = s.erasedDepth) :
    CleanAt s (restoreKeep saved) := by
  intro b u s' h
  unfold restoreKeep at h
  have e := Machine.runs_modify_inv h
  subst e
  refine ⟨⟨⟨hg.globals.symm, hg.inds.symm, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, Nat.le_refl _⟩,
    Nat.le_of_eq (size_absTy_merge hn).symm, hs, StClean.of_merge hsv hs hn rfl rfl rfl rfl rfl rfl rfl rfl
      (fun r hr => by
        obtain ⟨r', hr', e⟩ := List.mem_map.1 hr
        refine ⟨r', hr', ?_⟩
        subst e; split <;> exact ⟨rfl, rfl⟩), he⟩, trivial⟩

/-- **`privately`** (`onCopy`): the computation runs from the state with the private flag raised, and the copy's exit
keeps cleanliness; a monotone postcondition of the result survives the exit. -/
theorem cleanAt_privately (hs : StClean s) (hQ : CMono Q)
    (hx : CleanAt { s with privateDepth := s.privateDepth + 1 } x Q) : CleanAt s (privately x) Q := by
  have e : privately x = (do
      let saved ← get
      modify fun s => { s with privateDepth := s.privateDepth + 1 }
      let r ← onFail x (restoreKeep saved)
      restoreKeep saved
      pure r) := rfl
  rw [e]
  refine cleanAt_get_bind (cleanAt_modify_bind (OnAnchorC.of_eqs hs rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl) ?_)
  refine cleanAt_bind (cleanAt_onFail hx) fun r s₁ h₁ hq => ?_
  refine cleanAt_bind (P := fun _ _ => True) (cleanAt_restoreKeep h₁.clean hs
    ((⟨rfl, rfl, Nat.le_refl _, fun _ _ => rfl, Nat.le_refl _, Nat.le_refl _⟩ :
      TablesGrow s { s with privateDepth := s.privateDepth + 1 }).trans h₁.1) h₁.le h₁.erased.symm) fun _ s₂ h₂ _ => ?_
  exact cleanAt_pure _ h₂.clean (hQ _ _ _ h₂.le hq)

/-- **`inStatement`** (a statement position: a private copy, erased): the computation runs from the state with both
flags raised. -/
theorem cleanAt_inStatement (hs : StClean s) (hQ : CMono Q)
    (hx : CleanAt { { s with privateDepth := s.privateDepth + 1 } with
      erasedDepth := s.erasedDepth + 1 } x Q) : CleanAt s (inStatement x) Q :=
  cleanAt_privately hs hQ (cleanAt_withErased hs hQ hx)

end Ochr.Meaning.Steps.Form.Master
