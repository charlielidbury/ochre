import Ochr.Meaning.Steps.Machine.Temps.Tactic

/-!
# The temporaries' fact: the leaves that move the profile (mc8)

A push adds one temporary to a frame, a pop or a take takes some off the top of one (only above the floor: the side
condition `PLe F …`), a frame pushed adds a profile entry and a frame popped removes the last. Below the floor every
other temporary keeps its value. A write at a position (`setAt`) keeps the profile; at a temporary below the floor the
value written must be a rewrite of what the anchor's state held there (`TSteps`).
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.DecideScope

theorem prof_getElem? (s : MState) (f : Nat) : (prof s)[f]? = (s.env[f]?).map (·.temps.size) := by
  simp [prof]

theorem prof_getD (s : MState) (f : Nat) : (prof s).getD f 0 = ((s.env[f]?).map (·.temps.size)).getD 0 := by
  simp only [List.getD_eq_getElem?_getD, prof_getElem?]

theorem tempAt_some {s : MState} {f i : Nat} {v : Value} (h : tempAt s f i = some v) :
    ∃ fr, s.env[f]? = some fr ∧ fr.temps[i]? = some v := by
  unfold tempAt at h
  cases e : s.env[f]? with
  | none => rw [e] at h; cases h
  | some fr => rw [e] at h; exact ⟨fr, rfl, h⟩

/-- **A frame rewritten in place** (`modifyFrame f g`): its number of temporaries moves by `k`, the temporaries it keeps
keep their values, and the floor lies within the new profile. -/
theorem Anc.modifyFrame {s₀ s : MState} {F P : List Nat} {f : Nat} {g : Frame → Frame} {k : Nat → Nat}
    (h : Anc s₀ F P s) (hk : ∀ fr, s.env[f]? = some fr → (g fr).temps.size = k fr.temps.size)
    (hkeep : ∀ fr i, s.env[f]? = some fr → i < fr.temps.size → i < k fr.temps.size → (g fr).temps[i]? = fr.temps[i]?)
    (hF : PLe F (P.modify f k)) : Anc s₀ F (P.modify f k) { s with env := s.env.modify f g } := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨?_, hF, fun f' i v hi hv => ?_, h₄⟩
  · rw [← h₁]; apply List.ext_getElem?; intro j
    simp only [prof_getElem?, Array.getElem?_modify, List.getElem?_modify]
    by_cases e : f = j
    · subst e; cases e' : s.env[f]? with
      | none => simp
      | some fr => simp [hk fr e']
    · simp [e]
  · obtain ⟨v₁, hv₁, hs⟩ := h₃ f' i v hi hv
    refine ⟨v₁, ?_, hs⟩
    obtain ⟨fr, hfr, hi₁⟩ := tempAt_some hv₁
    unfold tempAt
    simp only [Array.getElem?_modify]
    by_cases e : f = f'
    · subst e
      rw [if_pos rfl, hfr]
      have hlt : i < fr.temps.size := by
        rcases Nat.lt_or_ge i fr.temps.size with h | h
        · exact h
        · rw [Array.getElem?_eq_none h] at hi₁; cases hi₁
      have hlt' : i < k fr.temps.size := by
        have := hF.2 f
        rw [getD_modify] at this
        have hP : P.getD f 0 = fr.temps.size := by rw [← h₁, prof_getD, hfr]; rfl
        have hl : f < P.length := by
          rw [← h₁]; simp only [prof, List.length_map, Array.length_toList]
          exact (Array.getElem?_eq_some_iff.mp hfr).1
        rw [if_pos ⟨rfl, hl⟩, hP] at this; omega
      simp only [Option.map_some, Option.bind_some]
      rw [hkeep fr i hfr hlt hlt']; exact hi₁
    · rw [if_neg e]; unfold tempAt at hv₁; exact hv₁

/-- A temporary written in place: the profile kept; below the floor the value written is a rewrite of the anchor's. -/
theorem Anc.setTemp {s₀ s : MState} {F P : List Nat} {f i : Nat} {v : Value} (h : Anc s₀ F P s)
    (hv : i < F.getD f 0 → ∀ w, tempAt s₀ f i = some w → TSteps w v) :
    Anc s₀ F P { s with env := s.env.modify f fun fr => { fr with temps := fr.temps.set! i v } } := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨?_, h₂, fun f' i' w hi hw => ?_, h₄⟩
  · rw [← h₁]; apply List.ext_getElem?; intro j
    simp only [prof_getElem?, Array.getElem?_modify]
    by_cases e : f = j
    · subst e; cases s.env[f]? <;> simp
    · simp [e]
  · obtain ⟨v₁, hv₁, hs⟩ := h₃ f' i' w hi hw
    obtain ⟨fr, hfr, hi₁⟩ := tempAt_some hv₁
    have hlt : i' < fr.temps.size := by
      rcases Nat.lt_or_ge i' fr.temps.size with h | h
      · exact h
      · rw [Array.getElem?_eq_none h] at hi₁; cases hi₁
    unfold tempAt
    simp only [Array.getElem?_modify]
    by_cases e : f = f'
    · subst e
      rw [if_pos rfl, hfr]
      simp only [Option.map_some, Option.bind_some, Array.set!_eq_setIfInBounds, Array.getElem?_setIfInBounds]
      by_cases e₂ : i = i'
      · subst e₂; rw [if_pos rfl, if_pos hlt]; exact ⟨v, rfl, hv hi w hw⟩
      · rw [if_neg e₂]; exact ⟨v₁, hi₁, hs⟩
    · rw [if_neg e]; unfold tempAt at hv₁; exact ⟨v₁, hv₁, hs⟩

/-- A frame pushed. -/
theorem Anc.pushFrame {s₀ s : MState} {F P : List Nat} (fr : Frame) (h : Anc s₀ F P s) :
    Anc s₀ F (P ++ [fr.temps.size]) { s with env := s.env.push fr } := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨by rw [← h₁]; simp [prof], h₂.concat _, fun f i w hi hw => ?_, h₄⟩
  obtain ⟨v₁, hv₁, hs⟩ := h₃ f i w hi hw
  obtain ⟨fr', hfr, _⟩ := tempAt_some hv₁
  refine ⟨v₁, ?_, hs⟩
  unfold tempAt at hv₁ ⊢
  rw [Array.getElem?_push, if_neg (by have := (Array.getElem?_eq_some_iff.mp hfr).1; omega)]; exact hv₁

/-- The top frame popped, the floor below it. -/
theorem Anc.popFrame {s₀ s : MState} {F P : List Nat} (h : Anc s₀ F P s) (hF : PLe F P.dropLast) :
    Anc s₀ F P.dropLast { s with env := s.env.pop } := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨by rw [← h₁]; simp [prof, List.map_dropLast], hF, fun f i w hi hw => ?_, h₄⟩
  obtain ⟨v₁, hv₁, hs⟩ := h₃ f i w hi hw
  refine ⟨v₁, ?_, hs⟩
  have hfl : f < P.dropLast.length := by
    have := hF.2 f
    rcases Nat.lt_or_ge f P.dropLast.length with h | h
    · exact h
    · have h0 : P.dropLast.getD f 0 = 0 := by simp [List.getD_eq_getElem?_getD, List.getElem?_eq_none h]
      omega
  have hsz : f < s.env.size - 1 := by
    rw [List.length_dropLast, ← h₁] at hfl; simpa [prof] using hfl
  unfold tempAt at hv₁ ⊢
  rw [Array.getElem?_pop, if_pos hsz]; exact hv₁

/-! ## The leaves -/

variable {s₀ : MState} {F P F' P' : List Nat}

theorem PLe.subTop_le {F P : List Nat} (j k : Nat) (h : PLe F (subTop (j + k) P)) : PLe F (subTop j P) := by
  refine ⟨by simpa [subTop, subAt] using h.1, fun f => ?_⟩
  have := h.2 f
  simp only [subTop, subAt, topOf, getD_modify, List.length_modify] at this ⊢
  split <;> split at this <;> omega

theorem modify_id_P (P : List Nat) (f : Nat) : P.modify f id = P := modify_id' _ _ _ fun _ => rfl

theorem tin_topIdx_bind {α : Type} {k : Nat → M α} (hk : TIn s₀ F P F' P' (k (topOf P))) :
    TIn s₀ F P F' P' (topIdx >>= k) := by
  intro s fu l a s' fu' l' hs h
  have e : runAll (topIdx >>= k) s fu l = runAll (k (s.env.size - 1)) s fu l := rfl
  rw [e] at h
  have : s.env.size - 1 = topOf P := by rw [← hs.1]; simp [topOf, prof]
  rw [this] at h; exact hk s fu l a s' fu' l' hs h

/-- A read of the state and a write computed from it, with nothing between (`takeCallTemps`). -/
theorem tin_get_modify_bind {α : Type} {F₁ P₁ : List Nat} {g : MState → MState → MState} {k : Unit → M α}
    (hg : ∀ s, Anc s₀ F P s → Anc s₀ F₁ P₁ (g s s)) (hk : TIn s₀ F₁ P₁ F' P' (k ())) :
    TIn s₀ F P F' P' (get >>= fun s => modify (g s) >>= k) := by
  intro s fu l a s' fu' l' hs h
  have e : runAll (get >>= fun s => modify (g s) >>= k) s fu l = runAll (k ()) (g s s) fu l := rfl
  rw [e] at h; exact hk _ fu l a s' fu' l' (hg s hs) h

theorem tin_modifyFrame_eq (f : Nat) (g : Frame → Frame) (hg : ∀ fr, (g fr).temps = fr.temps) :
    TIn s₀ F P F P (modifyFrame f g) := by
  unfold modifyFrame
  refine tin_modify fun s hs => ?_
  have := hs.modifyFrame (f := f) (g := g) (k := id) (fun fr _ => by rw [hg]; rfl) (fun fr i _ _ _ => by rw [hg])
    (by rw [modify_id_P]; exact hs.2.1)
  rwa [modify_id_P] at this

attribute [temps] tin_modifyFrame_eq tin_topIdx_bind

@[temps] theorem tin_notePush (site : String) (v : Value) (T : Option Value) : TIn s₀ F P F P (notePush site v T) := by
  unfold notePush; tin_go

@[temps] theorem tin_pushTemp (v : Value) (T : Option Value) (site : String) :
    TIn s₀ F P F (bumpTop 1 P) (pushTemp v T site) := by
  unfold pushTemp
  refine tin_bind (tin_notePush site v T) fun _ => tin_topIdx_bind ?_
  unfold modifyFrame
  exact tin_modify fun s hs => hs.modifyFrame (k := (· + 1)) (fun fr _ => by simp)
    (fun fr i _ h _ => by simp [Array.getElem?_push, Nat.ne_of_lt h]) (hs.2.1.bumpTop 1)

@[temps] theorem tin_pushTempAt (f : Nat) (v : Value) (T : Option Value) (site : String) :
    TIn s₀ F P F (bumpAt f 1 P) (pushTempAt f v T site) := by
  unfold pushTempAt
  refine tin_bind (tin_notePush site v T) fun _ => ?_
  unfold modifyFrame
  exact tin_modify fun s hs => hs.modifyFrame (k := (· + 1)) (fun fr _ => by simp)
    (fun fr i _ h _ => by simp [Array.getElem?_push, Nat.ne_of_lt h]) (hs.2.1.bumpAt f 1)

@[temps] theorem tin_popTemp (hF : PLe F (subTop 1 P)) : TIn s₀ F P F (subTop 1 P) popTemp := by
  unfold popTemp
  refine tin_topIdx_bind (tin_get_bind fun s hs => ?_)
  split
  · refine tin_bind ?_ fun _ => tin_pure _
    unfold modifyFrame
    exact tin_modify fun s hs => hs.modifyFrame (k := (· - 1)) (fun fr _ => by simp)
      (fun fr i _ h h' => by simp [Array.getElem?_pop]; omega) hF
  · exact tin_err _

@[temps] theorem tin_pushFrame (fr : Frame) : TIn s₀ F P F (P ++ [fr.temps.size]) (pushFrame fr) := by
  unfold pushFrame
  exact tin_modify fun s hs => hs.pushFrame fr

@[temps] theorem tin_popFrameRaw (hF : PLe F P.dropLast) : TIn s₀ F P F P.dropLast popFrameRaw := by
  unfold popFrameRaw
  refine tin_get_bind fun s hs => ?_
  split
  · exact tin_bind (tin_set (hs.popFrame hF)) fun _ => tin_pure _
  · exact tin_err _

@[temps] theorem tin_setAt_bind (f i : Nat) (v : Value) : TIn s₀ F P F P (setAt (.bind f i) v) := by
  unfold setAt; exact tin_modifyFrame_eq _ _ fun _ => rfl

@[temps] theorem tin_setAt_temp (f i : Nat) (v : Value) (hv : i < F.getD f 0 → ∀ w, tempAt s₀ f i = some w → TSteps w v) :
    TIn s₀ F P F P (setAt (.temp f i) v) := by
  unfold setAt modifyFrame
  exact tin_modify fun s hs => hs.setTemp hv

@[temps] theorem tin_pushBind (h : Hint) (ty : Option Value) (v : Value) (proof : Bool) (decl : DeclInfo) :
    TIn s₀ F P F P (pushBind h ty v proof decl) := by
  unfold pushBind
  exact tin_topIdx_bind (tin_modifyFrame_eq _ _ fun _ => rfl)

/-- A loop each of whose iterations takes one temporary off the top and goes on. -/
theorem tin_forIn_list_sub {α β : Type} (xs : List α) (b : β) {body : α → β → M (ForInStep β)}
    (hb : ∀ a b Q, PLe F (subTop 1 Q) → TIn s₀ F Q F (subTop 1 Q) (body a b))
    (hy : ∀ a b, RetK (body a b) fun r => ∃ b', r = .yield b') :
    ∀ P, PLe F (subTop xs.length P) → TIn s₀ F P F (subTop xs.length P) (forIn xs b body) := by
  induction xs generalizing b with
  | nil => intro P _; simpa using (tin_pure b : TIn s₀ F P F P (pure b : M β))
  | cons a as ih =>
    intro P hP
    rw [List.forIn_cons]
    have e : (a :: as).length = 1 + as.length := by simp [Nat.add_comm]
    rw [e] at hP ⊢
    refine tin_bind_ret (hb a b P (PLe.subTop_le 1 as.length hP)) (hy a b) fun r ⟨b', hr⟩ => ?_
    subst hr
    have := ih b' (subTop 1 P) (by rw [subTop_subTop]; exact hP)
    rwa [subTop_subTop] at this

@[temps] theorem tin_popTemps (n : Nat) (hF : PLe F (subTop n P)) : TIn s₀ F P F (subTop n P) (popTemps n) := by
  unfold popTemps
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  have hl : (List.range' 0 [:n].size).length = n := by simp [Std.Legacy.Range.size]
  refine tin_bind (tin_forIn_list_sub _ _ (fun a b Q hQ => ?_) (fun a b => ?_) P (by rw [hl]; exact hF))
    fun _ => tin_pure_eq _ rfl (by rw [hl])
  · tin_go
  · exact RetK.bind' fun _ => RetK.pure' ⟨_, rfl⟩

@[temps] theorem tin_takeCallTemps (f n : Nat) (hF : PLe F (subAt f (n + 1) P)) :
    TIn s₀ F P F (subAt f (n + 1) P) (takeCallTemps f n) := by
  unfold takeCallTemps
  refine tin_bind (by unfold callTemps; tin_go) fun r => ?_
  unfold modifyFrame
  refine tin_get_modify_bind (fun s hs => hs.modifyFrame (k := (· - (n + 1))) (fun fr hfr => ?_)
    (fun fr i hfr h h' => ?_) hF) (tin_pure _)
  · have e : s.env[f]! = fr := by simp [getElem!_def, hfr]
    simp [e]
  · have e : s.env[f]! = fr := by simp [getElem!_def, hfr]
    simp [e, Array.getElem?_extract]; omega

@[temps] theorem tin_getAt (p : Pos) : TIn s₀ F P F P (getAt p) := by unfold getAt; split <;> tin_go

/-- A read of a temporary: what it returns is a rewrite of what the anchor's state held there. -/
theorem tin_getAt_temp_bind {α : Type} {fi i : Nat} {k : Value → M α}
    (hk : ∀ v, (∀ w, i < F.getD fi 0 → tempAt s₀ fi i = some w → TSteps w v) → TIn s₀ F P F' P' (k v)) :
    TIn s₀ F P F' P' (getAt (.temp fi i) >>= k) := by
  intro s fu l a s' fu' l' hs h
  have e : runAll (getAt (.temp fi i) >>= k) s fu l = runAll (k (s.env[fi]!.temps[i]!)) s fu l := rfl
  rw [e] at h
  refine hk _ (fun w hi hw => ?_) s fu l a s' fu' l' hs h
  obtain ⟨v₁, hv₁, hst⟩ := hs.2.2.1 fi i w hi hw
  obtain ⟨fr, hfr, hi₁⟩ := tempAt_some hv₁
  have : s.env[fi]!.temps[i]! = v₁ := by simp [getElem!_def, hfr, hi₁]
  rw [this]; exact hst

/-- A bind whose computation, run at the anchor, returns what `Q` says (its records loan-free at its start). -/
theorem tin_bind_retR {α β : Type} {F₁ P₁ : List Nat} {x : M α} {k : α → M β} {Q : α → Prop}
    (hx : TIn s₀ F P F₁ P₁ x) (hr : RetKR x Q) (hk : ∀ a, Q a → TIn s₀ F₁ P₁ F' P' (k a)) :
    TIn s₀ F P F' P' (x >>= k) := by
  intro s f l b s' f' l' hs h
  rw [runAll_bind] at h
  revert h
  rcases e : runAll x s f l with ⟨⟨e₁ | e₁ | ⟨a, s₁⟩, f₁⟩, l₁⟩
  · intro h; cases h
  · intro h; cases h
  · intro h
    exact hk a (hr.run s f l a s₁ f₁ l₁ hs.2.2.2 e) s₁ f₁ l₁ b s' f' l' (hx s f l a s₁ f₁ l₁ hs e) h

/-- **The whole-state rewrite** (`mapState`): a function of the uniform role each of whose results is one rewrite of
its argument rewrites every temporary by one step. -/
theorem tin_mapState (f : Value → M Value) (types : Bool) (hf : ∀ v, TIn s₀ F P F P (f v))
    (hs : ∀ v, RetKR (f v) (TStep v)) : TIn s₀ F P F P (mapState f types) := by
  unfold mapState
  refine tin_get_bind fun s _ => tin_bind (tin_forIn_list _ _ fun p _ => ?_) fun _ => ?_
  · cases p with
    | bind fi i => tin_go
    | temp fi i =>
      refine tin_getAt_temp_bind fun v hv => tin_bind_retR (hf v) (hs v) fun v' hst =>
        tin_bind (tin_setAt_temp fi i v' fun hi w hw => (hv w hi hw).tail hst) fun _ => ?_
      tin_go
  · tin_go

/-! ## What `mapState`'s functions return: one rewrite of their argument -/

theorem retK_substV_step {nf : Nat} {x r v : Value} (hxr : (∃ l, x = .loan l) ∨ r.hasLoanOrMark = false) :
    RetKR (Ochr.substV nf x r v) (TStep v) := ⟨fun s f l a s' f' l' hr h => .subst nf x r hxr ⟨s, f, l, s', f', l', hr, h⟩⟩
theorem retK_renormV_step {nf : Nat} {v : Value} : RetKR (Ochr.renormV nf v) (TStep v) :=
  ⟨fun s f l a s' f' l' hr h => .renorm nf ⟨s, f, l, s', f', l', hr, h⟩⟩
theorem retK_lendV_step {nf : Nat} {op : LendOp} {v : Value} : RetKR (Ochr.lendV nf op v) (TStep v) :=
  ⟨fun s f l a s' f' l' _ h => .lend nf op ⟨s, f, l, s', f', l', h⟩⟩

attribute [temps] tin_mapState

end Ochr.Meaning.Steps.Machine
