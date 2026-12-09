import Ochr.Meaning.Steps.Machine.Temps.Quiet.Tactic
import Ochr.Meaning.Steps.Machine.Temps.Quiet.Values

/-!
# The temporaries' fact: the leaves that move the profile (mc8)

A push adds one temporary to a frame, a pop or a take takes some off the top of one (only above the floor: the side
condition `PLe F …`), a frame pushed adds a profile entry and a frame popped removes the last. Below the floor every
other temporary keeps its value. A write at a position (`setAt`) keeps the profile; at a temporary below the floor the
value written must be a rewrite of what the anchor's state held there (`TSteps`).
-/

namespace Ochr.Meaning.Steps.Machine.Quiet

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
theorem QAnc.modifyFrame {s₀ s : MState} {F P : List Nat} {f : Nat} {g : Frame → Frame} {k : Nat → Nat}
    (h : QAnc s₀ F P s) (hk : ∀ fr, s.env[f]? = some fr → (g fr).temps.size = k fr.temps.size)
    (hkeep : ∀ fr i, s.env[f]? = some fr → i < fr.temps.size → i < k fr.temps.size → (g fr).temps[i]? = fr.temps[i]?)
    (hF : PLe F (P.modify f k)) : QAnc s₀ F (P.modify f k) { s with env := s.env.modify f g } := by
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
theorem QAnc.setTemp {s₀ s : MState} {F P : List Nat} {f i : Nat} {v : Value} (h : QAnc s₀ F P s)
    (hv : i < F.getD f 0 → ∀ w, tempAt s₀ f i = some w → KE w v) :
    QAnc s₀ F P { s with env := s.env.modify f fun fr => { fr with temps := fr.temps.set! i v } } := by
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
theorem QAnc.pushFrame {s₀ s : MState} {F P : List Nat} (fr : Frame) (h : QAnc s₀ F P s) :
    QAnc s₀ F (P ++ [fr.temps.size]) { s with env := s.env.push fr } := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨by rw [← h₁]; simp [prof], h₂.concat _, fun f i w hi hw => ?_, h₄⟩
  obtain ⟨v₁, hv₁, hs⟩ := h₃ f i w hi hw
  obtain ⟨fr', hfr, _⟩ := tempAt_some hv₁
  refine ⟨v₁, ?_, hs⟩
  unfold tempAt at hv₁ ⊢
  rw [Array.getElem?_push, if_neg (by have := (Array.getElem?_eq_some_iff.mp hfr).1; omega)]; exact hv₁

/-- The top frame popped, the floor below it. -/
theorem QAnc.popFrame {s₀ s : MState} {F P : List Nat} (h : QAnc s₀ F P s) (hF : PLe F P.dropLast) :
    QAnc s₀ F P.dropLast { s with env := s.env.pop } := by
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

theorem qin_topIdx_bind {α : Type} {k : Nat → M α} (hk : QIn s₀ F P F' P' (k (topOf P))) :
    QIn s₀ F P F' P' (topIdx >>= k) := by
  intro s fu l a s' fu' l' hs h
  have e : runAll (topIdx >>= k) s fu l = runAll (k (s.env.size - 1)) s fu l := rfl
  rw [e] at h
  have : s.env.size - 1 = topOf P := by rw [← hs.1]; simp [topOf, prof]
  rw [this] at h; exact hk s fu l a s' fu' l' hs h

/-- A read of the state and a write computed from it, with nothing between (`takeCallTemps`). -/
theorem qin_get_modify_bind {α : Type} {F₁ P₁ : List Nat} {g : MState → MState → MState} {k : Unit → M α}
    (hg : ∀ s, QAnc s₀ F P s → QAnc s₀ F₁ P₁ (g s s)) (hk : QIn s₀ F₁ P₁ F' P' (k ())) :
    QIn s₀ F P F' P' (get >>= fun s => modify (g s) >>= k) := by
  intro s fu l a s' fu' l' hs h
  have e : runAll (get >>= fun s => modify (g s) >>= k) s fu l = runAll (k ()) (g s s) fu l := rfl
  rw [e] at h; exact hk _ fu l a s' fu' l' (hg s hs) h

theorem qin_modifyFrame_eq (f : Nat) (g : Frame → Frame) (hg : ∀ fr, (g fr).temps = fr.temps) :
    QIn s₀ F P F P (modifyFrame f g) := by
  unfold modifyFrame
  refine qin_modify fun s hs => ?_
  have := hs.modifyFrame (f := f) (g := g) (k := id) (fun fr _ => by rw [hg]; rfl) (fun fr i _ _ _ => by rw [hg])
    (by rw [modify_id_P]; exact hs.2.1)
  rwa [modify_id_P] at this

attribute [quiet] qin_modifyFrame_eq qin_topIdx_bind

@[quiet] theorem qin_notePush (site : String) (v : Value) (T : Option Value) : QIn s₀ F P F P (notePush site v T) := by
  unfold notePush; qin_go

@[quiet] theorem qin_pushTemp (v : Value) (T : Option Value) (site : String) :
    QIn s₀ F P F (bumpTop 1 P) (pushTemp v T site) := by
  unfold pushTemp
  refine qin_bind (qin_notePush site v T) fun _ => qin_topIdx_bind ?_
  unfold modifyFrame
  exact qin_modify fun s hs => hs.modifyFrame (k := (· + 1)) (fun fr _ => by simp)
    (fun fr i _ h _ => by simp [Array.getElem?_push, Nat.ne_of_lt h]) (hs.2.1.bumpTop 1)

@[quiet] theorem qin_pushTempAt (f : Nat) (v : Value) (T : Option Value) (site : String) :
    QIn s₀ F P F (bumpAt f 1 P) (pushTempAt f v T site) := by
  unfold pushTempAt
  refine qin_bind (qin_notePush site v T) fun _ => ?_
  unfold modifyFrame
  exact qin_modify fun s hs => hs.modifyFrame (k := (· + 1)) (fun fr _ => by simp)
    (fun fr i _ h _ => by simp [Array.getElem?_push, Nat.ne_of_lt h]) (hs.2.1.bumpAt f 1)

@[quiet] theorem qin_popTemp (hF : PLe F (subTop 1 P)) : QIn s₀ F P F (subTop 1 P) popTemp := by
  unfold popTemp
  refine qin_topIdx_bind (qin_get_bind fun s hs => ?_)
  split
  · refine qin_bind ?_ fun _ => qin_pure _
    unfold modifyFrame
    exact qin_modify fun s hs => hs.modifyFrame (k := (· - 1)) (fun fr _ => by simp)
      (fun fr i _ h h' => by simp [Array.getElem?_pop]; omega) hF
  · exact qin_err _

@[quiet] theorem qin_pushFrame (fr : Frame) : QIn s₀ F P F (P ++ [fr.temps.size]) (pushFrame fr) := by
  unfold pushFrame
  exact qin_modify fun s hs => hs.pushFrame fr

@[quiet] theorem qin_popFrameRaw (hF : PLe F P.dropLast) : QIn s₀ F P F P.dropLast popFrameRaw := by
  unfold popFrameRaw
  refine qin_get_bind fun s hs => ?_
  split
  · exact qin_bind (qin_set (hs.popFrame hF)) fun _ => qin_pure _
  · exact qin_err _

@[quiet] theorem qin_setAt_bind (f i : Nat) (v : Value) : QIn s₀ F P F P (setAt (.bind f i) v) := by
  unfold setAt; exact qin_modifyFrame_eq _ _ fun _ => rfl

@[quiet] theorem qin_setAt_temp (f i : Nat) (v : Value) (hv : i < F.getD f 0 → ∀ w, tempAt s₀ f i = some w → KE w v) :
    QIn s₀ F P F P (setAt (.temp f i) v) := by
  unfold setAt modifyFrame
  exact qin_modify fun s hs => hs.setTemp hv

@[quiet] theorem qin_pushBind (h : Hint) (ty : Option Value) (v : Value) (proof : Bool) (decl : DeclInfo) :
    QIn s₀ F P F P (pushBind h ty v proof decl) := by
  unfold pushBind
  exact qin_topIdx_bind (qin_modifyFrame_eq _ _ fun _ => rfl)

/-- A loop each of whose iterations takes one temporary off the top and goes on. -/
theorem qin_forIn_list_sub {α β : Type} (xs : List α) (b : β) {body : α → β → M (ForInStep β)}
    (hb : ∀ a b Q, PLe F (subTop 1 Q) → QIn s₀ F Q F (subTop 1 Q) (body a b))
    (hy : ∀ a b, RetK (body a b) fun r => ∃ b', r = .yield b') :
    ∀ P, PLe F (subTop xs.length P) → QIn s₀ F P F (subTop xs.length P) (forIn xs b body) := by
  induction xs generalizing b with
  | nil => intro P _; simpa using (qin_pure b : QIn s₀ F P F P (pure b : M β))
  | cons a as ih =>
    intro P hP
    rw [List.forIn_cons]
    have e : (a :: as).length = 1 + as.length := by simp [Nat.add_comm]
    rw [e] at hP ⊢
    refine qin_bind_ret (hb a b P (PLe.subTop_le 1 as.length hP)) (hy a b) fun r ⟨b', hr⟩ => ?_
    subst hr
    have := ih b' (subTop 1 P) (by rw [subTop_subTop]; exact hP)
    rwa [subTop_subTop] at this

@[quiet] theorem qin_popTemps (n : Nat) (hF : PLe F (subTop n P)) : QIn s₀ F P F (subTop n P) (popTemps n) := by
  unfold popTemps
  simp only [Std.Legacy.Range.forIn_eq_forIn_range']
  have hl : (List.range' 0 [:n].size).length = n := by simp [Std.Legacy.Range.size]
  refine qin_bind (qin_forIn_list_sub _ _ (fun a b Q hQ => ?_) (fun a b => ?_) P (by rw [hl]; exact hF))
    fun _ => qin_pure_eq _ rfl (by rw [hl])
  · qin_go
  · exact RetK.bind' fun _ => RetK.pure' ⟨_, rfl⟩

@[quiet] theorem qin_takeCallTemps (f n : Nat) (hF : PLe F (subAt f (n + 1) P)) :
    QIn s₀ F P F (subAt f (n + 1) P) (takeCallTemps f n) := by
  unfold takeCallTemps
  refine qin_bind (by unfold callTemps; qin_go) fun r => ?_
  unfold modifyFrame
  refine qin_get_modify_bind (fun s hs => hs.modifyFrame (k := (· - (n + 1))) (fun fr hfr => ?_)
    (fun fr i hfr h h' => ?_) hF) (qin_pure _)
  · have e : s.env[f]! = fr := by simp [getElem!_def, hfr]
    simp [e]
  · have e : s.env[f]! = fr := by simp [getElem!_def, hfr]
    simp [e, Array.getElem?_extract]; omega

@[quiet] theorem qin_getAt (p : Pos) : QIn s₀ F P F P (getAt p) := by unfold getAt; split <;> qin_go

/-- A read of a temporary: what it returns is a rewrite of what the anchor's state held there. -/
theorem qin_getAt_temp_bind {α : Type} {fi i : Nat} {k : Value → M α}
    (hk : ∀ v, (∀ w, i < F.getD fi 0 → tempAt s₀ fi i = some w → KE w v) → QIn s₀ F P F' P' (k v)) :
    QIn s₀ F P F' P' (getAt (.temp fi i) >>= k) := by
  intro s fu l a s' fu' l' hs h
  have e : runAll (getAt (.temp fi i) >>= k) s fu l = runAll (k (s.env[fi]!.temps[i]!)) s fu l := rfl
  rw [e] at h
  refine hk _ (fun w hi hw => ?_) s fu l a s' fu' l' hs h
  obtain ⟨v₁, hv₁, hst⟩ := hs.2.2.1 fi i w hi hw
  obtain ⟨fr, hfr, hi₁⟩ := tempAt_some hv₁
  have : s.env[fi]!.temps[i]! = v₁ := by simp [getElem!_def, hfr, hi₁]
  rw [this]; exact hst

/-- A bind whose computation, run at the anchor, returns what `Q` says (its records loan-free at its start). -/
theorem qin_bind_retR {α β : Type} {F₁ P₁ : List Nat} {x : M α} {k : α → M β} {Q : α → Prop}
    (hx : QIn s₀ F P F₁ P₁ x) (hr : RetKR x Q) (hk : ∀ a, Q a → QIn s₀ F₁ P₁ F' P' (k a)) :
    QIn s₀ F P F' P' (x >>= k) := by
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
theorem qin_mapState (f : Value → M Value) (types : Bool) (hf : ∀ v, QIn s₀ F P F P (f v))
    (hs : ∀ v, RetKR (f v) (KE v)) : QIn s₀ F P F P (mapState f types) := by
  unfold mapState
  refine qin_get_bind fun s _ => qin_bind (qin_forIn_list _ _ fun p _ => ?_) fun _ => ?_
  · cases p with
    | bind fi i => qin_go
    | temp fi i =>
      refine qin_getAt_temp_bind fun v hv => qin_bind_retR (hf v) (hs v) fun v' hst =>
        qin_bind (qin_setAt_temp fi i v' fun hi w hw => (hv w hi hw).trans hst) fun _ => ?_
      qin_go
  · qin_go

attribute [quiet] qin_mapState

end Ochr.Meaning.Steps.Machine.Quiet
