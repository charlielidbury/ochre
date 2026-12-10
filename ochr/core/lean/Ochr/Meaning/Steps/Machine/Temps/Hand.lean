import Ochr.Meaning.Steps.Machine.Temps.IH

/-!
# The temporaries' fact: the steps written by hand (mc8)

`refine` (its value loan-free by D171's test: `refineLoanFree`, once the one named stand-in), `checkFix` (its tail check makes no claim; the whole state is
restored at its end), and the functions that write a temporary in place or move the profile by a count the walk cannot
see (`Temps/gen/hand.txt`).
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.DecideScope

variable {nf : Nat}

/-- **What was the one named stand-in** (RULING-mc8-1), now a theorem (`refineLoanFree`, D171): a successful run of
`refine σ r` has `r` holding no loan and no mark. Stated in the checker's terms; the checker's test in `refine` (`if
r.hasLoanOrMark then err …`, its first line after the fuel; D156's principle: a value that enters a record, here
`refs`, holds no loan and no mark, tested where it is recorded) makes it true by unfolding. -/
def RefineLoanFree : Prop :=
  ∀ nf σ r s f l u s' f' l', runAll (Ochr.refine nf σ r) s f l = ((.ok (.ok (u, s')), f'), l') → LF r

/-- **`RefineLoanFree` is a theorem** (D171): where `r` holds a loan or a mark, `refine`'s first line after its fuel
is an internal error, so no run succeeds. -/
theorem refineLoanFree : RefineLoanFree := by
  intro nf σ r s f l u s' f' l' h
  -- main's D178: the test is D176's walk (`hasLoanMarkOrBorrow`), its message chosen by `hasLoanOrMark`
  cases hm : r.hasLoanMarkOrBorrow
  · cases e : r.hasLoanOrMark with
    | false => exact e
    | true =>
      have : r.hasLoanMarkOrBorrow = true := Value.anyAtom_mono (fun a ha => by cases a <;> simp_all) r e
      rw [hm] at this; cases this
  · exfalso
    rcases nf with _ | n
    · unfold Ochr.refine at h
      exact (RetK.exhausted' (P := fun _ => False)).run _ _ _ _ _ _ _ h
    · unfold Ochr.refine at h
      simp only [hm, ↓reduceIte] at h
      -- the do-block duplicates the continuation into both branches of the inner test: each begins with an `err`
      exact (RetK.ite' (RetK.bind_of (P := fun (_ : Unit) => False) RetK.err' fun _ (ha : False) => ha.elim)
        (RetK.bind_of (P := fun (_ : Unit) => False) RetK.err' fun _ (ha : False) => ha.elim)).run _ _ _ _ _ _ _ h

/-- A refinement recorded: the records still hold no loan. -/
theorem Anc.push_ref {s₀ s s' : MState} {F P : List Nat} (h : Anc s₀ F P s) {σ : Nat} {r : Value} (hr : LF r)
    (e₁ : s'.env = s.env) (e₂ : s'.refs = (σ, r) :: s.refs) : Anc s₀ F P s' := by
  obtain ⟨h₁, h₂, h₃, h₄⟩ := h
  refine ⟨by rw [prof_of_env e₁, h₁], h₂, fun f i v hi hv => ?_, fun p hp => ?_⟩
  · obtain ⟨v', h', hs⟩ := h₃ f i v hi hv
    exact ⟨v', by rw [tempAt_of_env e₁]; exact h', hs⟩
  · rw [e₂] at hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hr
    · exact h₄ p hp

theorem tstep_refine (ih : MachineTemps nf) :
    ∀ (σ : Nat) (r : Value), ∀ (s₀ : MState) (F₀ P₀ : List Nat), TIn s₀ F₀ P₀ F₀ P₀ (Ochr.refine (nf + 1) σ r) := by
  intro σ r s₀ F₀ P₀ s f l a s' f' l' hs h
  have hr : LF r := refineLoanFree _ _ _ _ _ _ _ _ _ _ h
  have key : TIn s₀ F₀ P₀ F₀ P₀ (Ochr.refine (nf + 1) σ r) := by
    refine TIn.of_ple fun hFP => ?_
    unfold Ochr.refine; tin_go ih
    all_goals (rename_i s₁ hs₁; exact Anc.push_ref hs₁ hr rfl rfl)
  exact key s f l a s' f' l' hs h

set_option maxHeartbeats 4000000 in
/-- `checkFix`: its tail check makes no claim, and the whole state is restored at its end. -/
theorem tstep_checkFix (ih : MachineTemps nf) :
    ∀ (fv : Value) (cs : List Value) (t : Term) (capRec : Array (Option Nat)) (rd : List (DeclInfo × Value)),
    ∀ (s₀ : MState) (F₀ P₀ : List Nat), TIn s₀ F₀ P₀ F₀ P₀ (Ochr.checkFix (nf + 1) fv cs t capRec rd) := by
  intros
  unfold Ochr.checkFix; tin_go! ih

/-- A write at any position: below the floor, at a temporary, the value written is a rewrite of the anchor's. -/
theorem tin_setAt {s₀ : MState} {F P : List Nat} (p : Pos) (v : Value)
    (hv : ∀ f i, p = .temp f i → i < F.getD f 0 → ∀ w, tempAt s₀ f i = some w → TSteps w v) :
    TIn s₀ F P F P (setAt p v) := by
  cases p with
  | bind f i => exact tin_setAt_bind f i v
  | temp f i => exact tin_setAt_temp f i v (hv f i rfl)

theorem tsteps_remainder' {s₀ s : MState} {F P : List Nat} {f i l : Nat} {c rest : Value}
    (hc : (valAt s.env (.temp f i)).takeBorrow l = some (c, rest)) (hs : Anc s₀ F P s) :
    i < F.getD f 0 → ∀ w, tempAt s₀ f i = some w → TSteps w rest := tsteps_remainder hs hc

theorem tsteps_content {s₀ s : MState} {F P : List Nat} {f i l nf : Nat} {c rest T σ : Value}
    (hc : (valAt s.env (.temp f i)).takeBorrow l = some (c, rest)) (hσ : Ret (Ochr.absOf nf T) σ) (hs : Anc s₀ F P s) :
    i < F.getD f 0 → ∀ w, tempAt s₀ f i = some w → TSteps w ((valAt s.env (.temp f i)).setBorrowContent l σ) := by
  intro hi w hw
  obtain ⟨v₁, hv₁, hst⟩ := hs.2.2.1 f i w hi hw
  obtain ⟨fr, hfr, hi₁⟩ := tempAt_some hv₁
  have e : valAt s.env (.temp f i) = v₁ := by simp [valAt, getElem!_def, hfr, hi₁]
  rw [e] at hc ⊢
  exact hst.tail (.content nf l T σ (by rw [hc]; rfl) hσ)

theorem tin_absOf_bind {α : Type} {s₀ : MState} {F P F' P' : List Nat} {n : Nat} {T : Value} {k : Value → M α}
    (hk : ∀ σ, Ret (Ochr.absOf n T) σ → TIn s₀ F P F' P' (k σ)) : TIn s₀ F P F' P' (Ochr.absOf n T >>= k) :=
  tin_bind_ret (tin_absOf _ _) ⟨fun s f l a s' f' l' h => ⟨s, f, l, s', f', l', h⟩⟩ hk

attribute [temps] tin_setAt tin_absOf_bind

/-- The write of a borrow's remainder or content where the state read held it: a rewrite of the anchor's value. -/
theorem tsteps_remainder'' {s₀ s : MState} {F P : List Nat} {f i l : Nat} {u c rest : Value}
    (hv : valAt s.env (.temp f i) = u) (hc : u.takeBorrow l = some (c, rest)) (hs : Anc s₀ F P s) :
    i < F.getD f 0 → ∀ w, tempAt s₀ f i = some w → TSteps w rest := tsteps_remainder hs (hv ▸ hc)

macro "rem_close" : tactic => `(tactic| (injections; subst_vars; first
  | (apply tsteps_remainder' <;> assumption)
  | (apply tsteps_remainder'' <;> assumption)
  | (apply tsteps_content <;> assumption)))

set_option maxHeartbeats 4000000 in
theorem tstep_endBorrow (ih : MachineTemps nf) :
    ∀ (l : Nat), ∀ (s₀ : MState) (F₀ P₀ : List Nat), TIn s₀ F₀ P₀ F₀ P₀ (Ochr.endBorrow (nf + 1) l) := by
  intros
  refine TIn.of_ple fun hFP => ?_
  unfold Ochr.endBorrow; tin_go ih
  all_goals first | contradiction | rem_close

set_option maxHeartbeats 4000000 in
theorem tstep_unknownLent (ih : MachineTemps nf) :
    ∀ (what : String) (ls : List Nat), ∀ (s₀ : MState) (F₀ P₀ : List Nat), TIn s₀ F₀ P₀ F₀ P₀ (Ochr.unknownLent (nf + 1) what ls) := by
  intros
  refine TIn.of_ple fun hFP => ?_
  unfold Ochr.unknownLent; tin_go ih
  all_goals first | contradiction | rem_close

theorem dropLast_bumpAt (P : List Nat) : (bumpAt (topOf P - 1) 1 P).dropLast = bumpTop 1 P.dropLast := by
  apply List.ext_getElem?; intro j
  simp only [bumpAt, bumpTop, topOf, List.getElem?_dropLast, List.getElem?_modify, List.length_modify,
    List.length_dropLast]
  by_cases hj : j < P.length - 1
  · simp only [hj, if_true]
  · simp [hj]

theorem tstep_popBody (ih : MachineTemps nf) :
    ∀ (start : Option Env) (v : Value) (T : Option Value) (site : String), ∀ (s₀ : MState) (F₀ P₀ : List Nat),
    (∀ e, start = some e → AncEnv s₀ F₀ P₀ e) → PLe F₀ P₀.dropLast →
    TIn s₀ F₀ P₀ F₀ P₀.dropLast (Ochr.popBody (nf + 1) start v T site) := by
  intro start v T site s₀ F₀ P₀ hstart hF
  have e := dropLast_bumpAt P₀
  have key : TIn s₀ F₀ P₀ F₀ P₀.dropLast (do pushTempAt ((← topIdx) - 1) v T site; Ochr.popFrame nf; popTemp) := by
    refine tin_topIdx_bind (tin_bind (tin_pushTempAt _ _ _ _) fun _ => ?_)
    refine tin_bind (ih.popFrame _ _ _ (by rw [e]; exact hF.bumpTop 1)) fun _ => ?_
    rw [e]
    exact TIn.post_eq (tin_popTemp (by rw [subTop_bumpTop]; exact hF)) rfl (by rw [subTop_bumpTop])
  unfold Ochr.popBody
  cases start with
  | none => exact key
  | some e' => exact tin_bind (tin_modify fun s hs => hstart e' rfl s hs.2.2.2) fun _ => key

/-- A body's start (`runBodyCore`, D142): `some` of the Ω read, at the anchor. -/
theorem tin_start_bind {α : Type} {s₀ : MState} {F P F' P' : List Nat} {b : Bool} {k : Option Env → M α}
    (hk : ∀ start, (∀ e, start = some e → AncEnv s₀ F P e) → TIn s₀ F P F' P' (k start)) :
    TIn s₀ F P F' P' ((if b = true then (get >>= fun s => pure (some s.env)) else pure none) >>= k) := by
  refine tin_bind_r (Q := fun start => ∀ e, start = some e → AncEnv s₀ F P e) ?_ hk
  split
  · exact tinr_get_bind fun s hs => tinr_pure fun e he t ht => by cases he; exact hs.of_eqs' rfl ht
  · exact tinr_pure fun e he => by cases he

attribute [temps] tin_start_bind

theorem tinr_err_bind {α β : Type} {s₀ : MState} {F P F' P' : List Nat} {Q : β → Prop} (m : String) (k : α → M β) :
    TInR s₀ F P F' P' (err m >>= k) Q := by
  intro s f l a s' f' l' _ h; cases h

theorem getD_subTop {P : List Nat} (hP : P ≠ []) (k : Nat) :
    (subTop k P).getD (topOf P) 0 = P.getD (topOf P) 0 - k := by
  have hlt : topOf P < P.length := by unfold topOf; have := List.length_pos_iff.mpr hP; omega
  simp [subTop, subAt, getD_modify, hlt]

/-- **A call's argument position lies above the floor** (the call's temporaries are taken off above it). -/
theorem tin_callArgPos_bind {α : Type} {s₀ : MState} {F P F' P' : List Nat} {f n i : Nat} {k : Pos → M α}
    (hF : PLe F (subTop (n + 1) P)) (hf : f = topOf P)
    (hk : ∀ f' j, F.getD f' 0 ≤ j → TIn s₀ F P F' P' (k (.temp f' j))) :
    TIn s₀ F P F' P' (callArgPos f n i >>= k) := by
  refine tin_bind_r (Q := fun p => ∃ f' j, p = .temp f' j ∧ F.getD f' 0 ≤ j) ?_ fun p ⟨f', j, e, hj⟩ => e ▸ hk f' j hj
  unfold callArgPos
  refine tinr_get_bind fun s hs => ?_
  dsimp only
  split
  · first | exact tinr_err_bind _ _ | exact tinr_err _
  · rename_i hc
    refine tinr_pure ⟨f, s.env[f]!.temps.size - n + i, rfl, ?_⟩
    simp only [Bool.or_eq_true, decide_eq_true_eq, not_or, Nat.not_lt, Nat.not_le] at hc
    by_cases hP : P = []
    · subst hP
      have h0 : (subTop (n + 1) ([] : List Nat)).length = 0 := by simp [subTop, subAt]
      have : F = [] := List.eq_nil_of_length_eq_zero (by have := hF.1; omega)
      subst this; simp
    · have hlt : f < P.length := by subst hf; unfold topOf; have := List.length_pos_iff.mpr hP; omega
      have hPf : P.getD f 0 = s.env[f]!.temps.size := by
        rw [← hs.1, prof_getD]
        have : f < s.env.size := by rw [← hs.1] at hlt; simpa [prof] using hlt
        simp [getElem!_def, Array.getElem?_eq_getElem this]
      have h2 := hF.2 f
      rw [hf, getD_subTop hP, ← hf] at h2
      rw [← hPf] at hc ⊢
      omega

attribute [temps] tin_callArgPos_bind

/-- A call's head and arguments, read in place: `n` arguments. -/
theorem tin_callTemps_bind {α : Type} {s₀ : MState} {F P F' P' : List Nat} {f n : Nat} {k : Value × Array Value → M α}
    (hk : ∀ fv ws, ws.size = n → TIn s₀ F P F' P' (k (fv, ws))) : TIn s₀ F P F' P' (callTemps f n >>= k) := by
  refine tin_bind_r (Q := fun r => r.2.size = n) ?_ fun r hr => hk r.1 r.2 hr
  unfold callTemps
  refine tinr_get_bind fun s hs => ?_
  dsimp only
  split
  · first | exact tinr_err_bind _ _ | exact tinr_err _
  · rename_i hc
    refine tinr_pure ?_
    simp only [Bool.not_eq_true, decide_eq_false_iff_not, Nat.not_lt] at hc
    simp [Array.size_extract]; omega

attribute [temps] tin_callTemps_bind

end Ochr.Meaning.Steps.Machine
