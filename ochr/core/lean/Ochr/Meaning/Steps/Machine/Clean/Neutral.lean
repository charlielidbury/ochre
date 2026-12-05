import Ochr.Meaning.Steps.Machine.Clean.Subst

/-!
# The record expansion leaves: `expandRefsF`, `canonNeutral` (mc3, 2026-12-06)

A generalised sealed program is read back as its record's value (`canonNeutral`: the unknown `σ` the `neutrals` record
names, expanded through the refinements `refs`). In a clean state every record is a clean type that is not a borrow type
(RULING-mc3-1 (F2)), and the unknown is below the counter, so the expansion is a clean type, not a borrow type: no door
clause is needed (this is (F2)'s whole point).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Machine Ochr.Meaning.DecideScope

theorem keep_fuelLeft' : Slice.Keep fuelLeft := by
  intro s f l a s' f' l' h; cases h; rfl

theorem mem_of_lookup {refs : List (Nat × Value)} {σ : Nat} {r : Value} (h : refs.lookup σ = some r) : (σ, r) ∈ refs := by
  induction refs with
  | nil => simp [List.lookup] at h
  | cons e es ih =>
    obtain ⟨k, v⟩ := e
    simp only [List.lookup] at h
    split at h
    · rename_i hk; cases h; simp at hk; subst hk; exact List.mem_cons_self ..
    · exact List.mem_cons_of_mem _ (ih h)

/-- **The expansion through clean records**: a clean type stays a clean type, and is not a borrow type if it was not. -/
theorem expandRefsF_clean {refs : List (Nat × Value)} {n : Nat}
    (hrefs : ∀ σ r, (σ, r) ∈ refs → TyClean n r ∧ r.isRefV = false) :
    ∀ (fuel : Nat) (v : Value) (A : MState), n ≤ A.absTy.size → TyClean n v →
      CleanInA A (expandRefsF refs fuel v) (fun r s => TyClean s.absTy.size r ∧ (v.isRefV = false → r.isRefV = false))
  | 0, v, A, _, _ => by unfold expandRefsF; exact cleanInA_exhausted _
  | fuel + 1, v, A, hn, hv => by
    have hret : ∀ {B : MState} (w : Value), n ≤ B.absTy.size → TyClean n w → (v.isRefV = false → w.isRefV = false) →
        CleanInA B (pure w : M Value) (fun r s => TyClean s.absTy.size r ∧ (v.isRefV = false → r.isRefV = false)) :=
      fun w hB hw hr => cleanInA_pure _ fun s hs => ⟨hw.mono (Nat.le_trans hB hs.le), hr⟩
    cases v with
    | abs σ =>
      unfold expandRefsF
      split
      · rename_i r hr
        have := hrefs σ r (mem_of_lookup hr)
        exact (expandRefsF_clean hrefs fuel r A hn this.1).post' fun w s hw => ⟨hw.1, fun _ => hw.2 this.2⟩
      · exact hret _ hn hv id
    | succ w =>
      unfold expandRefsF
      have hw := tyClean_iff.2 ⟨valClean_succ.1 (tyClean_iff.1 hv).1, by
        have := (tyClean_iff.1 hv).2; simp only [NoLoan, Value.anyAtom, loanAtom, Bool.false_or] at this; exact this⟩
      refine cleanInA_bind (expandRefsF_clean hrefs fuel w A hn hw) fun w' s₁ hs₁ hw' =>
        cleanInA_pure _ fun s hs => ⟨tyClean_iff.2 ⟨valClean_succ.2 ((tyClean_iff.1 hw'.1).1.mono hs.le), ?_⟩, fun _ => rfl⟩
      have := (tyClean_iff.1 hw'.1).2
      simp only [NoLoan, Value.anyAtom, loanAtom, Bool.false_or]; exact this
    | ind t c h ps fs =>
      unfold expandRefsF
      obtain ⟨hvc, hvl⟩ := tyClean_iff.1 hv
      obtain ⟨hps, hfs⟩ := valClean_ind.1 hvc
      obtain ⟨hpl, hfl⟩ := noLoan_ind.1 hvl
      refine cleanInA_bind (cleanInA_mapM_mono (R := fun (w : Value) (B : MState) => n ≤ B.absTy.size ∧ TyClean n w)
        (S := fun (w : Value) (s : MState) => TyClean s.absTy.size w)
        (fun _ _ _ hs h => ⟨Nat.le_trans h.1 hs.le, h.2⟩) (fun _ _ _ hs h => h.mono hs.le)
        (fun w B h => (expandRefsF_clean hrefs fuel w B h.1 h.2).post' fun r s hr => hr.1) fs A
        fun f hf => ⟨hn, tyClean_iff.2 ⟨hfs f hf, hfl f hf⟩⟩) fun fs' s₁ hs₁ hfs' => cleanInA_pure _ fun s hs => ?_
      refine ⟨tyClean_iff.2 ⟨valClean_ind.2 ⟨fun p hp => (hps p hp).mono (Nat.le_trans hn (hs₁.trans hs).le),
        fun f hf => (tyClean_iff.1 ((hfs' f hf).mono hs.le)).1⟩, noLoan_ind.2 ⟨hpl, fun f hf => (tyClean_iff.1 (hfs' f hf)).2⟩⟩,
        fun _ => rfl⟩
    | _ => unfold expandRefsF; exact hret _ hn hv id

/-- **`canonNeutral`**: a clean value is read back as itself or as its record's expansion, a clean type that is not a
borrow type (F2); so no loan appears that was not there, and no borrow type. -/
theorem cleanInA_canonNeutral {v : Value} {A : MState} (hv : ValClean A.absTy.size v) :
    CleanInA A (canonNeutral v) (fun r s => ValClean s.absTy.size r ∧ (NoLoan v → NoLoan r) ∧
      (v.isRefV = false → r.isRefV = false)) := by
  have hself : ∀ {B : MState}, A.absTy.size ≤ B.absTy.size → CleanInA B (pure v : M Value)
      (fun r s => ValClean s.absTy.size r ∧ (NoLoan v → NoLoan r) ∧ (v.isRefV = false → r.isRefV = false)) :=
    fun hB => cleanInA_pure _ fun s hs => ⟨hv.mono (Nat.le_trans hB hs.le), id, id⟩
  unfold canonNeutral
  cases v with
  | sealed t =>
    simp only
    unfold neutralLookup
    refine cleanInA_bind (P := fun o s => ∀ σ, o = some σ → σ < s.absTy.size)
      (cleanInA_get_bind fun s hs => cleanInA_pure _ fun s' hs' σ hσ => ?_) fun o s₁ hs₁ ho => ?_
    · simp only [Option.map_eq_some_iff] at hσ
      obtain ⟨⟨m, σ'⟩, hf, rfl⟩ := hσ
      have hm := List.mem_of_find?_eq_some hf
      exact Nat.lt_of_lt_of_le (hs.clean.2.2.2.2.2.1 m _ hm).1 hs'.le
    · cases o with
      | none => exact hself hs₁.le
      | some σ =>
        simp only
        refine cleanInA_get_bind fun s₂ hs₂ => ?_
        have hσ := Nat.lt_of_lt_of_le (ho σ rfl) hs₂.le
        have hrefs : ∀ σ r, (σ, r) ∈ s₂.refs → TyClean s₂.absTy.size r ∧ r.isRefV = false :=
          fun σ r h => let h' := hs₂.clean.2.2.2.1 σ r h; ⟨h'.2.1, h'.2.2⟩
        unfold expandRefs
        refine cleanInA_bind (cleanInA_of_keep keep_fuelLeft' (Q := fun _ _ => True) fun _ _ _ => trivial)
          fun fl s₃ hs₃ _ => ?_
        exact (expandRefsF_clean hrefs _ (.abs σ) s₃ hs₃.le (tyClean_iff.2 ⟨valClean_abs.2 hσ,
          by simp [NoLoan, Value.anyAtom, loanAtom]⟩)).post' fun r s hr =>
            ⟨(tyClean_iff.1 hr.1).1, fun _ => (tyClean_iff.1 hr.1).2, fun _ => hr.2 rfl⟩
  | _ => exact hself (Nat.le_refl _)

/-! ## `nfSealed`'s step: the re-run -/

/-- `eval`'s field at fuel `n` (as `MachineClean.eval`, in the generator's form). -/
def FEval (n : Nat) : Prop :=
  ∀ (typed : Bool) (t : Term) (hint given : Option Value) (A : MState), TermClean A.absTy.size t →
    OptTyClean A.absTy.size hint → OptTyClean A.absTy.size given →
    CleanInA A (Ochr.eval n typed t hint given) (fun r s' => ValClean s'.absTy.size r.1 ∧ OptTyClean s'.absTy.size r.2 ∧
      ∀ P ws, s'.callTyLater = some (P, ws) → TyClean s'.absTy.size P ∧ ∀ w ∈ ws, TyClean s'.absTy.size w)

theorem cleanInA_tryCatch {A : MState} {α : Type} {x : M α} {h : Fail → M α} {Q : α → MState → Prop}
    (hx : CleanInA A x Q) (hh : ∀ e, CleanInA A (h e) Q) : CleanInA A (tryCatch x h) Q := by
  intro s f l a s' f' l' hs e
  rw [DecideScope.runAll_tryCatch] at e
  revert e
  rcases e₀ : runAll x s f l with ⟨⟨e₁ | e₁ | ⟨b, s₁⟩, f₁⟩, l₁⟩
  · intro e; cases e
  · intro e; exact hh e₁ s f₁ l₁ a s' f' l' hs e
  · intro e
    simp only [Prod.mk.injEq, Except.ok.injEq] at e
    obtain ⟨⟨⟨rfl, rfl⟩, rfl⟩, rfl⟩ := e
    exact hx s f l _ _ _ _ hs e₀

theorem cleanInA_catchStuck {A : MState} {α : Type} {x : M α} {h : Option Value → M α} {Q : α → MState → Prop}
    (hx : CleanInA A x Q) (hh : ∀ on, CleanInA A (h on) Q) : CleanInA A (catchStuck x h) Q := by
  unfold catchStuck
  refine cleanInA_tryCatch hx fun e => ?_
  cases e with
  | stuck on => exact hh on
  | error m l => intro s f l' a s' f' l'' _ e; cases e

theorem cleanInA_fire {A : MState} (r : Rule) (msg : Unit → String) :
    CleanInA A (fire r msg) (fun _ _ => True) := by
  unfold fire
  refine cleanInA_get_bind fun s hs => ?_
  repeat' (first
    | exact cleanInA_of_keep (Machine.keep_modifyThe_log _) (fun _ _ _ => trivial)
    | exact cleanInA_pure _ fun _ _ => trivial
    | (refine cleanInA_bind' ?_ fun _ => ?_)
    | split)

/-- **`nfSealed`'s step**: from `eval`'s field at the fuel below and the two door clauses. -/
theorem nfSealed_step {n : Nat} (hev : FEval n) (hi : NfSealedNotRef) (hii : NfSealedNoLoan) : FNfSealed (n + 1) := by
  intro t A ht
  refine ((CleanInA.and_runs (R := fun r => r.isRefV = false) ?_ fun s b r s' hs h => hi _ t s b r s' hs h).and_runs
    (R := fun r => t.anyAtom loanAtom = false → NoLoan r) fun s b r s' hs h hl => hii _ t s b r s' hs hl h).post'
    fun r s h => ⟨h.1.1, h.1.2, h.2⟩
  unfold Ochr.nfSealed
  simp only
  split
  · exact cleanInA_bind (cleanInA_fire _ _) fun _ s₁ hs₁ _ => cleanInA_pure _ fun s hs => valClean_sealed.2 (ht.mono (hs₁.trans hs).le)
  refine cleanInA_get_bind fun saved hsv => ?_
  split
  · exact cleanInA_exhausted _
  -- the run's private state: an empty Ω, the same tables and kernel otherwise
  refine cleanInA_bind (cleanInA_modify fun s hs => ?mod) fun _ s₁ hs₁ _ => ?rest
  case mod =>
    refine ⟨⟨hs.grows.globals, hs.grows.inds, hs.grows.size, hs.grows.old, hs.grows.nextAbs, hs.grows.nextLoan⟩,
      hs.le, hs.anchorClean, ?_, hs.erased⟩
    have h := StClean.of_env (E := #[{}]) hs.clean fun fr hfr => Or.inr (by
      simp at hfr; subst hfr; exact ⟨by simp, by simp⟩)
    unfold StClean CounterAligned at h ⊢
    exact h
  case rest =>
    refine cleanInA_bind (Q := fun v s => ValClean s.absTy.size v)
      (cleanInA_catchStuck (Q := fun (r : Option Value) s => ∀ v, r = some v → ValClean s.absTy.size v)
        (cleanInA_bind (hev false t none none s₁ (ht.mono (Nat.le_trans hsv.le hs₁.le)) (optTyClean_none _) (optTyClean_none _))
          fun p s₂ hs₂ hp => ?ret) fun _ => cleanInA_pure _ fun _ _ v hv => by cases hv) fun r s₃ hs₃ hr => ?k
    case ret =>
      obtain ⟨v, T⟩ := p
      exact cleanInA_pure _ fun s hs w hw => by cases hw; exact hp.1.mono hs.le
    case k =>
      have hres : CleanInA s₃ (restoreKeep saved) := cleanInA_iff.2 (CleanIn.of_at fun s hs =>
        let h := (hs₁.trans hs₃).trans hs
        cleanAt_restoreKeep hs.clean hsv.clean h.grows h.le h.erased.symm)
      refine cleanInA_bind hres fun _ s₄ hs₄ _ => ?_
      cases r with
      | some v => exact cleanInA_pure _ fun s hs => (hr v rfl).mono (hs₄.trans hs).le
      | none =>
        exact (cleanInA_canonNeutral (valClean_sealed.2 (ht.mono (Nat.le_trans (Nat.le_trans (Nat.le_trans hsv.le hs₁.le)
          hs₃.le) hs₄.le)))).post' fun r s h => h.1

end Ochr.Meaning.Steps.Form.Master
