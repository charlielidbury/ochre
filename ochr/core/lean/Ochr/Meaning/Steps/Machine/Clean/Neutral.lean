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
        have := (tyClean_iff.1 hv).2.1; simp only [NoLoan, Value.anyAtom, loanAtom, Bool.false_or] at this; exact this,
        by have := (tyClean_iff.1 hv).2.2; simpa only [hasBorrow_eq, Value.anyAtom, borrowAtom, Bool.false_or] using this⟩
      refine cleanInA_bind (expandRefsF_clean hrefs fuel w A hn hw) fun w' s₁ hs₁ hw' =>
        cleanInA_pure _ fun s hs => ⟨tyClean_iff.2 ⟨valClean_succ.2 ((tyClean_iff.1 hw'.1).1.mono hs.le), ?_, ?_⟩,
          fun _ => rfl⟩
      · have := (tyClean_iff.1 hw'.1).2.1
        simp only [NoLoan, Value.anyAtom, loanAtom, Bool.false_or]; exact this
      · have := (tyClean_iff.1 hw'.1).2.2
        simpa only [hasBorrow_eq, Value.anyAtom, borrowAtom, Bool.false_or] using this
    | ind t c h ps fs =>
      unfold expandRefsF
      obtain ⟨hvc, hvl, hvb⟩ := tyClean_iff.1 hv
      obtain ⟨hps, hfs⟩ := valClean_ind.1 hvc
      obtain ⟨hpl, hfl⟩ := noLoan_ind.1 hvl
      obtain ⟨hpb, hfb⟩ := noBorrow_ind.1 hvb
      refine cleanInA_bind (cleanInA_mapM_mono (R := fun (w : Value) (B : MState) => n ≤ B.absTy.size ∧ TyClean n w)
        (S := fun (w : Value) (s : MState) => TyClean s.absTy.size w)
        (fun _ _ _ hs h => ⟨Nat.le_trans h.1 hs.le, h.2⟩) (fun _ _ _ hs h => h.mono hs.le)
        (fun w B h => (expandRefsF_clean hrefs fuel w B h.1 h.2).post' fun r s hr => hr.1) fs A
        fun f hf => ⟨hn, tyClean_iff.2 ⟨hfs f hf, hfl f hf, hfb f hf⟩⟩) fun fs' s₁ hs₁ hfs' =>
          cleanInA_pure _ fun s hs => ?_
      refine ⟨tyClean_iff.2 ⟨valClean_ind.2 ⟨fun p hp => (hps p hp).mono (Nat.le_trans hn (hs₁.trans hs).le),
        fun f hf => (tyClean_iff.1 ((hfs' f hf).mono hs.le)).1⟩, noLoan_ind.2 ⟨hpl, fun f hf => (tyClean_iff.1 (hfs' f hf)).2.1⟩,
        noBorrow_ind.2 ⟨hpb, fun f hf => (tyClean_iff.1 (hfs' f hf)).2.2⟩⟩, fun _ => rfl⟩
    | _ => unfold expandRefsF; exact hret _ hn hv id

/-- **`canonNeutral`**: a clean value is read back as itself or as its record's expansion, a clean type that is not a
borrow type (F2); so no loan appears that was not there, and no borrow type. -/
theorem cleanInA_canonNeutral {v : Value} {A : MState} (hv : ValClean A.absTy.size v) :
    CleanInA A (canonNeutral v) (fun r s => ValClean s.absTy.size r ∧ (NoLoan v → NoLoan r) ∧
      (v.isRefV = false → r.isRefV = false) ∧ (v.anyAtom borrowAtom = false → r.anyAtom borrowAtom = false)) := by
  have hself : ∀ {B : MState}, A.absTy.size ≤ B.absTy.size → CleanInA B (pure v : M Value)
      (fun r s => ValClean s.absTy.size r ∧ (NoLoan v → NoLoan r) ∧ (v.isRefV = false → r.isRefV = false) ∧
        (v.anyAtom borrowAtom = false → r.anyAtom borrowAtom = false)) :=
    fun hB => cleanInA_pure _ fun s hs => ⟨hv.mono (Nat.le_trans hB hs.le), id, id, id⟩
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
          fun σ r h => let h' := hs₂.clean.2.2.2.1 σ r h; ⟨h'.2.1, h'.2.2.1⟩
        unfold expandRefs
        refine cleanInA_bind (cleanInA_of_keep keep_fuelLeft' (Q := fun _ _ => True) fun _ _ _ => trivial)
          fun fl s₃ hs₃ _ => ?_
        exact (expandRefsF_clean hrefs _ (.abs σ) s₃ hs₃.le (tyClean_iff.2 ⟨valClean_abs.2 hσ,
          by simp [NoLoan, Value.anyAtom, loanAtom], by simp [Value.hasBorrow, Value.anyAtom]⟩)).post' fun r s hr =>
            ⟨(tyClean_iff.1 hr.1).1, fun _ => (tyClean_iff.1 hr.1).2.1, fun _ => hr.2 rfl,
              fun _ => (tyClean_iff.1 hr.1).2.2⟩
  | _ => exact hself (Nat.le_refl _)

/-! ## `nfSealed`'s step: the re-run -/


/-- `eval`'s field at fuel `n` (as `MachineClean.eval`, in the generator's form). -/
def FEval (n : Nat) : Prop :=
  ∀ (typed : Bool) (t : Term) (hint given : Option Value) (A : MState), TermClean A.absTy.size t →
    HintClean A.absTy.size hint → OptTyClean A.absTy.size given →
    CleanInA A (Ochr.eval n typed t hint given) (fun r s' => ValClean s'.absTy.size r.1 ∧ OptTyClean s'.absTy.size r.2 ∧
      (∀ P ws, s'.callTyLater = some (P, ws) → TyClean s'.absTy.size P ∧
        ∀ w ∈ ws, ValClean s'.absTy.size w ∧ w.borrowBelowRoot = false) ∧
      -- mc5, job 2: the SECOND clause (`MachineClean.evalRetLF`'s, here in the generated form): the value holds no loan
      -- and no mark (mc11: in every run, the flag dropped since main's D175, D156's two tests in every position)
      r.1.anyAtom loanAtom = false ∧
      -- mc13 (design (α), RULING-mc12-4): and NO BORROW BELOW ITS ROOT (D111, D177: no borrow inside data)
      r.1.borrowBelowRoot = false)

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

/-- The checker's D163 walk is the loan test of "clean" (`NoLoan`): the same atoms. -/
theorem hasLoanOrMark_eq (v : Value) : v.hasLoanOrMark = v.anyAtom loanAtom := by
  unfold Value.hasLoanOrMark; congr 1

/-- D176: no loan, no mark and no borrow, so no loan and no mark. -/
theorem lom_of_lmb {v : Value} (h : v.hasLoanMarkOrBorrow = false) : v.hasLoanOrMark = false := by
  cases e : v.hasLoanOrMark with
  | false => rfl
  | true =>
    have : v.hasLoanMarkOrBorrow = true := Value.anyAtom_mono (fun a ha => by cases a <;> simp_all) v e
    rw [h] at this; cases this

/-- **`nfSealed`'s step**, from `eval`'s field at the fuel below ALONE. A re-run's result is not a borrow type and holds no
loan: D163's two tests at `| some v` (main 6eba343f5: `v matches .tRef _`, `v.hasLoanOrMark`, each an INTERNAL error);
the stuck branch's expansion by a record of the state AFTER the run (`canonNeutral`), clean there by the anchor (F2's
clause), which is why these are not standalone facts about runs from a clean start (mc3's `NfSealedNotRef`,
`NfSealedNoLoan`, deleted by mc4): the state the records are read in is the one `eval`'s field keeps clean. -/
theorem nfSealed_step {n : Nat} (hev : FEval n) : FNfSealed (n + 1) := by
  intro t A ht
  unfold Ochr.nfSealed
  simp only
  split
  · exact cleanInA_bind (cleanInA_fire _ _) fun _ s₁ hs₁ _ => cleanInA_pure _ fun s hs =>
      ⟨valClean_sealed.2 (ht.mono (hs₁.trans hs).le).atoms, rfl, noLoan_sealed.2, noBorrow_sealed.2⟩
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
    refine cleanInA_bind
      (cleanInA_catchStuck (Q := fun (r : Option Value) s => ∀ v, r = some v → ValClean s.absTy.size v)
        (cleanInA_bind (hev false t none none s₁ (ht.mono (Nat.le_trans hsv.le hs₁.le)) (HintClean.none _) (optTyClean_none _))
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
      | some v =>
        -- D163's two door tests (a borrow type; a loan or mark): each an INTERNAL error, else the value
        have herr : ∀ (m : String) (k : PUnit → M Value) (Q : Value → MState → Prop), CleanInA s₄ (err m >>= k) Q :=
          fun m k Q => cleanInA_bind (P := fun _ _ => False) (cleanInA_err m) fun _ _ _ h => h.elim
        dsimp only []
        repeat' first
          | exact herr _ _ _
          | split
        all_goals refine cleanInA_pure _ fun s hs => ⟨(hr v rfl).mono (hs₄.trans hs).le, ?_, fun _ => ?_, fun _ => ?_⟩
        all_goals first
          | (exact nb_of_lmb (by simpa using ‹¬ v.hasLoanMarkOrBorrow = true›))
          | (unfold NoLoan; rw [← hasLoanOrMark_eq]; simpa using ‹¬ v.hasLoanOrMark = true›)
          | (unfold NoLoan; rw [← hasLoanOrMark_eq]; exact lom_of_lmb (by simpa using ‹¬ v.hasLoanMarkOrBorrow = true›))
          | (cases v <;> simp_all [Value.isRefV])
      | none =>
        exact (cleanInA_canonNeutral (valClean_sealed.2 (ht.mono (Nat.le_trans (Nat.le_trans (Nat.le_trans hsv.le hs₁.le)
          hs₃.le) hs₄.le)).atoms)).post' fun r s h => ⟨h.1, h.2.2.1 rfl, fun hl => h.2.1 (noLoan_sealed.2 hl),
            fun hb => h.2.2.2 (noBorrow_sealed.2 hb)⟩


/-! ## `renormV`'s and `renormT`'s steps: the re-normalisation (the same walk as the substitution, no replacement) -/

/-- `renormV`'s field (its postcondition is the substitution's). -/
def FRenormV (n : Nat) : Prop :=
  ∀ (v : Value) (A : MState), ValClean A.absTy.size v → v.borrowBelowRoot = false →
    CleanInA A (Ochr.renormV n v) (fun w s' => SubstVPost v w s')

/-- `renormT`'s field (mc13: and no borrow where the term held none). -/
def FRenormT (n : Nat) : Prop :=
  ∀ (t : Term) (A : MState), TermClean A.absTy.size t →
    CleanInA A (Ochr.renormT n t)
      (fun u s' => TermClean s'.absTy.size u ∧ (t.anyAtom loanAtom = false → u.anyAtom loanAtom = false) ∧
        (t.anyAtom borrowAtom = false → u.anyAtom borrowAtom = false))

theorem renormV_step {n : Nat} (hV : FRenormV n) (hT : FRenormT n) (hN : FNfSealed n) (hE : FMkEqM n) :
    FRenormV (n + 1) := by
  intro v A hv hb
  have hret : ∀ {B : MState} (w : Value), ValClean B.absTy.size w → SubstVPost v w B →
      CleanInA B (pure w : M Value) (fun w s' => SubstVPost v w s') :=
    fun w _ hw => cleanInA_pure _ fun s hs => hw.mono hs.le
  unfold Ochr.renormV
  simp only
  split
  · exact hret v hv ⟨hv, id, fun _ h => h, hb, id⟩
  rename_i hany
  -- the lists: under a flag `L` (the whole value has no loan), each element keeps "clean, and no loan under `L`"; every
  -- element holds no borrow (mc13)
  have hList : ∀ (L : Prop) (cs : List Value) (B : MState),
      (∀ c ∈ cs, ValClean B.absTy.size c ∧ (L → NoLoan c) ∧ c.anyAtom borrowAtom = false) →
      CleanInA B (cs.mapM (Ochr.renormV n)) (fun cs' s => ∀ c ∈ cs', ValClean s.absTy.size c ∧ (L → NoLoan c) ∧
        c.anyAtom borrowAtom = false) :=
    fun L cs B hcs => cleanInA_mapM_mono
      (R := fun (c : Value) (B : MState) => ValClean B.absTy.size c ∧ (L → NoLoan c) ∧ c.anyAtom borrowAtom = false)
      (S := fun (c : Value) (s : MState) => ValClean s.absTy.size c ∧ (L → NoLoan c) ∧ c.anyAtom borrowAtom = false)
      (fun _ _ _ hs h => ⟨h.1.mono hs.le, h.2⟩) (fun _ _ _ hs h => ⟨h.1.mono hs.le, h.2⟩)
      (fun c B h => (hV c B h.1 (bbr_of_noBorrow h.2.2)).post' fun w s hw =>
        ⟨hw.1, fun hL => hw.2.1 (h.2.1 hL), hw.2.2.2.2 h.2.2⟩) cs B
      fun c hc => hcs c hc
  have hSens : ∀ (cs : List Value) (B : MState), (∀ c ∈ cs, SensOk B.absTy.size c ∧ c.anyAtom borrowAtom = false) →
      CleanInA B (cs.mapM (Ochr.renormV n)) (fun cs' s => ∀ c ∈ cs', SensOk s.absTy.size c ∧
        c.anyAtom borrowAtom = false) :=
    fun cs B hcs => cleanInA_mapM_mono
      (R := fun (c : Value) (B : MState) => SensOk B.absTy.size c ∧ c.anyAtom borrowAtom = false)
      (S := fun (c : Value) (s : MState) => SensOk s.absTy.size c ∧ c.anyAtom borrowAtom = false)
      (fun _ _ _ hs h => ⟨h.1.mono hs.le, h.2⟩)
      (fun _ _ _ hs h => ⟨h.1.mono hs.le, h.2⟩)
      (fun c B h => (hV c B h.1.1 (bbr_of_noBorrow h.2)).post' fun w s hw => ⟨hw.sens h.1, hw.2.2.2.2 h.2⟩) cs B
      fun c hc => hcs c hc
  cases v <;> simp only
  all_goals first | (exact hret _ hv ⟨hv, id, fun _ h => h, hb, id⟩) | skip
  case isFalse.succ w =>
    have hb' : w.anyAtom borrowAtom = false := by
      simpa only [Value.borrowBelowRoot, hasBorrow_eq, Value.anyAtom, borrowAtom, Bool.false_or] using hb
    refine cleanInA_bind (hV w A (valClean_succ.1 hv) (bbr_of_noBorrow hb')) fun w' s₁ hs₁ hw' =>
      cleanInA_pure _ fun s hs => ?_
    have hn : (Value.succ w').anyAtom borrowAtom = false := by
      simp only [Value.anyAtom, borrowAtom, Bool.false_or]; exact hw'.2.2.2.2 hb'
    refine ⟨valClean_succ.2 (hw'.1.mono hs.le), fun hl => ?_, fun _ _ => rfl, bbr_of_noBorrow hn, fun _ => hn⟩
    simp only [NoLoan, Value.anyAtom, loanAtom, Bool.false_or] at hl ⊢; exact hw'.2.1 hl
  case isFalse.borrow l w =>
    have hb' : w.anyAtom borrowAtom = false := by simpa only [Value.borrowBelowRoot, hasBorrow_eq] using hb
    refine cleanInA_bind (hV w A (valClean_borrow.1 hv) (bbr_of_noBorrow hb')) fun w' s₁ hs₁ hw' =>
      cleanInA_pure _ fun s hs => ?_
    refine ⟨valClean_borrow.2 (hw'.1.mono hs.le), fun hl => ?_, fun _ _ => rfl, hw'.2.2.2.2 hb', fun h => ?_⟩
    · simp only [NoLoan, Value.anyAtom, loanAtom, Bool.false_or] at hl ⊢; exact hw'.2.1 hl
    · simp [Value.anyAtom, borrowAtom] at h
  case isFalse.gloan l w =>
    have hb' : w.anyAtom borrowAtom = false := by
      simpa only [Value.borrowBelowRoot, hasBorrow_eq, Value.anyAtom, borrowAtom, Bool.false_or] using hb
    refine cleanInA_bind (hV w A (valClean_gloan.1 hv) (bbr_of_noBorrow hb')) fun w' s₁ hs₁ hw' =>
      cleanInA_pure _ fun s hs => ?_
    have hn : (Value.gloan l w').anyAtom borrowAtom = false := by
      simp only [Value.anyAtom, borrowAtom, Bool.false_or]; exact hw'.2.2.2.2 hb'
    refine ⟨valClean_gloan.2 (hw'.1.mono hs.le), fun hl => ?_, fun _ _ => rfl, bbr_of_noBorrow hn, fun _ => hn⟩
    simp [NoLoan, Value.anyAtom, loanAtom] at hl
  case isFalse.tRef B =>
    have hB := valClean_tRef.1 hv
    have hb' : B.anyAtom borrowAtom = false := by
      simpa only [Value.borrowBelowRoot, hasBorrow_eq, Value.anyAtom, borrowAtom, Bool.false_or] using hb
    refine cleanInA_bind (hV B A hB.1 (bbr_of_noBorrow hb')) fun w' s₁ hs₁ hw' => cleanInA_pure _ fun s hs => ?_
    have hn : (Value.tRef w').anyAtom borrowAtom = false := by
      simp only [Value.anyAtom, borrowAtom, Bool.false_or]; exact hw'.2.2.2.2 hb'
    refine ⟨valClean_tRef.2 ((hw'.sens hB).mono hs.le), fun _ => ?_, fun _ h => by simp [Value.isRefV] at h,
      bbr_of_noBorrow hn, fun _ => hn⟩
    simp only [NoLoan, Value.anyAtom, loanAtom, Bool.false_or]; exact hw'.2.1 hB.2.2
  case isFalse.tEq B a b =>
    obtain ⟨hB, ha, hb⟩ := valClean_tEq.1 hv
    have hnb : (B.anyAtom borrowAtom = false ∧ a.anyAtom borrowAtom = false) ∧ b.anyAtom borrowAtom = false := by
      rename_i hbb
      simpa only [Value.borrowBelowRoot, hasBorrow_eq, Value.anyAtom, borrowAtom, Bool.false_or, Bool.or_eq_false_iff]
        using hbb
    refine cleanInA_bind (hV B A hB.1 (bbr_of_noBorrow hnb.1.1)) fun B' s₁ hs₁ hB' => ?_
    refine cleanInA_bind (hV a s₁ (ha.1.mono hs₁.le) (bbr_of_noBorrow hnb.1.2)) fun a' s₂ hs₂ ha' => ?_
    refine cleanInA_bind (hV b s₂ (hb.1.mono (hs₁.trans hs₂).le) (bbr_of_noBorrow hnb.2)) fun b' s₃ hs₃ hb' => ?_
    have t1 := tyClean_iff.2 ⟨(hB'.1.mono (hs₂.trans hs₃).le), hB'.2.1 hB.2.2, hB'.2.2.2.2 hnb.1.1⟩
    have t2 := tyClean_iff.2 ⟨(ha'.1.mono hs₃.le), ha'.2.1 ha.2.2, ha'.2.2.2.2 hnb.1.2⟩
    have t3 := tyClean_iff.2 ⟨hb'.1, hb'.2.1 hb.2.2, hb'.2.2.2.2 hnb.2⟩
    exact (hE B' a' b' s₃ t1 t2.side t3.side).post' fun w s hw =>
      ⟨hw.1.1, fun _ => hw.1.2.2, fun _ _ => hw.1.2.1, bbr_of_noBorrow hw.2, fun _ => hw.2⟩
  case isFalse.tInd k as =>
    have hnb : ∀ c ∈ as, c.anyAtom borrowAtom = false :=
      noBorrow_tInd.1 (by simpa only [Value.borrowBelowRoot, hasBorrow_eq] using hb)
    refine cleanInA_bind (hSens as A fun c hc => ⟨valClean_tInd.1 hv c hc, hnb c hc⟩)
      fun as' s₁ hs₁ has' => cleanInA_pure _ fun s hs => ?_
    have hs' : ∀ c ∈ as', SensOk s.absTy.size c := fun c hc => (has' c hc).1.mono hs.le
    have hn : (Value.tInd k as').anyAtom borrowAtom = false := noBorrow_tInd.2 fun c hc => (has' c hc).2
    exact ⟨valClean_tInd.2 hs', fun _ => noLoan_tInd.2 fun c hc => (hs' c hc).2.2, fun _ _ => rfl,
      bbr_of_noBorrow hn, fun _ => hn⟩
  case isFalse.ind ty c h ps fs =>
    obtain ⟨hps, hfs⟩ := valClean_ind.1 hv
    have hnb := noBorrow_ind.1 (by simpa only [Value.borrowBelowRoot, hasBorrow_eq] using hb)
    refine cleanInA_bind (hSens ps A fun p hp => ⟨hps p hp, hnb.1 p hp⟩) fun ps' s₁ hs₁ hps' => ?_
    refine cleanInA_bind (hList (NoLoan (.ind ty c h ps fs)) fs s₁
      fun f hf => ⟨(hfs f hf).mono hs₁.le, fun hL => (noLoan_ind.1 hL).2 f hf, hnb.2 f hf⟩) fun fs' s₂ hs₂ hfs' => ?_
    have hn : (Value.ind ty c h ps' fs').anyAtom borrowAtom = false :=
      noBorrow_ind.2 ⟨fun p hp => (hps' p hp).2, fun f hf => (hfs' f hf).2.2⟩
    refine cleanInA_pure _ fun s hs => ⟨valClean_ind.2 ⟨fun p hp => (hps' p hp).1.mono (hs₂.trans hs).le,
      fun f hf => (hfs' f hf).1.mono hs.le⟩, fun hL => noLoan_ind.2 ⟨fun p hp => (hps' p hp).1.2.2,
      fun f hf => (hfs' f hf).2.1 hL⟩, fun _ _ => rfl, bbr_of_noBorrow hn, fun _ => hn⟩
  case isFalse.sealed t =>
    have ht := valClean_sealed.1 hv
    have htb : t.anyAtom borrowAtom = false :=
      noBorrow_sealed.1 (by simpa only [Value.borrowBelowRoot, hasBorrow_eq] using hb)
    refine cleanInA_bind (hT t A ⟨ht.1, ht.2, termAnyAtom_bbr_of_nb htb⟩) fun t' s₁ hs₁ ht' => ?_
    refine cleanInA_bind (hN t' s₁ ht'.1) fun w s₂ hs₂ hw => ?_
    exact (cleanInA_canonNeutral hw.1).post' fun w' s h =>
      ⟨h.1, fun hL => h.2.1 (hw.2.2.1 (ht'.2.1 (noLoan_sealed.1 hL))), fun _ _ => h.2.2.1 hw.2.1,
        bbr_of_noBorrow (h.2.2.2 (hw.2.2.2 (ht'.2.2 htb))), fun _ => h.2.2.2 (hw.2.2.2 (ht'.2.2 htb))⟩
  case isFalse.clo cs t rd =>
    obtain ⟨hcs, ht, hrd, hrdl, hcsl, htl⟩ := valClean_clo.1 hv
    have hnb := noBorrow_clo.1 (by simpa only [Value.borrowBelowRoot, hasBorrow_eq] using hb)
    -- F8's clause (mc5): a clean closure / Π-type holds no loan anywhere
    have hL0 : NoLoan (.clo cs t rd) := noLoan_clo.2 ⟨hcsl, htl, hrdl⟩
    refine cleanInA_bind (cleanInA_mapM_mono
      (R := fun (e : DeclInfo × Value) (B : MState) => ValClean B.absTy.size e.2 ∧ NoLoan e.2 ∧
        e.2.anyAtom borrowAtom = false)
      (S := fun (e : DeclInfo × Value) (s : MState) => ValClean s.absTy.size e.2 ∧ NoLoan e.2 ∧
        e.2.anyAtom borrowAtom = false)
      (fun _ _ _ hs h => ⟨h.1.mono hs.le, h.2⟩) (fun _ _ _ hs h => ⟨h.1.mono hs.le, h.2⟩)
      (fun e B h => ?hrd) rd A fun e he => ⟨hrd e he, hrdl e he, hnb.2.2 e he⟩) fun rd' s₁ hs₁ hrd' => ?k
    case hrd =>
      obtain ⟨d, T⟩ := e
      exact cleanInA_bind (hV T B h.1 (bbr_of_noBorrow h.2.2)) fun w _ _ hw =>
        cleanInA_pure _ fun s hs => ⟨hw.1.mono hs.le, hw.2.1 h.2.1, hw.2.2.2.2 h.2.2⟩
    case k =>
      refine cleanInA_bind (hList (NoLoan (.clo cs t rd)) cs s₁
        fun c hc => ⟨(hcs c hc).mono hs₁.le, fun hL => (noLoan_clo.1 hL).1 c hc, hnb.1 c hc⟩) fun cs' s₂ hs₂ hcs' => ?_
      refine cleanInA_bind (hT t s₂ (TermClean.mono (t := t) ⟨ht.1, ht.2, termAnyAtom_bbr_of_nb hnb.2.1⟩
        (hs₁.trans hs₂).le)) fun t' s₃ hs₃ ht' => cleanInA_pure _ fun s hs => ?_
      have hn : (Value.clo cs' t' rd').anyAtom borrowAtom = false :=
        noBorrow_clo.2 ⟨fun c hc => (hcs' c hc).2.2, ht'.2.2 hnb.2.1, fun e he => (hrd' e he).2.2⟩
      refine ⟨valClean_clo.2 ⟨fun c hc => (hcs' c hc).1.mono (hs₃.trans hs).le, (ht'.1.mono hs.le).atoms,
        fun e he => (hrd' e he).1.mono ((hs₂.trans hs₃).trans hs).le, fun e he => (hrd' e he).2.1,
        fun c hc => (hcs' c hc).2.1 hL0, ht'.2.1 htl⟩,
        fun hL => noLoan_clo.2 ⟨fun c hc => (hcs' c hc).2.1 hL, ht'.2.1 (noLoan_clo.1 hL).2.1,
          fun e he => (hrd' e he).2.1⟩, fun _ _ => rfl, bbr_of_noBorrow hn, fun _ => hn⟩
  case isFalse.tPi cs t rd =>
    obtain ⟨hcs, ht, hrd, hrdl, hcsl, htl⟩ := valClean_tPi.1 hv
    have hnb := noBorrow_tPi.1 (by simpa only [Value.borrowBelowRoot, hasBorrow_eq] using hb)
    -- F8's clause (mc5): a clean closure / Π-type holds no loan anywhere
    have hL0 : NoLoan (.tPi cs t rd) := noLoan_tPi.2 ⟨hcsl, htl, hrdl⟩
    refine cleanInA_bind (cleanInA_mapM_mono
      (R := fun (e : DeclInfo × Value) (B : MState) => ValClean B.absTy.size e.2 ∧ NoLoan e.2 ∧
        e.2.anyAtom borrowAtom = false)
      (S := fun (e : DeclInfo × Value) (s : MState) => ValClean s.absTy.size e.2 ∧ NoLoan e.2 ∧
        e.2.anyAtom borrowAtom = false)
      (fun _ _ _ hs h => ⟨h.1.mono hs.le, h.2⟩) (fun _ _ _ hs h => ⟨h.1.mono hs.le, h.2⟩)
      (fun e B h => ?hrd) rd A fun e he => ⟨hrd e he, hrdl e he, hnb.2.2 e he⟩) fun rd' s₁ hs₁ hrd' => ?k
    case hrd =>
      obtain ⟨d, T⟩ := e
      exact cleanInA_bind (hV T B h.1 (bbr_of_noBorrow h.2.2)) fun w _ _ hw =>
        cleanInA_pure _ fun s hs => ⟨hw.1.mono hs.le, hw.2.1 h.2.1, hw.2.2.2.2 h.2.2⟩
    case k =>
      refine cleanInA_bind (hList (NoLoan (.tPi cs t rd)) cs s₁
        fun c hc => ⟨(hcs c hc).mono hs₁.le, fun hL => (noLoan_tPi.1 hL).1 c hc, hnb.1 c hc⟩) fun cs' s₂ hs₂ hcs' => ?_
      refine cleanInA_bind (hT t s₂ (TermClean.mono (t := t) ⟨ht.1, ht.2, termAnyAtom_bbr_of_nb hnb.2.1⟩
        (hs₁.trans hs₂).le)) fun t' s₃ hs₃ ht' => cleanInA_pure _ fun s hs => ?_
      have hn : (Value.tPi cs' t' rd').anyAtom borrowAtom = false :=
        noBorrow_tPi.2 ⟨fun c hc => (hcs' c hc).2.2, ht'.2.2 hnb.2.1, fun e he => (hrd' e he).2.2⟩
      refine ⟨valClean_tPi.2 ⟨fun c hc => (hcs' c hc).1.mono (hs₃.trans hs).le, (ht'.1.mono hs.le).atoms,
        fun e he => (hrd' e he).1.mono ((hs₂.trans hs₃).trans hs).le, fun e he => (hrd' e he).2.1,
        fun c hc => (hcs' c hc).2.1 hL0, ht'.2.1 htl⟩,
        fun hL => noLoan_tPi.2 ⟨fun c hc => (hcs' c hc).2.1 hL, ht'.2.1 (noLoan_tPi.1 hL).2.1,
          fun e he => (hrd' e he).2.1⟩, fun _ _ => rfl, bbr_of_noBorrow hn, fun _ => hn⟩


theorem renormT_step {n : Nat} (hV : FRenormV n) (hT : FRenormT n) : FRenormT (n + 1) := by
  intro t A ht
  have hTL : ∀ (L Lb : Prop) (ts : List Term) (B : MState),
      (∀ u ∈ ts, TermClean B.absTy.size u ∧ (L → u.anyAtom loanAtom = false) ∧ (Lb → u.anyAtom borrowAtom = false)) →
      CleanInA B (ts.mapM (Ochr.renormT n))
        (fun ts' s => ∀ u ∈ ts', TermClean s.absTy.size u ∧ (L → u.anyAtom loanAtom = false) ∧
          (Lb → u.anyAtom borrowAtom = false)) :=
    fun L Lb ts B hts => cleanInA_mapM_mono
      (R := fun (u : Term) (B : MState) => TermClean B.absTy.size u ∧
        (L → u.anyAtom loanAtom = false) ∧ (Lb → u.anyAtom borrowAtom = false))
      (S := fun (u : Term) (s : MState) => TermClean s.absTy.size u ∧ (L → u.anyAtom loanAtom = false) ∧
        (Lb → u.anyAtom borrowAtom = false))
      (fun _ _ _ hs h => ⟨h.1.mono hs.le, h.2⟩) (fun _ _ _ hs h => ⟨h.1.mono hs.le, h.2⟩)
      (fun u B h => (hT u B h.1).post' fun w s hw => ⟨hw.1, fun hL => hw.2.1 (h.2.1 hL), fun hL => hw.2.2 (h.2.2 hL)⟩) ts B
      fun u hu => hts u hu
  unfold Ochr.renormT
  simp only
  split
  · exact cleanInA_pure _ fun s hs => ⟨ht.mono hs.le, id, id⟩
  rename_i hany
  cases t <;> simp only
  all_goals first | (exact cleanInA_pure _ fun s hs => ⟨ht.mono hs.le, id, id⟩) | skip
  case isFalse.val v =>
    have hd := termClean_val.1 ht
    refine cleanInA_bind (hV v A hd.1 hd.2) fun p0 s1 hs1 q0 => ?_
    refine cleanInA_pure _ fun s hs => ⟨termClean_val.2 ⟨q0.1.mono (by clean_facts; omega), q0.2.2.2.1⟩, fun hL => ?_,
      fun hL => ?_⟩
    · simp only [Term.anyAtom] at hL ⊢
      exact q0.2.1 hL
    · simp only [Term.anyAtom] at hL ⊢
      exact q0.2.2.2.2 hL
  case isFalse.assign p u =>
    have hd := (termClean_one (C := fun u => Term.assign p u) (fun _ _ => by simp [Term.anyAtom])).1 ht
    refine cleanInA_bind (hT u A hd) fun p0 s1 hs1 q0 => ?_
    refine cleanInA_pure _ fun s hs => ⟨(termClean_one (C := fun u => Term.assign p u) (fun _ _ => by simp [Term.anyAtom])).2 (q0.1.mono (by clean_facts; omega)), fun hL => ?_, fun hL => ?_⟩
    all_goals
      simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff, Term.anyAtomArms_false_iff] at hL ⊢
      simp_all [NoLoan]
  case isFalse.succ u =>
    have hd := (termClean_one (C := fun u => Term.succ u) (fun _ _ => by simp [Term.anyAtom])).1 ht
    refine cleanInA_bind (hT u A hd) fun p0 s1 hs1 q0 => ?_
    refine cleanInA_pure _ fun s hs => ⟨(termClean_one (C := fun u => Term.succ u) (fun _ _ => by simp [Term.anyAtom])).2 (q0.1.mono (by clean_facts; omega)), fun hL => ?_, fun hL => ?_⟩
    all_goals
      simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff, Term.anyAtomArms_false_iff] at hL ⊢
      simp_all [NoLoan]
  case isFalse.ref u =>
    have hd := (termClean_one (C := fun u => Term.ref u) (fun _ _ => by simp [Term.anyAtom])).1 ht
    refine cleanInA_bind (hT u A hd) fun p0 s1 hs1 q0 => ?_
    refine cleanInA_pure _ fun s hs => ⟨(termClean_one (C := fun u => Term.ref u) (fun _ _ => by simp [Term.anyAtom])).2 (q0.1.mono (by clean_facts; omega)), fun hL => ?_, fun hL => ?_⟩
    all_goals
      simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff, Term.anyAtomArms_false_iff] at hL ⊢
      simp_all [NoLoan]
  case isFalse.letIn h0 u w =>
    have hd := (termClean_two (C := fun u w => Term.letIn h0 u w) (fun _ _ _ => by simp [Term.anyAtom])).1 ht
    refine cleanInA_bind (hT u A hd.1) fun p0 s1 hs1 q0 => ?_
    refine cleanInA_bind (hT w s1 (hd.2.mono (by clean_facts; omega))) fun p1 s2 hs2 q1 => ?_
    refine cleanInA_pure _ fun s hs => ⟨(termClean_two (C := fun u w => Term.letIn h0 u w) (fun _ _ _ => by simp [Term.anyAtom])).2 ⟨q0.1.mono (by clean_facts; omega), q1.1.mono (by clean_facts; omega)⟩, fun hL => ?_, fun hL => ?_⟩
    all_goals
      simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff, Term.anyAtomArms_false_iff] at hL ⊢
      simp_all [NoLoan]
  case isFalse.seq u w =>
    have hd := (termClean_two (C := fun u w => Term.seq u w) (fun _ _ _ => by simp [Term.anyAtom])).1 ht
    refine cleanInA_bind (hT u A hd.1) fun p0 s1 hs1 q0 => ?_
    refine cleanInA_bind (hT w s1 (hd.2.mono (by clean_facts; omega))) fun p1 s2 hs2 q1 => ?_
    refine cleanInA_pure _ fun s hs => ⟨(termClean_two (C := fun u w => Term.seq u w) (fun _ _ _ => by simp [Term.anyAtom])).2 ⟨q0.1.mono (by clean_facts; omega), q1.1.mono (by clean_facts; omega)⟩, fun hL => ?_, fun hL => ?_⟩
    all_goals
      simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff, Term.anyAtomArms_false_iff] at hL ⊢
      simp_all [NoLoan]
  case isFalse.cong u w =>
    have hd := (termClean_two (C := fun u w => Term.cong u w) (fun _ _ _ => by simp [Term.anyAtom])).1 ht
    refine cleanInA_bind (hT u A hd.1) fun p0 s1 hs1 q0 => ?_
    refine cleanInA_bind (hT w s1 (hd.2.mono (by clean_facts; omega))) fun p1 s2 hs2 q1 => ?_
    refine cleanInA_pure _ fun s hs => ⟨(termClean_two (C := fun u w => Term.cong u w) (fun _ _ _ => by simp [Term.anyAtom])).2 ⟨q0.1.mono (by clean_facts; omega), q1.1.mono (by clean_facts; omega)⟩, fun hL => ?_, fun hL => ?_⟩
    all_goals
      simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff, Term.anyAtomArms_false_iff] at hL ⊢
      simp_all [NoLoan]
  case isFalse.ascribe u w =>
    have hd := (termClean_two (C := fun u w => Term.ascribe u w) (fun _ _ _ => by simp [Term.anyAtom])).1 ht
    refine cleanInA_bind (hT u A hd.1) fun p0 s1 hs1 q0 => ?_
    refine cleanInA_bind (hT w s1 (hd.2.mono (by clean_facts; omega))) fun p1 s2 hs2 q1 => ?_
    refine cleanInA_pure _ fun s hs => ⟨(termClean_two (C := fun u w => Term.ascribe u w) (fun _ _ _ => by simp [Term.anyAtom])).2 ⟨q0.1.mono (by clean_facts; omega), q1.1.mono (by clean_facts; omega)⟩, fun hL => ?_, fun hL => ?_⟩
    all_goals
      simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff, Term.anyAtomArms_false_iff] at hL ⊢
      simp_all [NoLoan]
  case isFalse.matchNat p u w =>
    have hd := (termClean_two (C := fun u w => Term.matchNat p u w) (fun _ _ _ => by simp [Term.anyAtom])).1 ht
    refine cleanInA_bind (hT u A hd.1) fun p0 s1 hs1 q0 => ?_
    refine cleanInA_bind (hT w s1 (hd.2.mono (by clean_facts; omega))) fun p1 s2 hs2 q1 => ?_
    refine cleanInA_pure _ fun s hs => ⟨(termClean_two (C := fun u w => Term.matchNat p u w) (fun _ _ _ => by simp [Term.anyAtom])).2 ⟨q0.1.mono (by clean_facts; omega), q1.1.mono (by clean_facts; omega)⟩, fun hL => ?_, fun hL => ?_⟩
    all_goals
      simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff, Term.anyAtomArms_false_iff] at hL ⊢
      simp_all [NoLoan]
  case isFalse.eq a b c =>
    have hd := (termClean_three (C := fun a b c => Term.eq a b c) (fun _ _ _ _ => by simp [Term.anyAtom])).1 ht
    refine cleanInA_bind (hT a A hd.1) fun p0 s1 hs1 q0 => ?_
    refine cleanInA_bind (hT b s1 (hd.2.1.mono (by clean_facts; omega))) fun p1 s2 hs2 q1 => ?_
    refine cleanInA_bind (hT c s2 (hd.2.2.mono (by clean_facts; omega))) fun p2 s3 hs3 q2 => ?_
    refine cleanInA_pure _ fun s hs => ⟨(termClean_three (C := fun a b c => Term.eq a b c) (fun _ _ _ _ => by simp [Term.anyAtom])).2 ⟨q0.1.mono (by clean_facts; omega), q1.1.mono (by clean_facts; omega), q2.1.mono (by clean_facts; omega)⟩, fun hL => ?_, fun hL => ?_⟩
    all_goals
      simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff, Term.anyAtomArms_false_iff] at hL ⊢
      simp_all [NoLoan]
  case isFalse.id a b c =>
    have hd := (termClean_three (C := fun a b c => Term.id a b c) (fun _ _ _ _ => by simp [Term.anyAtom])).1 ht
    refine cleanInA_bind (hT a A hd.1) fun p0 s1 hs1 q0 => ?_
    refine cleanInA_bind (hT b s1 (hd.2.1.mono (by clean_facts; omega))) fun p1 s2 hs2 q1 => ?_
    refine cleanInA_bind (hT c s2 (hd.2.2.mono (by clean_facts; omega))) fun p2 s3 hs3 q2 => ?_
    refine cleanInA_pure _ fun s hs => ⟨(termClean_three (C := fun a b c => Term.id a b c) (fun _ _ _ _ => by simp [Term.anyAtom])).2 ⟨q0.1.mono (by clean_facts; omega), q1.1.mono (by clean_facts; omega), q2.1.mono (by clean_facts; omega)⟩, fun hL => ?_, fun hL => ?_⟩
    all_goals
      simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff, Term.anyAtomArms_false_iff] at hL ⊢
      simp_all [NoLoan]
  case isFalse.pi hs0 ds c =>
    have hd := (termClean_list_one (C := fun ds c => Term.pi hs0 ds c) (fun _ _ _ => by simp [Term.anyAtom])).1 ht
    refine cleanInA_bind (hTL (Term.anyAtom loanAtom (Term.pi hs0 ds c) = false) (Term.anyAtom borrowAtom (Term.pi hs0 ds c) = false) ds A (fun t ht => ⟨(hd.1 t ht).mono (by clean_facts; omega), fun hL => by simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff] at hL; simp_all, fun hL => by simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff] at hL; simp_all⟩)) fun p0 s1 hs1 q0 => ?_
    refine cleanInA_bind (hT c s1 (hd.2.mono (by clean_facts; omega))) fun p1 s2 hs2 q1 => ?_
    refine cleanInA_pure _ fun s hs => ⟨(termClean_list_one (C := fun ds c => Term.pi hs0 ds c) (fun _ _ _ => by simp [Term.anyAtom])).2 ⟨fun t ht => (q0 t ht).1.mono (by clean_facts; omega), q1.1.mono (by clean_facts; omega)⟩, fun hL => ?_, fun hL => ?_⟩
    all_goals
      first | have qq0 := fun a ha => (q0 a ha).2.1 hL | have qq0 := fun a ha => (q0 a ha).2.2 hL
      clear q0
      simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff, Term.anyAtomArms_false_iff] at hL ⊢
      simp_all [NoLoan]
  case isFalse.fix h0 hs0 ds c d0 b =>
    have hd := (termClean_list_two (C := fun ds c b => Term.fix h0 hs0 ds c d0 b) (fun _ _ _ _ => by simp [Term.anyAtom])).1 ht
    refine cleanInA_bind (hTL (Term.anyAtom loanAtom (Term.fix h0 hs0 ds c d0 b) = false) (Term.anyAtom borrowAtom (Term.fix h0 hs0 ds c d0 b) = false) ds A (fun t ht => ⟨(hd.1 t ht).mono (by clean_facts; omega), fun hL => by simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff] at hL; simp_all, fun hL => by simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff] at hL; simp_all⟩)) fun p0 s1 hs1 q0 => ?_
    refine cleanInA_bind (hT c s1 (hd.2.1.mono (by clean_facts; omega))) fun p1 s2 hs2 q1 => ?_
    refine cleanInA_bind (hT b s2 (hd.2.2.mono (by clean_facts; omega))) fun p2 s3 hs3 q2 => ?_
    refine cleanInA_pure _ fun s hs => ⟨(termClean_list_two (C := fun ds c b => Term.fix h0 hs0 ds c d0 b) (fun _ _ _ _ => by simp [Term.anyAtom])).2 ⟨fun t ht => (q0 t ht).1.mono (by clean_facts; omega), q1.1.mono (by clean_facts; omega), q2.1.mono (by clean_facts; omega)⟩, fun hL => ?_, fun hL => ?_⟩
    all_goals
      first | have qq0 := fun a ha => (q0 a ha).2.1 hL | have qq0 := fun a ha => (q0 a ha).2.2 hL
      clear q0
      simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff, Term.anyAtomArms_false_iff] at hL ⊢
      simp_all [NoLoan]
  case isFalse.call f as hd0 =>
    have hd := (termClean_one_list (C := fun f as => Term.call f as hd0) (fun _ _ _ => by simp [Term.anyAtom])).1 ht
    refine cleanInA_bind (hT f A hd.1) fun p0 s1 hs1 q0 => ?_
    refine cleanInA_bind (hTL (Term.anyAtom loanAtom (Term.call f as hd0) = false) (Term.anyAtom borrowAtom (Term.call f as hd0) = false) as s1 (fun t ht => ⟨(hd.2 t ht).mono (by clean_facts; omega), fun hL => by simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff] at hL; simp_all, fun hL => by simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff] at hL; simp_all⟩)) fun p1 s2 hs2 q1 => ?_
    refine cleanInA_pure _ fun s hs => ⟨(termClean_one_list (C := fun f as => Term.call f as hd0) (fun _ _ _ => by simp [Term.anyAtom])).2 ⟨q0.1.mono (by clean_facts; omega), fun t ht => (q1 t ht).1.mono (by clean_facts; omega)⟩, fun hL => ?_, fun hL => ?_⟩
    all_goals
      first | have qq1 := fun a ha => (q1 a ha).2.1 hL | have qq1 := fun a ha => (q1 a ha).2.2 hL
      clear q1
      simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff, Term.anyAtomArms_false_iff] at hL ⊢
      simp_all [NoLoan]
  case isFalse.prim nm as =>
    have hd := (termClean_list (C := fun as => Term.prim nm as) (fun _ _ => by simp [Term.anyAtom])).1 ht
    refine cleanInA_bind (hTL (Term.anyAtom loanAtom (Term.prim nm as) = false) (Term.anyAtom borrowAtom (Term.prim nm as) = false) as A (fun t ht => ⟨(hd t ht).mono (by clean_facts; omega), fun hL => by simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff] at hL; simp_all, fun hL => by simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff] at hL; simp_all⟩)) fun p0 s1 hs1 q0 => ?_
    refine cleanInA_pure _ fun s hs => ⟨(termClean_list (C := fun as => Term.prim nm as) (fun _ _ => by simp [Term.anyAtom])).2 (fun t ht => (q0 t ht).1.mono (by clean_facts; omega)), fun hL => ?_, fun hL => ?_⟩
    all_goals
      first | have qq0 := fun a ha => (q0 a ha).2.1 hL | have qq0 := fun a ha => (q0 a ha).2.2 hL
      clear q0
      simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff, Term.anyAtomArms_false_iff] at hL ⊢
      simp_all [NoLoan]
  case isFalse.tind nm as =>
    have hd := (termClean_list (C := fun as => Term.tind nm as) (fun _ _ => by simp [Term.anyAtom])).1 ht
    refine cleanInA_bind (hTL (Term.anyAtom loanAtom (Term.tind nm as) = false) (Term.anyAtom borrowAtom (Term.tind nm as) = false) as A (fun t ht => ⟨(hd t ht).mono (by clean_facts; omega), fun hL => by simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff] at hL; simp_all, fun hL => by simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff] at hL; simp_all⟩)) fun p0 s1 hs1 q0 => ?_
    refine cleanInA_pure _ fun s hs => ⟨(termClean_list (C := fun as => Term.tind nm as) (fun _ _ => by simp [Term.anyAtom])).2 (fun t ht => (q0 t ht).1.mono (by clean_facts; omega)), fun hL => ?_, fun hL => ?_⟩
    all_goals
      first | have qq0 := fun a ha => (q0 a ha).2.1 hL | have qq0 := fun a ha => (q0 a ha).2.2 hL
      clear q0
      simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff, Term.anyAtomArms_false_iff] at hL ⊢
      simp_all [NoLoan]
  case isFalse.ctor ty0 c0 h0 ps as =>
    have hd := (termClean_list_list (C := fun ps as => Term.ctor ty0 c0 h0 ps as) (fun _ _ _ => by simp [Term.anyAtom])).1 ht
    refine cleanInA_bind (hTL (Term.anyAtom loanAtom (Term.ctor ty0 c0 h0 ps as) = false) (Term.anyAtom borrowAtom (Term.ctor ty0 c0 h0 ps as) = false) ps A (fun t ht => ⟨(hd.1 t ht).mono (by clean_facts; omega), fun hL => by simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff] at hL; simp_all, fun hL => by simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff] at hL; simp_all⟩)) fun p0 s1 hs1 q0 => ?_
    refine cleanInA_bind (hTL (Term.anyAtom loanAtom (Term.ctor ty0 c0 h0 ps as) = false) (Term.anyAtom borrowAtom (Term.ctor ty0 c0 h0 ps as) = false) as s1 (fun t ht => ⟨(hd.2 t ht).mono (by clean_facts; omega), fun hL => by simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff] at hL; simp_all, fun hL => by simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff] at hL; simp_all⟩)) fun p1 s2 hs2 q1 => ?_
    refine cleanInA_pure _ fun s hs => ⟨(termClean_list_list (C := fun ps as => Term.ctor ty0 c0 h0 ps as) (fun _ _ _ => by simp [Term.anyAtom])).2 ⟨fun t ht => (q0 t ht).1.mono (by clean_facts; omega), fun t ht => (q1 t ht).1.mono (by clean_facts; omega)⟩, fun hL => ?_, fun hL => ?_⟩
    all_goals
      first | have qq0 := fun a ha => (q0 a ha).2.1 hL | have qq0 := fun a ha => (q0 a ha).2.2 hL
      first | have qq1 := fun a ha => (q1 a ha).2.1 hL | have qq1 := fun a ha => (q1 a ha).2.2 hL
      clear q0 q1
      simp only [Term.anyAtom, Bool.or_eq_false_iff, Term.anyAtomList_false_iff, Term.anyAtomArms_false_iff] at hL ⊢
      simp_all [NoLoan]
  case isFalse.matchInd p ty0 as =>
    have hd := (termClean_arms (C := fun as => Term.matchInd p ty0 as) (fun _ _ => by simp [Term.anyAtom])).1 ht
    refine cleanInA_bind (cleanInA_mapM_mono
      (R := fun (e : Hint × Term) (B : MState) => TermClean B.absTy.size e.2 ∧
        (Term.anyAtom loanAtom (Term.matchInd p ty0 as) = false → e.2.anyAtom loanAtom = false) ∧
        (Term.anyAtom borrowAtom (Term.matchInd p ty0 as) = false → e.2.anyAtom borrowAtom = false))
      (S := fun (e : Hint × Term) (s : MState) => TermClean s.absTy.size e.2 ∧
        (Term.anyAtom loanAtom (Term.matchInd p ty0 as) = false → e.2.anyAtom loanAtom = false) ∧
        (Term.anyAtom borrowAtom (Term.matchInd p ty0 as) = false → e.2.anyAtom borrowAtom = false))
      (fun _ _ _ hs h => ⟨h.1.mono hs.le, h.2⟩) (fun _ _ _ hs h => ⟨h.1.mono hs.le, h.2⟩)
      (fun e B h => ?hrd) as A fun e he => ⟨hd e he, fun hL => by
        simp only [Term.anyAtom, Term.anyAtomArms_false_iff] at hL; exact hL e he, fun hL => by
        simp only [Term.anyAtom, Term.anyAtomArms_false_iff] at hL; exact hL e he⟩) fun p0 s1 hs1 q0 => ?k
    case hrd =>
      obtain ⟨hh, a⟩ := e
      exact cleanInA_bind (hT a B h.1) fun w _ _ hw =>
        cleanInA_pure _ fun s hs => ⟨hw.1.mono hs.le, fun hL => hw.2.1 (h.2.1 hL), fun hL => hw.2.2 (h.2.2 hL)⟩
    case k =>
      refine cleanInA_pure _ fun s hs => ⟨(termClean_arms (C := fun as => Term.matchInd p ty0 as) (fun _ _ => by simp [Term.anyAtom])).2 (fun t ht => (q0 t ht).1.mono (by clean_facts; omega)), fun hL => ?_, fun hL => ?_⟩
      · simp only [Term.anyAtom, Term.anyAtomArms_false_iff]
        exact fun e he => (q0 e he).2.1 hL
      · simp only [Term.anyAtom, Term.anyAtomArms_false_iff]
        exact fun e he => (q0 e he).2.2 hL


end Ochr.Meaning.Steps.Form.Master
