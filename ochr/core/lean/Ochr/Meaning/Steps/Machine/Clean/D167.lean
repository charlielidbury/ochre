import Ochr.Meaning.Steps.Machine.Clean.LeafKeeps

/-!
# D167's tests as facts (mc6, 2026-12-08)

D167 (main d813005f5, 344b7142b) tests, with an internal error, every place the checker builds a closure or a Π-type from
new captures or new code (the evaluator's `fix` and `pi` arms, the stuck block's function in `closeBlock`) and the one
place it reads a type off a text instead of evaluating it (`sealedType?`'s cell branch): each holds no loan and no mark
(`Value.hasLoanOrMark`, D156's walk). Here the tests become facts by unfolding at the assertions:

* `fixPiNoLoan : FixPiNoLoan` (the stand-in mc5 stated in `Clean/Subst.lean`, FINDING F8, RULING-mc5-7): a successful run
  of the evaluator's closure former or Π-type former returns a value and a type holding no loan and no mark. The `fix`
  arm tests the whole closure `v`; its returned type is built from `v`'s captures, recorded types and the CAPTURED code's
  parameter types and codomain (`capture` of a `fix` returns a `fix`: `retK_capture_fix`), so it is among `v`'s parts.
* `sealedTypeQ_step`: `sealedType?`'s step of the machine-clean induction (F9 was its counterexample before D167).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Machine

/-! ## `capture` of a closure's code returns a closure's code -/

/-- A closure's code: a `fix`. -/
def IsFixT (t : Term) : Prop := ∃ f hs ds c d b, t = .fix f hs ds c d b

theorem isFixT_inlineReads {t : Term} (h : IsFixT t) (o : Nat) (u : Term) (c : Nat) :
    IsFixT (t.inlineReads o u c) := by
  obtain ⟨f, hs, ds, c', d, b, rfl⟩ := h
  exact ⟨_, _, _, _, _, _, by rw [Term.inlineReads]⟩

theorem isFixT_mapFree {t : Term} (h : IsFixT t) (g : Nat → Nat → Place) (c : Nat) : IsFixT (t.mapFree g c) := by
  obtain ⟨f, hs, ds, c', d, b, rfl⟩ := h
  exact ⟨_, _, _, _, _, _, by rw [Term.mapFree]⟩

theorem isFixT_foldl {β : Type} (g : Term → β → Term) (hg : ∀ u x, IsFixT u → IsFixT (g u x)) (xs : Array β)
    {t : Term} (ht : IsFixT t) : IsFixT (xs.foldl g t) :=
  Array.foldl_induction (motive := fun _ u => IsFixT u) ht fun _ u hu => hg u _ hu

/-- **`capture` of a `fix` returns a `fix`** (its reads of a function under check inlined, its free variables renumbered:
both rebuild the term's outer former). -/
theorem retK_capture_fix (n : Nat) {t : Term} (ht : IsFixT t) :
    RetK (Ochr.capture n t) (fun r => IsFixT r.2.1) := by
  cases n with
  | zero => unfold Ochr.capture; exact RetK.exhausted'
  | succ n =>
    unfold Ochr.capture
    simp only
    repeat' first
      | exact RetK.err'
      | exact RetK.exhausted'
      | exact RetK.err_bind
      | exact RetK.pure' (isFixT_mapFree (isFixT_foldl _ (fun u ⟨_, _⟩ hu => isFixT_inlineReads hu _ _ _) _ ht) _ _)
      | refine RetK.bind' fun _ => ?_
      | refine RetK.ite' ?_ ?_
      | split

/-! ## The closure former's returned type is among the closure's parts -/

theorem hasLoanOrMark_tPi_of_clo {cs : List Value} {f : Hint} {hs hs' : List Hint} {ds : List Term} {c : Term}
    {d : Option Nat} {b : Term} {rd : List (DeclInfo × Value)}
    (h : (Value.clo cs (.fix f hs ds c d b) rd).hasLoanOrMark = false) :
    (Value.tPi cs (.pi hs' ds c) rd).hasLoanOrMark = false := by
  unfold Value.hasLoanOrMark at h ⊢
  rw [Value.anyAtom.eq_def] at h
  rw [Value.anyAtom.eq_def]
  simp only [Term.anyAtom, Bool.or_eq_false_iff, Bool.false_or] at h ⊢
  exact ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩

theorem nb_tPi_of_clo {cs : List Value} {f : Hint} {hs hs' : List Hint} {ds : List Term} {c : Term}
    {d : Option Nat} {b : Term} {rd : List (DeclInfo × Value)}
    (h : (Value.clo cs (.fix f hs ds c d b) rd).anyAtom borrowAtom = false) :
    (Value.tPi cs (.pi hs' ds c) rd).anyAtom borrowAtom = false := by
  rw [Value.anyAtom.eq_def] at h
  rw [Value.anyAtom.eq_def]
  simp only [Term.anyAtom, Bool.or_eq_false_iff, Bool.false_or, borrowAtom] at h ⊢
  exact ⟨⟨h.1.1, h.1.2.1⟩, h.2⟩

/-- What D167's two former tests give: the value and the type returned hold no loan and no mark; and (mc13, D177's
widened walk) no borrow. -/
def LoanFreeOut (r : Value × Option Value) : Prop :=
  r.1.hasLoanOrMark = false ∧ (∀ T, r.2 = some T → T.hasLoanOrMark = false) ∧
    r.1.anyAtom borrowAtom = false ∧ ∀ T, r.2 = some T → T.anyAtom borrowAtom = false

/-! ## The evaluator's two formers (D167's tests in the `fix` and `pi` arms) -/


/-- D177's widened test (main, mc12's merge): no loan, no mark and no borrow, so no loan and no mark. -/
theorem lom_of_not_lmb {v : Value} (h : ¬ v.hasLoanMarkOrBorrow = true) : v.hasLoanOrMark = false := by
  cases e : v.hasLoanOrMark with
  | false => rfl
  | true => exact absurd (Value.anyAtom_mono (fun a ha => by cases a <;> simp_all) v e) h

/-- D177's walk found nothing: no borrow (mc13). -/
theorem nb_of_not_lmb {v : Value} (h : ¬ v.hasLoanMarkOrBorrow = true) : v.anyAtom borrowAtom = false :=
  nb_of_lmb (by simpa using h)

set_option maxHeartbeats 1000000 in
/-- **The closure former's test** (D167, the evaluator's `fix` arm): the closure returned (or `⋆`) holds no loan and no
mark, nor does its Π-type. -/
theorem retK_evalCore_fix (n : Nat) (typed : Bool) (f : Hint) (hs : List Hint) (ds : List Term) (c : Term)
    (d : Option Nat) (b : Term) (hint given : Option Value) :
    RetK (Ochr.evalCore n typed (.fix f hs ds c d b) hint given) LoanFreeOut := by
  cases n with
  | zero => unfold Ochr.evalCore; exact RetK.exhausted'
  | succ n =>
    unfold Ochr.evalCore
    simp only [Term.placeOperand?]
    repeat' first
      | exact RetK.err'
      | exact RetK.exhausted'
      | exact RetK.err_bind
      | (refine RetK.bind_of (retK_capture_fix _ ⟨_, _, _, _, _, _, rfl⟩) fun r hr => ?_
         obtain ⟨cs, t', rd, kept⟩ := r
         obtain ⟨f', hs', ds', c', d', b', h⟩ := hr
         simp only at h; subst h; simp only)
      | split
      | (rw [pure_bind])
      | refine RetK.bind' fun _ => ?_
    all_goals
      have hlmb := ‹¬ (Value.clo cs (Term.fix f' hs' ds' c' d' b') rd).hasLoanMarkOrBorrow = true›
      have hno : (Value.clo cs (Term.fix f' hs' ds' c' d' b') rd).hasLoanOrMark = false := lom_of_not_lmb hlmb
      have hnb := nb_of_not_lmb hlmb
      refine RetK.pure' ⟨?_, ?_, ?_, ?_⟩
      · first | rfl | exact hno
      · rintro T ⟨⟩; exact hasLoanOrMark_tPi_of_clo hno
      · first | rfl | exact hnb
      · rintro T ⟨⟩; exact nb_tPi_of_clo hnb

set_option maxHeartbeats 1000000 in
/-- **The Π-type former's test** (D167, the evaluator's `pi` arm): the Π-type returned holds no loan and no mark. -/
theorem retK_evalCore_pi (n : Nat) (typed : Bool) (hs : List Hint) (ds : List Term) (c : Term)
    (hint given : Option Value) :
    RetK (Ochr.evalCore n typed (.pi hs ds c) hint given) LoanFreeOut := by
  cases n with
  | zero => unfold Ochr.evalCore; exact RetK.exhausted'
  | succ n =>
    unfold Ochr.evalCore
    simp only [Term.placeOperand?]
    repeat' first
      | exact RetK.err'
      | exact RetK.exhausted'
      | exact RetK.err_bind
      | split
      | (rw [pure_bind])
      | (rw [map_eq_pure_bind])
      | (rw [bind_assoc])
      | refine RetK.bind' fun _ => ?_
    all_goals
      refine RetK.pure' ⟨lom_of_not_lmb ‹¬ (Value.tPi _ _ _).hasLoanMarkOrBorrow = true›, ?_,
        nb_of_not_lmb ‹¬ (Value.tPi _ _ _).hasLoanMarkOrBorrow = true›, ?_⟩
      all_goals first
        | (rintro T ⟨⟩; done)
        | (rintro T ⟨⟩; rfl)


/-- What a successful run returns, from the run's `RetK` (as `TopKeeps`' `RetK.runs`, which this lane does not import). -/
theorem _root_.Ochr.Meaning.Steps.Machine.RetK.runs' {α : Type} {x : M α} {P : α → Prop} (h : RetK x P) {st st' : MState} {b : Nat} {a : α}
    (hr : Runs x st b a st') : P a := by
  obtain ⟨L, left, log, hr⟩ := hr
  have key : runMachineL x st b L = (match DecideScope.runAll x st ⟨b⟩ L with
      | ((r, fl), log) => ((match r with
        | .error e => Outcome.exhausted e.msg
        | .ok (.error f) => .fail f
        | .ok (.ok (a, st')) => .ok a st'), fl.left, log)) := rfl
  rw [key] at hr
  rcases e : DecideScope.runAll x st ⟨b⟩ L with ⟨⟨e₁ | e₁ | ⟨a', s₁⟩, f₁⟩, l₁⟩ <;> rw [e] at hr
  · simp at hr
  · simp at hr
  · simp only [Prod.mk.injEq, Outcome.ok.injEq] at hr
    obtain ⟨⟨rfl, -⟩, -⟩ := hr
    exact h.run st ⟨b⟩ L a' s₁ f₁ l₁ e

/-- **The stand-in `FixPiNoLoan` is a theorem** (D167, main d813005f5): by unfolding the evaluator at its two formers'
tests. Nothing assumed. -/
theorem fixPiNoLoan : FixPiNoLoan := by
  intro n typed t hint given s b r s' ht hr
  rcases ht with ⟨f, hs, ds, c, d, body, rfl⟩ | ⟨hs, ds, c, rfl⟩
  · exact ⟨((retK_evalCore_fix n typed f hs ds c d body hint given).runs' hr).1,
      ((retK_evalCore_fix n typed f hs ds c d body hint given).runs' hr).2.1⟩
  · exact ⟨((retK_evalCore_pi n typed hs ds c hint given).runs' hr).1,
      ((retK_evalCore_pi n typed hs ds c hint given).runs' hr).2.1⟩

/-! ## A sealed program's text: its parts -/

theorem anyAtom_unHead (P : Value → Bool) (t : Term) : t.unHead.anyAtom P = t.anyAtom P := by
  induction t using Term.unHead.induct <;> unfold Term.unHead <;> (try split) <;> simp_all [Term.anyAtom]

theorem anyAtom_letChain (P : Value → Bool) (t : Term) :
    ∀ u ∈ t.letChain.1, u.anyAtom P = true → t.anyAtom P = true := by
  induction t using Term.letChain.induct <;> unfold Term.letChain <;> (try split) <;> simp_all [Term.anyAtom]
  all_goals first
    | (rename_i ih _; intro x hx hP; rcases hx with hx | rfl
       · exact Or.inr (ih x hx hP)
       · exact Or.inl hP)
    | (rename_i ih; intro x hx hP; exact Or.inr (ih x hx hP))

/-! ## `sealedType?`'s step -/

theorem termClean_letChain {n : Nat} {t u : Term} {i : Nat} (ht : TermClean n t) (hu : t.letChain.fst[i]? = some u) :
    TermClean n u :=
  ht.of_sub fun P h => anyAtom_letChain P t u (List.mem_of_getElem? hu) h

/-- The cell's type `sealedType?` reads off a text, tested by D167: a clean TYPE. -/
theorem tyClean_sealedCell {n : Nat} {t : Term} {i : Nat} {v T : Value} (ht : TermClean n t)
    (htb : t.anyAtom borrowAtom = false)
    (hb : t.letChain.fst[i]? = some ((Term.val v).ascribe (Term.val T))) (hT : ¬ T.hasLoanOrMark = true) :
    TyClean n T := by
  have hc : TermClean n (.val T) :=
    (termClean_letChain ht hb).of_sub fun P h => by
      simp only [Term.anyAtom, Bool.or_eq_true] at h ⊢; exact Or.inr h
  -- mc13: the text holds no borrow (a sealed value's, with Ω's root clause), so neither does the cell's type
  have hTb : T.anyAtom borrowAtom = false := by
    cases e : T.anyAtom borrowAtom
    · rfl
    · have h1 : ((Term.val v).ascribe (Term.val T)).anyAtom borrowAtom = true := by
        simp only [Term.anyAtom, Bool.or_eq_true]; exact Or.inr e
      rw [anyAtom_letChain borrowAtom t _ (List.mem_of_getElem? hb) h1] at htb; cases htb
  exact tyClean_iff.2 ⟨(termClean_val.1 hc).1, by unfold NoLoan; rw [← hasLoanOrMark_eq]; simpa using hT, hTb⟩

theorem tyClean_of_tRef {n : Nat} {T : Value} (h : TyClean n (.tRef T)) : TyClean n T := by
  have h' := valClean_tRef.1 (tyClean_iff.1 h).1
  exact tyClean_iff.2 ⟨h'.1, h'.2.2, by
    simpa only [hasBorrow_eq, Value.anyAtom, borrowAtom, Bool.false_or] using (tyClean_iff.1 h).2.2⟩

set_option maxHeartbeats 1000000 in
/-- **`sealedType?`'s step** (mc6): the type of a sealed program is a clean TYPE. A text holding a loan is not run: the
cell's ascribed type is D167's test (F9 was its counterexample before D167), a bound value's type is `valType?`'s field,
the head's codomain `sealedResultType?`'s (its role raised to a clean type if any); otherwise the unheaded text is
evaluated, typed, at a cleared state (`eval`'s field). -/
theorem sealedTypeQ_step {nf : Nat} (hE : FEval nf)
    (hV : ∀ (v : Value), ∀ S₀ : MState, ValClean S₀.absTy.size v → v.borrowBelowRoot = false →
      CleanInA S₀ (Ochr.valType? nf v) (fun r s' => OptTyClean s'.absTy.size r))
    (hR : ∀ (t : Term), ∀ S₀ : MState, TermClean S₀.absTy.size t →
      CleanInA S₀ (Ochr.sealedResultType? nf t) (fun r s' => OptTyClean s'.absTy.size r)) :
    ∀ (t : Term), ∀ S₀ : MState, TermClean S₀.absTy.size t → t.anyAtom borrowAtom = false →
      CleanInA S₀ (Ochr.sealedType? (nf + 1) t) (fun r s' => OptTyClean s'.absTy.size r) := by
  intro t A ht htb
  have hmono : CMono (fun (r : Option Value) (s' : MState) => OptTyClean s'.absTy.size r) :=
    fun _ _ _ h hq => hq.mono h
  unfold Ochr.sealedType?
  refine cleanInA_privately hmono fun B hB => ?_
  have htB : TermClean B.absTy.size t := ht.mono hB
  clear ht hB
  simp only
  split
  · repeat' (first
      | exact cleanInA_err _
      | exact cleanInA_pure _ fun _ _ => optTyClean_none _
      | (refine cleanInA_bind (P := fun _ _ => False) (cleanInA_err _) fun _ _ _ h => h.elim)
      | split)
    -- the cell's type read off the text: tested by D167, an embedded value of the text
    case h_1.isFalse => exact cleanInA_pure _ fun s hs => OptTyClean.some' ((tyClean_sealedCell htB htb ‹_› ‹_›).mono hs.le)
    -- a bound value's type
    case h_2 => exact hV _ _ (termClean_val.1 (termClean_letChain htB ‹_›)).1 (termClean_val.1 (termClean_letChain htB ‹_›)).2
    -- a borrow result's content: the head's declared codomain, a borrow type; its content
    case h_1 =>
      refine cleanInA_bind (hR _ B (termClean_letChain htB ‹_›)) fun r s₁ hs₁ hr => cleanInA_pure _ fun s hs => ?_
      split
      · exact OptTyClean.some' ((tyClean_of_tRef (hr _ rfl)).mono hs.le)
      · exact optTyClean_none _
    -- a result form: the head's declared codomain
    case h_3 => exact hR _ B htB
  · refine cleanInA_bind (cleanInA_modify fun s hs => ?mod) fun _ s₁ hs₁ _ => ?rest
    case mod =>
      refine ⟨⟨hs.grows.globals, hs.grows.inds, hs.grows.size, hs.grows.old, hs.grows.nextAbs, hs.grows.nextLoan⟩,
        hs.le, hs.anchorClean, ?_, hs.erased⟩
      have h := StClean.of_env (E := #[{}]) hs.clean fun fr hfr => Or.inr (by
        simp at hfr; subst hfr; exact ⟨by simp, by simp⟩)
      unfold StClean at h ⊢
      refine ⟨h.1, h.2.1, ?_, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1, h.2.2.2.2.2.2.1, h.2.2.2.2.2.2.2.1, ?_⟩
      · intro G hG
        cases hG
      · -- the [Rec] stack with its tests off (D135): the functions and their entries unchanged
        intro r hr
        simp only [List.mem_map] at hr
        obtain ⟨r', hr', rfl⟩ := hr
        exact h.2.2.2.2.2.2.2.2 r' hr'
    case rest =>
      have htU : TermClean s₁.absTy.size t.unHead :=
        (htB.mono hs₁.le).of_sub fun P h => by rw [anyAtom_unHead] at h; exact h
      refine cleanInA_bind (hE true t.unHead none none s₁ htU (HintClean.none _) (optTyClean_none _)) fun r s₂ hs₂ hr => ?_
      exact cleanInA_pure _ fun s hs => hr.2.1.mono hs.le
end Ochr.Meaning.Steps.Form.Master
