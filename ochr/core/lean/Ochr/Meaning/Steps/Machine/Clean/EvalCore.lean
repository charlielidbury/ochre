import Ochr.Meaning.Steps.Machine.Clean.IH

/-!
# The evaluator's core by hand (mc6, job 2; RULING-mc6-3)

`evalCore`'s step of the machine-clean induction, arm by arm: one lemma per arm (`ecArm_*`), each from the induction
hypothesis at the fuel below (`MachineCleanIH nf`), the arm reached by unfolding `evalCore` at that constructor. The
step is their assembly by cases on the term. The walk (`clean_walk`) times out on the whole function; per arm it is
small.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Machine

variable {nf : Nat}

/-- `evalCore`'s field's statement at one term (its step at `nf + 1`). -/
abbrev ECArm (nf : Nat) (t : Term) : Prop :=
  ∀ (typed : Bool) (hint given : Option Value) (A : MState), TermClean A.absTy.size t → OptTyClean A.absTy.size hint →
    OptTyClean A.absTy.size given → CleanInA A (Ochr.evalCore (nf + 1) typed t hint given)
      (fun r s' => ValClean s'.absTy.size r.1 ∧ OptTyClean s'.absTy.size r.2)

/-- `tick` (the fuel, below the state) keeps every anchor. -/
@[cleanA] theorem cleanInA_tick {A : MState} : CleanInA A tick (fun _ _ => True) := by
  intro s ⟨n⟩ l a s' f' l' hs h
  rw [runAll_tick] at h
  cases n with
  | zero => cases h
  | succ k => cases h; exact ⟨hs, trivial⟩

theorem optTyClean_getD {n : Nat} {a : Option Value} {T : Value} (ha : OptTyClean n a) (hT : TyClean n T) :
    OptTyClean n (some (a.getD T)) := by
  cases a with
  | none => exact OptTyClean.some' hT
  | some T' => exact OptTyClean.some' (ha _ rfl)

theorem keep_isPropV (n : Nat) (T : Value) : Slice.Keep (isPropV n T) :=
  (Slice.decideKeep n).2.2.2.2.2.2.2.2.2.2.2.2.2.2.2.1 T

theorem optTyClean_orElse {n : Nat} {a b : Option Value} (ha : OptTyClean n a) (hb : OptTyClean n b) :
    OptTyClean n (a.orElse fun _ => b) := by
  cases a with
  | none => exact hb
  | some T' => exact ha

set_option maxHeartbeats 1000000 in
/-- **(1) The embedded value.** -/
theorem ecArm_val (ih : MachineCleanIH nf) (v : Value) : ECArm nf (.val v) := by
  intro typed hint given A ht hh hg
  have hv : ValClean A.absTy.size v := termClean_val.1 ht
  unfold Ochr.evalCore
  simp only [Term.placeOperand?]
  clean_walk ih
  all_goals (try dsimp only)
  all_goals try first
    | clean_go
    | exact optTyClean_orElse (by clean_go) (by clean_go)
    | exact optTyClean_getD (by clean_go) (by clean_go)
    | exact cleanInA_of_keep (keep_isPropV _ _) fun _ _ _ => by clean_go
    | (refine optTyClean_getD (by clean_go) (TyClean.mono ((‹OptTyClean _ (some _)›) _ rfl) ?_); clean_facts; omega)

/-- A run's postcondition from a clean run's conditional one and the run's `RetK`. -/
theorem cleanInA_of_retK {A : MState} {α : Type} {x : M α} {Q : α → MState → Prop} {P : α → Prop}
    (hc : CleanInA A x (fun r s => P r → Q r s)) (hr : RetK x P) : CleanInA A x Q := by
  intro s f l a s' f' l' hs e
  obtain ⟨h1, h2⟩ := hc s f l a s' f' l' hs e
  exact ⟨h1, h2 (hr.run s f l a s' f' l' e)⟩

/-- A Π-type built from clean parts and holding no loan or mark (D167's test) is a clean TYPE. -/
theorem tyClean_tPi_of {n : Nat} {cs : List Value} {t : Term} {rd : List (DeclInfo × Value)}
    (hcs : ∀ c ∈ cs, ValClean n c) (ht : TermClean n t) (hrd : ∀ e ∈ rd, TyClean n e.2)
    (h : (Value.tPi cs t rd).hasLoanOrMark = false) : TyClean n (.tPi cs t rd) := by
  have hnl : NoLoan (.tPi cs t rd) := by unfold NoLoan; rw [← hasLoanOrMark_eq]; exact h
  obtain ⟨hcsl, htl, hrdl⟩ := noLoan_tPi.1 hnl
  exact tyClean_iff.2 ⟨valClean_tPi.2 ⟨hcs, ht, fun e he => (hrd e he).val, hrdl, hcsl, htl⟩, hnl⟩

/-- `capture`'s postcondition (its field's: the role `CaptureOk`). -/
abbrev CapPost (r : List Value × Term × List (DeclInfo × Value) × List Nat) (s' : MState) : Prop :=
  (∀ v ∈ r.1, ValClean s'.absTy.size v) ∧ TermClean s'.absTy.size r.2.1 ∧ ∀ e ∈ r.2.2.1, TyClean s'.absTy.size e.2

theorem capPost_mono : CMono CapPost := fun _ _ _ h hq =>
  ⟨fun v hv => (hq.1 v hv).mono h, hq.2.1.mono h, fun e he => (hq.2.2 e he).mono h⟩

/-- The Π-type of a capture's parts, at a later counter, holding no loan or mark: a clean TYPE. -/
theorem tyClean_tPi_cap {m : Nat} {r : List Value × Term × List (DeclInfo × Value) × List Nat} {s : MState}
    (hc : CapPost r s) (hs : s.absTy.size ≤ m) (hl : (Value.tPi r.1 r.2.1 r.2.2.1).hasLoanOrMark = false) :
    TyClean m (.tPi r.1 r.2.1 r.2.2.1) :=
  tyClean_tPi_of (fun v hv => (hc.1 v hv).mono hs) (hc.2.1.mono hs) (fun e he => (hc.2.2 e he).mono hs) hl

theorem cleanInA_borrowParamCheck {A : MState} {ds : List Term} {c : Term} {Q : Unit → MState → Prop}
    (hQ : ∀ s, OnAnchorC A s → Q () s) : CleanInA A (borrowParamCheck ds c) Q := by
  unfold borrowParamCheck
  repeat' first
    | exact cleanInA_err _
    | exact cleanInA_pure _ hQ
    | split

/-- `capture` run as a statement, from its field (for the walk: tried before the general `inStatement` lemma). -/
theorem cleanInA_inStatement_capture {A : MState} {n : Nat} {t : Term}
    (hf : ∀ (t : Term) (B : MState), TermClean B.absTy.size t → CleanInA B (Ochr.capture n t) CapPost)
    (ht : TermClean A.absTy.size t) : CleanInA A (inStatement (Ochr.capture n t)) CapPost :=
  cleanInA_inStatement capPost_mono fun C hC => hf t C (ht.mono hC)

/-- A failure ends the run: what follows it is never run. -/
theorem err_bind_eq {α β : Type} (m : String) (k : α → M β) : (err m >>= k : M β) = err m := rfl

/-- An `if`, each branch under its condition (for the walk: the condition stays in the context). -/
theorem cleanInA_ite_dep {A : MState} {α : Type} {c : Prop} [Decidable c] {x y : M α} {Q : α → MState → Prop}
    (hx : c → CleanInA A x Q) (hy : ¬c → CleanInA A y Q) : CleanInA A (if c then x else y) Q := by
  split
  · exact hx ‹_›
  · exact hy ‹_›

theorem keep_sortOf (n : Nat) (T : Value) : Slice.Keep (sortOf n T) := (Slice.decideKeep n).2.2.2.2.2.2.1 T

/-- `capture` of a closure's code, from its field and its `RetK` (it returns a closure's code: `retK_capture_fix`). -/
theorem cleanInA_capture_fix {A : MState} {n : Nat} {t : Term}
    (hf : ∀ (t : Term) (B : MState), TermClean B.absTy.size t → CleanInA B (Ochr.capture n t) CapPost)
    (ht : TermClean A.absTy.size t) (hfix : IsFixT t) :
    CleanInA A (Ochr.capture n t) (fun r s => CapPost r s ∧ IsFixT r.2.1) :=
  cleanInA_of_retK ((hf t A ht).post' fun _ _ h hP => ⟨h, hP⟩) (retK_capture_fix n hfix)

/-- The closure of a capture's parts, at a later counter, holding no loan or mark (D167's test): a clean value. -/
theorem valClean_clo_cap {m : Nat} {r : List Value × Term × List (DeclInfo × Value) × List Nat} {s : MState}
    (hc : CapPost r s) (hs : s.absTy.size ≤ m) (hl : (Value.clo r.1 r.2.1 r.2.2.1).hasLoanOrMark = false) :
    ValClean m (.clo r.1 r.2.1 r.2.2.1) := by
  have hnl : NoLoan (.clo r.1 r.2.1 r.2.2.1) := by unfold NoLoan; rw [← hasLoanOrMark_eq]; exact hl
  obtain ⟨hcsl, htl, hrdl⟩ := noLoan_clo.1 hnl
  exact valClean_clo.2 ⟨fun v hv => (hc.1 v hv).mono hs, hc.2.1.mono hs, fun e he => (hc.2.2 e he).val.mono hs, hrdl,
    hcsl, htl⟩

/-- The closure former's type: its captures, the CAPTURED code's parameter types and codomain, its recorded types. -/
theorem tyClean_fixType_cap {m : Nat} {r : List Value × Term × List (DeclInfo × Value) × List Nat} {s : MState}
    (hc : CapPost r s) (hs : s.absTy.size ≤ m) {f : Hint} {hs' hh : List Hint} {ds' : List Term} {c' : Term}
    {d' : Option Nat} {b' : Term} (heq : r.2.1 = .fix f hs' ds' c' d' b')
    (hl : (Value.clo r.1 r.2.1 r.2.2.1).hasLoanOrMark = false) : TyClean m (.tPi r.1 (.pi hh ds' c') r.2.2.1) := by
  rw [heq] at hl
  have hsub : ∀ P, (Term.pi hh ds' c').anyAtom P = true → (Term.fix f hs' ds' c' d' b').anyAtom P = true := by
    intro P hP; simp only [Term.anyAtom, Bool.or_eq_true_iff] at hP ⊢; rcases hP with hP | hP <;> simp [hP]
  have ht : TermClean s.absTy.size (Term.fix f hs' ds' c' d' b') := heq ▸ hc.2.1
  exact tyClean_tPi_of (fun v hv => (hc.1 v hv).mono hs) ((ht.of_sub hsub).mono hs) (fun e he => (hc.2.2 e he).mono hs)
    (hasLoanOrMark_tPi_of_clo hl)

open Lean Elab Tactic Meta in
/-- Open `capture`'s postcondition (`(IsFixT t → IsFixT r.2.1) ∧ CapPost r s`) wherever it is a hypothesis. -/
elab "open_cap" : tactic => do
  let g ← getMainGoal
  g.withContext do
    for d in ← getLCtx do
      if d.isImplementationDetail then continue
      let ty ← instantiateMVars d.type
      if ty.isAppOfArity ``And 2 then
        let a := ty.getArg! 0
        if a.isArrow && a.bindingDomain!.isAppOf ``Ochr.Meaning.Steps.Form.Master.IsFixT then
          let gs ← g.cases d.fvarId
          replaceMainGoal (gs.toList.map (·.mvarId))
          return

/-- The arms' side-goal closer: the read-only leaves (`sortOf`, `isPropV`, `borrowParamCheck`) opened to their
postconditions, conjunctions split, then the walk's closer `clean_go`, the optional-type combinators, a Π-type from
a capture's parts and D167's test (the condition kept by `cleanInA_ite_dep`, or the run's `LoanFreeOut`). -/
macro "ec_close" : tactic => `(tactic| (
  all_goals open_cap
  all_goals try (intro _ _ hcp_; exact hcp_.2)
  all_goals try (refine cleanInA_of_keep (keep_sortOf _ _) ?_; intro _ _ _)
  all_goals try (refine cleanInA_of_keep (keep_isPropV _ _) ?_; intro _ _ _)
  all_goals try (refine cleanInA_borrowParamCheck ?_; intro _ _)
  all_goals (try dsimp only)
  all_goals try (refine (⟨?_, ?_⟩ : ValClean _ _ ∧ OptTyClean _ _))
  all_goals try first
    | clean_go
    | exact OptTyClean.some' (tyClean_sort _ _)
    | exact optTyClean_orElse (by clean_go) (by clean_go)
    | exact optTyClean_getD (by clean_go) (by clean_go)
    | (refine optTyClean_getD (by clean_go) (TyClean.mono ((‹OptTyClean _ (some _)›) _ rfl) ?_); clean_facts; omega)
    | (refine (tyClean_tPi_cap ‹CapPost _ _› ?_ ‹LoanFreeOut _›.1).val; clean_facts; omega)
    | (refine tyClean_tPi_cap ‹CapPost _ _› ?_ ‹LoanFreeOut _›.1; clean_facts; omega)
    | (refine (tyClean_tPi_cap ‹CapPost _ _› ?_ (by simpa using ‹¬ _ = true›)).val; clean_facts; omega)
    | (refine tyClean_tPi_cap ‹CapPost _ _› ?_ (by simpa using ‹¬ _ = true›); clean_facts; omega)))

attribute [local cleanA] cleanInA_inStatement_capture cleanInA_ite_dep in
set_option maxHeartbeats 1000000 in
/-- **(2a) The Π-type former.** The type built from `capture`'s parts (its field) and D167's test (`retK_evalCore_pi`). -/
theorem ecArm_pi (ih : MachineCleanIH nf) (hs : List Hint) (ds : List Term) (c : Term) : ECArm nf (.pi hs ds c) := by
  intro typed hint given A ht hh hg
  refine cleanInA_of_retK (P := LoanFreeOut) ?_ (retK_evalCore_pi _ _ _ _ _ _ _)
  have hcap : ∀ (t : Term) (B : MState), TermClean B.absTy.size t → CleanInA B (Ochr.capture nf t) CapPost :=
    fun t B h => (ih.capture t B h).post' fun _ _ h => h.2
  unfold Ochr.evalCore
  simp only [Term.placeOperand?, map_eq_pure_bind, err_bind_eq, bind_assoc, pure_bind, Function.comp]
  clean_walk ih
  ec_close

attribute [local cleanA] cleanInA_capture_fix cleanInA_ite_dep in
set_option maxHeartbeats 1000000 in
/-- **(2b) The closure former.** The closure and its type from `capture`'s parts (its field; the captured code a
`fix`, `retK_capture_fix`) and D167's test (`retK_evalCore_fix`). -/
theorem ecArm_fix (ih : MachineCleanIH nf) (f : Hint) (hs : List Hint) (ds : List Term) (c : Term) (d : Option Nat)
    (b : Term) : ECArm nf (.fix f hs ds c d b) := by
  intro typed hint given A ht hh hg
  refine cleanInA_of_retK (P := LoanFreeOut) ?_ (retK_evalCore_fix _ _ _ _ _ _ _ _ _ _)
  have hcap : ∀ (t : Term) (B : MState), TermClean B.absTy.size t → CleanInA B (Ochr.capture nf t) CapPost :=
    fun t B h => (ih.capture t B h).post' fun _ _ h => h.2
  have hfixT : IsFixT (.fix f hs ds c d b) := ⟨_, _, _, _, _, _, rfl⟩
  unfold Ochr.evalCore
  simp only [Term.placeOperand?, err_bind_eq, pure_bind]
  clean_walk ih
  ec_close
  all_goals (try dsimp only)
  all_goals try split
  all_goals try first
    | (refine valClean_clo_cap ‹CapPost _ _› ?_
        (Bool.eq_false_iff.mpr ‹¬ (Value.clo _ _ _).hasLoanOrMark = true›); clean_facts; omega)
    | (refine OptTyClean.some' (tyClean_fixType_cap ‹CapPost _ _› ?_ ‹_ = Term.fix _ _ _ _ _ _›
        (Bool.eq_false_iff.mpr ‹¬ (Value.clo _ _ _).hasLoanOrMark = true›)); clean_facts; omega)
    | (exfalso; obtain ⟨_, _, _, _, _, _, hfx⟩ := ‹IsFixT (Term.fix _ _ _ _ _ _) → IsFixT _› hfixT
       rename_i hne _ _ _ _ _ _; exact hne _ _ _ _ _ _ hfx)
    | exact (tyClean_of_closed (n := _) (T := .proof) (by decide) (by decide)).val

end Ochr.Meaning.Steps.Form.Master
