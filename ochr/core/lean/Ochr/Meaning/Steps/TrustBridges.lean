import Ochr.Meaning.Steps.Column
import Ochr.Meaning.HintIndep
import Ochr.Meaning.DecisionsFF
import Ochr.Meaning.Steps.DropOne

/-!
# The bridges at the sealed re-run (lead93, RULING-93-2 B; side branch)

`sealedType?` re-runs a sealed program's text CHECKED, from one empty frame, with its head marks cleared (`t.unHead`). The
reference's success there (the thirteenth change's entry condition at a bare `⋆`) is supplied by the sealed value's
meaning not being `err` (`Rel.sim` and `SGood` where it is held; `OutG` where it is in flight), which IS the reference's
run of `t` from `emptyState 0` at the value's hint. The three bridges from that run to the re-run's, all PROVED here
(standard axioms):
- (1) `rel_emptyFrame`: the consumer picks the reference state `emptyState 0`: a checker state with one empty frame is
  related to it at every renaming;
- (2) `sealed_run_some`: the hint against none: the text reads no hint at a tail (WF16), so it runs at every hint
  (`runT_hintIndep`);
- (3) `runT_unHead_chain`: the head mark: the decision procedure reads none (`declOf_unHead`, `preFlags_unHead`, away
  from a conflicting reading where it fails), so the fuel-free table's flags and readings at `t.unHead` are its own at
  `t` (`checkerDecisionsFF_unHead`), and the reference's run of `t.unHead` is its run of `t` (`runT_unHead`).
-/

namespace Ochr.Meaning.Steps.Form

open Ochr Ochr.Meaning Ochr.Meaning.Steps

/-- A state of one empty frame holds no value (lead127). -/
theorem _root_.Ochr.Meaning.Steps.HeldAt.not_emptyFrame {st : MState} (he : st.env = #[{}]) {cl : Bool} {v : Value}
    (h : HeldAt st cl v) : False := by
  cases h with
  | @bind f i fr b hf hb => rw [he] at hf; rcases f with _ | f <;> simp at hf; subst hf; simp at hb
  | @temp f i fr u hf ht => rw [he] at hf; rcases f with _ | f <;> simp at hf; subst hf; simp at ht

/-- **(1) `Rel` at the empty reference state**: a checker state with one empty frame is related to `emptyState 0`
(no label occurs, nothing is held, the two skeletons are one empty frame). -/
theorem rel_emptyFrame (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) {st : MState}
    (he : st.env = #[{}]) : Rel K ρ φ π st (emptyState 0) := by
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, fun _ _ _ _ hv => (HeldAt.not_emptyFrame he hv).elim,
    fun _ _ _ _ _ hf ht => (HeldAt.not_emptyFrame he (.temp hf ht)).elim⟩
  · simp [skelAt, SM', MState.sstate, he, emptyState]
  · intro l _ ho
    obtain ⟨v, hv, -⟩ := ho
    simp [he, Env.values] at hv
    obtain ⟨a, ha, -⟩ := hv
    first | (simp [allPos] at ha) | (exact absurd ha (by decide)) | (cases ha)
  · refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · intro ψ _ p _; simp only [MState.mean, he, emptyState, SState.valAt]
      cases p with
      | bind f i => rcases f with _ | f <;> simp [Env.mean]
      | temp f i => rcases f with _ | f <;> simp [Env.mean]
    · intro p l _ h; simp [MState.mean, he, Env.shape] at h
      cases p with
      | bind f i => rcases f with _ | f <;> simp [valAt] at h <;> cases h
      | temp f i => rcases f with _ | f <;> simp [valAt] at h <;> cases h
    · intro p l _ h; simp [emptyState] at h
    · intro f i l h; simp [MState.mean, he, Env.shape] at h
      exfalso; rcases f with _ | f <;> simp [valAt] at h <;> cases h
    · intro f j l h; simp [emptyState] at h
  · intro l _ hl; simp [liveLoan, he, findBorrow] at hl; obtain ⟨a, ha, -⟩ := hl; simp [allPos] at ha
  · intro l hl; simp [liveLoan, he, findBorrow] at hl; obtain ⟨a, ha, -⟩ := hl; simp [allPos] at ha
  · intro p l h; simp [emptyState] at h
  · intro l hl; simp [SState.Live, emptyState, SState.liveLabels] at hl

/-- **(2) The hint against none** (WF16): a sealed program whose meaning at some hint is not `err` runs its text from
`emptyState 0` successfully at EVERY hint, in particular at the re-run's (`hintM none`, the error type), since its text
reads no hint at a tail (`Value.topHintFree` of a sealed program is `Term.tailHintFree` of its text). -/
theorem sealed_run_some (K : RunCtx) (ρ : Assignment) (φ : Future) {t : Term} {H : TyS}
    (hfree : Value.topHintFree K.Γ (.sealed t) = true) (hne : meanV K ρ φ H (.sealed t) ≠ .err) (H' : TyS) :
    (runT K ρ φ false H' t (emptyState 0)).isSome := by
  have h1 : (runT K ρ φ false H t (emptyState 0)).isSome := by
    revert hne
    unfold meanV
    cases runT K ρ φ false H t (emptyState 0) with
    | none => intro h; exact absurd rfl h
    | some _ => intro _; rfl
  have e := runT_hintIndep K ρ φ false t hfree H H' (emptyState 0)
  cases h : runT K ρ φ false H' t (emptyState 0) with
  | some _ => rfl
  | none =>
    rw [h] at e
    cases h2 : runT K ρ φ false H t (emptyState 0) with
    | none => rw [h2] at h1; exact absurd h1 (by simp)
    | some _ => rw [h2] at e; cases e

/-! ### (3) The head mark: the decisions read none, so the reference's run of `t.unHead` is its run of `t` -/

/-- The checker's reading of a term reads no head mark: `declOf`'s `.call` arm ignores it, and `unHead` clears marks
only along a `let`/`;` spine, which `declOf` recurses through. -/
theorem declOf_unHead (t : Term) : ∀ (fuel : Nat) (chk : Bool) (sc : List DeclInfo) (ns : List String),
    Ochr.declOf fuel chk sc ns t.unHead = Ochr.declOf fuel chk sc ns t := by
  cases t with
  | letIn h u w =>
    intro fuel chk sc ns
    simp only [Term.unHead]
    cases fuel with
    | zero => rw [Ochr.declOf, Ochr.declOf] <;> intro _ h <;> cases h
    | succ f =>
      rw [Ochr.declOf, Ochr.declOf]
      simp only [declOf_unHead u, declOf_unHead w]
  | seq u w =>
    intro fuel chk sc ns
    simp only [Term.unHead]
    cases fuel with
    | zero => rw [Ochr.declOf, Ochr.declOf] <;> intro _ h <;> cases h
    | succ f =>
      rw [Ochr.declOf, Ochr.declOf]
      simp only [declOf_unHead u, declOf_unHead w]
  | call f as hd =>
    intro fuel chk sc ns
    simp only [Term.unHead]
    cases fuel with
    | zero => rw [Ochr.declOf, Ochr.declOf] <;> intro _ h <;> cases h
    | succ f' => rw [Ochr.declOf, Ochr.declOf]
  | _ => intros; rfl

/-- The erasure pre-pass reads no head mark (away from a conflicting reading, where it fails with a message naming the
term). -/
theorem preFlags_unHead (t : Term) (d : DeclInfo) (hc : (d == .conflict) = false) :
    Ochr.preFlags t.unHead d = Ochr.preFlags t d := by
  cases t with
  | call f as hd =>
    simp only [Term.unHead]
    unfold Ochr.preFlags
    simp only [hc, Bool.false_eq_true, if_false]
    split
    · rfl
    · split <;> split <;> simp_all
  | letIn h u w => simp only [Term.unHead]; unfold Ochr.preFlags; simp only [hc, Bool.false_eq_true, if_false]
  | seq u w => simp only [Term.unHead]; unfold Ochr.preFlags; simp only [hc, Bool.false_eq_true, if_false]
  | _ => rfl

/-- A run of `x >>= g₁` is one of `x >>= g₂` where the continuations agree at every result at which `g₁` can run. -/
theorem runs_bind_congr {α β : Type} {x : M α} {g₁ g₂ : α → M β}
    (hg : ∀ a, g₁ a = g₂ a ∨ ∀ st b y st', ¬ Runs (g₁ a) st b y st') {st st' : MState} {b : Nat} {y : β}
    (h : Runs (x >>= g₁) st b y st') : Runs (x >>= g₂) st b y st' := by
  obtain ⟨L, left, log, h⟩ := h
  refine ⟨L, left, log, ?_⟩
  rw [runMachineL_bind] at h ⊢
  rcases e : runMachineL x st b L with ⟨o, b₁, L₁⟩
  (try rw [e] at h); (try rw [e])
  rcases o with ⟨a, st₁⟩ | f | m
  · simp only at h ⊢
    rcases hg a with heq | hno
    · rw [← heq]; exact h
    · exact absurd ⟨L₁, left, log, h⟩ (hno st₁ b₁ y st')
  · cases h
  · cases h

/-- The pre-pass's flags read no head mark (the decision `flagsD`'s successful runs). -/
theorem flagsD_unHead_runs (t : Term) (f : Nat) {st st' : MState} {b : Nat} {y : Bool × Bool} :
    Runs (flagsD t.unHead f) st b y st' ↔ Runs (flagsD t f) st b y st' := by
  have key : ∀ (t₁ t₂ : Term), (∀ d : DeclInfo, (d == .conflict) = false → Ochr.preFlags t₁ d = Ochr.preFlags t₂ d) →
      ∀ d : DeclInfo, ((do let o ← Ochr.preFlags t₁ d; pure (o.getD (false, false))) : M (Bool × Bool)) =
          (do let o ← Ochr.preFlags t₂ d; pure (o.getD (false, false))) ∨
        ∀ st b y st', ¬ Runs ((do let o ← Ochr.preFlags t₁ d; pure (o.getD (false, false))) : M (Bool × Bool)) st b y st' := by
    intro t₁ t₂ hp d
    cases hc : (d == .conflict) with
    | false => exact .inl (by rw [hp d hc])
    | true =>
      refine .inr fun st b y st' h => ?_
      obtain ⟨o, s₁, b₁, h₁, -⟩ := Runs.bind_inv h
      unfold Ochr.preFlags at h₁
      rw [hc] at h₁
      obtain ⟨u, s₂, b₂, h₂, -⟩ := Runs.bind_inv h₁
      exact runs_err_false h₂
  unfold flagsD
  rw [declOf_unHead]
  exact ⟨runs_bind_congr (key _ _ fun d hc => preFlags_unHead t d hc),
    runs_bind_congr (key _ _ fun d hc => (preFlags_unHead t d hc).symm)⟩

theorem readDecisionFF_congr {α : Type} {st : MState} {dflt : α} {x₁ x₂ : Nat → M α}
    (h : ∀ a, SucceedsAt x₁ st a ↔ SucceedsAt x₂ st a) : readDecisionFF st dflt x₁ = readDecisionFF st dflt x₂ := by
  have e : SucceedsAt x₁ st = SucceedsAt x₂ st := funext fun a => propext (h a)
  unfold readDecisionFF
  rw [e]

/-- **The fuel-free table reads no head mark**: its flags and its readings at `t.unHead` are its own at `t`. -/
theorem checkerDecisionsFF_unHead (st : MState) (bc : List DeclInfo → List Place → Term → List Place × List (Place × Nat))
    (sc : List DeclInfo) (t : Term) :
    (checkerDecisionsFF st bc).flags sc t.unHead = (checkerDecisionsFF st bc).flags sc t ∧
      (checkerDecisionsFF st bc).declOf sc t.unHead = (checkerDecisionsFF st bc).declOf sc t := by
  refine ⟨readDecisionFF_congr fun a => ?_, ?_⟩
  · exact ⟨fun ⟨f, b, st', h⟩ => ⟨f, b, st', (flagsD_unHead_runs t f).mp h⟩,
      fun ⟨f, b, st', h⟩ => ⟨f, b, st', (flagsD_unHead_runs t f).mpr h⟩⟩
  · show readDecisionFF _ _ (declOfD t.unHead) = readDecisionFF _ _ (declOfD t)
    have : declOfD t.unHead = declOfD t := funext fun f => by unfold declOfD; rw [declOf_unHead]
    rw [this]

/-- **The reference's run of `t.unHead` is its run of `t`** at a table that reads no head mark: `runT` reads the term
only through the table's flags (at a `let`, a `;`, a call) and readings (a `let`'s bound term), and a call's mark nowhere
else. -/
theorem runT_unHead (K : RunCtx) (ρ : Assignment) (φ : Future)
    (hb : ∀ sc t, K.D.flags sc t.unHead = K.D.flags sc t ∧ K.D.declOf sc t.unHead = K.D.declOf sc t) (t : Term) :
    ∀ (tl : Bool) (hint : TyS) (s : SState), runT K ρ φ tl hint t.unHead s = runT K ρ φ tl hint t s := by
  cases t with
  | letIn x u w =>
    intro tl hint s
    have e := (hb (scopeOf s) (.letIn x u w)).1
    simp only [Term.unHead] at e ⊢
    rw [runT, runT]; dsimp only; rw [e]
    simp only [runT_unHead K ρ φ hb u, runT_unHead K ρ φ hb w, (hb _ u).2]
  | seq u w =>
    intro tl hint s
    have e := (hb (scopeOf s) (.seq u w)).1
    simp only [Term.unHead] at e ⊢
    rw [runT, runT]; dsimp only; rw [e]
    have hu : ∀ tl h, runT K ρ φ tl h u.unHead = runT K ρ φ tl h u := fun tl h => funext (runT_unHead K ρ φ hb u tl h)
    have hw : ∀ tl h, runT K ρ φ tl h w.unHead = runT K ρ φ tl h w := fun tl h => funext (runT_unHead K ρ φ hb w tl h)
    simp only [hu, hw]
  | call f as hd =>
    intro tl hint s
    have e := (hb (scopeOf s) (.call f as hd)).1
    simp only [Term.unHead] at e ⊢
    rw [runT, runT]; dsimp only; rw [e]
  | _ => intros; rfl

/-- **(3) at the chain's table**: the reference's run of a sealed program's text with its head marks cleared (what
`sealedType?` re-runs, `t.unHead`) is its run of the text, at every context whose table is the chain's. -/
theorem runT_unHead_chain (K : RunCtx) (ρ : Assignment) (φ : Future) (fuel : Nat) (st : MState)
    (hK : K.D = chainDecisions fuel st) (t : Term) (tl : Bool) (hint : TyS) (s : SState) :
    runT K ρ φ tl hint t.unHead s = runT K ρ φ tl hint t s :=
  runT_unHead K ρ φ (fun sc t => by rw [hK]; exact checkerDecisionsFF_unHead st _ sc t) t tl hint s

end Ochr.Meaning.Steps.Form

