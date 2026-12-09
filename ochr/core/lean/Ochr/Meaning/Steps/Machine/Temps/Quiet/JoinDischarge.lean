import Ochr.Meaning.Steps.MatchLend
import Ochr.Meaning.Steps.Machine.Temps.Quiet.Discharge
import Ochr.Meaning.Steps.Machine.Clean.State
import Ochr.Meaning.Steps.Machine.Inv
import Ochr.Meaning.Steps.Machine.Clean.Walk
import Ochr.Meaning.Steps.Machine.Clean.WalkLemmas2
import Ochr.Meaning.Steps.Machine.BorrowInv
import Ochr.Meaning.Steps.DropRuns
import Ochr.Meaning.Steps.Machine.StepInv
import Ochr.Meaning.Steps.Machine.VarEndInv
import Ochr.Meaning.Steps.Machine.ContentCheck

/-!
# The join's four checker facts (lead91's `QuietMarkReservedG`, `QuietLendResultG`, `MarkKeepsG`, `LendKeepsG`), PROVED (mc12)

The two segments of `joinEnds`' lending path (`Steps/JoinSegs.lean`: `markReserved`, `lendResult`, the checker's own lines):
- QUIET (the waiting temporaries kept or ended, `KeptOrEnded` at the whole profile): the quiet walk `qin_go` as it stands
  (`freshLoan`, `content?`, `lendEnv` off `.into`, the push and pop above the floor).
- KEEPS: every successful run of either changes only Ω and the loan counter (`NLK`, walked by `nlk_go`; `lendV`/`lendT` keep
  the state, `keep_lend`), so the tail flags, the unknowns' types and the goal are as they were; the marking keeps a clean
  state clean (`markReserved_clean`, by the clean walk's leaves; `cleanInA_freshLoan`: the counter only).
PROVED against verbatim copies of the two definitions before the merge (scratchpad `keep/mc12_js_scratch.lean`, standard axioms only).
-/

namespace Ochr.Meaning.Steps.Form.Master
open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Machine
open Ochr.Meaning.DecideScope Ochr.Meaning.Steps.Machine.Quiet
open Ochr.Meaning.Steps.Slice (Keep runs_keep)

theorem quietMarkReservedG : QuietMarkReservedG := fun nf caps =>
  keptOrEnded_of_qin (P' := Machine.prof) (fun s => Machine.PLe.refl _) fun s => by
    unfold markReserved; qin_go

theorem quietLendResultG : QuietLendResultG := fun nf g caps v T =>
  keptOrEnded_of_qin (P' := Machine.prof) (fun s => Machine.PLe.refl _) fun s => by
    refine Machine.Quiet.QIn.of_ple fun hFP => ?_
    unfold lendResult; qin_go
    all_goals (rw [Machine.subTop_bumpTop]; exact hFP)

/-- `freshLoan` keeps cleanliness: it moves the loan counter only. -/
theorem cleanInA_freshLoan {A : MState} : CleanInA A freshLoan (fun _ _ => True) := by
  intro s f l a s' f' l' hs h
  have e : runAll freshLoan s f l = ((.ok (.ok (s.nextLoan, { s with nextLoan := s.nextLoan + 1 })), f), l) := rfl
  rw [e] at h; cases h
  refine ⟨⟨⟨hs.grows.globals, hs.grows.inds, hs.grows.size, hs.grows.old, hs.grows.nextAbs,
    Nat.le_trans hs.grows.nextLoan (Nat.le_succ _)⟩, hs.le, hs.anchorClean, hs.clean, hs.erased⟩, trivial⟩

attribute [local cleanA] cleanInA_freshLoan in
theorem markReserved_clean (m : Nat) (caps : Array (Place × Nat)) (A : MState) :
    CleanInA A (markReserved m caps) (fun _ _ => True) := by
  unfold markReserved
  refine cleanInA_bind cleanInA_freshLoan fun g s₁ _ _ => ?_
  refine cleanInA_bind' (cleanInA_forIn_array _ _ fun x _ => ?_) fun _ => cleanInA_pure _ fun _ _ => trivial
  obtain ⟨q, mode⟩ := x
  dsimp only
  split
  · refine cleanInA_bind (cleanInA_contentQ q) fun o s₂ _ _ => ?_
    split
    · exact cleanInA_bind' (cleanInA_lendEnv _ _) fun _ => cleanInA_pure _ fun _ _ => trivial
    · exact cleanInA_pure _ fun _ _ => trivial
  · exact cleanInA_pure _ fun _ _ => trivial

/-! ### Runs that change only Ω and the loan counter (the two segments' keeps facts) -/

/-- `s'` is `s` but for Ω and the loan counter. -/
def EnvNL (s s' : MState) : Prop := ∃ e n, s' = { s with env := e, nextLoan := n }

theorem EnvNL.refl (s : MState) : EnvNL s s := ⟨s.env, s.nextLoan, by cases s; rfl⟩

theorem EnvNL.trans {a b c : MState} (h₁ : EnvNL a b) (h₂ : EnvNL b c) : EnvNL a c := by
  obtain ⟨e₁, n₁, rfl⟩ := h₁; obtain ⟨e₂, n₂, rfl⟩ := h₂; exact ⟨e₂, n₂, rfl⟩

/-- Every successful run of `x` changes only Ω and the loan counter. -/
def NLK {α : Type} (x : M α) : Prop := ∀ s b a s', Runs x s b a s' → EnvNL s s'

theorem nlk_bind {α β : Type} {x : M α} {k : α → M β} (hx : NLK x) (hk : ∀ a, NLK (k a)) : NLK (x >>= k) := by
  intro s b a s' h
  obtain ⟨a₁, s₁, b₁, h₁, h₂⟩ := Runs.bind_inv h
  exact (hx _ _ _ _ h₁).trans (hk a₁ _ _ _ _ h₂)

theorem nlk_pure {α : Type} (a : α) : NLK (pure a : M α) := fun s b a' s' h => by
  obtain ⟨-, rfl⟩ := runs_pure_inv h; exact EnvNL.refl _

theorem nlk_err {α : Type} (m : String) : NLK (err m : M α) := fun _ _ _ _ h => (runs_err_false h).elim

theorem nlk_exhausted {α : Type} (m : String) : NLK (exhausted m : M α) := fun _ _ _ _ h =>
  (runs_exhausted_iff.mp h).elim

theorem nlk_of_keep {α : Type} {x : M α} (hk : Keep x) : NLK x := fun s b a s' h => by
  rw [runs_keep hk h]; exact EnvNL.refl _

theorem nlk_get_bind {α : Type} {k : MState → M α} (hk : ∀ s₀, NLK (k s₀)) : NLK (get >>= k) := fun s b a s' h =>
  hk s _ _ _ _ (runs_get_bind.mp h)

theorem nlk_forIn_list {γ β : Type} (xs : List γ) (c : β) {body : γ → β → M (ForInStep β)}
    (hb : ∀ a c, NLK (body a c)) : NLK (forIn xs c body) := by
  induction xs generalizing c with
  | nil => rw [List.forIn_nil]; exact nlk_pure _
  | cons a as ih =>
    rw [List.forIn_cons]
    refine nlk_bind (hb a c) fun r => ?_
    cases r with
    | done c' => exact nlk_pure _
    | yield c' => exact ih c'

theorem nlk_forIn_array {γ β : Type} (xs : Array γ) (c : β) {body : γ → β → M (ForInStep β)}
    (hb : ∀ a c, NLK (body a c)) : NLK (forIn xs c body) := by
  rw [← Array.forIn_toList]; exact nlk_forIn_list _ _ hb

theorem nlk_freshLoan : NLK freshLoan := fun s b a s' h => by
  obtain ⟨-, rfl⟩ := runs_freshLoan_inv h; exact ⟨s.env, _, rfl⟩

theorem nlk_contentQ (q : Place) : NLK (content? q) := fun s b a s' h => by
  rw [(Steps.runs_content?_inv h).1]; exact EnvNL.refl _

theorem nlk_getAt (p : Pos) : NLK (getAt p) := fun s b a s' h => by
  rw [(Machine.runs_getAt_inv h).2]; exact EnvNL.refl _

theorem nlk_setAt (p : Pos) (v : Value) : NLK (setAt p v) := fun s b a s' h => by
  rw [runs_setAt_inv h]; exact ⟨_, s.nextLoan, rfl⟩

theorem nlk_pushTemp (v : Value) (T : Option Value) (site : String) : NLK (pushTemp v T site) := fun s b a s' h => by
  rw [runs_pushTemp_inv h]; exact ⟨_, s.nextLoan, rfl⟩

theorem nlk_popTemp : NLK popTemp := fun s b a s' h => by
  rw [(runs_popTemp_inv h).2]; exact ⟨_, s.nextLoan, rfl⟩

macro "kp_go" : tactic => `(tactic| repeat (any_goals first
  | exact Slice.keep_pure _
  | exact Slice.keep_err _
  | exact Slice.keep_exhausted _
  | assumption
  | (refine Slice.keep_bind ?_ fun _ => ?_)
  | (refine Slice.keep_mapM _ fun _ => ?_)
  | split
  | (dsimp only)))

/-- `lendV` and `lendT` read and write nothing. -/
theorem keep_lend : ∀ fuel, (∀ op v, Keep (lendV fuel op v)) ∧ (∀ op t, Keep (lendT fuel op t))
  | 0 => ⟨fun op v => by unfold lendV; exact Slice.keep_exhausted _,
      fun op t => by unfold lendT; exact Slice.keep_exhausted _⟩
  | n + 1 => by
    obtain ⟨h₁, h₂⟩ := keep_lend n
    have h₁' : ∀ op v, Keep (lendV n op v) := h₁
    have h₂' : ∀ op t, Keep (lendT n op t) := h₂
    refine ⟨fun op v => ?_, fun op t => ?_⟩
    · unfold lendV; kp_go
      all_goals first | exact h₁' _ _ | exact h₂' _ _
    · unfold lendT; kp_go
      all_goals first | exact h₁' _ _ | exact h₂' _ _

macro "nlk_step" : tactic => `(tactic| first
  | contradiction
  | with_reducible exact nlk_pure _
  | with_reducible exact nlk_err _
  | with_reducible exact nlk_exhausted _
  | with_reducible exact nlk_freshLoan
  | with_reducible exact nlk_contentQ _
  | with_reducible exact nlk_getAt _
  | with_reducible exact nlk_setAt _ _
  | with_reducible exact nlk_pushTemp _ _ _
  | with_reducible exact nlk_popTemp
  | with_reducible exact nlk_of_keep (keep_ppPlace' _)
  | with_reducible exact nlk_of_keep (keep_varPos _)
  | with_reducible exact nlk_of_keep ((keep_lend _).1 _ _)
  | (with_reducible refine nlk_get_bind fun _ => ?_)
  | (with_reducible refine nlk_bind ?_ fun _ => ?_)
  | (with_reducible refine nlk_forIn_array _ _ fun _ _ => ?_)
  | (with_reducible refine nlk_forIn_list _ _ fun _ _ => ?_)
  | split
  | (dsimp only))

macro "nlk_go" : tactic => `(tactic| repeat (any_goals nlk_step))

theorem nlk_lendEnv (m : Nat) (op : LendOp) : NLK (lendEnv m op) := by
  unfold lendEnv; cases m with
  | zero => exact nlk_exhausted _
  | succ m => unfold mapState; nlk_go

theorem nlk_setPlace (q : Place) (v : Value) : NLK (setPlace q v) := by
  unfold setPlace; nlk_go

theorem nlk_markReserved (m : Nat) (caps : Array (Place × Nat)) : NLK (markReserved m caps) := by
  unfold markReserved; nlk_go
  all_goals first | exact nlk_lendEnv _ _ | skip

theorem nlk_lendResult (m g : Nat) (caps : Array (Place × Nat)) (v : Value) (T : Option Value) :
    NLK (lendResult m g caps v T) := by
  unfold lendResult; nlk_go
  all_goals first | exact nlk_lendEnv _ _ | exact nlk_setPlace _ _ | skip

theorem markKeepsG : MarkKeepsG := by
  intro m caps st st' b g h
  obtain ⟨e, n, rfl⟩ := nlk_markReserved m caps _ _ _ _ h
  refine ⟨rfl, rfl, rfl, rfl, fun hc => ?_⟩
  obtain ⟨f, l, f', l', hr⟩ := Machine.runAll_of_runs h
  exact (markReserved_clean m caps st _ _ _ _ _ _ _ (OnAnchorC.refl hc) hr).1.clean

theorem lendKeepsG : LendKeepsG := by
  intro m g caps v T st st' b out h
  obtain ⟨e, n, rfl⟩ := nlk_lendResult m g caps v T _ _ _ _ h
  exact ⟨rfl, rfl⟩

end Ochr.Meaning.Steps.Form.Master
