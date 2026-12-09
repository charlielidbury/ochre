import Ochr.Meaning.Steps.TopFix
import Ochr.Meaning.Steps.MasterMatch
import Ochr.Meaning.Steps.Machine.Keeps.All

/-!
# The tables' shape kept by every continuation the checker builds (lead53, docs/31 D308)

`Master.KeepsTab k` (every successful run from a state meeting `TabInv` ends in one), PROVED for the continuations the
proof line asks it of, from the whole-machine fact `Machine.machineKeeps` (every function of the block keeps the
tables' shape, `TabOk` = `TabInv`):
* `checkFix`'s continuation (`fixCont`, at every fuel, name, start, value and type): `keepsTab_fixCont`; so the three
  named facts `KeepsTabFixR`, `KeepsTabFixI`, `KeepsTabFixS` hold (`keepsTabFixR` … in their files);
* the join's (`joinCont` returns the given continuation, or the drops then it): `joinCont_keepsTab`, the `KeepsTab`
  clause of `JoinContInv`;
* the `let`'s at the end of a body (`checkTailAt`'s `.letIn`: the binding dropped, then the given continuation):
  `letTailCont_keepsTab`.
What an unknown's type may CONTAIN after a continuation is not this fact but `KeepsClean` (docs/31 D309 to D311), PROVED
here from the ONE named fact `MachineClean` for `checkFix`'s continuation (`keepsCleanFix`) and the `let`'s
(`letTailContClean`); the join's is `MachineClean`'s `joinCont` field itself.
-/

namespace Ochr.Meaning.Steps.Form.Top

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master
open Ochr.Meaning.Steps.Machine Ochr.Meaning.DecideScope

/-- The anchored fact at every anchor gives `KeepsTab`'s form. -/
theorem keepsTab_of {α : Type} {x : M α} (h : ∀ A, KeepsIn A x) : KeepsTab x :=
  fun _ _ _ _ hr hs => KeepsIn.runs h hr hs

/-- Machine code, then a computation that keeps the tables' invariant, keeps it. -/
theorem keepsTab_bind_of {α β : Type} {x : M α} {k : α → M β} (hx : ∀ A, KeepsIn A x) (hk : ∀ a, KeepsTab (k a)) :
    KeepsTab (x >>= k) := by
  intro st b c st' hr hs
  obtain ⟨a, s₁, b₁, h₁, h₂⟩ := Runs.bind_inv hr
  exact hk a s₁ b₁ c st' h₂ (KeepsIn.runs hx h₁ hs)

/-- What a successful run returns, from the run's `RetK`. -/
theorem RetK.runs {α : Type} {x : M α} {P : α → Prop} (h : RetK x P) {st st' : MState} {b : Nat} {a : α}
    (hr : Runs x st b a st') : P a := by
  obtain ⟨L, left, log, hr⟩ := hr
  have key : runMachineL x st b L = (match runAll x st ⟨b⟩ L with
      | ((r, fl), log) => ((match r with
        | .error e => Outcome.exhausted e.msg
        | .ok (.error f) => .fail f
        | .ok (.ok (a, st')) => .ok a st'), fl.left, log)) := rfl
  rw [key] at hr
  rcases e : runAll x st ⟨b⟩ L with ⟨⟨e₁ | e₁ | ⟨a', s₁⟩, f₁⟩, l₁⟩ <;> rw [e] at hr
  · simp at hr
  · simp at hr
  · simp only [Prod.mk.injEq, Outcome.ok.injEq] at hr
    obtain ⟨⟨rfl, -⟩, -⟩ := hr
    exact h.run st ⟨b⟩ L a' s₁ f₁ l₁ e

/-- **`checkFix`'s continuation keeps the tables' shape**, at every fuel, name, start, value and type. -/
theorem keepsIn_fixCont (n : Nat) (name : String) (start : Option Env) (v T : Value) :
    ∀ A, KeepsIn A (fixCont n name start v T) := by
  have ih := machineKeeps n
  intro A
  unfold fixCont
  keeps_go ih

/-- **`KeepsTab` of `checkFix`'s continuation** (`TailAt`'s clause at the function check's leaf; owed since docs/31 D250):
PROVED, from the whole-machine fact. -/
theorem keepsTab_fixCont (n : Nat) (name : String) (start : Option Env) (v T : Value) :
    KeepsTab (fixCont n name start v T) :=
  keepsTab_of (keepsIn_fixCont n name start v T)

/-- **What `joinCont` returns keeps the tables' invariant where the given continuation does**: the given one, or the
join's drops (machine code) then it. -/
theorem retK_joinCont_tab (m : Nat) (t : Term) (k : Value → Value → M Unit) :
    RetK (Ochr.joinCont m t k) (fun kc => (∀ v T, KeepsTab (k v T)) → ∀ v T, KeepsTab (kc v T)) := by
  cases m with
  | zero => unfold Ochr.joinCont; exact RetK.exhausted'
  | succ n =>
    have ih := machineKeeps n
    unfold Ochr.joinCont
    dsimp only
    refine RetK.bind' fun x => ?_
    refine RetK.ite' (RetK.pure' fun hk => hk) (RetK.pure' fun hk r R => ?_)
    refine keepsTab_bind_of (fun A => by keeps_go ih) fun fl => ?_
    refine keepsTab_bind_of (fun A => by keeps_go ih) fun _ => ?_
    refine keepsTab_bind_of (fun A => by keeps_go ih) fun _ => ?_
    refine keepsTab_bind_of (fun A => by keeps_go ih) fun r' => ?_
    refine keepsTab_bind_of (fun A => by keeps_go ih) fun _ => ?_
    exact hk r' R

/-- **The `let`'s continuation at the end of a body** (`checkTailAt`'s `.letIn`, copied: the result held as a temporary,
the binding dropped, then the given continuation). -/
def letTailCont (n : Nat) (k : Value → Value → M Unit) : Value → Value → M Unit := fun r R => do
  let fl ← getFlags
  pushTemp r (some R) "checkTail"
  dropTopBind n
  setFlags fl
  k (← popTemp) R

/-- The `let`'s continuation keeps the tables' invariant where the given one does. -/
theorem letTailCont_keepsTab (n : Nat) (k : Value → Value → M Unit) (hk : ∀ v T, KeepsTab (k v T)) (r R : Value) :
    KeepsTab (letTailCont n k r R) := by
  unfold letTailCont
  have ih := machineKeeps n
  refine keepsTab_bind_of (fun A => by keeps_go ih) fun fl => ?_
  refine keepsTab_bind_of (fun A => by keeps_go ih) fun _ => ?_
  refine keepsTab_bind_of (fun A => by keeps_go ih) fun _ => ?_
  refine keepsTab_bind_of (fun A => by keeps_go ih) fun _ => ?_
  refine keepsTab_bind_of (fun A => by keeps_go ih) fun r' => ?_
  exact hk r' R


/-- **The `let`'s continuation keeps cleanliness where the given one does** (`KeepsCleanFrom`, from every base the given
one does; docs/31 D309 to D311, D314). A THEOREM from `MachineClean` (`letTailContClean`); owed by the `let` step at the end
of a body (`TStepLetIn`, not proved), which hands the body's `TailAt` this continuation. -/
def LetTailContClean : Prop :=
  ∀ (n : Nat) (k : Value → Value → M Unit) (B : MState), KeepsCleanFrom B k → KeepsCleanFrom B (letTailCont n k)

theorem cleanIn_map {A : MState} {α β : Type} (g : α → β) {x : M α} {P : α → MState → Prop} (hx : CleanIn A x P) :
    CleanIn A (g <$> x) (fun _ _ => True) := by
  rw [map_eq_pure_bind]
  exact cleanIn_bind hx fun _ _ _ _ => cleanIn_pure _ fun _ _ => trivial

theorem cleanIn_discard {A : MState} {α : Type} {x : M α} {P : α → MState → Prop} (hx : CleanIn A x P) :
    CleanIn A (discard x) (fun _ _ => True) := by
  show CleanIn A (Functor.mapConst PUnit.unit x) _
  rw [LawfulFunctor.map_const]
  exact cleanIn_map _ hx

theorem tyClean_bot (n : Nat) : TyClean n .bot :=
  ⟨⟨fun σ h => by simp [Value.hasAbs, Value.anyAtom, BEq.beq, Value.beq] at h,
    ⟨by simp [Value.refMisplaced, Value.anyAtom],
      by simp [Value.loanMisplaced, Value.sensAny, Value.rdAny, Value.closAny, Value.anyAtom],
      by simp [Value.borrowBelowRoot, Value.hasBorrow, Value.anyAtom]⟩⟩, fun l => by simp [Value.hasLoan, Value.anyAtom],
    by simp [Value.hasBorrow, Value.anyAtom]⟩

/-- **The `let`'s continuation keeps cleanliness where the given one does**: PROVED from `MachineClean`. -/
theorem letTailContClean (hcl : MachineClean) : LetTailContClean := by
  intro n k B hk r R A hBA hr hR
  unfold letTailCont
  exact cleanIn_bind (hcl.getFlags A) fun fl s₁ h₁ _ =>
    cleanIn_bind (hcl.pushTemp r (some R) "checkTail" s₁ (hr.mono h₁.le)) fun _ s₂ h₂ _ =>
    cleanIn_bind (hcl.dropTopBind n s₂) fun _ s₃ h₃ _ =>
    cleanIn_bind (hcl.setFlags fl s₃) fun _ s₄ h₄ _ =>
    cleanIn_bind (hcl.popTemp s₄) fun r' s₅ h₅ hr' =>
    have h15 := Nat.le_trans h₁.le (Nat.le_trans h₂.le (Nat.le_trans h₃.le (Nat.le_trans h₄.le h₅.le)))
    hk r' R s₅ (Nat.le_trans hBA h15) hr' (hR.mono h15)

/-- **`checkFix`'s continuation keeps cleanliness** (`KeepsCleanFix`): PROVED from `MachineClean`: [Return]
(`wholeReturned`, `bodyReturns`), the frame's pop (`popBody`, from no start environment), the read of the goal (clean, a
clean state's), the conversion of the leaf's clean type with it (`conv`'s side condition), an error otherwise. -/
theorem keepsCleanFix (hcl : MachineClean) : KeepsCleanFix := by
  intro n name v T A hv hT
  unfold fixCont
  refine cleanIn_bind (hcl.wholeReturned v A) fun _ s₁ h₁ _ => ?_
  refine cleanIn_bind (hcl.bodyReturns n _ v T [] "" s₁ (hv.mono h₁.le) (hT.mono h₁.le)) fun _ s₂ h₂ _ => ?_
  have h12 := Nat.le_trans h₁.le h₂.le
  refine cleanIn_bind (cleanIn_discard (hcl.popBody n none v (some T) "checkFix" s₂ (hv.mono h12)
    (fun T' e => by cases e; exact hT.mono h12) (fun env e => by cases e))) fun _ s₃ h₃ _ => ?_
  refine cleanIn_get_bind fun s₄ h₄ => ?_
  refine cleanIn_bind (hcl.trace _ s₄) fun _ s₅ h₅ _ => ?_
  have hT5 : TyClean s₅.absTy.size T := hT.mono (Nat.le_trans h12 (Nat.le_trans h₃.le (Nat.le_trans h₄.le h₅.le)))
  have hg5 : TyClean s₅.absTy.size (s₄.goal.getD .bot) := by
    cases hg : s₄.goal with
    | none => exact tyClean_bot _
    | some G => exact (h₄.clean.2.2.1 G hg).mono h₅.le
  refine cleanIn_bind (hcl.conv n T _ s₅ hT5 hg5) fun b s₆ _ _ => ?_
  exact cleanIn_ite (cleanIn_pure () fun _ _ => trivial) (cleanIn_err _)

/-- **`checkFix`'s continuation keeps cleanliness from anchors grown from the check's start, an erased body's included**
(PROVED from `MachineClean`; lead55, docs/31 D314): as `keepsCleanFix`, the pop of an erased body restoring the start's
environment `B.env` (main's D142), which `popBody`'s field asks clean in the anchor: `StClean.withEnv` (the start clean, its
counter below the anchor's). Over every anchor it is FALSE at `start = some B.env` (`CleanAtk.env0`, `KeepsCleanAttack`). -/
theorem keepsCleanFixFrom (hcl : MachineClean) {B : MState} (hB : StClean B) {start : Option Env}
    (hs : start = none ∨ start = some B.env) (n : Nat) (name : String) : KeepsCleanFrom B (fixCont n name start) := by
  intro v T A hBA hv hT
  unfold fixCont
  refine cleanIn_bind (hcl.wholeReturned v A) fun _ s₁ h₁ _ => ?_
  refine cleanIn_bind (hcl.bodyReturns n _ v T [] "" s₁ (hv.mono h₁.le) (hT.mono h₁.le)) fun _ s₂ h₂ _ => ?_
  have h12 := Nat.le_trans h₁.le h₂.le
  have hpop : ∀ env, start = some env → StClean { s₂ with env := env } := fun env e => by
    rcases hs with rfl | rfl
    · cases e
    · cases e; exact h₂.clean.withEnv hB (Nat.le_trans hBA h12)
  refine cleanIn_bind (cleanIn_discard (hcl.popBody n start v (some T) "checkFix" s₂ (hv.mono h12)
    (fun T' e => by cases e; exact hT.mono h12) hpop)) fun _ s₃ h₃ _ => ?_
  refine cleanIn_get_bind fun s₄ h₄ => ?_
  refine cleanIn_bind (hcl.trace _ s₄) fun _ s₅ h₅ _ => ?_
  have hT5 : TyClean s₅.absTy.size T := hT.mono (Nat.le_trans h12 (Nat.le_trans h₃.le (Nat.le_trans h₄.le h₅.le)))
  have hg5 : TyClean s₅.absTy.size (s₄.goal.getD .bot) := by
    cases hg : s₄.goal with
    | none => exact tyClean_bot _
    | some G => exact (h₄.clean.2.2.1 G hg).mono h₅.le
  refine cleanIn_bind (hcl.conv n T _ s₅ hT5 hg5) fun b s₆ _ _ => ?_
  exact cleanIn_ite (cleanIn_pure () fun _ _ => trivial) (cleanIn_err _)

/-- **The `KeepsTab` clause of `JoinContInv`**, PROVED (docs/31 D250's clause, owed since): the continuation a successful
run of `joinCont` builds keeps the tables' invariant where the given one does. -/
theorem joinCont_keepsTab {m : Nat} {t : Term} {k kc : Value → Value → M Unit} {stW stJ : MState} {bj : Nat}
    (h : Runs (Ochr.joinCont m t k) stW bj kc stJ) : (∀ v T, KeepsTab (k v T)) → ∀ v T, KeepsTab (kc v T) :=
  RetK.runs (retK_joinCont_tab m t k) h

end Ochr.Meaning.Steps.Form.Top
