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
What an unknown's type may CONTAIN after a continuation is not this fact (the separate `KeepsClean`, docs/31 D309): for
the `let`'s continuation it is the named fact `LetTailContClean` (NOT proved; the join's is `JoinContInv`'s last clause).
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


/-- **The `let`'s continuation keeps every unknown's type clean where the given one does** (`KeepsClean`, docs/31 D309; a
fact about the checker alone, NAMED, NOT proved; read true GIVEN that dropping the top binding with the result held as a
temporary keeps `Inv`, so that the given continuation's `KeepsClean` applies at the state the drop leaves: an "invariant
survives the drop" fact, docs/31 D310). Owed by the `let` step at the end of a body (`TStepLetIn`, not proved), which hands
the body's `TailAt` this continuation. -/
def LetTailContClean : Prop :=
  ∀ (n : Nat) (k : Value → Value → M Unit), KeepsClean k → KeepsClean (letTailCont n k)

/-- **The `KeepsTab` clause of `JoinContInv`**, PROVED (docs/31 D250's clause, owed since): the continuation a successful
run of `joinCont` builds keeps the tables' invariant where the given one does. -/
theorem joinCont_keepsTab {m : Nat} {t : Term} {k kc : Value → Value → M Unit} {stW stJ : MState} {bj : Nat}
    (h : Runs (Ochr.joinCont m t k) stW bj kc stJ) : (∀ v T, KeepsTab (k v T)) → ∀ v T, KeepsTab (kc v T) :=
  RetK.runs (retK_joinCont_tab m t k) h

end Ochr.Meaning.Steps.Form.Top
