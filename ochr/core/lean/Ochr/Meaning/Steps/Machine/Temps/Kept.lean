import Ochr.Meaning.Steps.Machine.Temps.IH

/-!
# The third whole-checker fact, as the lead lane uses it (mc9)

`MachineTempsAll` is the third whole-checker fact itself (every function of the machine's mutual block, at every fuel,
has its role; `machineTemps` in `Temps/All.lean` proves it): the lead lane takes it as ONE named hypothesis until then.
`KeepsTemps x` is what a function of the uniform role gives a caller that holds values as temporaries across a run of
it (corollary (ii) in `Runs`' form): every frame keeps its number of temporaries, and every temporary that was there is
afterwards at the same frame and index, rewritten only by a chain of the named rewrites `TStep` (`Temps/Defs.lean`:
`subst`, `lend`, `renorm`, `remainder`, `content`); the refinements' records still hold no loan and no mark, so the
fact chains from one run to the next. `keepsTemps_eval` and its siblings: the instances for the evaluator.
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.DecideScope

/-- **The third whole-checker fact** (`machineTemps`, `Temps/All.lean`): every function of the machine's mutual block
has its role at every fuel. -/
def MachineTempsAll : Prop := ∀ nf, MachineTemps nf

/-- **The temporaries kept across a run of `x`** from a state whose refinements' records hold no loan and no mark:
the same frames, each with the same number of temporaries; each temporary of `s` is in `s'` at the same frame and
index, rewritten only by `TStep`s (`TempsKept`); and the records of `s'` still hold no loan and no mark. -/
def KeepsTemps {α : Type} (x : M α) : Prop :=
  ∀ s b a s', RefsLF s → Runs x s b a s' → TempsKept s s' ∧ RefsLF s'

/-- A successful run in `Runs`' form is a successful `runAll`. -/
theorem runAll_of_runs {α : Type} {x : M α} {s : MState} {b : Nat} {a : α} {s' : MState} (hr : Runs x s b a s') :
    ∃ f l f' l', runAll x s f l = ((.ok (.ok (a, s')), f'), l') := by
  obtain ⟨L, left, log, hr⟩ := hr
  have key : runMachineL x s b L = (match runAll x s ⟨b⟩ L with
      | ((r, fl), log) => ((match r with
        | .error e => Outcome.exhausted e.msg
        | .ok (.error f) => .fail f
        | .ok (.ok (a, st')) => .ok a st'), fl.left, log)) := rfl
  rw [key] at hr
  rcases e : runAll x s ⟨b⟩ L with ⟨⟨e₁ | e₁ | ⟨a', s₁⟩, f₁⟩, l₁⟩ <;> rw [e] at hr
  · simp at hr
  · simp at hr
  · simp only [Prod.mk.injEq, Outcome.ok.injEq] at hr
    obtain ⟨⟨rfl, rfl⟩, -⟩ := hr
    exact ⟨_, _, _, _, e⟩

/-- **Corollary (ii)**: a function of the uniform role keeps the temporaries (and the records loan-free). -/
theorem TKeeps.keepsTemps {α : Type} {x : M α} (h : TKeeps x) : KeepsTemps x := by
  intro s b a s' hs hr
  obtain ⟨f, l, f', l', e⟩ := runAll_of_runs hr
  obtain ⟨h₁, -, h₃, h₄⟩ := h s (prof s) (prof s) s f l a s' f' l' ⟨rfl, PLe.refl _, RelBelow.refl _ _, hs⟩ e
  exact ⟨⟨h₁, h₃⟩, h₄⟩

variable (hT : MachineTempsAll) (nf : Nat) (typed : Bool) (t : Term) (hint given : Option Value)
include hT

theorem keepsTemps_eval : KeepsTemps (Ochr.eval nf typed t hint given) :=
  TKeeps.keepsTemps fun s₀ F P => (hT nf).eval typed t hint given s₀ F P

theorem keepsTemps_evalAt : KeepsTemps (Ochr.evalAt nf typed t hint given) :=
  TKeeps.keepsTemps fun s₀ F P => (hT nf).evalAt typed t hint given s₀ F P

theorem keepsTemps_evalCore : KeepsTemps (Ochr.evalCore nf typed t hint given) :=
  TKeeps.keepsTemps fun s₀ F P => (hT nf).evalCore typed t hint given s₀ F P

end Ochr.Meaning.Steps.Machine
