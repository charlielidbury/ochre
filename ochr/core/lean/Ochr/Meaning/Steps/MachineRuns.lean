import Ochr.Machine
import Ochr.Check

/-!
# A run of the machine from a given log (the checker alone)

`runMachineL`, `Runs` and their laws, and the readings' invariant `ReadingsSorted`: moved here from
`Steps/Statements.lean` and `RunLib.lean` (lead97, the decoupling of the machine lane from the model), since
they mention the checker alone. The whole-checker inductions under `Steps/Machine/` import them from here, so
that their import closure does not reach `Run.lean`; `Statements.lean` and `RunLib.lean` import this file, so
every other file sees the same names.
-/

namespace Ochr.Meaning.Steps

open Ochr

/-- `runMachine` from a given log. -/
def runMachineL {α : Type} (x : M α) (st : MState) (fuel : Nat) (L : Array LogEntry) :
    Outcome α × Nat × Array LogEntry :=
  let ((r, fl), log) := (((((x.run st).run).run).run ⟨fuel⟩).run L)
  let o := match r with
    | .error e => Outcome.exhausted e.msg
    | .ok (.error f) => .fail f
    | .ok (.ok (a, st')) => .ok a st'
  (o, fl.left, log)

theorem runMachine_eq_L {α : Type} (x : M α) (st : MState) (fuel : Nat) :
    runMachine x st fuel = runMachineL x st fuel #[] := rfl

/-- `f` run from `st`, with the budget `fuel`, succeeds with `a` and `st'`, from SOME starting log.
The log is a trace the checker only appends to; a run nested in a `do` block starts from the log
the steps before it left, and a statement about it must apply there (the drop at the join's loop,
docs/31 D29, task C). As first written (from the empty log only) a statement about a step could
not be used at its nested occurrences. The top-level run (`runMachine`, the empty log) is a case. -/
def Runs {α : Type} (f : M α) (st : MState) (fuel : Nat) (a : α) (st' : MState) : Prop :=
  ∃ L left log, runMachineL f st fuel L = (.ok a st', left, log)

theorem Runs.of_runMachine {α : Type} {f : M α} {st : MState} {fuel : Nat} {a : α} {st' : MState} {left : Nat}
    {log : Array LogEntry} (h : runMachine f st fuel = (.ok a st', left, log)) : Runs f st fuel a st' :=
  ⟨#[], left, log, h⟩

/-- (Rd), a clause of `ShapeFacts` (the lead's decision, docs/31 D78): an unknown whose frozen reading is `Sort l` (D96) has the type `Sort l`.
`freshAbsR` freezes `valTypeDecl` of the type it pushes, which is `.sort l` exactly at `Sort l`;
nothing else writes a reading, and a type `Sort l` holds no unknown, so no substitution changes it.
Swept on the suite's recorded states (docs/31 D77): 40,214 unknowns read as a sort over 76,568
states, every one of type `Sort l`.
**The readings are as many as the types** (docs/31 D306, the orchestrator's ruling): `freshAbs` names the new unknown's
reading at `absDecl.size` and its type at `absTy.size`, so from a state with one reading fewer than types it writes the
reading `Sort l` beside an old type (`TabInvAttack.misaligned`); the checker keeps the two lengths equal (`freshAbs` pushes
both, every restore keeps the copy's readings and a types table of the copy's length, `seedHoles` sets both). -/
def ReadingsSorted (st : MState) : Prop :=
  st.absDecl.size = st.absTy.size ∧
  ∀ (σ l : Nat), st.absDecl[σ]? = some (DeclInfo.sort l) → st.absTy[σ]? = some (Value.sort l)

theorem runs_iff_L {α : Type} (x : M α) (st : MState) (fuel : Nat) (a : α) (st' : MState) :
    Runs x st fuel a st' ↔ ∃ L left log, runMachineL x st fuel L = (.ok a st', left, log) := Iff.rfl

/-- The bind law of the stack. -/
theorem runMachineL_bind {α β : Type} (x : M α) (k : α → M β) (st : MState) (fuel : Nat) (L : Array LogEntry) :
    runMachineL (x >>= k) st fuel L =
      match runMachineL x st fuel L with
      | (.ok a st', left, log) => runMachineL (k a) st' left log
      | (.fail f, left, log) => (.fail f, left, log)
      | (.exhausted m, left, log) => (.exhausted m, left, log) := by
  simp only [runMachineL]
  rw [StateT.run_bind, ExceptT.run_bind, ExceptT.run_bind, StateT.run_bind, StateT.run_bind]
  generalize hx : StateT.run ((StateT.run x st).run.run.run { left := fuel }) L = p
  obtain ⟨⟨r, fl⟩, log⟩ := p
  rcases r with e | f | ⟨a, st'⟩
  all_goals first | rfl | (simp [runMachineL])

/-! ## The primitives -/

section
variable {α : Type} (st : MState) (fuel : Nat) (L : Array LogEntry)

theorem runMachineL_pure (a : α) : runMachineL (pure a : M α) st fuel L = (.ok a st, fuel, L) := rfl
theorem runMachineL_get : runMachineL (get : M MState) st fuel L = (.ok st st, fuel, L) := rfl
theorem runMachineL_set (st' : MState) : runMachineL (set st' : M Unit) st fuel L = (.ok () st', fuel, L) := rfl
theorem runMachineL_modify (g : MState → MState) :
    runMachineL (modify g : M Unit) st fuel L = (.ok () (g st), fuel, L) := rfl
theorem runMachineL_err (msg : String) :
    runMachineL (err msg : M α) st fuel L = (.fail (.error msg), fuel, L) := rfl
theorem runMachineL_exhausted (msg : String) :
    runMachineL (exhausted msg : M α) st fuel L = (.exhausted msg, fuel, L) := rfl

end

end Ochr.Meaning.Steps
