import Ochr.Machine
import Ochr.Check

/-!
# The checker's monad run to its whole outcome (the checker alone)

`Out`, `runAll` and its laws for `bind` and `tryCatch`: moved here from `DecideScope.lean` (lead97, the decoupling of
the machine lane from the model), since they mention the checker alone. `Steps/Slice/Keep.lean` and the whole-checker
inductions under `Steps/Machine/` import them from here, so that their import closure holds no module of the model;
`DecideScope.lean` imports this file, so every other file sees the same names.
-/

namespace Ochr.Meaning.DecideScope

open Ochr

abbrev Out (α : Type) := ((Except Exhausted (Except Fail (α × MState))) × Fuel) × Array LogEntry
def runAll {α : Type} (x : M α) (s : MState) (f : Fuel) (l : Array LogEntry) : Out α := x s f l

theorem runAll_bind {α β : Type} (x : M α) (k : α → M β) (s : MState) (f : Fuel) (l : Array LogEntry) :
    runAll (x >>= k) s f l = (match runAll x s f l with
      | ((.ok (.ok (a, s')), f'), l') => runAll (k a) s' f' l'
      | ((.ok (.error e), f'), l') => ((.ok (.error e), f'), l')
      | ((.error e, f'), l') => ((.error e, f'), l')) := by
  unfold runAll
  simp only [bind, StateT.bind, ExceptT.bind, ExceptT.bindCont, ExceptT.mk]
  generalize x s f l = o
  rcases o with ⟨⟨e, f'⟩, l'⟩
  rcases e with e | e
  · rfl
  · rcases e with e | ⟨a, s'⟩ <;> rfl

theorem runAll_tryCatch {α : Type} (x : M α) (h : Fail → M α) (s : MState) (f : Fuel) (l : Array LogEntry) :
    runAll (tryCatch x h) s f l = (match runAll x s f l with
      | ((.ok (.error e), f'), l') => runAll (h e) s f' l'
      | o => o) := by
  unfold runAll
  simp only [tryCatch, MonadExcept.tryCatch, MonadExceptOf.tryCatch, tryCatchThe,
    ExceptT.tryCatch, ExceptT.mk, bind, StateT.bind, ExceptT.bind, ExceptT.bindCont]
  generalize x s f l = o
  rcases o with ⟨⟨e | e | ⟨a, s'⟩, f'⟩, l'⟩ <;> rfl

end Ochr.Meaning.DecideScope
