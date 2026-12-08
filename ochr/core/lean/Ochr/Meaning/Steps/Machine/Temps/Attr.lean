import Lean

/-!
# The `@[temps]` attribute: a `KeepsIn` lemma indexed by the machine function it is about

`tin_step` (`Steps/Machine/Temps/Tactic.lean`) looks a computation's head constant up here, so it
dispatches on the head in one lookup instead of trying every lemma in turn (the bodies are large).
A lemma's conclusion is `KeepsIn A (f …)`; its key is `f`.
-/

namespace Ochr.Meaning.Steps.Machine

open Lean Meta

initialize tempsExt : SimpleScopedEnvExtension (Name × Name) (NameMap (List Name)) ←
  registerSimpleScopedEnvExtension {
    addEntry := fun m (k, v) => m.insert k (v :: (m.getD k []))
    initial := {} }

/-- The head constant of the computation in a `TIn s₀ F P F' P' x` conclusion. -/
def tempsHead (type : Expr) : MetaM Name := forallTelescope type fun _ concl => do
  let concl ← instantiateMVars concl
  let x := concl.appArg!.headBeta
  match x.getAppFn with
  | .const n _ => pure n
  | _ => throwError "@[temps]: the computation in {concl} has no constant head"

initialize registerBuiltinAttribute {
  name := `temps
  descr := "a TIn lemma for a machine function, indexed by the function"
  add := fun decl _ kind => do
    let info ← getConstInfo decl
    let h ← (tempsHead info.type).run'
    tempsExt.add (h, decl) kind }

/-- The `@[temps]` lemmas about `f`. -/
def tempsLemmas (env : Environment) (f : Name) : List Name :=
  (tempsExt.getState env).getD f []

end Ochr.Meaning.Steps.Machine
