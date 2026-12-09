import Lean

/-!
# The `@[quiet]` attribute: a `KeepsIn` lemma indexed by the machine function it is about

`qin_step` (`Steps/Machine/Temps/Tactic.lean`) looks a computation's head constant up here, so it
dispatches on the head in one lookup instead of trying every lemma in turn (the bodies are large).
A lemma's conclusion is `KeepsIn A (f …)`; its key is `f`.
-/

namespace Ochr.Meaning.Steps.Machine.Quiet

open Lean Meta

initialize quietExt : SimpleScopedEnvExtension (Name × Name) (NameMap (List Name)) ←
  registerSimpleScopedEnvExtension {
    addEntry := fun m (k, v) => m.insert k (v :: (m.getD k []))
    initial := {} }

/-- The head constant of the computation in a `QIn s₀ F P F' P' x` conclusion. -/
def quietHead (type : Expr) : MetaM Name := forallTelescope type fun _ concl => do
  let concl ← instantiateMVars concl
  let x := concl.appArg!.headBeta
  match x.getAppFn with
  | .const n _ => pure n
  | _ => throwError "@[quiet]: the computation in {concl} has no constant head"

initialize registerBuiltinAttribute {
  name := `quiet
  descr := "a QIn lemma for a machine function, indexed by the function"
  add := fun decl _ kind => do
    let info ← getConstInfo decl
    let h ← (quietHead info.type).run'
    quietExt.add (h, decl) kind }

/-- The `@[quiet]` lemmas about `f`. -/
def quietLemmas (env : Environment) (f : Name) : List Name :=
  (quietExt.getState env).getD f []

end Ochr.Meaning.Steps.Machine.Quiet
