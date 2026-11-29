import Lean

/-!
# The `@[keeps]` attribute: a `KeepsIn` lemma indexed by the machine function it is about

`keeps_step` (`Steps/Machine/Keeps/Tactic.lean`) looks a computation's head constant up here, so it
dispatches on the head in one lookup instead of trying every lemma in turn (the bodies are large).
A lemma's conclusion is `KeepsIn A (f …)`; its key is `f`.
-/

namespace Ochr.Meaning.Steps.Machine

open Lean Meta

initialize keepsExt : SimpleScopedEnvExtension (Name × Name) (NameMap (List Name)) ←
  registerSimpleScopedEnvExtension {
    addEntry := fun m (k, v) => m.insert k (v :: (m.getD k []))
    initial := {} }

/-- The head constant of the computation in a `KeepsIn A x` conclusion. -/
def keepsHead (type : Expr) : MetaM Name := forallTelescope type fun _ concl => do
  let concl ← instantiateMVars concl
  let x := concl.appArg!.headBeta
  match x.getAppFn with
  | .const n _ => pure n
  | _ => throwError "@[keeps]: the computation in {concl} has no constant head"

initialize registerBuiltinAttribute {
  name := `keeps
  descr := "a KeepsIn lemma for a machine function, indexed by the function"
  add := fun decl _ kind => do
    let info ← getConstInfo decl
    let h ← (keepsHead info.type).run'
    keepsExt.add (h, decl) kind }

/-- The `@[keeps]` lemmas about `f`. -/
def keepsLemmas (env : Environment) (f : Name) : List Name :=
  (keepsExt.getState env).getD f []

end Ochr.Meaning.Steps.Machine
