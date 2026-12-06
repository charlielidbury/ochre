import Lean
/-!
# The `@[cleanA]` attribute: a `CleanInA` lemma indexed by the computation's head (mc4, 2026-12-06)

`clean_walk` (`Clean/Walk.lean`) looks a computation's head constant up here, as `keeps_step` does with `@[keeps]`.
A lemma's conclusion is `CleanInA A (f …) Q`; its key is `f`. The last registered is tried first.
-/
namespace Ochr.Meaning.Steps.Form.Master
open Lean Meta

initialize cleanAExt : SimpleScopedEnvExtension (Name × Name) (NameMap (List Name)) ←
  registerSimpleScopedEnvExtension {
    addEntry := fun m (k, v) => m.insert k (v :: (m.getD k []))
    initial := {} }

/-- The head constant of the computation in a `CleanInA A x Q` conclusion. -/
def cleanAHead (type : Expr) : MetaM Name := forallTelescope type fun _ concl => do
  let concl ← instantiateMVars concl
  let x := (concl.getArg! 2).headBeta
  match x.getAppFn with
  | .const n _ => pure n
  | _ => throwError "@[cleanA]: the computation in {concl} has no constant head"

initialize registerBuiltinAttribute {
  name := `cleanA
  descr := "a CleanInA lemma for a machine computation, indexed by its head"
  add := fun decl _ kind => do
    let info ← getConstInfo decl
    let h ← (cleanAHead info.type).run'
    cleanAExt.add (h, decl) kind }

/-- The `@[cleanA]` lemmas about `f`. -/
def cleanALemmas (env : Environment) (f : Name) : List Name :=
  (cleanAExt.getState env).getD f []

end Ochr.Meaning.Steps.Form.Master
