import Ochr.Meaning.Steps.Statements
import Ochr.Meaning.Steps.CleanDefs

/-!
# The top level's side of F10's clause (mc6, 2026-12-08; RULING-mc6-2; proposed D169)

"Clean" asks every global to hold no loan and no mark (its value, its type, a function global's term: `GDefClean`, FINDING
F10). The checker's mutual block never writes a global, so its steps keep the clause for free; the top level writes
them, in `Check.checkDef`, and establishes the clause there. Until the checker asserts it where a global is recorded
(proposed D169), it is this ONE named stand-in, consumed by the top level's proof of a clean state after a definition
(not yet written).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps

/-- **STAND-IN for a checker test, proposed as D169** (FINDING F10, RULING-mc6-2): a successful `checkDef` records only
globals holding no loan and no mark: the value, the type, and a function global's term (`fn?`). The orchestrator's
trial of the constant's assertion on main (the value and the type) fires on no row of the suite; a function global's
type is read off its written text and its value is its name (`gfn`), so the term's test is the one the trial lacks. When
D169 lands this is proved by unfolding `checkDef` at the assertions. -/
def CheckDefRecordsClean : Prop :=
  ∀ (d : Def) (st : MState) (b : Nat) (st' : MState), Runs (Ochr.checkDef d) st b () st' →
    ∀ g ∈ st'.globals, g ∉ st.globals →
      g.val.anyAtom loanAtom = false ∧ g.ty.anyAtom loanAtom = false ∧
        ∀ f, g.fn? = some f → f.anyAtom loanAtom = false

end Ochr.Meaning.Steps.Form.Master
