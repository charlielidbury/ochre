import Ochr.Meaning.Steps.CleanDefs

/-!
# Where the entry condition on embedded values comes from (lead73, RULING-73-D; docs/31 D385)

`EmbOk` (the entry condition on embedded values) is defined in `CleanDefs.lean`, beside `EvalClean`, which asks it. A
term with embedded values that is not a sub-term of the term being run is CODE the kernel holds (a closure's or
Π-type's code; a sealed program's text once it holds no hole, `nfSealed`'s guard), or a term the checker BUILDS from
values and TYPES the kernel holds (a stuck block's domains and codomain, `closeBlock`; [Close]'s fills; `J`'s block):
discharge table in docs/31 D385. One named fact gives it at every such site (RULING-73-D item 1): `KernelEmbOkG`.

**What the entry conditions already give** (`Pre`'s `Inv`, and `StClean`, which `EvalAt` and `TailAt` take), atom by
atom of `embBad`:
* at a value of Ω and in the code inside it: (WF1) a borrow, (WF4) a bad capture, (WF8) a misplaced `&`, (WF10) a bare
  constructor, (WF15) a reading with a loan, (WF16) a hint-reading sealed program, (N) a bad constructor: GIVEN by `Inv`
  (each clause an `anyAtom`, which walks code); `RefOk`'s atoms: GIVEN by clean (`ValClean`); a LOAN or a MARK in code:
  NOT GIVEN ((L′) gives liveness of loans and of a sealed text's marks, (WF6) the bound): gap G1;
* at a TYPE or a record (stored, deferred, an unknown's, the goal, the records, a global's): no loan and no mark anywhere,
  code included, and `RefOk`'s atoms: GIVEN by clean (`TyClean`); (WF8): GIVEN by `Inv` too; a borrow, a bad capture, a
  bare constructor, a hint-reading sealed program, a bad constructor: NOT GIVEN (`Inv`'s per-value clauses read Ω only):
  gap G2.
The two gaps are a candidate CLAUSE OF CLEAN (it composes across functions), to be proved with `MachineClean`'s induction
by its own lane (docs/31 D385); `StClean`, `ValClean`, `MachineClean` are NOT changed here.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-- Code that breaks the entry condition: a closure's or Π-type's code, or a sealed program's text holding no hole (one
that holds a hole is never run while it does, `nfSealed`), embedding a value that is not `EmbOk` (a term's `anyAtom`
walks its embedded values whole). -/
def codeBad (Γ : List IndDecl) : Value → Bool
  | .clo _ t _ | .tPi _ t _ => t.anyAtom (embBad Γ)
  | .sealed t => !t.hasLoanAtom && t.anyAtom (embBad Γ)
  | _ => false

/-- A value the kernel holds as a TYPE or a record (what `StClean` asks `TyClean` of). -/
def TypeHeld (st : MState) (T : Value) : Prop :=
  (∃ (f i : Nat) (b : Binding), st.env[f]?.bind (fun fr => fr.binds[i]?) = some b ∧
    (b.ty = some T ∨ ∃ ws j, b.lazyTy = some (T, ws, j))) ∨
  T ∈ st.absTy.toList ∨ st.goal = some T ∨ (∃ σ, (σ, T) ∈ st.refs) ∨ (∃ σ, (σ, T) ∈ st.etaRefs) ∨
  (∃ σ, (T, σ) ∈ st.neutrals) ∨ (∃ g ∈ st.globals, g.ty = T)

/-- **`KernelEmbOkG`** (a fact about the checker alone; STATED, consumed by no derivation yet: the discharge sites,
docs/31 D385's table, are not derived): at a state the entry conditions describe (`Pre`, clean), every type and record
the kernel holds is `EmbOk` (G2), and no value embedded in code anywhere in the kernel breaks it (G1, and G2 for code
inside types). Swept: (EV) in `Sweep.lean`, no violation at 129,324 registry states (depth 0) and 7,201 attack states at
every depth (docs/31 D385). Read true; its home is a clause of clean (RULING-73-D item 1). -/
def KernelEmbOkG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (st : MState), Pre K ρ st → StClean st →
    (∀ v ∈ Env.values st.env, v.anyAtom (codeBad K.Γ) = false) ∧
    (∀ T, TypeHeld st T → EmbOk K.Γ T ∧ T.anyAtom (codeBad K.Γ) = false)

end Ochr.Meaning.Steps.Form.Master
