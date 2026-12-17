import Ochr.Meaning.Steps.StepValKinds
import Ochr.Meaning.Steps.MasterMatchInd

/-!
# The named facts the merge of D182 to D184 owes (merge1; STATED, not proved)

The checker of main cf776adeb changed under the proof line in three ways this file answers for (each fact is stated once,
in the form its consumer needs, with a row in `OPEN.md`, status "stated (merge1)"):

* D183: a match not in tail position is its block's CALL on every path (a known constructor as an unknown one; every arm
  checked in a type-checking run). The derived steps of the old path (`stepMatchSev_val`, `stepMatchSev_lend`,
  `stepMatchSev_lend8`: the arm in place inside `joinEnds`, with `blockEntry`'s entry and the lending marks) are deleted
  with it; the non-tail several-constructor match now rests on the block's step (`Steps/MasterBlock.lean`, lead105).
* D182: a sealed program's type is READ OFF ITS TEXT (`sealedType`: its head's declared function type at its arguments),
  never by a type-checking re-run; `SealedTypeReadG` is what the typing re-run's facts become (the sealed kinds of
  `ValAgreeG` and `ValRefG`, row 204's `SealedRerunSimG`, the exclusion's rows TR00/TR05).
* D182's entry: the read trusts the arguments, not re-checked at the read; what it owes is `UncheckedCloseArgsG`.

The one-constructor match is NOT among them: on cf776adeb it still runs its one arm in place (D93), no block and no join,
so `stepMatchOne_val` and `stepMatchOne_unk` stand as they were.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

-- (R6 a, merge1; D183) `BlockCallMeansMatchG` DELETED (lead105): its first class (a known constructor or numeral, an
-- untyped run, a direct place, not in tail position) is the DERIVED step `stepBlockMatch` (`Steps/MasterBlock.lean`, from
-- `BlockCallPtG` and `BlockCallFnG`); the rest is restated there as `BlockMatchTypedG` (the type-checking run),
-- `BlockMatchUnknownG` (an unknown scrutinee) and `MatchTailSevG` (a match in tail position, which is no block;
-- lead107: its several-constructor half DERIVED, `stepMatchTailSev_val`; lead108: its number half, `MatchTailNatG`
-- between, DERIVED, `stepMatchTailNat_val`: deleted).

/-- (R6 b, merge1; D182) **The type `sealedType` reads off a sealed program's text means the reference's type of that
sealed value** (MIXED; stated, not proved). `sealedType` reads, from the text [Close] wrote, the head's function type at
the arguments: the codomain for a result, its content for a borrow result's content, the borrowed parameter's domain's
content for a fill. At a related state, that type means the reference's own type of the sealed value (`valT`), where the
reference's tests at the value pass. It replaces everything about the type-checking re-run of a sealed text: row 204
(`SealedRerunSimG`, never stated), the thirteenth change's exclusion (rows TR00/TR05), and the sealed kinds of `ValAgreeG`
(row 202) and `ValRefG` (row 203), whose sealed case is to be derived from it and the embedded value's arm's inversion (the
arm types a sealed program by `valType?`, which reads `sealedType`). Its truth needs `UncheckedCloseArgsG` (below) for the
texts closed off in a run that is not type-checking. -/
def SealedTypeReadG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (n : Nat) (t : Term) (st st' : MState) (bh : Nat)
    (T : Value) (s : SState) (H : TyS),
    Pre K ρ st → Rel K ρ φ π st s → Strict.SGood K.dm K.Γ φ s → (Term.val (.sealed t)).EmbTyped K ρ st →
    Runs (Ochr.sealedType n t) st bh T st' →
    (strictVal K.dm.read (.sealed t) (meanV K ρ φ H (.sealed t), { valT K ρ φ H (.sealed t) with label := none }) s).isSome →
    (Value.tyS K.dm K.M K.Γ ρ T).m = (valT K ρ φ H (.sealed t)).m

/-- (R6 c, merge1; D182's entry: "the proof owes") **A call closed off in a run that is not type-checking has arguments of
its parameters' types** (MIXED; stated, not proved). D182 deleted the re-check of a sealed program's arguments against its
head's parameters (the typing re-run's `callType`); a call made in a type-checking run had its arguments checked there,
and a call closed off in a run that is not type-checking (a called body, an observation's run, a sealed program's re-run)
runs checked code. Stated at `closeCall` in `closeCall_step_stmt`'s form: from a related state of a run that is not
type-checking, a successful [Close] of the callee `fv` at the arguments `ws` has the reference's arguments members along
the callee's function type (`ArgsMember`). Consumer: `SealedTypeReadG`'s truth at such a text. -/
def UncheckedCloseArgsG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (fuel : Nat) (st st' : MState) (fv : Value)
    (ws : Array Value) (kind : Kind) (res : DeclInfo) (fills : Array Bool) (tys : Array (Option Value)) (v : Value)
    (s : SState) (fres : Res) (as : List Res) (bh : Nat),
    st.typing = false →
    Good K.dm K.M K.Γ ρ (st.withTemps (fv :: ws.toList)) → CtxOk K ρ st →
    Rel K ρ φ π (st.withTemps (fv :: ws.toList)) s →
    run K ρ (fun l => φ (π l)) (.plain .err) (.val fv) s = some (fres, s) → fres.2.m.isPi = true →
    ArgsAgree K ρ φ π ws as →
    Runs (Ochr.closeCall fuel ws.size kind res fills tys) (st.withTemps (fv :: ws.toList)) bh v st' →
    ArgsMember K.dm.read fres.2.m as

end Ochr.Meaning.Steps.Form.Master
