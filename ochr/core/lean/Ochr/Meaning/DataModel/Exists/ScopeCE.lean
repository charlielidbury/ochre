import Ochr.Meaning.DataModel.Exists.KnotCE
import Ochr.Meaning.DataModel.CtorMem
import Ochr.Meaning.DataModel.Exists.Knot.Congr

/-!
# Weakening in the declaration list needs a scope invariant (exists8, the lead's ruling (a))

The reference run reads the declaration list `K.Γ` not only at the names a term mentions: reading a
field of a constructor value whose content is a tree of ANOTHER declaration than the field's shape
names (a strong update's tree, D112) looks that tree's declaration up by the name the tree carries
(`DataModel.readTy`'s `ownTy`, through `Sem.stepField` and `Sem.follow`). So the run of a term that
names no declaration at all can differ between a declaration list and an extension of it, when the
state holds a tree whose name only the extension declares.

The smallest instance (`run_differs`): the lists `[]` and `[L]`; the state one binding `x : M` holding
`MkM(t)` where `M`'s record makes its field a `N`, and `t` is a tree of `L` (`MkL`); the term `x.0`.
Under `[]` the read fails (`ownTy` finds no `L`); under `[L]` it reads `t` at `L`'s type. The state
names `L`, which `[]` does not declare: it is outside the scope invariant (`Γ1`'s names only), which
is therefore necessary.

SINCE lead111 (RULING-94-2 (1): `readTy` reads a tree at its own record, and looks a declaration up by
name, ONLY in a DEPENDENT field), THIS INSTANCE NO LONGER DIFFERS: `M`'s field is not dependent, so it
is read at its shape, `N`'s type, under every list (`follow_any`), and the read of `x.0` fails under
every list, `t` being no member of `N` (`run_none`, `run_same`). The statements `follow_nil`,
`follow_L`, `run_L` and `run_differs` were false after the change and are restated so. The lookup by
name, and with it the list-dependence, survives only at a dependent field: the counterexample is OWED
again at a dependent field wherever the scope invariant's necessity is cited (`Program.lean`).
-/

namespace Ochr.Meaning.DataModel.Exists.ScopeCE

open Ochr Ochr.Meaning Ochr.Meaning.DataLib

def declL : IndDecl := { name := "L", ctors := [("MkL", [])] }
def declN : IndDecl := { name := "N", ctors := [("MkN", [])] }
def declM : IndDecl := { name := "M", ctors := [("MkM", [("x", .tind "N" [])])] }

/-- `M`'s record: its field is an `N`. -/
def recM : Rec
  | [(0, 0, [])] => .data declN
  | _ => .none
/-- `L`'s record: nothing to keep. -/
def recL : Rec := fun _ => .none

/-- A tree of `L`. -/
def tL : Sem := .dat declL recL 0 []
/-- `MkM(t)` with `t` a tree of `L` where the shape says `N`. -/
def vM : Sem := .dat declM recM 0 [tL]

/-- **Under every list the read of `x.0` gives `t` at `N`'s type** (lead111: `M`'s field is not dependent, so it
is read at its shape; no declaration is looked up). -/
theorem follow_any (dm : DataModel) (Γ : List IndDecl) :
    Sem.follow dm Γ (.plain (dm.rawTy declM recM)) vM [.proj 0] =
      some (tL, .plain (dm.rawTy declN (DataLib.contRec recM (DataLib.contStep 0 0 [])))) := by
  have hnd : declM.fieldDependent 0 0 = false := by decide
  simp only [declM] at hnd
  simp [Sem.follow, Sem.step, Sem.stepField, vM, tL, DataModel.rawTy, Code0.dataCode?, declM, DataModel.readTy,
    DataModel.sig, uSig, uShape, recM, kindKey, projIdx, DataModel.ownTy, declN, Sem.asNat_dat, TyS.plain, TyM.dataCode?,
    hnd, DataModel.shapeReadTy, DataModel.OwnCarrier]

/-! ## The run of `x.0` -/

/-- The binding `x : M` holding `vM`. -/
noncomputable def bx (dm : DataModel) : SBinding := { ty := .plain (dm.rawTy declM recM), val := fun _ => vM, decl := .other }
/-- One frame, the binding `x`. -/
noncomputable def sx (dm : DataModel) : SState := stateOf 0 [bx dm]
/-- The place `x.0`. -/
def px : Place := .proj 0 (.var 0)

theorem sx_shape (dm : DataModel) : (sx dm).shape = fun _ => none := rfl

theorem sx_live (dm : DataModel) : (sx dm).liveLabels = [] := by
  have h0 : ∀ l : List Pos, List.filterMap (fun _ : Pos => (none : Option Nat)) l = [] := by
    intro l; induction l with
    | nil => rfl
    | cons _ _ ih => simp [ih]
  simp [SState.liveLabels, sx_shape, h0]

theorem contentOf_px (K : RunCtx) (φ : Future) :
    contentOf K φ px (sx K.dm) = (Sem.follow K.dm K.Γ (.plain (K.dm.rawTy declM recM)) vM [.proj 0]).map
      fun vt => ((vt.1, { vt.2 with label := none }, .bind 0 0, [.proj 0]), sx K.dm) := by
  have hacc : ∀ pos hit, (sx K.dm).access pos hit = sx K.dm := fun pos hit => Attack.access_noShape _ (sx_shape _) pos hit
  have htf : (sx K.dm).typedFuture φ = φ := by funext l; simp [SState.typedFuture, sx_live]
  have hv : (sx K.dm).varPos 0 = some (.bind 0 0) := by simp [sx, SState.varPos, stateOf, SState.topIdx]
  have hty : (sx K.dm).tyAt (.bind 0 0) = .plain (K.dm.rawTy declM recM) := by simp [sx, SState.tyAt, stateOf, bx]
  have hval : (sx K.dm).valAt (.bind 0 0) φ = vM := by simp [sx, SState.valAt, stateOf, bx]
  simp only [contentOf, resolve, px, Place.steps, hacc, htf, hv, Option.map_some, hty, hval, List.nil_append]
  cases Sem.follow K.dm K.Γ (TyS.plain (K.dm.rawTy declM recM)) vM [Step.proj 0] <;> rfl

theorem tL_mem (dm : DataModel) : tL ∈ₛ[dm.read] dm.rawTy declL recL := by
  have h := dm.ctorR_mem declL recL 0 [] rfl (by decide) rfl (fun i f hf => by simp at hf)
    (fun c i e hc hi _ => by
      have : c = 0 := by simp [declL] at hc; omega
      subst this; simp [declL, DataLib.arity] at hi)
  have e1 : DataModel.ctorR declL recL 0 [] = tL := rfl
  have e2 : dm.tyR declL recL = dm.rawTy declL recL := by simp [DataModel.tyR, DataModel.rawTy, declL]
  rwa [e1, e2] at h

/-- `t`, a tree of `L`, is no member of `N`'s type at any record. -/
theorem tL_not_memN (dm : DataModel) (r : Rec) : ¬ tL ∈ₛ[dm.read] dm.rawTy declN r := by
  intro hw
  have hm : dm.Mem declN r tL := by
    obtain ⟨a, ha⟩ := hw
    exact (dm.mem_iff_meanC declN r tL).2 ⟨a, (dm.read_car a).symm.trans ha⟩
  obtain ⟨_, _, he, -⟩ := (DataLib.mem_iff dm.sig declN r _).1 hm
  exact absurd (congrArg IndDecl.name (Sem.dat.inj he).1) (by decide)

/-- **Under every list the read of `x.0` fails** (lead111; before, only under `[]`, where `ownTy` found no `L`):
it reads `t` at `N`'s type, and `t` is no member of it. -/
theorem run_none (K : RunCtx) (ρ : Assignment) (φ : Future) (tl : Bool) (h : TyS)
    (hD : ∀ sc t, K.D.flags sc t = (false, false)) : runT K ρ φ tl h (.place px) (sx K.dm) = none := by
  have hc : contentOf K φ px (sx K.dm) =
      some ((tL, .plain (K.dm.rawTy declN (DataLib.contRec recM (DataLib.contStep 0 0 []))), .bind 0 0, [.proj 0]),
        sx K.dm) := by
    rw [contentOf_px, follow_any]; rfl
  have hw : tL.whole := by simp [tL, Sem.whole]
  have hg : ¬ ReadGood K.dm.read (K.dm.rawTy declN (DataLib.contRec recM (DataLib.contStep 0 0 []))) tL := by
    rintro (hm | ⟨he, -⟩)
    · exact tL_not_memN K.dm _ hm
    · have := congrArg TyM.dataCode? he
      simp [DataModel.rawTy, TyM.err, TyM.dataCode?, Code0.dataCode?] at this
  simp only [runT]
  rw [hD]
  simp only [SM.erasedIf, SM.stmtIf, Bool.false_eq_true, if_false,
    SM.guarded_of (Strict.Witness.contentOk_noLive (sx_live K.dm) px)]
  simp only [readPlace, hc, bind, Option.bind]
  rw [if_neg (fun hn => hn hw)]
  exact if_pos hg

/-- **The run of `x.0` is the same under `[]` and `[L]`** (lead111; before, `run_differs`: it failed under `[]` and
read `t` at `L`'s type under `[L]`): it fails under both. -/
theorem run_same (K : RunCtx) (ρ : Assignment) (φ : Future) (tl : Bool) (h : TyS)
    (hD : ∀ sc t, K.D.flags sc t = (false, false)) :
    runT { K with Γ := [] } ρ φ tl h (.place px) (sx K.dm) = none ∧
      runT { K with Γ := [declL] } ρ φ tl h (.place px) (sx K.dm) = none :=
  ⟨run_none { K with Γ := [] } ρ φ tl h hD, run_none { K with Γ := [declL] } ρ φ tl h hD⟩

/-! ## At ONE list, two models differing at `L`'s records: the same run (the lead's ruling, point 2)

With the declaration list fixed at the whole program's, a later declaration's records change between
stages, not the list. The read of `x.0` through the tree of `L` reads `L`'s declaration from the list
and its type at the record the TREE carries (`DataModel.rawTy`, the universal signature's carrier),
never `L`'s record in the model: `Knot.runT_congrR` (no hypothesis on the state) gives the same run
under the two models. -/
theorem run_models_same (K : RunCtx) (ρ : Assignment) (φ : Future) (tl : Bool) (h : TyS)
    (R : List Sem → Rec) (s : SState) :
    runT { K with Γ := [declL] } ρ φ tl h (.place px) s =
      runT { K with Γ := [declL], dm := setRec K.dm declL R } ρ φ tl h (.place px) s :=
  Knot.runT_congrR { K with Γ := [declL] } declL R ρ φ tl (.place px) h s ⟨rfl, rfl⟩

end Ochr.Meaning.DataModel.Exists.ScopeCE
