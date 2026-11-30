import Ochr.Meaning.Steps.ErasedWrap
import Ochr.Meaning.Steps.MasterMatchInd
import Ochr.Meaning.Steps.ProofMatchAttack

/-!
# The match on a PROOF: the step, out of tail position and in it, and its rule lemma (lead58, 2026-11-30; docs/31 D323)

D320's most doubtful row. The reference does NOT run a match on a proof of a proposition that is not a subsingleton
(two constructors, or a data field: `Run.lean`'s `.matchInd`, the `.proof` case, D229): it gives `•` at `prop True`, the
state untouched. The checker's TYPED run checks every arm `t_c*` (the fields the arm cannot read as places bound as
locals: a data field to a fresh unknown, a proof field to `(⋆ : T_j)` at its type computed from the earlier fields;
D153, D154) and returns `⋆` at the match's type `B`, convertible to each arm's type; its untyped run returns `⋆` without
running. So the step's content is (R3) alone: **`⟦B⟧` is the TRUE proposition** at the step's extended assignment, and
the only route to it is a witness (D229, D231):

1. **The witness** (`proof_witness`, PROVED, any proposition, dependent or not): the scrutinee's type means a TRUE
   proposition (the scrutinee is a binding holding `⋆`: `ProofVarTrueG`, D322), i.e. `⟦D(ps)⟧ = prop (Nonempty car)`
   is inhabited, so some constructor `c` has a member `C_c(f̄)` of `D`'s carrier whose fields fit their shapes
   (`DataLib.mem_iff`): a data field a member of its field type, a proof field `•` with its proposition true, each at the
   earlier fields.
2. **The arm at the witness** (named, `ProofArmAtWitnessG`, MIXED): the checker's typed run of `t_c*`, from the state
   after the tag's access, is simulated (the induction hypothesis, at less fuel) from a reference state related to it at
   the assignment extended at the arm's fresh unknowns by the witness's data fields, so the arm's type `A_c` is TRUE
   there. Its content beyond the induction hypothesis is the START of the arm: the reference's run of `t_c*`'s binding
   prefix (`let g_j = σ_j` at a data field, `let g_j = (⋆ : T_j)` at a proof field) succeeds, each local related, which
   asks that the checker's field type `T_j` mean, at the extended assignment, the type the witness's field fits
   (`FieldFitM`, below).
3. **The rule lemma** (`proofMatch_rule`, PROVED from 1 and the two hypotheses it names): each arm's type true at a
   witness of its constructor, and the match's type the same meaning as each arm's (N3 at `B ≡ A_c`) ⇒ the match's type
   true.

`ProofMatchTailG` (`MasterMatchInd`, the tail form) is ALREADY in the wrapper's form: its conclusion `TailConcl` is, at a
term the table reads as a proof, `TailOutE`, whose `StrAgree T r.2` at the reference's `prop True` is (R3) at the leaf.
-/

namespace Ochr.Meaning.Steps.Form.Erased

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master
open Classical

/-! ## 1. The witness -/

/-- **A true proposition declared as an inductive has a witness** (MODEL; PROVED): if `•` is a member of `D`'s meaning at
the record `r`, `D` declared in `Prop`, then some constructor `c` builds a member of `D`'s carrier from fields fitting
their shapes (`DataLib.mem_iff`): `FitsM` gives each field, in order, its fit at the earlier fields' small readings. -/
theorem proof_witness (dm : DataModel) (d : IndDecl) (r : Rec) (hs : (d.sort == 0) = true)
    (h : Sem.proof ∈ₛ[dm.read] dm.tyR d r) :
    ∃ (c : Fin d.ctors.length) (fs : List Sem), dm.Mem d r (.dat d.name r c fs) ∧
      DataLib.FitsM dm.sig d r c 0 (DataLib.arity d c) [] fs := by
  have hne : Nonempty (dm.car d r) := by
    unfold DataModel.tyR at h
    rw [hs] at h
    obtain ⟨a, _⟩ := h
    exact a.down
  obtain ⟨x⟩ := hne
  have hm : dm.Mem d r (dm.meanC x) := (DataModel.mem_iff_meanC dm d r _).2 ⟨x, rfl⟩
  obtain ⟨c, fs, he, hf⟩ := (DataLib.mem_iff dm.sig d r _).1 hm
  exact ⟨c, fs, he ▸ hm, hf⟩

/-! ## 3. The rule lemma -/

/-- **The rule lemma of a match on a proof** (MODEL; PROVED): `ext c fs` is the assignment extended at arm `c`'s fresh
unknowns by the fields `fs` of a witness of constructor `c` (the step builds it); `B` is the match's type, read at an
assignment (`⟦B⟧ρ`, `Value.tyS`), each arm's type `A c` likewise. If (arm) every arm's type is TRUE at every witness of
its constructor, and (conv) the match's type means what each arm's type means at each such assignment (N3 at the
checker's `conv B A_c`), then at a true proposition the match's type is TRUE at the assignment of the witness the
proposition has. -/
theorem proofMatch_rule (dm : DataModel) (d : IndDecl) (r : Rec) (hs : (d.sort == 0) = true)
    (ext : Fin d.ctors.length → List Sem → Assignment) (B : Assignment → TyM)
    (A : Fin d.ctors.length → Assignment → TyM)
    (harm : ∀ (c : Fin d.ctors.length) (fs : List Sem), dm.Mem d r (.dat d.name r c fs) → DataLib.FitsM dm.sig d r c 0 (DataLib.arity d c) [] fs →
      A c (ext c fs) = TyM.prop True)
    (hconv : ∀ (c : Fin d.ctors.length) (fs : List Sem), B (ext c fs) = A c (ext c fs))
    (htrue : Sem.proof ∈ₛ[dm.read] dm.tyR d r) :
    ∃ (c : Fin d.ctors.length) (fs : List Sem), B (ext c fs) = TyM.prop True := by
  obtain ⟨c, fs, hm, hf⟩ := proof_witness dm d r hs htrue
  exact ⟨c, fs, (hconv c fs).trans (harm c fs hm hf)⟩

/-! ## The step out of tail position, in the wrapper's form, and the fact it rests on -/

/-- **`EvalAtIf` at TYPED runs only** (lead59, docs/31 D339): the form a step is stated in while its untyped case waits for
the model's reading of a typeless `⋆` (the ruling RULING-TYPELESS-EQUATION on D338: at an untyped run whose type is
wanted the checker returns `⋆` with no type, and `OutL`'s clause R4 as it stands asks the reference's type to be `err`). -/
def EvalAtIfT (K : RunCtx) (ρ : Assignment) (φ : Future) (n : Nat) (t : Term) (Q : SState → Prop) : Prop :=
  ∀ (st st' : MState) (hint : Option Value) (v : Value) (T? : Option Value) (s : SState) (π : Nat → Nat),
    Q s → ModeR st → st.tailNext = false → 0 < st.env.size →
    (st.tailDecl = none ∨ st.tailDecl = some (K.D.declOf (DecideScope.topReadings st) t)) →
    Pre K ρ st → RecTie K ρ st → Rel K ρ φ π st s → Strict.SGood K.dm K.Γ φ s →
    t.valsOk (Strict.ValsP K ρ φ) → t.absBelow st.absTy.size → HintBelow hint st.absTy.size → EvalClean st t hint →
    t.hasHolePrim = false → DecTab K.D st' →
    ∀ bh, Runs (Ochr.eval n true t hint) st bh (v, T?) st' →
    OutL K ρ φ π st st' s (runT K ρ φ st.tailNext (hintM K ρ hint) t) v T? t ∧ Kept st st'

/-- `EvalAtIf` gives its typed half (at no given type: since main's D157 a typed run of a match on a proof of a
non-subsingleton with no given type is REJECTED, so at such a match this half is vacuous; lead60, docs/31 D342). -/
theorem EvalAtIf.typed {K : RunCtx} {ρ : Assignment} {φ : Future} {n : Nat} {t : Term} {Q : SState → Prop}
    (h : EvalAtIf K ρ φ n t Q) : EvalAtIfT K ρ φ n t Q :=
  fun st st' hint v T? s π hQ hm htn hne htd hp hrt hr hS hv hab hhb hec hnh hD bh hrun =>
    h st st' true hint v T? s π hQ hm (fun _ => htn) hne htd hp hrt hr hS hv hab hhb hec hnh (fun e => by cases e) hD none
      (optTyClean_none _) bh hrun

/-- **The step for a match on a proof of a proposition that is NOT a subsingleton, out of tail position, TYPED**
(STATED; RESTATED by lead59 at `typed = true`, docs/31 D339: at an untyped run with its type wanted the checker returns
`⋆` with no type, `PMUnt`'s `C`, and as `OutL`'s R4 stands the untyped case is FALSE; it returns with the typeless reading,
RULING-TYPELESS-EQUATION). The wrapper at a `.matchInd` whose scrutinee the reference reads as a proof (`tagOf` giving
`•`): the checker's typed run (every arm checked with its fields as locals, `⋆` at the match's type) is simulated by the
reference's `•` at `prop True` at the same state, and the checker's type means the TRUE proposition. Its derivation:
`Steps/ProofMatchDerive.lean`. -/
def ProofMatchStepG (K₀ : RunCtx) (φ : Future) : Prop :=
  ∀ n, IH K₀ φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (p : Place) (ty : String) (arms : List (Hint × Term)),
    K₀.D.subsingleton ty = false →
    EvalAtIfT { K₀ with Δ := Δ } ρ φ n (.matchInd p ty arms)
      (fun s => (K₀.D.flags (scopeOf s) (.matchInd p ty arms)).2 = true ∧
        ∃ s₁, tagOf { K₀ with Δ := Δ } φ p indTag s = some (.proof, s₁))

/-! **The arm at a witness, `ProofArmAtWitnessG`** (MIXED; READ TRUE where the constructor has no dependent field, DOUBTED nowhere for a
proposition that is not a subsingleton; NOT derived): the content of D231's "(I) on the rewritten arm". At a match on a
proof whose scrutinee's type means `D`'s code at the record `r`, for every witness `C_c(f̄)` of `D` at `r` (a member,
fields fitting, `proof_witness`'s conclusion) and every successful typed run of the arm `t_c*` the checker makes from the
state after the tag's access (at less fuel), the arm's type `A_c` is TRUE at an extension of the assignment that sends the
arm's fresh unknowns (`bindDataFields`'s `σ_j`, one per data field) to the witness's data fields. Its content beyond the
induction hypothesis at `t_c*` is the arm's START: the reference's run of `t_c*`'s binding prefix succeeds, each local
related, which asks the checker's field type `T_j` (computed by `bindDataFields` from the parameters and, at a dependent
constructor, the earlier LOCALS) to mean at the extension the type the witness's field fits (`DataLib.FitsOneM` of
`S.shape d r c j e`, `e` the earlier fields' small readings): at a field type mentioning no earlier field, the data
model's faithfulness at the declared field type at the parameters; at a dependent one, the same through "a member is
determined by its small reading" (`DataLib.Members`). Stated in prose here: its Lean form fixes `bindDataFields`'s
inversion, a checker fact the machine lane owns. -/

end Ochr.Meaning.Steps.Form.Erased
