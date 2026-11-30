import Ochr.Meaning.Steps.ProofMatchStep

/-!
# The match on a proof: the induction hypothesis at the checker's REWRITTEN arm (lead59, 2026-11-30; docs/31 D337)

`Machine.evalMatchByType` checks each arm of a match on a proof of a proposition that is not a subsingleton as
`t_c* = bindDataFields … c a`: `let g_j = σ_j` at a data field (a fresh unknown), `let g_j = (⋆ : T_j)` at a proof field
(D153: every field of a proposition with several constructors; D154: every field of a dependent constructor with a data
field), then the arm with the field places renamed. The step for the match (`ProofMatchStepG`) needs the induction
hypothesis at `t_c*` (that is what the checker runs, one `eval`), at the assignment EXTENDED by a witness's fields.

**Finding (this file, Lean): one entry condition of the induction hypothesis is FALSE there.** `EvalAt` asks
`t.valsOk (Strict.ValsP K ρ φ)`: the fundamental lemma at every embedded value, at EVERY hint (`ValsP v = Fund K ρ φ
(.val v)`). The reference's `.val` clause types `⋆` (and every type value) by the HINT it is run at, unchecked
(`Run.lean`'s `.val`, `strictVal`'s last case), so at the hint `Nat` it returns `•` at `Nat`, not a good result:
`ValsP ⋆` is false at every good reference state (`not_valsP_proof`), so is `ValsP` at a type value such as `Nat`'s
(`not_valsP_tNat`), and so `valsOk` fails at every rewritten arm that binds a proof field (`not_valsOk_proofLocal`).
The guards at the end pin that the checker makes exactly such a term at the simplest match on a proof with two
constructors (`OrArm`) and at one whose proof field's type is an equation (`EqArm`).
-/

namespace Ochr.Meaning.Steps.Form.Erased

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master

/-- The reference's run of an embedded `⋆`: `•` at whatever hint it is run at, unchecked. -/
theorem runT_val_proof (K : RunCtx) (ρ : Assignment) (φ : Future) (tl : Bool) (s : SState) (hint : TyS) :
    runT K ρ φ tl hint (.val .proof) s = some ((.proof, { hint with label := none }), s) := by
  rw [runT_val_def]; rfl

/-- The reference's run of the embedded type value `Nat`: its code at whatever hint it is run at, unchecked. -/
theorem runT_val_tNat (K : RunCtx) (ρ : Assignment) (φ : Future) (tl : Bool) (s : SState) (hint : TyS) :
    runT K ρ φ tl hint (.val .tNat) s = some ((.ty TyM.nat, { hint with label := none }), s) := by
  rw [runT_val_def]; rfl

theorem nat_ne_err : TyM.nat ≠ TyM.err := fun e => by
  have := congrArg TyM.isErr e
  simp [TyM.isErr, TyM.nat, TyM.err] at this

/-- **`ValsP ⋆` is FALSE at every good reference state** (MODEL; PROVED): run at the hint `Nat`, the embedded `⋆` gives
`•` at `Nat`, which is neither a member, nor moved, nor at the error type. -/
theorem not_valsP_proof {K : RunCtx} {ρ : Assignment} {φ : Future} {s : SState}
    (hs : Strict.SGood K.dm K.Γ φ s) : ¬ Strict.ValsP K ρ φ .proof := by
  intro h
  rcases (h false (.plain TyM.nat) s s _ hs (runT_val_proof K ρ φ false s _)).1 with h1 | h1 | ⟨h1, -⟩
  · obtain ⟨a, ha⟩ := h1; cases ha
  · cases h1
  · exact nat_ne_err h1

/-- **`ValsP` at an embedded TYPE value is FALSE at every good reference state** (MODEL; PROVED; `Nat`'s code as the
instance): a type value is typed by the hint too, and a type's code is not a number. -/
theorem not_valsP_tNat {K : RunCtx} {ρ : Assignment} {φ : Future} {s : SState}
    (hs : Strict.SGood K.dm K.Γ φ s) : ¬ Strict.ValsP K ρ φ .tNat := by
  intro h
  rcases (h false (.plain TyM.nat) s s _ hs (runT_val_tNat K ρ φ false s _)).1 with h1 | h1 | ⟨h1, -⟩
  · obtain ⟨a, ha⟩ := h1; cases ha
  · cases h1
  · exact nat_ne_err h1

/-- **The induction hypothesis's entry condition fails at a rewritten arm binding a proof field** (PROVED): a term
`let g = (⋆ : T); u` (what `bindDataFields` makes at a proof field) has no `valsOk (ValsP …)` at any good reference
state. So `EvalAt` at it, as stated, is vacuous: the step for a match on a proof cannot get the arm's type from the
induction hypothesis at `t_c*`. -/
theorem not_valsOk_proofLocal {K : RunCtx} {ρ : Assignment} {φ : Future} {s : SState}
    (hs : Strict.SGood K.dm K.Γ φ s) (x : Hint) (T : Term) (u : Term) :
    ¬ (Term.letIn x (.ascribe (.val .proof) T) u).valsOk (Strict.ValsP K ρ φ) := by
  intro h
  exact not_valsP_proof hs h.1.1

end Ochr.Meaning.Steps.Form.Erased

/-! ## The checker makes such a term (guarded) -/

open Ochr.Test in
#guard_msgs (drop warning) in
ochr PMArm {
  inductive Or2 (P : Prop) (Q : Prop) : Prop := inl(p : P) | inr(q : Q)
  def OrArm (P : Prop) (h : Or2(P, P)) : P := match h { inl(a) => a, inr(b) => b, }
  def EqArm (n : Nat) (h : Or2(Eq(Nat, n, Z), Eq(Nat, n, Z))) : Eq(Nat, n, Z) := match h { inl(a) => a, inr(b) => b, }
}

namespace Ochr.Meaning.Steps.ProofMatchArmG

open Ochr

#guard (Ochr.Test.runWith (some Prelude) "PMArm" PMArm {} (located := false)).allAsExpected

/-- The checker's state at the entry of a body with two parameters (the frame: `self`'s slot, then the parameters). -/
def entryArm (nm : String) : Option MState :=
  let r := Ochr.Test.runWith (some Prelude) "PMArm" PMArm { recordStates := true } (located := true)
  match r.rows.find? (·.name == nm) with
  | some row => (row.trace.toList.filterMap fun e => match e with
      | .state _ _ _ st => if st.env.size == 2 && st.env[1]!.binds.size == 3 then some st else none
      | _ => none).head?
  | none => none

/-- Arm `c` of a body that is a match, as the surface resolves it. -/
def armArm (nm : String) (c : Nat) : Term :=
  let p := Ochr.Test.libOf {} 2000000 PMArm ++ PMArm.decls
  match PMArm.decls.find? (·.name == nm) with
  | some d => match Ochr.Surface.resolveProgram p d with
    | .ok (.defn df) => match df.body with
      | .matchInd _ _ arms => (arms[c]?.map (·.2)).getD .zero
      | _ => .zero
    | _ => .zero
  | none => .zero

/-- What the typed check runs for arm `c` (`bindDataFields` at `Or2`'s constructor `c`, at the scrutinee's parameters
read from the entry state's binding of `h`). -/
def boundArm (nm : String) (c : Nat) : Option Term :=
  (entryArm nm).bind fun st => match st.inds.find? (·.name == "Or2"), st.env[1]!.binds[2]!.ty with
    | some d, some (.tInd _ ps) => match runMachine (Ochr.bindDataFields 1000 (.var 0) d ps c (armArm nm c)) st 100000 with
      | (.ok t _, _, _) => some t
      | _ => none
    | _, _ => none

-- `OrArm`: each arm's proof field is let-bound to `⋆` at the unknown `P`
#guard [0, 1].all fun c => match boundArm "OrArm" c with
  | some (.letIn _ (.ascribe (.val .proof) (.val (.abs _))) (.place (.var 0))) => true
  | _ => false
-- `EqArm`: each arm's proof field is let-bound to `⋆` at an EQUATION, an embedded type value
#guard [0, 1].all fun c => match boundArm "EqArm" c with
  | some (.letIn _ (.ascribe (.val .proof) (.val (.tEq _ _ _))) (.place (.var 0))) => true
  | _ => false

end Ochr.Meaning.Steps.ProofMatchArmG
