import Ochr.Meaning.Strict.Fund
import Ochr.Meaning.Steps.CleanDefs

/-!
# What a checked run trusts (lead93, RULING-93-2 B: the general statement's thirteenth change, measured)

A CHECKED run of an embedded value tests nothing the reference's `strictVal` tests (docs/31 D438). The change gives
`EvalAt` two entry conditions, split by whether the reference's test reads the hint:
- (a) the HINT-FREE kinds (a constructor value, a closure, a sealed program: `Value.trustedHF`): per value, the
  reference's `.val` succeeds at every hint and state (`Strict.ValsS`), beside `valsOk ValsP`;
- (b) a BARE proof token (`Term.bareProof`: a `⋆` not the checker-built `(⋆ : A)`, whose truth its builder owes): the
  reference's success is an entry condition at a checked run too, as at an unchecked one.
-/

namespace Ochr.Meaning.Strict

open Ochr

/-- The hint-free kinds a checked `.val` trusts. -/
def _root_.Ochr.Value.trustedHF : Value → Bool
  | .ind .. | .clo .. | .sealed _ => true
  | _ => false

variable (K : RunCtx) (ρ : Assignment) (φ : Future) in
/-- **(a) The reference's test passes at a hint-free trusted value**, at every hint and state. -/
def ValsS (v : Value) : Prop :=
  v.trustedHF = true → ∀ (tl : Bool) (hint : TyS) (s : SState), (runT K ρ φ tl hint (.val v) s).isSome

end Ochr.Meaning.Strict

namespace Ochr

mutual
/-- **(b) A bare proof token**: a `.val ⋆` at one of the term's own value positions (`Term.valsOk`'s), not the term of
the checker-built `(⋆ : A)`. -/
def Term.bareProof : Term → Bool
  | .val v => v == .proof
  | .ascribe (.val .proof) A => A.bareProof
  | .assign _ t | .succ t | .ref t => t.bareProof
  | .letIn _ t u | .seq t u | .cong t u | .ascribe t u => t.bareProof || u.bareProof
  | .matchNat _ z s => z.bareProof || s.bareProof
  | .pi _ ds c => Term.bareProofList ds || c.bareProof
  | .fix _ _ ds c _ b => Term.bareProofList ds || c.bareProof || b.bareProof
  | .call f as _ => f.bareProof || Term.bareProofList as
  | .eq a b c | .id a b c => a.bareProof || b.bareProof || c.bareProof
  | .prim _ as | .tind _ as => Term.bareProofList as
  | .ctor _ _ _ ps as => Term.bareProofList ps || Term.bareProofList as
  | .matchInd _ _ arms => Term.bareProofArms arms
  | _ => false
termination_by structural t => t

def Term.bareProofList : List Term → Bool
  | [] => false
  | t :: ts => t.bareProof || Term.bareProofList ts
termination_by structural ts => ts

def Term.bareProofArms : List (Hint × Term) → Bool
  | [] => false
  | (_, t) :: ts => t.bareProof || Term.bareProofArms ts
termination_by structural ts => ts
end

end Ochr

namespace Ochr.Meaning.Strict

variable (K : RunCtx) (ρ : Assignment) (φ : Future) in
/-- **The entry condition on embedded values, with (a)**: the fundamental lemma at the value (`ValsP`) and, at a
hint-free trusted kind, the reference's test passing (`ValsS`). -/
def ValsPS (v : Value) : Prop := ValsP K ρ φ v ∧ ValsS K ρ φ v

end Ochr.Meaning.Strict

namespace Ochr.Meaning.Steps

open Ochr Ochr.Meaning

/-- (side branch, the thirteenth change's measurement) The entry condition's old half. -/
theorem _root_.Ochr.Term.valsOk.toP {K : RunCtx} {ρ : Assignment} {φ : Future} {t : Term}
    (h : t.valsOk (Strict.ValsPS K ρ φ)) : t.valsOk (Strict.ValsP K ρ φ) :=
  Form.Master.valsOk_mono (fun _ h => h.1) t h

/-- (side branch) The success premise's old shape (an unchecked run). -/
theorem oldOk {typed : Bool} {t : Term} {X : Prop} (h : (typed = false ∨ t.bareProof = true) → X) : typed = false → X :=
  fun e => h (.inl e)

end Ochr.Meaning.Steps
