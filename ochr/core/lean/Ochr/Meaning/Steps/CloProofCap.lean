import Ochr.Meaning.Steps.ProofMatchArm
import Ochr.Test

/-!
# A closure that CAPTURED A PROOF is outside the general statement's domain where its code runs (lead67, 2026-12-01; docs/31 D370; RULING-67-C)

The checker's `capture` (`Machine.lean`, the loop after `kept`) keeps a captured proof as a capture slot with its
recorded type AND rewrites every read of it in the closure's code to the embedded term `(⋆ : T)`
(`.ascribe (.val .proof) (.val T)`). Pinned below on the real checker (the stored closure printed in a rejection):
`C5 (n : Nat) (h : Eq(Nat, n, Z)) : Nat := (let f = (λ(x : Nat) : Nat => PE2(x, clone(n), h)); f(Z))` (accepted) stores
`fix _ (x : Nat) : Nat := PE2(x, clone(κ1), (⋆ : Eq(Nat, σ0, 0))) where κ1 = σ0, κ2 = ⋆`; at a closed proposition the
type is `⊤` (`C3`: `PE(x, (⋆ : ⊤))`).

**FINDING (PROVED, `not_valsOk_capBody`):** the general statement's entry condition on embedded values,
`t.valsOk (Strict.ValsP K ρ φ)`, is FALSE at that body at every good reference state (it embeds `⋆`; D337's
`not_valsP_proof`). The checker runs that body twice: at the closure's formation, typed (`checkFix` → `checkTail`, the
tail step's same condition), and at every call, in place (`runBodyCore` → `eval`). So `EvalAt`/`TailAt` (the induction
hypothesis) say NOTHING at either run: neither the `fix` step's (A) (the closure's membership from its body's typed
check) nor the call in place can be derived for a closure whose code reads a captured proof, as the checker stands.
-/

namespace Ochr.Meaning.Steps.Form.Erased

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-- The body `capture` stores for `C5`'s λ (`PE2(x, clone(κ1), (⋆ : T))`, `T` the captured hypothesis's type). -/
def capBodyC5 (T : Value) : Term :=
  .call (.const "PE2") [.place (.var 0), .prim "clone" [.place (.var 2)], .ascribe (.val .proof) (.val T)] false

/-- **The entry condition on embedded values fails at the stored body** (PROVED, standard axioms): at every good
reference state and every recorded type `T`. -/
theorem not_valsOk_capBody {K : RunCtx} {ρ : Assignment} {φ : Future} {s : SState}
    (hs : Strict.SGood K.dm K.Γ φ s) (T : Value) : ¬ (capBodyC5 T).valsOk (Strict.ValsP K ρ φ) := by
  intro h
  exact not_valsP_proof hs h.2.2.2.1.1

/-- The same at ANY term reading a captured proof through `capture`'s inlining: `(⋆ : T)` anywhere inside. -/
theorem not_valsOk_ascribeProof {K : RunCtx} {ρ : Assignment} {φ : Future} {s : SState}
    (hs : Strict.SGood K.dm K.Γ φ s) (T : Term) : ¬ (Term.ascribe (.val .proof) T).valsOk (Strict.ValsP K ρ φ) :=
  fun h => not_valsP_proof hs h.1

end Ochr.Meaning.Steps.Form.Erased

/-! ## The checker stores the inlined proof (guarded) -/

open Ochr.Test in
#guard_msgs (drop warning) in
ochr CloCP {
  def PE (x : Nat) (h : Eq(Nat, Z, Z)) : Nat := x
  def C3 (n : Nat) (h : Eq(Nat, Z, Z)) : Nat := (let f = (λ(x : Nat) : Nat => PE(x, h)); f(n))
  reject def C3r (n : Nat) (h : Eq(Nat, Z, Z)) : Nat := (let f = (λ(x : Nat) : Nat => PE(x, h)); let g = (λ(x : Nat) : Nat => Z); let e : Eq(Π(x : Nat). Nat, f, g) = refl; Z)
  def PE2 (x : Nat) (m : Nat) (h : Eq(Nat, m, Z)) : Nat := x
  def C5 (n : Nat) (h : Eq(Nat, n, Z)) : Nat := (let f = (λ(x : Nat) : Nat => PE2(x, clone(n), h)); f(Z))
  reject def C5r (n : Nat) (h : Eq(Nat, n, Z)) : Nat := (let f = (λ(x : Nat) : Nat => PE2(x, clone(n), h)); let g = (λ(x : Nat) : Nat => Z); let e : Eq(Π(x : Nat). Nat, f, g) = refl; Z)
}

-- The closure the checker stores at `C5`, as printed in `C5r`'s rejection: the captured hypothesis's reads are
-- `(⋆ : Eq(Nat, σ0, 0))`.
#guard (Ochr.Test.run "CloCP" CloCP).rejectedWith
    [("C5r", "the ascribed term has type ⊤, expected Eq(Π(x : Nat). Nat, fix _ (x : Nat) : Nat := PE2(x, clone(κ1), (⋆ : Eq(Nat, σ0, 0))) where κ1 = σ0, κ2 = ⋆"),
     ("C3r", "the ascribed term has type ⊤, expected Eq(Π(x : Nat). Nat, fix _ (x : Nat) : Nat := PE(x, (⋆ : ⊤)) where κ1 = ⋆")]
