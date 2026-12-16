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

**FINDING (PROVED under the old `.val` clause; CLOSED twice: by main's D161 below, and by the model's eleventh change,
docs/31 D396, under which `valsOk_capBody` holds):** the general statement's entry condition on embedded values,
`t.valsOk (Strict.ValsP K ρ φ)`, is FALSE at that body at every good reference state (it embeds `⋆`; D337's
`not_valsP_proof`). The checker runs that body twice: at the closure's formation, typed (`checkFix` → `checkTail`, the
tail step's same condition), and at every call, in place (`runBodyCore` → `eval`). So `EvalAt`/`TailAt` (the induction
hypothesis) say NOTHING at either run: neither the `fix` step's (A) (the closure's membership from its body's typed
check) nor the call in place can be derived for a closure whose code reads a captured proof, as the checker stood.

**CLOSED by main's D161 (merged into the proof line by lead72, docs/31 D382).** `capture` no longer rewrites a read
of a captured proof: the read stays a read of its capture slot (`pushCaps` binds the slot to `⋆` at the recorded type
and reading, with the proof flag). `valsOk_capBody` and `valsOk_ascribeProof` are KEPT AS A RECORD: they are
about a term the checker no longer builds. The body the checker stores at `C5` now is `PE2(x, clone(κ1), κ2)`
(`capBodyC5D161`, the guard below), which embeds no value at all, so the entry condition on embedded values HOLDS
there at every predicate (`valsOk_capBodyC5D161`, PROVED): D370's finding is closed at `C5`.
-/

namespace Ochr.Meaning.Steps.Form.Erased

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-- The body `capture` STORED, before main's D161, for `C5`'s λ (`PE2(x, clone(κ1), (⋆ : T))`, `T` the captured
hypothesis's type). A record: the checker no longer builds it. -/
def capBodyC5 (T : Value) : Term :=
  .call (.const "PE2") [.place (.var 0), .prim "clone" [.place (.var 2)], .ascribe (.val .proof) (.val T)] false

/-- A value the reference tests at the hint is no sealed block's head (lead102: `valsOk` descends only there). -/
theorem valsOkSealed_of_tested {P : Value → Prop} {T : Value} (hT : (T.hintTested || T.isTyVal) = true) :
    T.valsOkSealed P := by
  cases T <;> simp_all [Value.hintTested, Value.isTyVal, Value.valsOkSealed]

/-- **The entry condition on embedded values at the stored body** (PROVED): under the OLD `.val` clause it FAILED at every
good reference state (D370, through `not_valsP_proof`); under the model's eleventh change (docs/31 D396) `⋆` and a
type value are tested at the hint, so it HOLDS (a RECORD since main's D161, about a term the checker no longer builds). -/
theorem valsOk_capBody {K : RunCtx} {ρ : Assignment} {φ : Future} (T : Value) (hT : (T.hintTested || T.isTyVal) = true) :
    (capBodyC5 T).valsOk (Strict.ValsP K ρ φ) :=
  ⟨trivial, ⟨trivial, ⟨⟨trivial, trivial⟩, ⟨⟨⟨Strict.valsP_of_hintTested rfl, trivial⟩, ⟨Strict.valsP_of_tested hT, valsOkSealed_of_tested hT⟩⟩, trivial⟩⟩⟩⟩

/-- The same at ANY term reading a captured proof through `capture`'s old inlining, `(⋆ : T)`. -/
theorem valsOk_ascribeProof {K : RunCtx} {ρ : Assignment} {φ : Future} (T : Term)
    (hT : T.valsOk (Strict.ValsP K ρ φ)) : (Term.ascribe (.val .proof) T).valsOk (Strict.ValsP K ρ φ) :=
  ⟨⟨Strict.valsP_of_hintTested rfl, trivial⟩, hT⟩

/-- The body `capture` stores for `C5`'s λ since main's D161: `PE2(x, clone(κ1), κ2)`, each captured value read
through its slot (the indices as the printer reads a closure's code, `Pretty.lean`: `x` at 0, the own-name slot at 1,
then the captures, the last nearest: `κ2` at 2, `κ1` at 3). -/
def capBodyC5D161 : Term :=
  .call (.const "PE2") [.place (.var 0), .prim "clone" [.place (.var 3)], .place (.var 2)] false

/-- **D370's finding CLOSED at `C5`** (PROVED, no hypothesis): the body the checker stores since main's D161 embeds no
value, so the general statement's entry condition on embedded values holds there, at every predicate (in particular
at `Strict.ValsP K ρ φ`, at every reference state). -/
theorem valsOk_capBodyC5D161 (P : Value → Prop) : capBodyC5D161.valsOk P := by
  simp [capBodyC5D161, Term.valsOk, Term.valsOkList]

end Ochr.Meaning.Steps.Form.Erased

/-! ## The checker stores the capture slot's read, not an inlined proof (guarded; main's D161) -/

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

-- The closure the checker stores at `C5`, as printed in `C5r`'s rejection. Until main's D161 the captured
-- hypothesis's reads were `(⋆ : Eq(Nat, σ0, 0))` (`PE2(x, clone(κ1), (⋆ : Eq(Nat, σ0, 0)))`, `PE(x, (⋆ : ⊤))`); since
-- D161 they are reads of the capture slot `κ2` (`capBodyC5D161`).
#guard (Ochr.Test.run "CloCP" CloCP).rejectedWith
    [("C5r", "the ascribed term has type ⊤, expected Eq(Π(x : Nat). Nat, fix _ (x : Nat) : Nat := PE2(x, clone(κ1), κ2) where κ1 = σ0, κ2 = ⋆"),
     ("C3r", "the ascribed term has type ⊤, expected Eq(Π(x : Nat). Nat, fix _ (x : Nat) : Nat := PE(x, κ1) where κ1 = ⋆")]
