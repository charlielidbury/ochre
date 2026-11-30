import Ochr.Meaning.Steps.ErasedWrap
import Ochr.Meaning.Steps.RewriteAttack

/-!
# The rewriting primitives: the step and its rule lemma (lead58, 2026-11-30; docs/31 D324)

`rewrite h in u` (and `rewrite ← h in u`) is a proof (D60): the reference returns `•` at `prop True` from its own clause
(`SM.onCopy`, running `h` and `u` at no hint), so the step's content is (R3) alone: the goal `G` the checker returns as
the term's type is TRUE. The checker checks `u` against `G'` (`rewriteGoal`), so `u`'s own step gives `⟦G'⟧` TRUE, and
`h`'s gives `⟦Eq(A, a, b)⟧` TRUE; the RULE LEMMA turns these into `⟦G⟧` TRUE (`RewriteRuleG`), through the generalisation
`G1 = G[b ↦ σ]`, `G' = G1[σ ↦ a]` (`rewriteGen`, `rewriteGoal`'s value once `h`'s type is known).
-/

namespace Ochr.Meaning.Steps.Form.Erased

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master

/-- `rewriteGoal`'s value once `h`'s type is known to be `Eq(A, a, b)` (its last lines, the trace line left out): the
source generalised to a fresh unknown at `A`, then the destination substituted for it. -/
def rewriteGen (fuel : Nat) (rev : Bool) (A a b G : Value) : M Value := do
  let (src, dst) := if rev then (a, b) else (b, a)
  let σ ← Ochr.freshAbsR fuel A
  let G1 ← Ochr.substV fuel src (.abs σ) G
  Ochr.substV fuel (.abs σ) dst G1

/-- **The rule lemma of `rewrite`** (MIXED; STATED; READ TRUE, with one doubted instance, below): from a state meeting
`Pre`, if the checker's generalisation turns the goal `G` into `G'` at the equation `Eq(A, a, b)` (`rewriteGen`), the
equation means the TRUE proposition at `ρ`, and `G'` means the TRUE proposition at an extension `ρ'` meeting `Pre` after
it, then `G` means the TRUE proposition at `ρ`. Its proof (owed): (i) `⟦Eq(A, a, b)⟧ρ = prop True` gives
`⟦a⟧ = ⟦b⟧` at `⟦A⟧` (`Value.mean`'s `.tEq` clause: `prop (⟦a⟧ = ⟦b⟧)` under `EqOk`; `• ∈ prop P` gives `P`); (ii) THE
SUBSTITUTION LEMMA at `substV`: the generalisation's value read with `σ ↦ ⟦src⟧` means `G` (`⟦G1⟧ρ'[σ ↦ ⟦b⟧] = ⟦G⟧ρ`),
and the substitution back reads `σ`'s value (`⟦G'⟧ρ' = ⟦G1⟧ρ'[σ ↦ ⟦a⟧]`), through `substV`'s re-normalisations
(`mkEqM` at `Eq`: `mkEqM_sound_fo`, FO values, code open; `nfSealed` at a sealed program: the re-run's meaning); (iii)
`σ` is fresh, so `ρ'` at it is free. DOUBTED where an occurrence's meaning depends on the type it is read at: `substV`
matches by `Value.exact`, which compares a constructor value's RECORDED parameters, but a constructor value recording
none takes its record from the hint (`Value.mean`'s `.ind` clause), so two parameterless occurrences at different
types would be generalised together and mean different things; the substitution lemma holds where the generalised
value is hint-free (`HintFree`, `Value.topHintFree`). Not found in a goal (the checker infers or demands a
constructor's parameters where it evaluates one: `RWAtk`'s attempt at `Nil` with none was rejected for that); attacked
on the real checker (`Steps/RewriteAttack`, nothing false found). -/
def RewriteRuleG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (n : Nat) (rev : Bool) (A a b G G' : Value) (st st' : MState) (bh : Nat),
    Pre K ρ st → Runs (rewriteGen n rev A a b G) st bh G' st' →
    (Value.tyS K.dm K.M K.Γ ρ (.tEq A a b)).m = TyM.prop True →
    ∀ (ρ' : Assignment) (Δ' : Nat → TyS), (∀ σ, σ < st.absTy.size → ρ' σ = ρ σ ∧ Δ' σ = K.Δ σ) →
      Pre { K with Δ := Δ' } ρ' st' →
      (Value.tyS K.dm ({ K with Δ := Δ' } : RunCtx).M K.Γ ρ' G').m = TyM.prop True →
      (Value.tyS K.dm K.M K.Γ ρ G).m = TyM.prop True

/-- **(i) of the rule lemma, PROVED** (MODEL): an equation the checker holds meaning the TRUE proposition has sides of
equal meaning at its type's code (`Value.mean`'s `.tEq` clause: `prop (⟦a⟧ = ⟦b⟧)` where `EqOk` holds, the error type
otherwise, which is not a proposition). -/
theorem eq_sides_of_true {K : RunCtx} {ρ : Assignment} {A a b : Value}
    (h : (Value.tyS K.dm K.M K.Γ ρ (.tEq A a b)).m = TyM.prop True) :
    Value.mean K.dm K.M K.Γ ρ (fun _ => .err) (TyS.plain (Value.mean K.dm K.M K.Γ ρ (fun _ => .err) (.plain TyM.err) A).asTy) a =
      Value.mean K.dm K.M K.Γ ρ (fun _ => .err) (TyS.plain (Value.mean K.dm K.M K.Γ ρ (fun _ => .err) (.plain TyM.err) A).asTy) b := by
  simp only [Value.tyS, Value.mean] at h
  split at h
  · have hm : Sem.proof ∈ₛ[K.dm.read] TyM.prop True := Strict.proof_mem_true K.dm.read
    rw [← h] at hm
    obtain ⟨e, _⟩ := hm
    exact e.down
  · exact absurd h.symm (prop_ne_err True)

/-! ## `symm` and `trans`: their rule lemmas at the equation's value (D325) -/

/-- The meaning of an equation the checker holds: `prop (⟦a⟧ = ⟦b⟧)` where `EqOk` holds, the error type otherwise. -/
theorem tyS_tEq_m (K : RunCtx) (ρ : Assignment) (A a b : Value) :
    (Value.tyS K.dm K.M K.Γ ρ (.tEq A a b)).m =
      (open Classical in
      if EqOk K.dm.read (Value.mean K.dm K.M K.Γ ρ (fun _ => .err) (.plain TyM.err) A)
          (Value.mean K.dm K.M K.Γ ρ (fun _ => .err)
            (TyS.plain (Value.mean K.dm K.M K.Γ ρ (fun _ => .err) (.plain TyM.err) A).asTy) a)
          (Value.mean K.dm K.M K.Γ ρ (fun _ => .err)
            (TyS.plain (Value.mean K.dm K.M K.Γ ρ (fun _ => .err) (.plain TyM.err) A).asTy) b) then
        TyM.prop (Value.mean K.dm K.M K.Γ ρ (fun _ => .err)
            (TyS.plain (Value.mean K.dm K.M K.Γ ρ (fun _ => .err) (.plain TyM.err) A).asTy) a =
          Value.mean K.dm K.M K.Γ ρ (fun _ => .err)
            (TyS.plain (Value.mean K.dm K.M K.Γ ρ (fun _ => .err) (.plain TyM.err) A).asTy) b)
      else TyM.err) := by
  simp only [Value.tyS, Value.mean]
  split <;> rfl

/-- **`symm`'s rule lemma at the equation's value** (MODEL; PROVED): an equation meaning the TRUE proposition, its
sides swapped, means it too (`EqOk` is symmetric in the sides). The step also needs `mkEqM`'s soundness at the checker's
NORMALISED swapped equation (`mkEqM_sound_fo`, FO values). -/
theorem symm_tEq_true {K : RunCtx} {ρ : Assignment} {A a b : Value}
    (h : (Value.tyS K.dm K.M K.Γ ρ (.tEq A a b)).m = TyM.prop True) :
    (Value.tyS K.dm K.M K.Γ ρ (.tEq A b a)).m = TyM.prop True := by
  have hab := eq_sides_of_true h
  rw [tyS_tEq_m] at h ⊢
  split at h
  · rename_i hok
    rw [if_pos ⟨hok.1, hok.2.2, hok.2.1⟩]
    exact congrArg TyM.prop (propext ⟨fun _ => trivial, fun _ => hab.symm⟩)
  · exact absurd h.symm (prop_ne_err True)

/-- **`trans`'s rule lemma at the equations' values** (MODEL; PROVED): two equations meaning the TRUE proposition at
one type, meeting at `b`, give the third (`EqOk` from the outer sides). The step also needs N3 at the checker's
`conv b b'` and `conv A A'` (the middle sides and the types it lets differ by conversion) and `mkEqM`'s soundness at the
normalised result. -/
theorem trans_tEq_true {K : RunCtx} {ρ : Assignment} {A a b c : Value}
    (h₁ : (Value.tyS K.dm K.M K.Γ ρ (.tEq A a b)).m = TyM.prop True)
    (h₂ : (Value.tyS K.dm K.M K.Γ ρ (.tEq A b c)).m = TyM.prop True) :
    (Value.tyS K.dm K.M K.Γ ρ (.tEq A a c)).m = TyM.prop True := by
  have hab := eq_sides_of_true h₁
  have hbc := eq_sides_of_true h₂
  rw [tyS_tEq_m] at h₁ h₂ ⊢
  split at h₁
  · split at h₂
    · rename_i hok₁ hok₂
      rw [if_pos ⟨hok₁.1, hok₁.2.1, hok₂.2.2⟩]
      exact congrArg TyM.prop (propext ⟨fun _ => trivial, fun _ => hab.trans hbc⟩)
    · exact absurd h₂.symm (prop_ne_err True)
  · exact absurd h₁.symm (prop_ne_err True)

/-- **The step for `rewrite`/`rewriteR`, out of tail position** (STATED; the wrapper at the primitive; not derived):
from `rewriteGoal`'s inversion (the goal handed down, `h`'s run on a copy at less fuel and its type, the generalisation,
`u` checked at `G'` at less fuel), `h`'s and `u`'s steps (the induction hypothesis: their types TRUE, (R3)), N3 at
`expectTy` of `u`'s type against `G'`, and `RewriteRuleG`. In tail position the primitive is `TStepPrim`'s (the erased
tail form, `TailOutE`), from the same pieces at the leaf. -/
def RewriteStepG (K₀ : RunCtx) (φ : Future) : Prop :=
  ∀ n, IH K₀ φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (h u : Term),
    ErasedProofAt { K₀ with Δ := Δ } ρ φ n (.prim "rewrite" [h, u]) ∧
      ErasedProofAt { K₀ with Δ := Δ } ρ φ n (.prim "rewriteR" [h, u])

end Ochr.Meaning.Steps.Form.Erased
