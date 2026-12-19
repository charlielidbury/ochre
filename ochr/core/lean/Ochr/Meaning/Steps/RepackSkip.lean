import Ochr.Meaning.Steps.MasterPlace
import Ochr.Meaning.DataModel.OpenPath

/-!
# [Repack]'s skip case, reduced (lead136, 19 December)

`RepackSkipG` (Steps/MasterPlace.lean, OPEN.md row 235): where [Repack] skipped at the checker's content, the content
the reference's read finds is `ReadGood`, or an open member of its type, whole and `Plain`. Its OPEN MEMBERSHIP part is
PROVED here (`contentOf_goodVal`): `SGood` after the access (`access_sgood` with the read's strict ends, `ContentOk`)
makes the root binding good at the typed future, and the open read lemma (`DataModel.goodVal_follow`) carries that
along the place's path, every step but a field of a DEPENDENT constructor value. What remains is three named facts,
one kind each: the path's dependent steps (`SkipDepPathG`), the content's wholeness (`SkipWholeG`), its plainness
(`SkipPlainG`). `repackSkipG_of` derives `RepackSkipG` from them (a good value is an open member, or a type value or
`⋆` at `err`, which is `ReadGood`'s second clause).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps

/-- **The content a read finds is good at its type** (lead136; PROVED from `SGood`, `ContentOk` and the path's
dependent steps): `SGood` after the access at the root binding, at the typed future; `goodVal_follow` along the path. -/
theorem contentOf_goodVal {K : RunCtx} {φ : Future} {p : Place} {s s₁ : SState} {x : Sem × TyS × Pos × List Step}
    (hs : Strict.SGood K.dm K.Γ φ s) (hok : ContentOk K φ p s) (h : contentOf K φ p s = some (x, s₁))
    (hdep : DataModel.DepStepsGood K.dm K.Γ (s₁.tyAt x.2.2.1) (s₁.valAt x.2.2.1 (s₁.typedFuture φ)) x.2.2.2) :
    Strict.GoodVal K.dm K.Γ x.1 x.2.1.m := by
  obtain ⟨v, T, pos, steps⟩ := x
  obtain ⟨T', hres, rfl, hf, rfl⟩ := Strict.contentOf_view h
  have hs₁ := Strict.access_sgood hs pos (dataHit steps) (Strict.contentOk_access hok hres)
  have hpos : pos ∈ (s.access pos (dataHit steps)).positions := by rw [access_positions]; exact resolve_mem hres
  have hnt := resolve_bind hres
  cases pos with
  | temp a b => exact absurd trivial hnt
  | bind f i =>
    have hroot := hs₁.bind _ (Strict.typedF_typedFuture hs₁) f i hpos
    have hg := DataModel.goodVal_follow steps hroot hdep hf
    split
    · rename_i he
      have : steps = [] := List.isEmpty_iff.mp he
      subst this
      simp only [Sem.follow, Option.some.injEq, Prod.mk.injEq] at hf
      obtain ⟨-, rfl⟩ := hf
      exact hg
    · exact hg

/-- **The path's steps through dependent constructor values** (lead136; MIXED; unproved: OPEN.md row 281): at
`RepackSkipG`'s premises, where the place's path passes a constructor value of a DEPENDENT constructor (in the
reference's root content after the access, at the typed future), the field it reads is good at the type the read gives
it at the ACTUAL earlier fields. The model alone gives it where the earlier fields are whole and no number in them is in
tuple form (then the completion `OField` reads at is the earlier fields themselves); a moved or partly moved earlier
index field is what is left: argued that a typed read's type part (`placeType` of the field, its type mentioning the
earlier field) does not pass there, and a write through an index field invalidates the dependent fields (D112). -/
def SkipDepPathG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st₁ : MState) (s : SState) (p : Place)
    (T v w : Value),
    ModeR st₁ → 0 < st₁.env.size → Pre K ρ st₁ → Rel K ρ φ π st₁ s → Strict.SGood K.dm K.Γ φ s →
    st₁.typing = true → ContentOk K φ p s → OpaqueCtx K →
    K.D.flags (scopeOf s) (.place p) = (false, false) →
    (∃ (b' : Nat) (st'' : MState), Runs (Ochr.content? p) st₁ b' (some w) st'') → RepackSkipped T st₁ w →
    AccessWhole p st₁ v →
    ∀ x s', contentOf K φ p s = some (x, s') →
    DataModel.DepStepsGood K.dm K.Γ (s'.tyAt x.2.2.1) (s'.valAt x.2.2.1 (s'.typedFuture φ)) x.2.2.2

/-- **The skipped content is whole** (lead136; MIXED; unproved: OPEN.md row 282): at `RepackSkipG`'s premises, the
content the reference's read finds is whole. Argued: the checker's content `v` after the access has no `⊥` in its data
(`AccessWhole`); the relation makes the reference's content its meaning, and a meaning of a value with no data hole is
whole (`⊥` means `moved`; a loan, ended or not by the access, means the typed future's member at its label). -/
def SkipWholeG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st₁ : MState) (s : SState) (p : Place)
    (T v w : Value),
    ModeR st₁ → 0 < st₁.env.size → Pre K ρ st₁ → Rel K ρ φ π st₁ s → Strict.SGood K.dm K.Γ φ s →
    st₁.typing = true → ContentOk K φ p s → OpaqueCtx K →
    K.D.flags (scopeOf s) (.place p) = (false, false) →
    (∃ (b' : Nat) (st'' : MState), Runs (Ochr.content? p) st₁ b' (some w) st'') → RepackSkipped T st₁ w →
    AccessWhole p st₁ v →
    ∀ x s', contentOf K φ p s = some (x, s') →
    x.1.whole

/-- **The skipped content is plain** (lead136; MIXED; unproved: OPEN.md row 283): at `RepackSkipG`'s premises, a
content the reference's read finds that is an open member of its type and whole is `Plain` at it. The argument, by
induction on the checker's content `w` (where `hasDependent` answered `false`), one kind each: a constructor value of a
constructor with no dependent field (`Plain.dat`: its fields at their shapes' types, the induction step); an unknown
(`Pre`'s assignment typing: a member of its recorded type, then `mem_of_omem_mem`, `Plain.mem`); a sealed program and a
closure (`Rel.vok`: a member of its own type, then `mem_of_omem_mem`); a loan the access ended (`EndOk` through
`ContentOk`: the holder's content a member); the leaves (`Plain.leaf`). Not yet split into those kinds. -/
def SkipPlainG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st₁ : MState) (s : SState) (p : Place)
    (T v w : Value),
    ModeR st₁ → 0 < st₁.env.size → Pre K ρ st₁ → Rel K ρ φ π st₁ s → Strict.SGood K.dm K.Γ φ s →
    st₁.typing = true → ContentOk K φ p s → OpaqueCtx K →
    K.D.flags (scopeOf s) (.place p) = (false, false) →
    (∃ (b' : Nat) (st'' : MState), Runs (Ochr.content? p) st₁ b' (some w) st'') → RepackSkipped T st₁ w →
    AccessWhole p st₁ v →
    ∀ x s', contentOf K φ p s = some (x, s') →
    K.dm.OMem K.Γ x.2.1.m x.1 → x.1.whole → K.dm.Plain x.2.1.m x.1

/-- **`RepackSkipG` DERIVED** (lead136) from the path's dependent steps, wholeness and plainness; the open membership
is PROVED (`contentOf_goodVal`). -/
theorem repackSkipG_of (hD : SkipDepPathG) (hW : SkipWholeG) (hP : SkipPlainG) : RepackSkipG := by
  intro K ρ φ π st₁ s p T v w hM hsz hPre hR hS hty hok hoc hfl hc hsk haw x s' hx
  rcases contentOf_goodVal hS hok hx (hD K ρ φ π st₁ s p T v w hM hsz hPre hR hS hty hok hoc hfl hc hsk haw x s' hx)
    with hO | ⟨he, hnd⟩
  · have hw := hW K ρ φ π st₁ s p T v w hM hsz hPre hR hS hty hok hoc hfl hc hsk haw x s' hx
    exact .inr ⟨hO, hw, hP K ρ φ π st₁ s p T v w hM hsz hPre hR hS hty hok hoc hfl hc hsk haw x s' hx hO hw⟩
  · exact .inl (.inr ⟨he, hnd⟩)

end Ochr.Meaning.Steps.Form.Master
