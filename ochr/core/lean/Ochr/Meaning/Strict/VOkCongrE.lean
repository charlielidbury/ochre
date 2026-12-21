import Ochr.Meaning.Strict.VOkDef

/-!
# A sound value's soundness depends on the future only at the loans it holds (lead129; `vok_congrE`)

The simulation relation's field "every value the state holds is sound at every future of the family" (lead127's
threading, lead128's report) has to carry soundness from one future to another that AGREES WITH IT ON THE LOANS THE
VALUE HOLDS. This file proves that, as a clause-by-clause copy of `vok_congrA`'s mutual block (`Strict/VOkCongr.lean`)
with the future in place of the assignment.

`VOk` (`Strict/VOkDef.lean`) reads the future only through meanings: `meanV` (a successor, `MeansTy`, `PiCanon`, a
closure's meaning in `CloPiOk`, a constructor value's in `IndOk`), `valT` at a constructor value (through
`meanParams`), the captures' frame (`capsVals`, `capsTys`), and two runs: a sealed text's from `emptyState 0`
(`SealedOk`) and a closure's code in its captures' frame `stateOf 0 …` (`CloRunOk`, `CloGood`). `Value.tyS` (the
recorded Π's reading in `CloPiOk`) reads the constant future, an unknown's clause reads `ρ` and `Δ`, and the rest is
syntax. Each meaning is the same at two futures that agree at the loans written in the value or text: the reference's
own congruences `meanV_congrE`, `runT_congrE`, `capsVals_congrE`, `capsTys_congrE`, `meanParams_congrE`
(`RunCongr.lean`, under `hK`: no global holds a label), the two runs with `rinv_emptyState` and `rinv_stateOf`, which
give the start states' invariant for EVERY set of labels. No clause needs anything else (lead129's report).

Below, `vok_congrE` and its corollaries: a value holding no loan (`vok_of_noLoan`), the transport from one family of
futures to another (`vok_transport`), and its instance at a freshly allocated label (`vok_fresh`).
-/

namespace Ochr.Meaning.Strict

open Ochr Ochr.Meaning

section
variable {K : RunCtx} {ρ : Assignment} {φ φ' : Future}

/-- `valT` at a constructor value reads the future only through its parameters' meanings. -/
theorem valT_ind_congrE (hK : ∀ n, (K.C.global n).2.label = none) (H : TyS) (ty : String) (c : Nat) (hd : Hint)
    (ps fs : List Value) (hps : ∀ l, Value.anyAtomList (· == .loan l) ps = true → φ l = φ' l) :
    valT K ρ φ H (.ind ty c hd ps fs) = valT K ρ φ' H (.ind ty c hd ps fs) := by
  simp only [valT]
  cases List.find? (fun x => x.name == ty) K.Γ with
  | none => rfl
  | some d => simp only []; rw [meanParams_congrE K ρ φ φ' hK d ps 0 [] hps]

/-- `IndOk` (a closed constructor value with written parameters is a member of its own type). -/
theorem indOk_congrE (hK : ∀ n, (K.C.global n).2.label = none) {ty : String} {c : Nat} {hd : Hint}
    {ps fs : List Value} (hv : ∀ l, (Value.ind ty c hd ps fs).hasLoanM l = true → φ l = φ' l)
    (h : IndOk K ρ φ ty c hd ps fs) : IndOk K ρ φ' ty c hd ps fs := by
  unfold IndOk at h ⊢
  intro hw H
  obtain ⟨h₁, h₂⟩ := h hw H
  rw [← meanV_congrE K ρ φ φ' hK _ H hv,
    ← valT_ind_congrE hK H ty c hd ps fs (fun l hl => hv l (by simp [Value.hasLoanM, Value.anyAtom, hl]))]
  exact ⟨h₁, h₂⟩

/-- `CloOk` (a block head with a good code, or a code that runs to a member of its type and a meaning in the recorded
Π). The code's run is in the captures' frame (`rinv_stateOf`); the recorded Π's reading `Value.tyS` reads no future. -/
theorem cloOk_congrE (hK : ∀ n, (K.C.global n).2.label = none) {cs : List Value} {t : Term}
    {rd : List (DeclInfo × Value)} (hv : ∀ l, (Value.clo cs t rd).hasLoanM l = true → φ l = φ' l)
    (h : CloOk K ρ φ cs t rd) : CloOk K ρ φ' cs t rd := by
  have hcv := capsVals_congrE K ρ φ φ' hK cs (fun l hl => hv l (by simp [Value.hasLoanM, Value.anyAtom, hl]))
  have hct := capsTys_congrE K ρ φ φ' hK rd (fun l hl => hv l (by simp [Value.hasLoanM, Value.anyAtom, hl]))
  have hrun : ∀ (H : TyS) (vs : List Sem) (tys : List (DeclInfo × TyS)),
      runT K ρ φ false H t (stateOf 0 (capsState vs tys)) = runT K ρ φ' false H t (stateOf 0 (capsState vs tys)) :=
    fun H vs tys => runT_congrE K ρ φ φ' hK false t H _ (fun l => φ l = φ' l) (fun _ h => h)
      (fun l hl => hv l (by simp [Value.hasLoanM, Value.anyAtom, hl])) (rinv_stateOf _ _ _)
  unfold CloOk CloGood CloRunOk CloPiOk at h ⊢
  rcases h with ⟨hu, hg⟩ | ⟨⟨hcap, v, R, s', hr, hne, hm⟩, hpi⟩
  · refine .inl ⟨hu, fun v R s' hr => hg v R s' ?_⟩
    rw [← hcv, ← hct, ← hrun] at hr; exact hr
  · refine .inr ⟨⟨?_, v, R, s', ?_, hne, hm⟩, ?_⟩
    · rw [← hcv, ← hct]; exact hcap
    · rw [← hcv, ← hct, ← hrun]; exact hr
    · intro self hs ds c dec body ht
      rw [← meanV_congrE K ρ φ φ' hK (.clo cs t rd) _ hv]
      exact hpi self hs ds c dec body ht

/-- `SealedOk` (a sealed program's text runs, at every hint, from the empty state to a whole member of its own type). -/
theorem sealedOk_congrE (hK : ∀ n, (K.C.global n).2.label = none) {t : Term}
    (ht : ∀ l, t.anyAtom (· == .loan l) = true → φ l = φ' l)
    (h : SealedOk K ρ φ t) : SealedOk K ρ φ' t := by
  unfold SealedOk at h ⊢
  intro H
  obtain ⟨v, R, s', hr, hw, hne, hm⟩ := h H
  exact ⟨v, R, s', by
    rw [← runT_congrE K ρ φ φ' hK false t H _ (fun l => φ l = φ' l) (fun _ h => h) ht (rinv_emptyState _)]
    exact hr, hw, hne, hm⟩

mutual
/-- **A sound value stays sound at a future that agrees with the old one at every loan the value holds** (PROVED;
lead129). The hypothesis `hK` (no global holds a label) is `CtxOk.noLabel`. -/
theorem vok_congrE (hK : ∀ n, (K.C.global n).2.label = none) : ∀ (cl : Bool) (v : Value),
    (∀ l, v.hasLoanM l = true → φ l = φ' l) → VOk K ρ φ cl v → VOk K ρ φ' cl v
  | _, .zero, _, _ | _, .unit, _, _ | _, .tNat, _, _ | _, .tUnit, _, _ | _, .sort _, _, _ | _, .bot, _, _
  | _, .proof, _, _ | _, .loan _, _, _ | _, .gfn _, _, _ => by simp only [VOk]
  | cl, .succ w, hv, h => by
    simp only [VOk] at h ⊢
    refine ⟨vok_congrE hK cl w (fun l hl => hv l (by simp [Value.hasLoanM, Value.anyAtom] at hl ⊢; simp [hl])) h.1, ?_⟩
    intro hcl; rw [← meanV_congrE K ρ φ φ' hK (.succ w) _ hv]; exact h.2 hcl
  | _, .abs σ, _, h => by
    simp only [VOk] at h ⊢; exact h
  | cl, .borrow _ w, hv, h => by
    simp only [VOk] at h ⊢
    exact vok_congrE hK cl w (fun l hl => hv l (by simp [Value.hasLoanM, Value.anyAtom] at hl ⊢; simp [hl])) h
  | cl, .gloan _ w, hv, h => by
    simp only [VOk] at h ⊢
    exact vok_congrE hK cl w (fun l hl => hv l (by simp [Value.hasLoanM, Value.anyAtom] at hl ⊢; simp [hl])) h
  | cl, .ind ty c hd ps fs, hv, h => by
    simp only [VOk] at h ⊢
    exact ⟨vokL_congrE hK true ps (fun l hl => hv l (by simp [Value.hasLoanM, Value.anyAtom, hl])) h.1,
      vokL_congrE hK _ fs (fun l hl => hv l (by simp [Value.hasLoanM, Value.anyAtom, hl])) h.2.1,
      fun hcl => indOk_congrE hK hv (h.2.2.1 hcl), fun d hd hw => by
        rw [← meanParams_congrE K ρ φ φ' hK d ps 0 [] (fun l hl => hv l (by simp [Value.hasLoanM, Value.anyAtom, hl]))]
        exact h.2.2.2 d hd hw⟩
  | _, .tRef A, hv, h => by
    simp only [VOk, MeansTy, RefOk] at h ⊢
    have hA : ∀ l, A.hasLoanM l = true → φ l = φ' l :=
      fun l hl => hv l (by simp [Value.hasLoanM, Value.anyAtom] at hl ⊢; simp [hl])
    refine ⟨vok_congrE hK true A hA h.1, ?_⟩
    rw [← meanV_congrE K ρ φ φ' hK A _ hA]; exact h.2
  | _, .tEq A a b, hv, h => by
    simp only [VOk, MeansTy] at h ⊢
    refine ⟨vok_congrE hK true A (fun l hl => hv l (by simp [Value.hasLoanM, Value.anyAtom] at hl ⊢; simp [hl])) h.1,
      vok_congrE hK true a (fun l hl => hv l (by simp [Value.hasLoanM, Value.anyAtom] at hl ⊢; simp [hl])) h.2.1,
      vok_congrE hK true b (fun l hl => hv l (by simp [Value.hasLoanM, Value.anyAtom] at hl ⊢; simp [hl])) h.2.2.1,
      ?_⟩
    rw [← meanV_congrE K ρ φ φ' hK (.tEq A a b) _ hv]; exact h.2.2.2
  | _, .tInd n ps, hv, h => by
    simp only [VOk, MeansTy] at h ⊢
    refine ⟨vokL_congrE hK true ps (fun l hl => hv l (by simp [Value.hasLoanM, Value.anyAtom, hl])) h.1, ?_⟩
    rw [← meanV_congrE K ρ φ φ' hK (.tInd n ps) _ hv]; exact h.2
  | _, .tPi cs t rd, hv, h => by
    simp only [VOk, PiCanon] at h ⊢
    refine ⟨vokL_congrE hK true cs (fun l hl => hv l (by simp [Value.hasLoanM, Value.anyAtom, hl])) h.1,
      vokRd_congrE hK rd (fun l hl => hv l (by simp [Value.hasLoanM, Value.anyAtom, hl])) h.2.1,
      tok_congrE hK t (fun l hl => hv l (by simp [Value.hasLoanM, Value.anyAtom, hl])) h.2.2.1, ?_, ?_⟩
    · rw [← capsVals_congrE K ρ φ φ' hK cs (fun l hl => hv l (by simp [Value.hasLoanM, Value.anyAtom, hl])),
        ← capsTys_congrE K ρ φ φ' hK rd (fun l hl => hv l (by simp [Value.hasLoanM, Value.anyAtom, hl]))]
      exact h.2.2.2.1
    · rw [← meanV_congrE K ρ φ φ' hK (.tPi cs t rd) _ hv]; exact h.2.2.2.2
  | _, .clo cs t rd, hv, h => by
    simp only [VOk] at h ⊢
    exact ⟨vokL_congrE hK true cs (fun l hl => hv l (by simp [Value.hasLoanM, Value.anyAtom, hl])) h.1,
      vokRd_congrE hK rd (fun l hl => hv l (by simp [Value.hasLoanM, Value.anyAtom, hl])) h.2.1,
      tok_congrE hK t (fun l hl => hv l (by simp [Value.hasLoanM, Value.anyAtom, hl])) h.2.2.1,
      h.2.2.2.1, cloOk_congrE hK hv h.2.2.2.2⟩
  | _, .sealed t, hv, h => by
    simp only [VOk] at h ⊢
    have ht : ∀ l, t.anyAtom (· == .loan l) = true → φ l = φ' l :=
      fun l hl => hv l (by simp [Value.hasLoanM, Value.anyAtom, hl])
    exact ⟨tok_congrE hK t ht h.1, h.2.1, sealedOk_congrE hK ht h.2.2⟩

theorem vokL_congrE (hK : ∀ n, (K.C.global n).2.label = none) : ∀ (cl : Bool) (vs : List Value),
    (∀ l, Value.anyAtomList (· == .loan l) vs = true → φ l = φ' l) →
    VOkL K ρ φ cl vs → VOkL K ρ φ' cl vs
  | _, [], _, _ => by simp only [VOkL]
  | cl, v :: vs, hv, h => by
    simp only [VOkL] at h ⊢
    exact ⟨vok_congrE hK cl v (fun l hl => hv l (by simp [Value.hasLoanM] at hl; simp [Value.anyAtomList, hl])) h.1,
      vokL_congrE hK cl vs (fun l hl => hv l (by simp [Value.anyAtomList, hl])) h.2⟩

theorem vokRd_congrE (hK : ∀ n, (K.C.global n).2.label = none) : ∀ (rd : List (DeclInfo × Value)),
    (∀ l, Value.anyAtomRd (· == .loan l) rd = true → φ l = φ' l) →
    VOkRd K ρ φ rd → VOkRd K ρ φ' rd
  | [], _, _ => by simp only [VOkRd]
  | (_, v) :: rd, hv, h => by
    simp only [VOkRd] at h ⊢
    exact ⟨vok_congrE hK true v (fun l hl => hv l (by simp [Value.hasLoanM] at hl; simp [Value.anyAtomRd, hl])) h.1,
      vokRd_congrE hK rd (fun l hl => hv l (by simp [Value.anyAtomRd, hl])) h.2⟩

/-- **A sound text stays sound at a future that agrees with the old one at every loan written in the text** (PROVED). -/
theorem tok_congrE (hK : ∀ n, (K.C.global n).2.label = none) : ∀ (t : Term),
    (∀ l, t.anyAtom (· == .loan l) = true → φ l = φ' l) → TOk K ρ φ t → TOk K ρ φ' t
  | .place _, _, _ | .borrow _, _, _ | .const _, _, _ | .sort _, _, _ | .nat, _, _ | .zero, _, _ | .unit, _, _
  | .tt, _, _ => by simp only [TOk]
  | .val v, ht, h => by
    simp only [TOk] at h ⊢
    have hv : ∀ l, v.hasLoanM l = true → φ l = φ' l :=
      fun l hl => ht l (by simp [Value.hasLoanM] at hl; simp [Term.anyAtom, hl])
    exact ⟨vok_congrE hK true v hv h.1, vokSealed_congrE hK v hv h.2⟩
  | .assign _ t, ht, h | .succ t, ht, h | .ref t, ht, h => by
    simp only [TOk] at h ⊢
    exact tok_congrE hK t (fun l hl => ht l (by simp [Term.anyAtom, hl])) h
  | .letIn _ t u, ht, h | .seq t u, ht, h | .cong t u, ht, h | .ascribe t u, ht, h | .matchNat _ t u, ht, h => by
    simp only [TOk] at h ⊢
    exact ⟨tok_congrE hK t (fun l hl => ht l (by simp [Term.anyAtom, hl])) h.1,
      tok_congrE hK u (fun l hl => ht l (by simp [Term.anyAtom, hl])) h.2⟩
  | .eq a b c, ht, h | .id a b c, ht, h => by
    simp only [TOk] at h ⊢
    exact ⟨tok_congrE hK a (fun l hl => ht l (by simp [Term.anyAtom, hl])) h.1,
      tok_congrE hK b (fun l hl => ht l (by simp [Term.anyAtom, hl])) h.2.1,
      tok_congrE hK c (fun l hl => ht l (by simp [Term.anyAtom, hl])) h.2.2⟩
  | .pi _ ds c, ht, h => by
    simp only [TOk] at h ⊢
    exact ⟨tokL_congrE hK ds (fun l hl => ht l (by simp [Term.anyAtom, hl])) h.1,
      tok_congrE hK c (fun l hl => ht l (by simp [Term.anyAtom, hl])) h.2⟩
  | .fix _ _ ds c _ b, ht, h => by
    simp only [TOk] at h ⊢
    exact ⟨tokL_congrE hK ds (fun l hl => ht l (by simp [Term.anyAtom, hl])) h.1,
      tok_congrE hK c (fun l hl => ht l (by simp [Term.anyAtom, hl])) h.2.1,
      tok_congrE hK b (fun l hl => ht l (by simp [Term.anyAtom, hl])) h.2.2⟩
  | .call f as _, ht, h => by
    simp only [TOk] at h ⊢
    exact ⟨tok_congrE hK f (fun l hl => ht l (by simp [Term.anyAtom, hl])) h.1,
      tokL_congrE hK as (fun l hl => ht l (by simp [Term.anyAtom, hl])) h.2⟩
  | .prim _ as, ht, h | .tind _ as, ht, h => by
    simp only [TOk] at h ⊢
    exact tokL_congrE hK as (fun l hl => ht l (by simp [Term.anyAtom, hl])) h
  | .ctor _ _ _ ps as, ht, h => by
    simp only [TOk] at h ⊢
    exact ⟨tokL_congrE hK ps (fun l hl => ht l (by simp [Term.anyAtom, hl])) h.1,
      tokL_congrE hK as (fun l hl => ht l (by simp [Term.anyAtom, hl])) h.2⟩
  | .matchInd _ _ arms, ht, h => by
    simp only [TOk] at h ⊢
    exact tokArms_congrE hK arms (fun l hl => ht l (by simp [Term.anyAtom, hl])) h

theorem vokSealed_congrE (hK : ∀ n, (K.C.global n).2.label = none) : ∀ (v : Value),
    (∀ l, v.hasLoanM l = true → φ l = φ' l) → VOkSealed K ρ φ v → VOkSealed K ρ φ' v
  | v, hv, h => by
    rw [VOkSealed.eq_def] at h ⊢
    revert hv h
    split
    · rename_i c body rd
      intro hv h
      by_cases hrd : rd.isEmpty
      · simp [hrd]
      · simp only [hrd, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact ⟨tok_congrE hK body (fun l hl => hv l (by simp [Value.hasLoanM, Value.anyAtom, Term.anyAtom, hl])) h.1,
          tok_congrE hK c (fun l hl => hv l (by simp [Value.hasLoanM, Value.anyAtom, Term.anyAtom, hl])) h.2⟩
    · intros; trivial

theorem tokL_congrE (hK : ∀ n, (K.C.global n).2.label = none) : ∀ (ts : List Term),
    (∀ l, Term.anyAtomList (· == .loan l) ts = true → φ l = φ' l) → TOkL K ρ φ ts → TOkL K ρ φ' ts
  | [], _, _ => by simp only [TOkL]
  | t :: ts, ht, h => by
    simp only [TOkL] at h ⊢
    exact ⟨tok_congrE hK t (fun l hl => ht l (by simp [Term.anyAtomList, hl])) h.1,
      tokL_congrE hK ts (fun l hl => ht l (by simp [Term.anyAtomList, hl])) h.2⟩

theorem tokArms_congrE (hK : ∀ n, (K.C.global n).2.label = none) : ∀ (ts : List (Hint × Term)),
    (∀ l, Term.anyAtomArms (· == .loan l) ts = true → φ l = φ' l) → TOkArms K ρ φ ts → TOkArms K ρ φ' ts
  | [], _, _ => by simp only [TOkArms]
  | (_, t) :: ts, ht, h => by
    simp only [TOkArms] at h ⊢
    exact ⟨tok_congrE hK t (fun l hl => ht l (by simp [Term.anyAtomArms, hl])) h.1,
      tokArms_congrE hK ts (fun l hl => ht l (by simp [Term.anyAtomArms, hl])) h.2⟩
end

end

/-! ## The transport corollaries the relation's field needs (lead129)

The threading (lead127's patch) states the field through `VokAt K ρ φ π s cl v := ∀ ψ, RelF φ s ψ ∧ TypedLive K s ψ →
VOk K ρ (fun l => ψ (π l)) cl v`. Those names are not on the line yet, so the corollaries below are stated over `VOk`
with the family as a predicate `F` on futures; at `F := fun ψ => RelF φ s ψ ∧ TypedLive K s ψ` each is the `VokAt`
statement by unfolding. -/

section
variable {K : RunCtx} {ρ : Assignment}

/-- **A value holding no loan is sound at every future if at one** (lead128's `VokAt.of_noLoan`; PROVED). -/
theorem vok_of_noLoan (hK : ∀ n, (K.C.global n).2.label = none) {φ₀ : Future} {cl : Bool} {v : Value}
    (hn : ∀ l, v.hasLoanM l = false) (h : VOk K ρ φ₀ cl v) : ∀ ψ : Future, VOk K ρ ψ cl v :=
  fun _ => vok_congrE hK cl v (fun l hl => by rw [hn l] at hl; cases hl) h

/-- **The transport** (lead128's `VokAt.transport`, over `VOk`; PROVED): soundness at every future of one family, read
through the renaming `π`, gives soundness at every future of another, read through `π'`, when each future of the second
agrees, at the value's loans read through the renamings, with some future of the first. -/
theorem vok_transport (hK : ∀ n, (K.C.global n).2.label = none) {F F' : Future → Prop} {π π' : Nat → Nat}
    {cl : Bool} {v : Value} (h : ∀ ψ, F ψ → VOk K ρ (fun l => ψ (π l)) cl v)
    (hfam : ∀ ψ', F' ψ' → ∃ ψ, F ψ ∧ ∀ l, v.hasLoanM l = true → ψ (π l) = ψ' (π' l)) :
    ∀ ψ', F' ψ' → VOk K ρ (fun l => ψ' (π' l)) cl v := by
  intro ψ' hψ'
  obtain ⟨ψ, hψ, hag⟩ := hfam ψ' hψ'
  exact vok_congrE hK cl v hag (h ψ hψ)

/-- **The instance at a freshly allocated label** (the lend; PROVED): a reference label `n` is allocated and a checker
label `lc` is renamed to it (`π' l = π l` away from `lc`: `renameAt π lc n`'s body). A future `ψ'` of the new family,
with `n` set back to the old future's value (`ψ'.upd n (φ₀ n)`), is a future of the old family (`hfam`: the holder
types are unchanged by `lendState` and the old state's `RelF` reads `φ` at `n`), and agrees with `ψ'` at every
loan the value holds: its loans are below the checker's counter `lc` (they occur in the old state) and their images
below the reference's counter `n` (`Rel.fresh`), so none is renamed and none reads `n`. -/
theorem vok_fresh (hK : ∀ n, (K.C.global n).2.label = none) {F F' : Future → Prop} {π π' : Nat → Nat}
    {lc n : Nat} {φ₀ : Future} {cl : Bool} {v : Value} (h : ∀ ψ, F ψ → VOk K ρ (fun l => ψ (π l)) cl v)
    (hfam : ∀ ψ', F' ψ' → F (ψ'.upd n (φ₀ n)))
    (hπ' : ∀ l, l ≠ lc → π' l = π l)
    (hlt : ∀ l, v.hasLoanM l = true → l < lc ∧ π l < n) :
    ∀ ψ', F' ψ' → VOk K ρ (fun l => ψ' (π' l)) cl v :=
  vok_transport hK h fun ψ' hψ' => ⟨ψ'.upd n (φ₀ n), hfam ψ' hψ', fun l hl => by
    obtain ⟨h₁, h₂⟩ := hlt l hl
    rw [hπ' l (Nat.ne_of_lt h₁)]
    simp only [Future.upd, if_neg (Nat.ne_of_lt h₂)]⟩

end

end Ochr.Meaning.Strict
