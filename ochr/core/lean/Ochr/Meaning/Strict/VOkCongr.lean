import Ochr.Meaning.Strict.VOk
import Ochr.Meaning.AssignCongr

/-!
# A sound value stays sound under the extension a step hands on (lead123; PROVED)

Every step hands its sub-runs an assignment and a world that EXTEND its own (`Steps.Form.Ext`): they agree with the
old ones at every unknown below the starting state's counter, and the term holds only such unknowns (`absBelow`). The
future does not change (the induction hypothesis is `IH K φ`, at one future). `VOk` (`Strict/VOk.lean`) reads only
meanings (`meanV`, `valT`, `runT` at a closure's code or a sealed text, the captures' frame `capsVals`/`capsTys`,
`Value.tyS`), `Δ` at an unknown, membership, `Γ` and syntax; each meaning is the same at two assignments and two worlds
that agree at the unknowns the value holds (`meanV_congrA`, `runT_congrA`, `capsVals_congrA`, `capsTys_congrA`,
`meanParams_congrA`, `AssignCongr.lean`). So each clause survives (the argument per clause: the lead123 report §1):
`vok_congrA` (a value), `tok_congrA` (a text). The term-level form at the shape of `ValsCongrA` is `vokCongrA`
(`Steps/MatchModel.lean`).
-/

namespace Ochr.Meaning.Strict

open Ochr Ochr.Meaning

section
variable {K : RunCtx} {Δ' : Nat → TyS} {ρ ρ' : Assignment} {ψ : Future}

/-- `valT` at a constructor value reads the assignment only through its parameters' meanings. -/
theorem valT_ind_congrA (H : TyS) (ty : String) (c : Nat) (hd : Hint) (ps fs : List Value)
    (hps : ∀ σ, Value.anyAtomList (· == .abs σ) ps = true → AgreeA K Δ' ρ ρ' σ) :
    valT K ρ ψ H (.ind ty c hd ps fs) = valT (KA K Δ') ρ' ψ H (.ind ty c hd ps fs) := by
  simp only [valT]
  cases List.find? (fun x => x.name == ty) K.Γ with
  | none => rfl
  | some d => simp only []; rw [meanParams_congrA K Δ' ρ ρ' ψ d ps 0 [] hps]

/-- A stored type value's reading (`Value.tyS`: `meanV` at the constant future) at two assignments and worlds. -/
theorem tyS_congrA (X : Value) (hX : ∀ σ, X.anyAtom (· == .abs σ) = true → AgreeA K Δ' ρ ρ' σ) :
    Value.tyS K.dm K.M K.Γ ρ X = Value.tyS (KA K Δ').dm (KA K Δ').M (KA K Δ').Γ ρ' X := by
  unfold Value.tyS
  rw [meanV_eq_mean K ρ, meanV_eq_mean (KA K Δ') ρ', meanV_congrA K Δ' ρ ρ' _ X _ hX]

/-- `IndOk` (a closed constructor value with written parameters is a member of its own type). -/
theorem indOk_congrA {ty : String} {c : Nat} {hd : Hint} {ps fs : List Value}
    (ha : ∀ σ, (Value.ind ty c hd ps fs).anyAtom (· == .abs σ) = true → AgreeA K Δ' ρ ρ' σ)
    (h : IndOk K ρ ψ ty c hd ps fs) : IndOk (KA K Δ') ρ' ψ ty c hd ps fs := by
  unfold IndOk at h ⊢
  intro hw H
  obtain ⟨h₁, h₂⟩ := h hw H
  rw [← meanV_congrA K Δ' ρ ρ' ψ _ H ha,
    ← valT_ind_congrA H ty c hd ps fs (fun σ hσ => ha σ (by simp [Value.anyAtom, hσ]))]
  exact ⟨h₁, h₂⟩

/-- A Π-type value's atoms are among the closure's whose code is a `fix` at that telescope. -/
theorem anyAtom_tPi_of_clo {σ : Nat} {cs : List Value} {rd : List (DeclInfo × Value)} {self : Hint}
    {hs : List Hint} {ds : List Term} {c : Term} {dec : Option Nat} {body : Term}
    (h : (Value.tPi cs (.pi hs ds c) rd).anyAtom (· == .abs σ) = true) :
    (Value.clo cs (.fix self hs ds c dec body) rd).anyAtom (· == .abs σ) = true := by
  simp only [Value.anyAtom, Term.anyAtom, Bool.or_eq_true] at h ⊢
  rcases h with h | ((h | (h | h)) | h)
  · simp [BEq.beq, Value.beq] at h
  · exact .inr (.inl (.inl h))
  · exact .inr (.inl (.inr (.inl (.inl h))))
  · exact .inr (.inl (.inr (.inl (.inr h))))
  · exact .inr (.inr h)

/-- `CloOk` (a closure is sound: a block head (untyped or typed, lead126) with a good code, or a code that runs to a member of its type
and a meaning in the recorded Π). -/
theorem cloOk_congrA {cs : List Value} {t : Term} {rd : List (DeclInfo × Value)}
    (ha : ∀ σ, (Value.clo cs t rd).anyAtom (· == .abs σ) = true → AgreeA K Δ' ρ ρ' σ)
    (h : CloOk K ρ ψ cs t rd) : CloOk (KA K Δ') ρ' ψ cs t rd := by
  have hcv := capsVals_congrA K Δ' ρ ρ' ψ cs (fun σ hσ => ha σ (by simp [Value.anyAtom, hσ]))
  have hct := capsTys_congrA K Δ' ρ ρ' ψ rd (fun σ hσ => ha σ (by simp [Value.anyAtom, hσ]))
  have hrun : ∀ (tl : Bool) (H : TyS) (s : SState), runT K ρ ψ tl H t s = runT (KA K Δ') ρ' ψ tl H t s :=
    fun tl H s => runT_congrA K Δ' ρ ρ' ψ tl t H s (fun σ hσ => ha σ (by simp [Value.anyAtom, hσ]))
  unfold CloOk CloGood CloRunOk CloPiOk at h ⊢
  rcases h with ⟨hu, hg⟩ | ⟨⟨hcap, v, R, s', hr, hne, hm⟩, hpi⟩
  · refine .inl ⟨hu, fun v R s' hr => hg v R s' ?_⟩
    rw [← hcv, ← hct, ← hrun] at hr; exact hr
  · refine .inr ⟨⟨?_, v, R, s', ?_, hne, hm⟩, ?_⟩
    · rw [← hcv, ← hct]; exact hcap
    · rw [← hcv, ← hct, ← hrun]; exact hr
    · intro self hs ds c dec body ht
      have hX : ∀ σ, (Value.tPi cs (.pi hs ds c) rd).anyAtom (· == .abs σ) = true → AgreeA K Δ' ρ ρ' σ :=
        fun σ hσ => ha σ (by subst ht; exact anyAtom_tPi_of_clo hσ)
      rw [← meanV_congrA K Δ' ρ ρ' ψ (.clo cs t rd) _ ha, ← tyS_congrA _ hX]
      exact hpi self hs ds c dec body ht

/-- `SealedOk` (a sealed program's text runs, at every hint, to a whole member of its own type). -/
theorem sealedOk_congrA {t : Term} (ht : ∀ σ, t.anyAtom (· == .abs σ) = true → AgreeA K Δ' ρ ρ' σ)
    (h : SealedOk K ρ ψ t) : SealedOk (KA K Δ') ρ' ψ t := by
  unfold SealedOk at h ⊢
  intro H
  obtain ⟨v, R, s', hr, hw, hne, hm⟩ := h H
  exact ⟨v, R, s', by rw [← runT_congrA K Δ' ρ ρ' ψ false t H _ ht]; exact hr, hw, hne, hm⟩

mutual
/-- **A sound value stays sound** at an assignment and a world that agree with the old ones at every unknown the
value holds (PROVED). -/
theorem vok_congrA : ∀ (cl : Bool) (v : Value), (∀ σ, v.anyAtom (· == .abs σ) = true → AgreeA K Δ' ρ ρ' σ) →
    VOk K ρ ψ cl v → VOk (KA K Δ') ρ' ψ cl v
  | _, .zero, _, _ | _, .unit, _, _ | _, .tNat, _, _ | _, .tUnit, _, _ | _, .sort _, _, _ | _, .bot, _, _
  | _, .proof, _, _ | _, .loan _, _, _ | _, .gfn _, _, _ => by simp only [VOk]
  | cl, .succ w, ha, h => by
    simp only [VOk] at h ⊢
    refine ⟨vok_congrA cl w (fun σ hσ => ha σ (by simp [Value.anyAtom, hσ])) h.1, ?_⟩
    intro hcl; rw [← meanV_congrA K Δ' ρ ρ' ψ (.succ w) _ ha]; exact h.2 hcl
  | _, .abs σ, ha, h => by
    simp only [VOk] at h ⊢
    obtain ⟨e₁, e₂⟩ := ha σ (by simp [Value.anyAtom, BEq.beq, Value.beq])
    show ρ' σ ∈ₛ[K.dm.read] (Δ' σ).m
    rw [← e₁, ← e₂]; exact h
  | cl, .borrow _ w, ha, h => by
    simp only [VOk] at h ⊢
    exact vok_congrA cl w (fun σ hσ => ha σ (by simp [Value.anyAtom, hσ])) h
  | cl, .gloan _ w, ha, h => by
    simp only [VOk] at h ⊢
    exact vok_congrA cl w (fun σ hσ => ha σ (by simp [Value.anyAtom, hσ])) h
  | cl, .ind ty c hd ps fs, ha, h => by
    simp only [VOk] at h ⊢
    exact ⟨vokL_congrA true ps (fun σ hσ => ha σ (by simp [Value.anyAtom, hσ])) h.1,
      vokL_congrA _ fs (fun σ hσ => ha σ (by simp [Value.anyAtom, hσ])) h.2.1,
      fun hcl => indOk_congrA ha (h.2.2.1 hcl), fun d hd hw => by
        rw [← meanParams_congrA K Δ' ρ ρ' ψ d ps 0 [] (fun σ hσ => ha σ (by simp [Value.anyAtom, hσ]))]
        exact h.2.2.2 d hd hw⟩
  | _, .tRef A, ha, h => by
    simp only [VOk, MeansTy, RefOk] at h ⊢
    refine ⟨vok_congrA true A (fun σ hσ => ha σ (by simp [Value.anyAtom, hσ])) h.1, ?_⟩
    rw [← meanV_congrA K Δ' ρ ρ' ψ A _ (fun σ hσ => ha σ (by simp [Value.anyAtom, hσ]))]; exact h.2
  | _, .tEq A a b, ha, h => by
    simp only [VOk, MeansTy] at h ⊢
    refine ⟨vok_congrA true A (fun σ hσ => ha σ (by simp [Value.anyAtom, hσ])) h.1,
      vok_congrA true a (fun σ hσ => ha σ (by simp [Value.anyAtom, hσ])) h.2.1,
      vok_congrA true b (fun σ hσ => ha σ (by simp [Value.anyAtom, hσ])) h.2.2.1, ?_⟩
    -- lead126: the value means a type, transported as `&A`'s and `PiCanon` are
    rw [← meanV_congrA K Δ' ρ ρ' ψ (.tEq A a b) _ ha]; exact h.2.2.2
  | _, .tInd n ps, ha, h => by
    simp only [VOk, MeansTy] at h ⊢
    refine ⟨vokL_congrA true ps (fun σ hσ => ha σ (by simp [Value.anyAtom, hσ])) h.1, ?_⟩
    rw [← meanV_congrA K Δ' ρ ρ' ψ (.tInd n ps) _ ha]; exact h.2
  | _, .tPi cs t rd, ha, h => by
    simp only [VOk, MeansTy] at h ⊢
    refine ⟨vokL_congrA true cs (fun σ hσ => ha σ (by simp [Value.anyAtom, hσ])) h.1,
      vokRd_congrA rd (fun σ hσ => ha σ (by simp [Value.anyAtom, hσ])) h.2.1,
      tok_congrA t (fun σ hσ => ha σ (by simp [Value.anyAtom, hσ])) h.2.2.1, ?_, ?_⟩
    · rw [← capsVals_congrA K Δ' ρ ρ' ψ cs (fun σ hσ => ha σ (by simp [Value.anyAtom, hσ])),
        ← capsTys_congrA K Δ' ρ ρ' ψ rd (fun σ hσ => ha σ (by simp [Value.anyAtom, hσ]))]
      exact h.2.2.2.1
    · rw [← meanV_congrA K Δ' ρ ρ' ψ (.tPi cs t rd) _ ha]; exact h.2.2.2.2
  | _, .clo cs t rd, ha, h => by
    simp only [VOk] at h ⊢
    exact ⟨vokL_congrA true cs (fun σ hσ => ha σ (by simp [Value.anyAtom, hσ])) h.1,
      vokRd_congrA rd (fun σ hσ => ha σ (by simp [Value.anyAtom, hσ])) h.2.1,
      tok_congrA t (fun σ hσ => ha σ (by simp [Value.anyAtom, hσ])) h.2.2.1, h.2.2.2.1, cloOk_congrA ha h.2.2.2.2⟩
  | _, .sealed t, ha, h => by
    simp only [VOk] at h ⊢
    have ht : ∀ σ, t.anyAtom (· == .abs σ) = true → AgreeA K Δ' ρ ρ' σ :=
      fun σ hσ => ha σ (by simp [Value.anyAtom, hσ])
    exact ⟨tok_congrA t ht h.1, h.2.1, sealedOk_congrA ht h.2.2⟩

theorem vokL_congrA : ∀ (cl : Bool) (vs : List Value),
    (∀ σ, Value.anyAtomList (· == .abs σ) vs = true → AgreeA K Δ' ρ ρ' σ) →
    VOkL K ρ ψ cl vs → VOkL (KA K Δ') ρ' ψ cl vs
  | _, [], _, _ => by simp only [VOkL]
  | cl, v :: vs, ha, h => by
    simp only [VOkL] at h ⊢
    exact ⟨vok_congrA cl v (fun σ hσ => ha σ (by simp [Value.anyAtomList, hσ])) h.1,
      vokL_congrA cl vs (fun σ hσ => ha σ (by simp [Value.anyAtomList, hσ])) h.2⟩

theorem vokRd_congrA : ∀ (rd : List (DeclInfo × Value)),
    (∀ σ, Value.anyAtomRd (· == .abs σ) rd = true → AgreeA K Δ' ρ ρ' σ) →
    VOkRd K ρ ψ rd → VOkRd (KA K Δ') ρ' ψ rd
  | [], _, _ => by simp only [VOkRd]
  | (_, v) :: rd, ha, h => by
    simp only [VOkRd] at h ⊢
    exact ⟨vok_congrA true v (fun σ hσ => ha σ (by simp [Value.anyAtomRd, hσ])) h.1,
      vokRd_congrA rd (fun σ hσ => ha σ (by simp [Value.anyAtomRd, hσ])) h.2⟩

/-- **A sound text stays sound** (PROVED). -/
theorem tok_congrA : ∀ (t : Term), (∀ σ, t.anyAtom (· == .abs σ) = true → AgreeA K Δ' ρ ρ' σ) →
    TOk K ρ ψ t → TOk (KA K Δ') ρ' ψ t
  | .place _, _, _ | .borrow _, _, _ | .const _, _, _ | .sort _, _, _ | .nat, _, _ | .zero, _, _ | .unit, _, _
  | .tt, _, _ => by simp only [TOk]
  | .val v, ha, h => by
    simp only [TOk] at h ⊢
    have hv : ∀ σ, v.anyAtom (· == .abs σ) = true → AgreeA K Δ' ρ ρ' σ :=
      fun σ hσ => ha σ (by simp [Term.anyAtom, hσ])
    exact ⟨vok_congrA true v hv h.1, vokSealed_congrA v hv h.2⟩
  | .assign _ t, ha, h | .succ t, ha, h | .ref t, ha, h => by
    simp only [TOk] at h ⊢
    exact tok_congrA t (fun σ hσ => ha σ (by simp [Term.anyAtom, hσ])) h
  | .letIn _ t u, ha, h | .seq t u, ha, h | .cong t u, ha, h | .ascribe t u, ha, h | .matchNat _ t u, ha, h => by
    simp only [TOk] at h ⊢
    exact ⟨tok_congrA t (fun σ hσ => ha σ (by simp [Term.anyAtom, hσ])) h.1,
      tok_congrA u (fun σ hσ => ha σ (by simp [Term.anyAtom, hσ])) h.2⟩
  | .eq a b c, ha, h | .id a b c, ha, h => by
    simp only [TOk] at h ⊢
    exact ⟨tok_congrA a (fun σ hσ => ha σ (by simp [Term.anyAtom, hσ])) h.1,
      tok_congrA b (fun σ hσ => ha σ (by simp [Term.anyAtom, hσ])) h.2.1,
      tok_congrA c (fun σ hσ => ha σ (by simp [Term.anyAtom, hσ])) h.2.2⟩
  | .pi _ ds c, ha, h => by
    simp only [TOk] at h ⊢
    exact ⟨tokL_congrA ds (fun σ hσ => ha σ (by simp [Term.anyAtom, hσ])) h.1,
      tok_congrA c (fun σ hσ => ha σ (by simp [Term.anyAtom, hσ])) h.2⟩
  | .fix _ _ ds c _ b, ha, h => by
    simp only [TOk] at h ⊢
    exact ⟨tokL_congrA ds (fun σ hσ => ha σ (by simp [Term.anyAtom, hσ])) h.1,
      tok_congrA c (fun σ hσ => ha σ (by simp [Term.anyAtom, hσ])) h.2.1,
      tok_congrA b (fun σ hσ => ha σ (by simp [Term.anyAtom, hσ])) h.2.2⟩
  | .call f as _, ha, h => by
    simp only [TOk] at h ⊢
    exact ⟨tok_congrA f (fun σ hσ => ha σ (by simp [Term.anyAtom, hσ])) h.1,
      tokL_congrA as (fun σ hσ => ha σ (by simp [Term.anyAtom, hσ])) h.2⟩
  | .prim _ as, ha, h | .tind _ as, ha, h => by
    simp only [TOk] at h ⊢
    exact tokL_congrA as (fun σ hσ => ha σ (by simp [Term.anyAtom, hσ])) h
  | .ctor _ _ _ ps as, ha, h => by
    simp only [TOk] at h ⊢
    exact ⟨tokL_congrA ps (fun σ hσ => ha σ (by simp [Term.anyAtom, hσ])) h.1,
      tokL_congrA as (fun σ hσ => ha σ (by simp [Term.anyAtom, hσ])) h.2⟩
  | .matchInd _ _ arms, ha, h => by
    simp only [TOk] at h ⊢
    exact tokArms_congrA arms (fun σ hσ => ha σ (by simp [Term.anyAtom, hσ])) h

theorem vokSealed_congrA : ∀ (v : Value), (∀ σ, v.anyAtom (· == .abs σ) = true → AgreeA K Δ' ρ ρ' σ) →
    VOkSealed K ρ ψ v → VOkSealed (KA K Δ') ρ' ψ v
  | v, ha, h => by
    rw [VOkSealed.eq_def] at h ⊢
    revert ha h
    split
    · rename_i c body rd
      intro ha h
      by_cases hrd : rd.isEmpty
      · simp [hrd]
      · simp only [hrd, Bool.false_eq_true, ↓reduceIte] at h ⊢
        exact ⟨tok_congrA body (fun σ hσ => ha σ (by simp [Value.anyAtom, Term.anyAtom, hσ])) h.1,
          tok_congrA c (fun σ hσ => ha σ (by simp [Value.anyAtom, Term.anyAtom, hσ])) h.2⟩
    · intros; trivial

theorem tokL_congrA : ∀ (ts : List Term), (∀ σ, Term.anyAtomList (· == .abs σ) ts = true → AgreeA K Δ' ρ ρ' σ) →
    TOkL K ρ ψ ts → TOkL (KA K Δ') ρ' ψ ts
  | [], _, _ => by simp only [TOkL]
  | t :: ts, ha, h => by
    simp only [TOkL] at h ⊢
    exact ⟨tok_congrA t (fun σ hσ => ha σ (by simp [Term.anyAtomList, hσ])) h.1,
      tokL_congrA ts (fun σ hσ => ha σ (by simp [Term.anyAtomList, hσ])) h.2⟩

theorem tokArms_congrA : ∀ (ts : List (Hint × Term)),
    (∀ σ, Term.anyAtomArms (· == .abs σ) ts = true → AgreeA K Δ' ρ ρ' σ) →
    TOkArms K ρ ψ ts → TOkArms (KA K Δ') ρ' ψ ts
  | [], _, _ => by simp only [TOkArms]
  | (_, t) :: ts, ha, h => by
    simp only [TOkArms] at h ⊢
    exact ⟨tok_congrA t (fun σ hσ => ha σ (by simp [Term.anyAtomArms, hσ])) h.1,
      tokArms_congrA ts (fun σ hσ => ha σ (by simp [Term.anyAtomArms, hσ])) h.2⟩
end

end

/-! ## The embedded values' entry condition (lead123) -/

/-- **The entry condition on an embedded value** (lead123; `Steps.EntryC`'s `valsOk` field): `ValsP` (the fundamental
lemma at `.val v`, as before) AND sound (`VOk`, closed). `ValsP` follows from `VOk` at a label-free value
(`VOk_valsP`); it is kept until that is used everywhere (fewer breaks). Pointwise, so that `valsOk`'s projections to
subterms, generic in the predicate, carry both halves unchanged. -/
def ValsE (K : RunCtx) (ρ : Assignment) (φ : Future) (v : Value) : Prop := ValsP K ρ φ v ∧ VOk K ρ φ true v

mutual
/-- `valsOk` of two predicates gives `valsOk` of their conjunction. -/
theorem valsOk_and {P Q : Value → Prop} : ∀ (t : Term), t.valsOk P → t.valsOk Q → t.valsOk (fun v => P v ∧ Q v)
  | .val v, hp, hq => ⟨⟨hp.1, hq.1⟩, valsOkSealed_and v hp.2 hq.2⟩
  | .assign _ t, hp, hq | .succ t, hp, hq | .ref t, hp, hq => valsOk_and t hp hq
  | .letIn _ t u, hp, hq | .seq t u, hp, hq | .cong t u, hp, hq | .ascribe t u, hp, hq =>
    ⟨valsOk_and t hp.1 hq.1, valsOk_and u hp.2 hq.2⟩
  | .matchNat _ z s, hp, hq => ⟨valsOk_and z hp.1 hq.1, valsOk_and s hp.2 hq.2⟩
  | .pi _ ds c, hp, hq => ⟨valsOkList_and ds hp.1 hq.1, valsOk_and c hp.2 hq.2⟩
  | .fix _ _ ds c _ b, hp, hq => ⟨valsOkList_and ds hp.1 hq.1, valsOk_and c hp.2.1 hq.2.1, valsOk_and b hp.2.2 hq.2.2⟩
  | .call f as _, hp, hq => ⟨valsOk_and f hp.1 hq.1, valsOkList_and as hp.2 hq.2⟩
  | .eq a b c, hp, hq | .id a b c, hp, hq =>
    ⟨valsOk_and a hp.1 hq.1, valsOk_and b hp.2.1 hq.2.1, valsOk_and c hp.2.2 hq.2.2⟩
  | .prim _ as, hp, hq | .tind _ as, hp, hq => valsOkList_and as hp hq
  | .ctor _ _ _ ps as, hp, hq => ⟨valsOkList_and ps hp.1 hq.1, valsOkList_and as hp.2 hq.2⟩
  | .matchInd _ _ arms, hp, hq => valsOkArms_and arms hp hq
  | .place _, _, _ | .borrow _, _, _ | .const _, _, _ | .sort _, _, _ | .nat, _, _ | .zero, _, _ | .unit, _, _
  | .tt, _, _ => trivial

theorem valsOkSealed_and {P Q : Value → Prop} : ∀ (v : Value), v.valsOkSealed P → v.valsOkSealed Q →
    v.valsOkSealed (fun v => P v ∧ Q v)
  | v, hp, hq => by
    rw [Value.valsOkSealed.eq_def] at hp hq ⊢
    revert hp hq
    split
    · rename_i c body rd
      intro hp hq
      by_cases hrd : rd.isEmpty
      · simp [hrd]
      · simp only [hrd, Bool.false_eq_true, ↓reduceIte] at hp hq ⊢
        exact ⟨valsOk_and body hp.1 hq.1, valsOk_and c hp.2 hq.2⟩
    · intros; trivial

theorem valsOkList_and {P Q : Value → Prop} : ∀ (ts : List Term), Term.valsOkList P ts → Term.valsOkList Q ts →
    Term.valsOkList (fun v => P v ∧ Q v) ts
  | [], _, _ => trivial
  | t :: ts, hp, hq => ⟨valsOk_and t hp.1 hq.1, valsOkList_and ts hp.2 hq.2⟩

theorem valsOkArms_and {P Q : Value → Prop} : ∀ (arms : List (Hint × Term)), Term.valsOkArms P arms →
    Term.valsOkArms Q arms → Term.valsOkArms (fun v => P v ∧ Q v) arms
  | [], _, _ => trivial
  | (_, t) :: ts, hp, hq => ⟨valsOk_and t hp.1 hq.1, valsOkArms_and ts hp.2 hq.2⟩
end

/-- The entry condition from its two halves. -/
theorem valsE_mk {K : RunCtx} {ρ : Assignment} {φ : Future} {t : Term} (hp : t.valsOk (ValsP K ρ φ))
    (hq : t.valsOk (VOk K ρ φ true)) : t.valsOk (ValsE K ρ φ) :=
  valsOk_and t hp hq

end Ochr.Meaning.Strict
