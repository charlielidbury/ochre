import Ochr.Meaning.Steps.ProofTypeless

/-!
# The step for a match on a proof, TYPED, derived (lead59, 2026-11-30; docs/31 D340)

`ProofMatchStepG` (at typed runs, D339) DERIVED from the induction hypothesis applied at the WITNESS's arm AS WRITTEN,
after its binding prefix (the ruling (P) on D337), from the reference state after the tag's access with the witness's
locals pushed (D338). What is proved here: the reference's run of the match (`runT_matchInd_proofErased`); the
witness's assignment (`extW`); the pushed state's relation and goodness from the witness (`rel_pushArm`,
`sgood_pushArm`, `localsMem_of_witness`); every entry condition of the induction hypothesis at the arm's body; the
arm's type TRUE there; the match's type TRUE by N3. What is named: the run's bookkeeping (`ProofMatchRunG`), the locals
(`ArmFieldTyG`), the prefix (`ArmPrefixInvG`), `Pre` at the pushed state (`ArmPushPreG`), N3 at the arms' comparison
(`ArmConvG`), the reference's type at a proof (`ErasedResTrueG`), `ValsCongrA`.
-/

namespace Ochr.Meaning.Steps.Form.Erased

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master

/-- **The reference's run of a match on a proof of a non-subsingleton, where the table reads it as a proof** (MODEL;
PROVED): the tag is `•`, no arm is chosen (D229), the inner run gives `•` at `prop True`, and the erased wrapper
returns it at the state the match started from. -/
theorem runT_matchInd_proofErased {K : RunCtx} {ρ : Assignment} {φ : Future} (tl : Bool) (hint : TyS) (p : Place)
    (n : String) (arms : List (Hint × Term)) {s sA : SState}
    (hfl2 : (K.D.flags (scopeOf s) (.matchInd p n arms)).2 = true)
    (hT : TagOk K φ p s) (htag : tagOf K φ p indTag s = some (.proof, sA)) (hns : K.D.subsingleton n = false) :
    runT K ρ φ tl hint (.matchInd p n arms) s = some ((.proof, .plain (TyM.prop True)), s) := by
  have hme : optCheck (MatchEntryOk K φ (!tl && !Sem.proof.isProof && !oneCtor K.Γ n) (.matchInd p n arms) sA)
      = some ⟨⟩ := by
    unfold optCheck; rw [if_pos]; intro e; simp [Sem.isProof] at e
  have hent : matchEntry K φ (!tl && !Sem.proof.isProof && !oneCtor K.Γ n) (.matchInd p n arms) sA =
      (sA, fun _ s₂ => s₂) := by
    simp [matchEntry, Sem.isProof]
  rw [runT]
  simp only [SM.erasedIf, hfl2, if_true]
  rw [SM.guarded_of hT, htag]
  simp only [bind, Option.bind, hent]
  rw [hme]
  simp [hns]

/-! ## The witness's assignment -/

/-- A value is the unknown `σ` (a test through `Nat`'s equality). -/
def isAbs (σ : Nat) : Value → Bool
  | .abs σ' => σ' == σ
  | _ => false

theorem isAbs_iff {σ : Nat} {v : Value} : isAbs σ v = true ↔ v = .abs σ := by
  cases v <;> simp [isAbs]

/-- **The assignment extended by a witness** at a rewritten arm's locals: each data local's unknown `σ_j` sent to the
witness's field `is[j]`, every other unknown as `ρ` has it. -/
noncomputable def extW (ρ : Assignment) (ls : List ArmLocal) (is : List Nat) (fs : List Sem) : Assignment := fun σ =>
  match (ls.zip is).find? (fun li => isAbs σ li.1.val) with
  | some (_, i) => fs.getD i .err
  | none => ρ σ

/-- Below the locals' unknowns, the witness's assignment is `ρ`. -/
theorem extW_below {ρ : Assignment} {ls : List ArmLocal} {is : List Nat} {fs : List Sem} {n σ : Nat}
    (hfresh : ∀ l ∈ ls, ∀ σ', l.val = .abs σ' → n ≤ σ') (hσ : σ < n) : extW ρ ls is fs σ = ρ σ := by
  unfold extW
  rw [List.find?_eq_none.mpr]
  intro x hx
  have hl := (List.of_mem_zip hx).1
  intro e
  have e' : x.1.val = .abs σ := isAbs_iff.mp (by simpa using e)
  exact absurd (hfresh _ hl σ e') (Nat.not_le.mpr hσ)

/-- At a data local, the witness's assignment is the witness's field. -/
theorem extW_local {ρ : Assignment} {ls : List ArmLocal} {is : List Nat} {fs : List Sem} {j i σ : Nat} {l : ArmLocal}
    (hdist : ∀ (j j' : Nat) (l l' : ArmLocal) (σ : Nat), ls[j]? = some l → ls[j']? = some l' → l.val = .abs σ →
      l'.val = .abs σ → j = j')
    (hl : ls[j]? = some l) (hi : is[j]? = some i) (hv : l.val = .abs σ) : extW ρ ls is fs σ = fs.getD i .err := by
  unfold extW
  have hjl : j < ls.length := (List.getElem?_eq_some_iff.mp hl).1
  have hji : j < is.length := (List.getElem?_eq_some_iff.mp hi).1
  have hmem : (l, i) ∈ ls.zip is := by
    rw [List.mem_iff_getElem]
    refine ⟨j, by simp [List.length_zip]; omega, ?_⟩
    rw [List.getElem_zip]
    simp only [Prod.mk.injEq]
    exact ⟨(List.getElem?_eq_some_iff.mp hl).2, (List.getElem?_eq_some_iff.mp hi).2⟩
  cases hf : (ls.zip is).find? (fun li => isAbs σ li.1.val) with
  | none =>
    have := List.find?_eq_none.mp hf _ hmem
    simp [hv, isAbs] at this
  | some li =>
    obtain ⟨l', i'⟩ := li
    obtain ⟨hp, k, hk, hget, -⟩ := List.find?_eq_some_iff_getElem.mp hf
    rw [List.getElem_zip] at hget
    simp only [Prod.mk.injEq] at hget
    have hp' : l'.val = .abs σ := isAbs_iff.mp (by simpa using hp)
    have hkl : k < ls.length := by simp [List.length_zip] at hk; omega
    have hki : k < is.length := by simp [List.length_zip] at hk; omega
    have hjk : k = j := hdist k j l' l σ (by rw [List.getElem?_eq_getElem hkl, hget.1]) hl hp' hv
    subst hjk
    have : is[k] = i := (List.getElem?_eq_some_iff.mp hi).2
    simp only
    rw [← hget.2, this]

/-! ## The named facts -/

/-- **A term the table reads as a proof runs to a TRUE proposition's code** (MODEL; READ TRUE, not proved): at every
former the reference wraps in `SM.erasedIf` the result is `•` at `prop True` (D320); at a global proof constant's name
it is the global's recorded type, a true proposition by `GlobalsOk`'s membership at a good state; an embedded value the
table reads as a proof is `⋆`, run at its hint. Used at the arm's body, whose run's type the induction hypothesis
ties to the arm's type. -/
def ErasedResTrueG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (tl : Bool) (hint : TyS) (t : Term) (s s' : SState) (r : Res),
    Strict.SGood K.dm K.Γ φ s → (K.D.flags (scopeOf s) t).2 = true → runT K ρ φ tl hint t s = some (r, s') →
    ∃ P : Prop, r.2.m = TyM.prop P ∧ P

/-- **N3 at the arms' comparison** (MIXED; READ TRUE where the types hold no code, by `Conv.conv_sound_fo'` with the
side conditions `LeafSideG` names; OPEN at code, `CodeOk`): a successful `conv A B` at a state meeting `Pre` makes the
two types mean the same at the assignment. -/
def ArmConvG : Prop :=
  ∀ (m : Nat) (A B : Value) (st₁ st₂ : MState) (b : Nat) (K : RunCtx) (ρ : Assignment),
    Runs (Ochr.conv m A B) st₁ b true st₂ → Pre K ρ st₁ →
    (Value.tyS K.dm K.M K.Γ ρ A).m = (Value.tyS K.dm K.M K.Γ ρ B).m

/-- **`Pre` at the state with the locals pushed** (MIXED; READ TRUE, not proved): from `Pre` at the arm's start, with each
local's meaning a member of its type's meaning (the WITNESS gives it, `localsMem_of_witness`), the state whose kernel is
the start's with the locals pushed meets `Pre` under `Δ` extended at the data locals' unknowns (now referenced: `Asg`'s
membership is the witness's; `DeltaOk` fixes `Δ` there), and stays clean (CHECKER: `Inv` and `StClean` across pushes of
an unknown at its own type and of `⋆` at a clean proposition). -/
def ArmPushPreG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (st stB : MState) (ls : List ArmLocal),
    Pre K ρ st → StClean st → (∀ l ∈ ls, l.Ok) →
    (∀ l ∈ ls, ∀ σ, l.val = .abs σ → st.absTy[σ]? = some l.ty) →
    (∀ l ∈ ls, localSem ρ l.val ∈ₛ[K.dm.read] (Value.tyS K.dm K.M K.Γ ρ l.ty).m) →
    Kern { st with env := pushArmE st.env ls } stB →
    ∃ Δ' : Nat → TyS, (∀ σ, σ < st.absTy.size → Δ' σ = K.Δ σ) ∧ Pre { K with Δ := Δ' } ρ stB ∧ StClean stB

/-- **The run of a match on a proof of a non-subsingleton, inverted, against the reference's tag** (MIXED; STATED, not
proved; RESTATED by lead60 at main's D157, docs/31 D344: every run, typed or not, at the GIVEN type; the inferred case,
`B = A`, DELETED). The run's BOOKKEEPING, every clause either about the checker alone or a transfer of `Pre`/`Rel` across
states that differ by unreferenced unknowns. CHECKER: `evalAt`'s erased path (`inStatement`, `env := before`,
`restoreKeep`), `evalMatchInd` to `evalMatchByType` (a direct scrutinee; `[Proj]` names a projected one first), the access.
UNTYPED (`!typed && !large`): `⋆` with NO type, the match not run: `Pre` and `Rel` at the entry's assignment after the
erased restore. TYPED: the given type is some `E` (else "annotate …"), the result `⋆` at `E`; `scrutType` (`d`, `ps`),
`ctorArms` (one arm per constructor), and per constructor `c` (`armAt`, one constructor as several): the arm's start (its
world's base after the earlier arms, or the access state at one constructor), `bindDataFields` to `t`, `eval … t` AT THE
GIVEN TYPE to the arm's type `A`, the arm's body read as a proof in its locals' scope, its embedded values, unknowns and
holes the written arm's; `conv A E` succeeds. MIXED: the reference's tag of the scrutinee is `•` after a strict access
(`TagOk`), at a good state; the scrutinee's type means `D` at a record `r` where `•` is a member; `Pre`, `Rel`, `RecTie`
at each arm's start and `Pre` where the types are compared, under ANY assignment agreeing below the entry's unknowns; and
the END: `Pre` and `Rel` after the erased restore wherever `Pre` held at the arm's body's end (a one-constructor arm runs
in no world, so its records, η and generalisation, survive `restoreKeep`: the end may need that arm's assignment at its
leftover unknowns; the TYPE never does, `given_support`). -/
def ProofMatchRunG (K₀ : RunCtx) (φ : Future) : Prop :=
  ∀ (Δ : Nat → TyS) (ρ : Assignment) (n : Nat) (p : Place) (ty : String) (arms : List (Hint × Term))
    (st st' : MState) (typed : Bool) (hint given : Option Value) (v : Value) (T? : Option Value) (s : SState)
    (π : Nat → Nat) (bh : Nat),
    K₀.D.subsingleton ty = false → (K₀.D.flags (scopeOf s) (.matchInd p ty arms)).2 = true →
    ModeR st → (typed = true → st.tailNext = false) → 0 < st.env.size →
    Pre { K₀ with Δ := Δ } ρ st → RecTie { K₀ with Δ := Δ } ρ st → Rel { K₀ with Δ := Δ } ρ φ π st s →
    Strict.SGood K₀.dm K₀.Γ φ s → StClean st → OptTyClean st.absTy.size given → DecTab K₀.D st' →
    Runs (Ochr.eval n typed (.matchInd p ty arms) hint given) st bh (v, T?) st' →
    v = .proof ∧ Kept st st' ∧ st'.goal = st.goal ∧ st.absTy.size ≤ st'.absTy.size ∧ st.nextLoan ≤ st'.nextLoan ∧
    TagOk { K₀ with Δ := Δ } φ p s ∧
    ∃ sA : SState, tagOf { K₀ with Δ := Δ } φ p indTag s = some (.proof, sA) ∧
    (typed = false → T? = none ∧ Pre { K₀ with Δ := Δ } ρ (st'.withTempT .proof none) ∧
      Rel { K₀ with Δ := Δ } ρ φ π (st'.withTempT .proof none) s) ∧
    (typed = true → ∃ (E : Value) (d : IndDecl) (ps : List Value) (r : Rec),
      given = some E ∧ T? = some E ∧ Strict.SGood K₀.dm K₀.Γ φ sA ∧ sA.env ≠ [] ∧ (d.sort == 0) = true ∧
      (Value.tyS K₀.dm ({ K₀ with Δ := Δ } : RunCtx).M K₀.Γ ρ (.tInd d.name ps)).m = K₀.dm.tyR d r ∧
      Sem.proof ∈ₛ[K₀.dm.read] K₀.dm.tyR d r ∧
      ∀ c : Fin d.ctors.length, ∃ (x : Hint) (a : Term) (m : Nat) (stc₀ stc stc' : MState) (b b' : Nat) (t : Term)
          (va A : Value),
        arms[c.val]? = some (x, a) ∧ m < n ∧
        Runs (Ochr.bindDataFields m p d ps c.val a) stc₀ b t stc ∧
        Runs (Ochr.eval m true t none (some E)) stc b' (va, some A) stc' ∧
        ModeR stc ∧ stc.tailNext = false ∧ 0 < stc.env.size ∧ DecTab K₀.D stc' ∧ StClean stc ∧
        st.absTy.size ≤ stc₀.absTy.size ∧ stc₀.absTy.size ≤ stc.absTy.size ∧
        (∀ (ρ' : Assignment) (Δ' : Nat → TyS), (∀ σ, σ < st.absTy.size → ρ' σ = ρ σ ∧ Δ' σ = Δ σ) →
          Pre { K₀ with Δ := Δ' } ρ' stc₀ ∧ Pre { K₀ with Δ := Δ' } ρ' stc ∧
          Rel { K₀ with Δ := Δ' } ρ' φ π stc sA ∧ RecTie { K₀ with Δ := Δ' } ρ' stc) ∧
        -- the comparison `conv A E` runs at the arm's exit `st₁`; `Pre` there only where it held at the arm body's end
        -- (RESTATED by lead61, docs/31 D347: it was asked at EVERY assignment agreeing below the entry, which is FALSE
        -- where the arm leaves an η record naming its own unknowns, `MP`: `Steps/ProofMatchAccept.lean`)
        ∃ (m' : Nat) (st₁ st₂ : MState) (b₁ : Nat), Runs (Ochr.conv m' A E) st₁ b₁ true st₂ ∧
        ∀ (ls : List ArmLocal) (arm' : Term), t = armLets ls arm' →
          (∀ P, a.valsOk P → arm'.valsOk P) ∧
          (∀ σ, arm'.anyAtom (· == .abs σ) = true → a.anyAtom (· == .abs σ) = true) ∧
          (a.hasHolePrim = false → arm'.hasHolePrim = false) ∧
          ∀ (stB stB' : MState) (mB bB : Nat) (vB AB : Value), Kern { stc with env := pushArmE stc.env ls } stB →
            Runs (Ochr.eval mB true arm' none (some E)) stB bB (vB, some AB) stB' →
            (K₀.D.flags (DecideScope.topReadings stB) arm').2 = true ∧
            ∀ (ρ' : Assignment) (Δ' : Nat → TyS), (∀ σ, σ < st.absTy.size → ρ' σ = ρ σ ∧ Δ' σ = Δ σ) →
              Pre { K₀ with Δ := Δ' } ρ' (stB'.withTempT vB (some AB)) →
              Pre { K₀ with Δ := Δ' } ρ' (st'.withTempT .proof (some E)) ∧
              Rel { K₀ with Δ := Δ' } ρ' φ π (st'.withTempT .proof (some E)) s ∧
              Pre { K₀ with Δ := Δ' } ρ' st₁)

/-- **An arm's fresh unknowns are not in the given type's support** (PROVED; the orchestrator's brief, task 2): the given
type names only unknowns below the counter where the match is entered (`EvalAt`'s entry condition on `given`), and every
unknown an arm makes is at or above it; so the given type means the same at every assignment agreeing with the entry's
below that counter, the witness's extension included: its truth needs no extension. -/
theorem given_support {n σ : Nat} {E : Value} (hE : OptTyClean n (some E)) (hσ : n ≤ σ) :
    E.hasAbs σ = false := by
  cases h : E.hasAbs σ with
  | false => rfl
  | true => exact absurd ((hE E rfl).1.1 σ h) (Nat.not_lt.mpr hσ)

/-! ## The derivation -/

theorem pushArmE_size : ∀ (env : Env) (ls : List ArmLocal), (pushArmE env ls).size = env.size
  | _, [] => rfl
  | env, l :: ls => by rw [pushArmE, pushArmE_size, size_pushBindE]

/-- **The step for a match on a proof of a non-subsingleton, at the GIVEN type, DERIVED** (docs/31 D340, restated at
main's D157 by lead60, D344; D320's row "a match on a proof, several constructors or a data field"), over EVERY run.
UNTYPED: `⋆` with no type, the reference's `•` at `prop True` at the same state, the entry's assignment (no extension).
TYPED: the induction hypothesis at the witness's arm as written after its prefix, run AT THE GIVEN TYPE `E`; the arm's type
TRUE there, `E` TRUE by N3 (each arm's type converts to `E`: one rule, one constructor as several); `E`'s support lies
below the entry's counter (`given_support`), so its truth is the entry assignment's. ASSUMES 7 facts: `ProofMatchRunG`
(MIXED, the run's bookkeeping, stated, restated at D157), `ArmFieldTyG` (MIXED, stated), `ArmPrefixInvG` (CHECKER, stated,
guarded), `ArmPushPreG` (MIXED, stated), `ArmConvG` (MIXED, N3 at the comparison; read true without code, open at code),
`ErasedResTrueG` (MODEL, read true), `ValsCongrA` (MODEL, named before). -/
theorem proofMatchStepG_of {K₀ : RunCtx} {φ : Future} (hRun : ProofMatchRunG K₀ φ) (hFT : ArmFieldTyG)
    (hPfx : ArmPrefixInvG) (hPush : ArmPushPreG) (hConv : ArmConvG) (hRes : ErasedResTrueG) (hVC : ValsCongrA) :
    ProofMatchStepG K₀ φ := by
  intro n ih Δ ρ p ty arms hns st st' typed hint v T? s π hQ hm htl hne htd hp hrt hr hS hv hab hhb hec hnh _ hD given hgc
    bh hrun
  obtain ⟨hfl2, -⟩ := hQ
  obtain ⟨hvp, hK, hgoal, habs, hlab, hTok, sA, htag, hU, hT⟩ :=
    hRun Δ ρ n p ty arms st st' typed hint given v T? s π bh hns hfl2 hm htl hne hp hrt hr hS hec.clean hgc hD hrun
  subst hvp
  cases typed with
  | false =>
  -- UNTYPED: the match is not run; `⋆` with no type, at the entry's assignment (no extension at all)
  obtain ⟨rfl, hpE, hrE⟩ := hU rfl
  have hExt0 : Ext { K₀ with Δ := Δ } ρ π st st' ρ Δ π := ⟨habs, hlab, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
  exact ⟨⟨ρ, Δ, π, (.proof, .plain (TyM.prop True)), s, hExt0,
    runT_matchInd_proofErased _ _ p ty arms hfl2 hTok htag hns, rfl, (fun T h => by cases h), rfl, hpE, hrE,
    laterOk_of_not_call (fun _ _ _ e => by cases e), goal_kept hp hExt0 hgoal⟩, hK⟩
  | true =>
  -- TYPED: at the given type `E`
  obtain ⟨E, d, ps, r, rfl, rfl, hSA, hsAne, hsort, hscrTy, htrue, harms⟩ := hT rfl
  have htn : st.tailNext = false := htl rfl
  -- the witness: a constructor and its fields
  obtain ⟨c, fs, -, hfits⟩ := proof_witness K₀.dm d r hsort htrue
  obtain ⟨x, a, m, stc₀, stc, stc', b, b', t, va, A, hget, hmn, hbind, hevt, hmc, htnc, hnec, hDc, hclc, hsz0, hsz1,
    hstart, m', st₁, st₂, b₁, hconv, harm'⟩ := harms c
  -- the locals `bindDataFields` made, and their types' meanings
  have hp0 := (hstart ρ Δ (fun _ _ => ⟨rfl, rfl⟩)).1
  obtain ⟨ls, arm', is, rfl, hlen, hok, hdist, hfresh, hloc⟩ :=
    hFT { K₀ with Δ := Δ } ρ m p d ps c.val a stc₀ stc b t r hp0 hbind hscrTy
  -- the witness's assignment
  let ρc := extW ρ ls is fs
  have hρc_below : ∀ σ, σ < stc₀.absTy.size → ρc σ = ρ σ := fun σ hσ =>
    extW_below (fun l hl σ' e => (hfresh l hl σ' e).1) hσ
  have hρc_loc : ∀ (j i σ : Nat) (l : ArmLocal), ls[j]? = some l → is[j]? = some i → l.val = .abs σ →
      ρc σ = fs.getD i .err := fun j i σ l hl hi hv => extW_local hdist hl hi hv
  -- each local stands for a field fitting the witness, at any `Δ`
  have hloc' : ∀ Δc : Nat → TyS, ∀ l ∈ ls, ∃ (i : Nat) (hi : i < fs.length),
      (Value.tyS K₀.dm ({ K₀ with Δ := Δc } : RunCtx).M K₀.Γ ρc l.ty).m = K₀.dm.fieldTyR d r c.val i (fs.take i) ∧
      K₀.dm.fieldTyR d r c.val i (fs.take i) ≠ TyM.err ∧
      K₀.dm.LeafOk (K₀.dm.sig.shape d r c.val i ((fs.take i).map Sem.small)) ∧
      (∀ σ, l.val = .abs σ → ρc σ = fs[i]) ∧
      (l.val = .proof → ∃ P : Prop, (Value.tyS K₀.dm ({ K₀ with Δ := Δc } : RunCtx).M K₀.Γ ρc l.ty).m = TyM.prop P) := by
    intro Δc l hl
    obtain ⟨j, hj⟩ := List.mem_iff_getElem?.mp hl
    have hjl : j < ls.length := (List.getElem?_eq_some_iff.mp hj).1
    have hji : j < is.length := by omega
    obtain ⟨hi, h1, h2, h3, h4⟩ := hloc fs ρc Δc hfits hρc_below hρc_loc j is[j] l hj (List.getElem?_eq_getElem hji)
    refine ⟨is[j], hi, h1, h2, h3, fun σ e => ?_, h4⟩
    rw [hρc_loc j is[j] σ l hj (List.getElem?_eq_getElem hji) e, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hi]; rfl
  -- the prefix: the arm's body runs at the state with the locals pushed
  have htyped : ∀ l ∈ ls, l.val = .proof ∨ ∃ σ, l.val = .abs σ ∧ stc.absTy[σ]? = some l.ty := fun l hl => by
    rcases hok l hl with e | ⟨σ, e⟩
    · exact .inl e
    · exact .inr ⟨σ, e, (hfresh l hl σ e).2⟩
  obtain ⟨mB, stB, stB', bB, vB, hmB, hkB, hmB', htnB, htdB, hDB, hrunB⟩ :=
    hPfx m ls arm' stc stc' b' va A K₀.D hmc hnec htnc hDc htyped hevt
  -- `Pre` at the pushed state, from the witness's membership
  have hagree0 : ∀ σ, σ < st.absTy.size → ρc σ = ρ σ ∧ Δ σ = Δ σ := fun σ hσ =>
    ⟨hρc_below σ (Nat.lt_of_lt_of_le hσ hsz0), rfl⟩
  have hpc := (hstart ρc Δ hagree0).2.1
  have hmem0 := localsMem_of_witness (K := { K₀ with Δ := Δ }) (ρ := ρc) hfits ls (hloc' Δ) hok
  obtain ⟨Δc, hΔc, hpB, hclB⟩ := hPush { K₀ with Δ := Δ } ρc stc stB ls hpc hclc hok
    (fun l hl σ e => (hfresh l hl σ e).2) hmem0 hkB
  have hagreec : ∀ σ, σ < st.absTy.size → ρc σ = ρ σ ∧ Δc σ = Δ σ := fun σ hσ =>
    ⟨hρc_below σ (Nat.lt_of_lt_of_le hσ hsz0), hΔc σ (Nat.lt_of_lt_of_le hσ (Nat.le_trans hsz0 hsz1))⟩
  obtain ⟨-, -, hrelc, hrtc⟩ := hstart ρc Δc hagreec
  -- the pushed reference state: related and good, from the witness
  let sB := pushArmS sA (ls.map (refLocal { K₀ with Δ := Δc } ρc))
  have hrelB : Rel { K₀ with Δ := Δc } ρc φ π stB sB :=
    Rel.of_kern hkB (rel_pushArm ls hrelc hnec hok)
  have hmemc := localsMem_of_witness (K := { K₀ with Δ := Δc }) (ρ := ρc) hfits ls (hloc' Δc) hok
  have hSB : Strict.SGood K₀.dm K₀.Γ φ sB :=
    sgood_pushArm (K := { K₀ with Δ := Δc }) (ρ := ρc) ls hSA hsAne (fun l hl => .inl (hmemc l hl))
  -- the arm as written: its values, unknowns, holes; the table reads its body as a proof
  have hvA : Term.valsOkArms (Strict.ValsP { K₀ with Δ := Δ } ρ φ) arms := by simpa [Term.valsOk] using hv
  have hva : a.valsOk (Strict.ValsP { K₀ with Δ := Δ } ρ φ) := arms_get_valsOk hget hvA
  have haba : a.absBelow st.absTy.size := fun σ hσ => hab σ (by simp only [Term.anyAtom]; exact arms_get_anyAtom hget hσ)
  obtain ⟨hvt, hat, hht, hbody⟩ := harm' ls arm' rfl
  have hagreeA : ∀ σ, arm'.anyAtom (· == .abs σ) = true → AgreeA { K₀ with Δ := Δ } Δc ρ ρc σ := fun σ hσ =>
    have h := hagreec σ (haba σ (hat σ hσ))
    ⟨h.1.symm, h.2.symm⟩
  have hvarm : arm'.valsOk (Strict.ValsP { K₀ with Δ := Δc } ρc φ) := hVC { K₀ with Δ := Δ } Δc ρ ρc φ arm' hagreeA (hvt _ hva)
  have hszB : st.absTy.size ≤ stB.absTy.size := by
    rw [← hkB.absTy]; exact Nat.le_trans hsz0 hsz1
  have habB : arm'.absBelow stB.absTy.size := fun σ hσ => Nat.lt_of_lt_of_le (haba σ (hat σ hσ)) hszB
  have hneB : 0 < stB.env.size := by
    rw [← Env.erase_size, ← hkB.env, Env.erase_size]; show 0 < (pushArmE stc.env ls).size
    rw [pushArmE_size]; exact hnec
  have hrtB : RecTie { K₀ with Δ := Δc } ρc stB :=
    (hrtc.move (Δ' := Δc) (st' := { stc with env := pushArmE stc.env ls }) rfl (Nat.le_refl _) (fun _ _ => rfl)).of_kern hkB
  have hecB : EvalClean stB arm' none :=
    ⟨hclB, hvt _ (arms_get_valsOk hget (by simpa [Term.valsOk] using hec.vals)), fun T h => by cases h⟩
  have hnhB : arm'.hasHolePrim = false := hht (arms_get_hole hget (by simpa [Term.hasHolePrim] using hnh))
  -- THE INDUCTION HYPOTHESIS at the witness's arm, as written, after its prefix
  obtain ⟨hO, -⟩ := (ih mB (Nat.lt_trans hmB hmn) Δc ρc).1 arm' stB stB' true none vB (some A) sB π hmB'
    (fun _ => htnB) hneB htdB hpB hrtB hrelB hSB hvarm habB (hintBelow_none _) hecB hnhB (fun e => by cases e) hDB (some E) (hgc.mono hszB) bB hrunB
  obtain ⟨ρa, Δa, πa, ra, sa, hea, hxa, -, haga, -, hpa, -, -, -⟩ := hO
  -- the arm's type is TRUE at the induction hypothesis's assignment
  obtain ⟨hflB, hend⟩ := hbody stB stB' mB bB vB A hkB hrunB
  have hflB' : ((({ K₀ with Δ := Δc } : RunCtx)).D.flags (scopeOf sB) arm').2 = true := by
    rw [scopeOf_rel hrelB]; exact hflB
  obtain ⟨P, hP, hPt⟩ := hRes { K₀ with Δ := Δc } ρc φ _ _ arm' sB sa ra hSB hflB' hxa
  have hA_true : (Value.tyS K₀.dm ({ K₀ with Δ := Δa } : RunCtx).M K₀.Γ ρa A).m = TyM.prop True := by
    have h := haga A rfl
    unfold StrAgree at h
    rw [h, hP]
    exact congrArg TyM.prop (propext ⟨fun _ => trivial, fun _ => hPt⟩)
  -- the induction hypothesis's assignment extends the entry's
  have hagree_a : ∀ σ, σ < st.absTy.size → ρa σ = ρ σ ∧ Δa σ = Δ σ := fun σ hσ => by
    obtain ⟨e1, e2⟩ := hea.agree σ (Nat.lt_of_lt_of_le hσ hszB)
    exact ⟨e1.trans (hagreec σ hσ).1, e2.trans (hagreec σ hσ).2⟩
  -- the end: `Pre` and the relation after the erased restore, and `Pre` where the comparison runs
  obtain ⟨hpE, hrE, hpre1⟩ := hend ρa Δa hagree_a hpa
  -- the match's type is the GIVEN type, which the arm's type converts to (N3): one rule, one constructor as several
  have hB_true : (Value.tyS K₀.dm ({ K₀ with Δ := Δa } : RunCtx).M K₀.Γ ρa E).m = TyM.prop True :=
    (hConv m' A E st₁ st₂ b₁ { K₀ with Δ := Δa } ρa hconv hpre1).symm.trans hA_true
  have hExt : Ext { K₀ with Δ := Δ } ρ π st st' ρa Δa π := ⟨habs, hlab, hagree_a, fun _ _ => rfl⟩
  refine ⟨⟨ρa, Δa, π, (.proof, .plain (TyM.prop True)), s, hExt,
    runT_matchInd_proofErased _ _ p ty arms hfl2 hTok htag hns, rfl, ?_, rfl, hpE, hrE,
    laterOk_of_not_call (fun _ _ _ e => by cases e), goal_kept hp hExt hgoal⟩, hK⟩
  intro T e
  cases e
  exact hB_true

end Ochr.Meaning.Steps.Form.Erased

/-! ## `ProofMatchRunG`'s checker clauses, attacked (the match's exit at the attack programs of `PMPre`) -/

namespace Ochr.Meaning.Steps.ProofMatchArmG

open Ochr

/-- Every recorded exit of `nm`'s check: the value and type in flight, and the state. -/
def exitsOf (nm : String) : List (Option (Value × Option Value) × MState) :=
  let r := Ochr.Test.runWith (some Prelude) "PMPre" PMPre { recordStates := true } (located := true)
  match r.rows.find? (·.name == nm) with
  | some row => row.trace.toList.filterMap fun e => match e with
      | .state _ true fl st => some (fl, st)
      | _ => none
  | none => []

/-- The match's exits: `⋆` with a type, at the body's entry frame (before the `let` binds the result), with the type. -/
def matchExits (nm : String) (np : Nat) : List (Value × MState) :=
  (exitsOf nm).filterMap fun (fl, st) => match fl with
    | some (.proof, some B) => if st.env.size == 2 && st.env[1]!.binds.size == np + 1 then some (B, st) else none
    | _ => none

/-- At the match's exit: the environment and the goal are the entry's (the erased restore), the counter aligned. -/
def matchExitOk (nm : String) (np : Nat) : Bool :=
  match entryP nm np with
  | none => false
  | some st0 => !(matchExits nm np).isEmpty && (matchExits nm np).all fun (_, st) =>
      bindsEq st.env[1]!.binds.toList st0.env[1]!.binds.toList && st.env[1]!.temps == st0.env[1]!.temps &&
      st.goal == st0.goal && st.refs == st0.refs && st.absTy.size == st.nextAbs && st0.absTy.size ≤ st.absTy.size

-- D157 (main, merged by lead60): the five bodies carry an annotation, and an annotated match is run by the ascription
-- itself (`evalMatchInd … (some A')`, not through `eval`), so the match's own exit is no longer a recorded state (the guard
-- `matchExitOk` at the body's frame, kept above, held on the pre-D157 checker). What is recorded: each arm leaves `⋆` at
-- the type it is compared with, the annotation: `P` (`σ0`) at `OrL`, the equation at `EqL`, `⊤` at the one-constructor `ExL`
#guard (exitsOf "OrL").any (·.1 == some (.proof, some (.abs 0)))
#guard (exitsOf "EqL").any (·.1 == some (.proof, some (.tEq .tNat (.abs 0) .zero)))
#guard (exitsOf "ExL").any (·.1 == some (.proof, some (.tInd "True" [])))

end Ochr.Meaning.Steps.ProofMatchArmG
