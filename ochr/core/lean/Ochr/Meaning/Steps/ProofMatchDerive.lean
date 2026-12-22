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
  rw [runT]
  simp only [SM.erasedIf, hfl2, if_true]
  rw [SM.guarded_of hT, htag]
  simp only [bind, Option.bind, Bool.true_eq_false, false_and, and_false, Sem.isProof, ↓reduceIte]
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

/-- A `pushBindE` keeps the environment's values and adds the pushed one (lead131). -/
theorem mem_values_pushBindE_of {env : Env} (h : Hint) (ty : Option Value) (v : Value) (pf : Bool) (d : DeclInfo)
    (hne : 0 < env.size) {w : Value} (hw : w ∈ Env.values env ∨ w = v) :
    w ∈ Env.values (Env.pushBindE env h ty v pf d) := by
  obtain ⟨fr, hfr⟩ : ∃ fr, env[env.size - 1]? = some fr := ⟨_, Array.getElem?_eq_getElem (by omega)⟩
  obtain ⟨A, B, h1, h2⟩ := allPos_pushBindE env h ty v pf d fr hfr hne
  have hn := new_not_mem_pushBindE env h ty v pf d fr h2
  simp only [Env.values, List.mem_map] at hw ⊢
  rcases hw with ⟨q, hq, rfl⟩ | hwv
  · rw [h1] at hq
    refine ⟨q, ?_, valAt_pushBindE_ne env h ty v pf d fr hfr q (fun e => hn (e ▸ hq))⟩
    rw [h2]
    rcases List.mem_append.1 hq with hq | hq
    · exact List.mem_append_left _ hq
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hq)
  · rw [hwv]
    exact ⟨Pos.bind (env.size - 1) fr.binds.size, by rw [h2]; simp, valAt_pushBindE_new env h ty v pf d fr hfr⟩

/-- **The arm's locals are among the pushed environment's values** (lead131), the environment's own kept. -/
theorem mem_values_pushArmE : ∀ (ls : List ArmLocal) {env : Env}, 0 < env.size → ∀ {w : Value},
    (w ∈ Env.values env ∨ ∃ l ∈ ls, l.val = w) → w ∈ Env.values (pushArmE env ls)
  | [], _, _, _, hw => by
    rcases hw with hw | ⟨_, hl, _⟩
    · exact hw
    · cases hl
  | l :: ls, env, hne, w, hw => by
    have hne' : 0 < (Env.pushBindE env l.hint (some l.ty) l.val l.proof l.decl).size := by
      simp only [Env.pushBindE, Array.size_modify]; exact hne
    show w ∈ Env.values (pushArmE (Env.pushBindE env l.hint (some l.ty) l.val l.proof l.decl) ls)
    refine mem_values_pushArmE ls hne' ?_
    rcases hw with hw | ⟨l', hl', rfl⟩
    · exact .inl (mem_values_pushBindE_of _ _ _ _ _ hne (.inl hw))
    · rcases List.mem_cons.1 hl' with rfl | hl'
      · exact .inl (mem_values_pushBindE_of _ _ _ _ _ hne (.inr rfl))
      · exact .inr ⟨l', hl', rfl⟩

/-- **The arm's locals pushed are sound** (lead127's `ArmLocalVokG`, `OPEN.md` row 270; PROVED by lead131, and the
named fact deleted): an establishment of `Rel.vok` at the push of a proof match's locals. A local is `⋆` (sound by
`VOk`'s clause) or an unknown `σ` at its own type; the pushed state references `σ` (it is a binding's content:
`mem_values_pushArmE`) and types it, and meets `Pre`, so `Asg` makes it sound (`Asg.vok_abs`). TAKES `0 < st.env.size`,
which the named fact lacked: at an empty environment `pushArmE` pushes nothing (`Array.modify` out of range), the
unknown need not be referenced, and `Pre` constrains `ρ` and `Δ` only at referenced unknowns, so the fact was not
provable from its premises there; its one use (`proofMatchCore`) holds it (`rel_pushArm`'s premise). -/
theorem armLocalVok (K : RunCtx) (ρ : Assignment) (st stB : MState) (ls : List ArmLocal) (hne : 0 < st.env.size)
    (hty : ∀ l ∈ ls, ∀ σ, l.val = .abs σ → st.absTy[σ]? = some l.ty)
    (hk : Kern { st with env := pushArmE st.env ls } stB) (hp : Pre K ρ stB) :
    ∀ l ∈ ls, l.Ok → ∀ ψ, Strict.VOk K ρ ψ false l.val := by
  intro l hl hok ψ
  rcases hok with e | ⟨σ, e⟩
  · rw [e]; simp [Strict.VOk]
  · rw [e]
    have hT : stB.norm.absTy[σ]? = some l.ty := by
      show stB.absTy[σ]? = some l.ty
      rw [← (show st.absTy = stB.absTy from hk.absTy)]; exact hty l hl σ e
    have hR : stB.norm.Refd σ := by
      refine .val (.abs σ) ?_ (by simp [Value.hasAbs, Value.anyAtom, BEq.beq, Value.beq])
      show _ ∈ Env.values stB.env.erase
      rw [← (show (pushArmE st.env ls).erase = stB.env.erase from hk.env), values_erase]
      exact mem_values_pushArmE ls hne (.inr ⟨l, hl, e⟩)
    exact Asg.vok_abs hp.asg hR hT ψ false

/-- **`Pre` and `Rel` at a state carry over to every assignment and `Δ` agreeing below its counter** (MIXED; STATED, not
proved; READ TRUE; lead61, docs/31 D348). CHECKER: every unknown a state references lies below its counter (`Inv`'s WF6
naming half). MODEL: what `Pre` and `Rel` read of the assignment and of `Δ` is the meaning of the state's values and
types and the referenced unknowns' entries, which agree (`meanV_congrA`, `runT_congrA`). (`RecTie`'s counterpart is
PROVED: `RecTie.move`.) Used where an arm's witness extends the entry's assignment above the entry counter. -/
def AgreeBelowG : Prop :=
  ∀ (K : RunCtx) (ρ ρ' : Assignment) (Δ' : Nat → TyS) (φ : Future) (π : Nat → Nat) (st : MState) (s : SState),
    (∀ σ, σ < st.absTy.size → ρ' σ = ρ σ ∧ Δ' σ = K.Δ σ) → Pre K ρ st → Rel K ρ φ π st s →
    Pre { K with Δ := Δ' } ρ' st ∧ Rel { K with Δ := Δ' } ρ' φ π st s

/-- **The arms of a match on a proof of a non-subsingleton at a GIVEN type `E`, as the checker's typed run of
`evalMatchByType` checks them** (the route-independent part of the run's inversion; lead61, docs/31 D348: shared by the
route through `eval`, `ProofMatchRunG`, and the ascription's direct call, `AscribeProofMatchRunG`). `sA` is the reference
state after the scrutinee's tag; `EndP` is what the ROUTE concludes at its end (after its erased restore) at an
assignment where `Pre` held at an arm body's end. `scrutType` (`d`, `ps`), `ctorArms`, and per constructor `c`
(`armAt`): the arm's start (its world's base after the earlier arms, or the access state at one constructor),
`bindDataFields` to `t`, `eval … t` AT `E` to the arm's type `A`, the arm's body read as a proof in its locals' scope,
its embedded values, unknowns and holes the written arm's; `conv A E` succeeds. ALL THREE `Pre`/`Rel` CLAUSES ARE
RELATIVE (the orchestrator's RULING-61-T2A): at the arm's START where `Pre`, `Rel`, `RecTie` held at the entry; at the
comparison and at the END where `Pre` held at the arm body's end. -/
def ProofMatchArmsAt (K₀ : RunCtx) (φ : Future) (Δ : Nat → TyS) (ρ : Assignment) (n : Nat) (p : Place)
    (arms : List (Hint × Term)) (st : MState) (s sA : SState) (π : Nat → Nat) (E : Value)
    (EndP : Assignment → (Nat → TyS) → Prop) : Prop :=
  Strict.SGood K₀.dm K₀.Γ φ sA ∧ sA.env ≠ [] ∧ ∃ (d : IndDecl) (ps : List Value) (r : Rec), (d.sort == 0) = true ∧
    (Value.tyS K₀.dm ({ K₀ with Δ := Δ } : RunCtx).M K₀.Γ ρ (.tInd d.name ps)).m = K₀.dm.tyR d r ∧
    Sem.proof ∈ₛ[K₀.dm.read] K₀.dm.tyR d r ∧
    ∀ c : Fin d.ctors.length, ∃ (x : Hint) (a : Term) (m : Nat) (stc₀ stc stc' : MState) (b b' : Nat) (t : Term)
        (va A : Value),
      arms[c.val]? = some (x, a) ∧ m < n ∧
      Runs (Ochr.bindDataFields m p d ps c.val a) stc₀ b t stc ∧
      Runs (Ochr.eval m true t none (some E)) stc b' (va, some A) stc' ∧
      ModeR stc ∧ stc.tailNext = false ∧ 0 < stc.env.size ∧ DecTab K₀.D stc' ∧ StClean stc ∧
      st.absTy.size ≤ stc₀.absTy.size ∧ stc₀.absTy.size ≤ stc.absTy.size ∧
      -- the START, relative to the entry (RESTATED by lead61: it was asked at EVERY assignment agreeing below the entry)
      (∀ (ρ' : Assignment) (Δ' : Nat → TyS), (∀ σ, σ < st.absTy.size → ρ' σ = ρ σ ∧ Δ' σ = Δ σ) →
        Pre { K₀ with Δ := Δ' } ρ' st → Rel { K₀ with Δ := Δ' } ρ' φ π st s → RecTie { K₀ with Δ := Δ' } ρ' st →
        Pre { K₀ with Δ := Δ' } ρ' stc₀ ∧ Pre { K₀ with Δ := Δ' } ρ' stc ∧
        Rel { K₀ with Δ := Δ' } ρ' φ π stc sA ∧ RecTie { K₀ with Δ := Δ' } ρ' stc) ∧
      -- CHECKER (lead76, docs/31 D391): the OLD entries of the table of unknowns' types at the arm's start are the
      -- entry's (the access and `scrutType` only read or restore, an earlier arm's world is left by `exitWorld`, which
      -- puts them back, `bindDataFields` only pushes fresh unknowns); typedness there follows (`EmbTyped.of_oldSame`)
      (∀ σ, σ < st.absTy.size → stc.absTy[σ]? = st.absTy[σ]?) ∧
      -- the comparison `conv A E` runs at the arm's exit `st₁` (RESTATED by lead61, docs/31 D347: it was asked at EVERY
      -- assignment agreeing below the entry, FALSE where the arm leaves an η record, `MP`, `Steps/ProofMatchAccept.lean`)
      ∃ (m' : Nat) (st₁ st₂ : MState) (b₁ : Nat), Runs (Ochr.conv m' A E) st₁ b₁ true st₂ ∧
      -- RESTATED (lead165, the orchestrator's ruling (M), 23 December; lead164's attack): the clauses are asked at THE
      -- split `bindDataFields` makes, the one whose body is the written arm with its free places rewritten
      -- (`arm.mapFreePlace … 0`, Machine.lean): they quantified over EVERY split of `t`, the empty one included
      -- (`armLets [] t = t`), where the whole let chain holds the fresh unknowns and the locals' types, and the
      -- unknowns', values' and head-only clauses are false. At the pinned split every clause reads only the renamed
      -- arm, which `mapFreePlace` leaves with the written arm's values, constants and unknowns (it rewrites places only).
      ∀ (ls : List ArmLocal) (arm' : Term), t = armLets ls arm' →
        (∃ f : Nat → Place → Place, arm' = a.mapFreePlace f 0) →
        (∀ P, a.valsOk P → arm'.valsOk P) ∧
        (∀ σ, arm'.anyAtom (· == .abs σ) = true → a.anyAtom (· == .abs σ) = true) ∧
        (a.hasHolePrim = false → arm'.hasHolePrim = false) ∧
        -- lead163: the entry condition's syntax (`Term.CurHeadOnly`) is the written arm's too (`bindDataFields` rewrites
        -- free places only, `mapFreePlace`: a call's head, a global, an embedded value unchanged)
        (∀ nm, a.headOnlyN nm = true → arm'.headOnlyN nm = true) ∧
        ∀ (stB stB' : MState) (mB bB : Nat) (vB AB : Value), Kern { stc with env := pushArmE stc.env ls } stB →
          Runs (Ochr.eval mB true arm' none (some E)) stB bB (vB, some AB) stB' →
          (K₀.D.flags (DecideScope.topReadings stB) arm').2 = true ∧
          ∀ (ρ' : Assignment) (Δ' : Nat → TyS), (∀ σ, σ < st.absTy.size → ρ' σ = ρ σ ∧ Δ' σ = Δ σ) →
            Pre { K₀ with Δ := Δ' } ρ' (stB'.withTempT vB (some AB)) →
            EndP ρ' Δ' ∧ Pre { K₀ with Δ := Δ' } ρ' st₁

/-- **The run of a match on a proof of a non-subsingleton through `eval`, inverted, against the reference's tag** (MIXED;
STATED, not proved; RESTATED by lead60 at main's D157, docs/31 D344; its arms factored out by lead61, D348:
`ProofMatchArmsAt`). The run's BOOKKEEPING, every clause either about the checker alone or a transfer of `Pre`/`Rel`.
CHECKER: `evalAt`'s erased path (`inStatement`, `env := before`, `restoreKeep`), `evalMatchInd` to `evalMatchByType` (a
direct scrutinee; `[Proj]` names a projected one first), the access. UNTYPED (`!typed && !large`): `⋆` with NO type, the
match not run: `Pre` and `Rel` at the entry's assignment after the erased restore. TYPED: the given type is some `E`
(else "annotate …"), the result `⋆` at `E`, the arms as `ProofMatchArmsAt` says, the END after the erased restore. MIXED:
the reference's tag of the scrutinee is `•` after a strict access (`TagOk`).
RESTATED (lead108; found FALSE on 15 December, sweep row K01 at `EtaClass.EtaA`, `EtaAU`): the scrutinee's type is a
PROPOSITION, its declaration's sort `0` (`byTypeMatch`'s test, the checker's dispatch to `evalMatchByType`). Without it the
premises (`subsingleton` false, the match erased) admitted an erased match on a DATA scrutinee whose arms are proofs,
which the checker runs as a block and whose typed run returns the block's computed type, not the given one. -/
def ProofMatchRunG (K₀ : RunCtx) (φ : Future) : Prop :=
  ∀ (Δ : Nat → TyS) (ρ : Assignment) (n : Nat) (p : Place) (ty : String) (arms : List (Hint × Term))
    (st st' : MState) (typed : Bool) (hint given : Option Value) (v : Value) (T? : Option Value) (s : SState)
    (π : Nat → Nat) (bh : Nat),
    K₀.D.subsingleton ty = false → (K₀.Γ.find? (·.name == ty)).any (·.sort == 0) = true →
    (K₀.D.flags (scopeOf s) (.matchInd p ty arms)).2 = true →
    ModeR st → (typed = true → st.tailNext = false) → 0 < st.env.size →
    Pre { K₀ with Δ := Δ } ρ st → RecTie { K₀ with Δ := Δ } ρ st → Rel { K₀ with Δ := Δ } ρ φ π st s →
    Strict.SGood K₀.dm K₀.Γ φ s → StClean st → OptTyClean st.absTy.size given → DecTab K₀.D st' →
    Runs (Ochr.eval n typed (.matchInd p ty arms) hint given) st bh (v, T?) st' →
    v = .proof ∧ Kept st st' ∧ st'.goal = st.goal ∧ st.absTy.size ≤ st'.absTy.size ∧ st.nextLoan ≤ st'.nextLoan ∧
    TagOk { K₀ with Δ := Δ } φ p s ∧
    ∃ sA : SState, tagOf { K₀ with Δ := Δ } φ p indTag s = some (.proof, sA) ∧
    (typed = false → T? = none ∧ Pre { K₀ with Δ := Δ } ρ (st'.withTempT .proof none) ∧
      Rel { K₀ with Δ := Δ } ρ φ π (st'.withTempT .proof none) s) ∧
    (typed = true → ∃ E : Value, given = some E ∧ T? = some E ∧
      ProofMatchArmsAt K₀ φ Δ ρ n p arms st s sA π E fun ρ' Δ' =>
        Pre { K₀ with Δ := Δ' } ρ' (st'.withTempT .proof (some E)) ∧
        Rel { K₀ with Δ := Δ' } ρ' φ π (st'.withTempT .proof (some E)) s) ∧
    -- the twelfth change (lead89, per-fact: the scrutinee's access may refine; the arms' checks run on copies): the
    -- clause at every extension the exit's `Pre` accepts (the untyped run's own, the typed run's witness)
    (∀ (ρ' : Assignment) (Δ' : Nat → TyS) (T : Option Value), Ext { K₀ with Δ := Δ } ρ π st st' ρ' Δ' π →
      Pre { K₀ with Δ := Δ' } ρ' (st'.withTempT .proof T) → TempsMean { K₀ with Δ := Δ } ρ φ π st st' ρ' Δ' π)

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

/-- **THE CONTENT of a match on a proof of a non-subsingleton at a GIVEN type, at the shared callee** (lead61, docs/31 D348;
the orchestrator's RULING-61-T2A: both routes to the rule, `eval (.matchInd …)` and the ascription's direct
`evalMatchInd … (some A')`, are corollaries). DERIVED: from the arms as the typed run checks them (`ProofMatchArmsAt`,
with the route's end `EndP`), the induction hypothesis ONCE at a witness's arm as written after its prefix, at `E`; the
arm's type TRUE there, `E` TRUE by N3; and the route's end at that assignment. Assumes, beside the arms' inversion, 7
facts: `ArmFieldTyG`, `ArmPrefixInvG`, `ArmPushPreG`, `ArmConvG`, `ErasedResTrueG`, `ValsCongrA`, `AgreeBelowG`. -/
theorem proofMatchCore {K₀ : RunCtx} {φ : Future} (hFT : ArmFieldTyG) (hPfx : ArmPrefixInvG) (hPush : ArmPushPreG)
    (hConv : ArmConvG) (hRes : ErasedResTrueG) (hVC : ValsCongrA) (hAB : AgreeBelowG)
    {n : Nat} (ih : IH K₀ φ n) (huc : K₀.uc = none) {Δ : Nat → TyS} {ρ : Assignment} {p : Place} {ty : String}
    {arms : List (Hint × Term)} {st : MState} {s sA : SState} {π : Nat → Nat} {E : Value}
    {EndP : Assignment → (Nat → TyS) → Prop}
    (hp : Pre { K₀ with Δ := Δ } ρ st) (hrt : RecTie { K₀ with Δ := Δ } ρ st)
    (hr : Rel { K₀ with Δ := Δ } ρ φ π st s)
    (hv : (Term.matchInd p ty arms).valsOk (Strict.ValsE { K₀ with Δ := Δ } ρ φ))
    (hab : (Term.matchInd p ty arms).absBelow st.absTy.size) (hvc : (Term.matchInd p ty arms).valsOk (EmbOk K₀.Γ))
    (het : (Term.matchInd p ty arms).EmbTyped { K₀ with Δ := Δ } ρ st)
    (hcho : (Term.matchInd p ty arms).CurHeadOnly { K₀ with Δ := Δ })
    (hnh : (Term.matchInd p ty arms).hasHolePrim = false) (hgc : OptTyClean st.absTy.size (some E))
    (hA : ProofMatchArmsAt K₀ φ Δ ρ n p arms st s sA π E EndP) :
    ∃ (ρa : Assignment) (Δa : Nat → TyS), (∀ σ, σ < st.absTy.size → ρa σ = ρ σ ∧ Δa σ = Δ σ) ∧
      (Value.tyS K₀.dm ({ K₀ with Δ := Δa } : RunCtx).M K₀.Γ ρa E).m = TyM.prop True ∧ EndP ρa Δa := by
  obtain ⟨hSA, hsAne, d, ps, r, hsort, hscrTy, htrue, harms⟩ := hA
  -- the witness: a constructor and its fields
  obtain ⟨c, fs, -, hfits⟩ := proof_witness K₀.dm d r hsort htrue
  obtain ⟨x, a, m, stc₀, stc, stc', b, b', t, va, A, hget, hmn, hbind, hevt, hmc, htnc, hnec, hDc, hclc, hsz0, hsz1,
    hstart, hetc, m', st₁, st₂, b₁, hconv, harm'⟩ := harms c
  -- the entry's `Pre`, `Rel`, `RecTie` at an assignment and `Δ` agreeing below its counter
  have hentry : ∀ (ρ' : Assignment) (Δ' : Nat → TyS), (∀ σ, σ < st.absTy.size → ρ' σ = ρ σ ∧ Δ' σ = Δ σ) →
      Pre { K₀ with Δ := Δ' } ρ' st ∧ Rel { K₀ with Δ := Δ' } ρ' φ π st s ∧ RecTie { K₀ with Δ := Δ' } ρ' st :=
    fun ρ' Δ' hag => by
      obtain ⟨h1, h2⟩ := hAB { K₀ with Δ := Δ } ρ ρ' Δ' φ π st s hag hp hr
      exact ⟨h1, h2, hrt.move (Δ' := Δ') rfl (Nat.le_refl _) fun σ hσ => (hag σ hσ).1⟩
  have hstart' : ∀ (ρ' : Assignment) (Δ' : Nat → TyS), (∀ σ, σ < st.absTy.size → ρ' σ = ρ σ ∧ Δ' σ = Δ σ) →
      Pre { K₀ with Δ := Δ' } ρ' stc₀ ∧ Pre { K₀ with Δ := Δ' } ρ' stc ∧
      Rel { K₀ with Δ := Δ' } ρ' φ π stc sA ∧ RecTie { K₀ with Δ := Δ' } ρ' stc := fun ρ' Δ' hag =>
    let ⟨h1, h2, h3⟩ := hentry ρ' Δ' hag
    hstart ρ' Δ' hag h1 h2 h3
  -- the locals `bindDataFields` made, and their types' meanings
  have hp0 := (hstart' ρ Δ (fun _ _ => ⟨rfl, rfl⟩)).1
  obtain ⟨ls, arm', is, rfl, hren, hlen, hok, hdist, hfresh, hloc⟩ :=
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
  have hpc := (hstart' ρc Δ hagree0).2.1
  have hmem0 := localsMem_of_witness (K := { K₀ with Δ := Δ }) (ρ := ρc) hfits ls (hloc' Δ) hok
  obtain ⟨Δc, hΔc, hpB, hclB⟩ := hPush { K₀ with Δ := Δ } ρc stc stB ls hpc hclc hok
    (fun l hl σ e => (hfresh l hl σ e).2) hmem0 hkB
  have hagreec : ∀ σ, σ < st.absTy.size → ρc σ = ρ σ ∧ Δc σ = Δ σ := fun σ hσ =>
    ⟨hρc_below σ (Nat.lt_of_lt_of_le hσ hsz0), hΔc σ (Nat.lt_of_lt_of_le hσ (Nat.le_trans hsz0 hsz1))⟩
  obtain ⟨-, -, hrelc, hrtc⟩ := hstart' ρc Δc hagreec
  -- the pushed reference state: related and good, from the witness
  let sB := pushArmS sA (ls.map (refLocal { K₀ with Δ := Δc } ρc))
  have hrelB : Rel { K₀ with Δ := Δc } ρc φ π stB sB :=
    Rel.of_kern hkB (rel_pushArm ls hrelc hnec hok
      (fun l hl ψ => armLocalVok { K₀ with Δ := Δc } ρc stc stB ls hnec (fun l hl σ e => (hfresh l hl σ e).2) hkB hpB l hl (hok l hl) ψ))
  have hmemc := localsMem_of_witness (K := { K₀ with Δ := Δc }) (ρ := ρc) hfits ls (hloc' Δc) hok
  have hSB : Strict.SGood K₀.dm K₀.Γ φ sB :=
    sgood_pushArm (K := { K₀ with Δ := Δc }) (ρ := ρc) ls hSA hsAne (fun l hl => .inl (hmemc l hl))
  -- the arm as written: its values, unknowns, holes; the table reads its body as a proof
  have hvA : Term.valsOkArms (Strict.ValsE { K₀ with Δ := Δ } ρ φ) arms := by simpa [Term.valsOk] using hv
  have hva : a.valsOk (Strict.ValsE { K₀ with Δ := Δ } ρ φ) := arms_get_valsOk hget hvA
  have haba : a.absBelow st.absTy.size := fun σ hσ => hab σ (by simp only [Term.anyAtom]; exact arms_get_anyAtom hget hσ)
  obtain ⟨hvt, hat, hht, hho, hbody⟩ := harm' ls arm' rfl hren
  have hagreeA : ∀ σ, arm'.anyAtom (· == .abs σ) = true → AgreeA { K₀ with Δ := Δ } Δc ρ ρc σ := fun σ hσ =>
    have h := hagreec σ (haba σ (hat σ hσ))
    ⟨h.1.symm, h.2.symm⟩
  have hvarm : arm'.valsOk (Strict.ValsE { K₀ with Δ := Δc } ρc φ) := hVC { K₀ with Δ := Δ } Δc ρ ρc φ arm' hagreeA (hvt _ hva)
  have hszB : st.absTy.size ≤ stB.absTy.size := by
    rw [← hkB.absTy]; exact Nat.le_trans hsz0 hsz1
  have habB : arm'.absBelow stB.absTy.size := fun σ hσ => Nat.lt_of_lt_of_le (haba σ (hat σ hσ)) hszB
  have hneB : 0 < stB.env.size := by
    rw [← Env.erase_size, ← hkB.env, Env.erase_size]; show 0 < (pushArmE stc.env ls).size
    rw [pushArmE_size]; exact hnec
  have hrtB : RecTie { K₀ with Δ := Δc } ρc stB :=
    (hrtc.move (Δ' := Δc) (st' := { stc with env := pushArmE stc.env ls }) rfl (Nat.le_refl _) (fun _ _ => rfl)).of_kern hkB
  have hecB : EvalClean K₀.Γ stB arm' none :=
    ⟨hclB, hvt _ (arms_get_valsOk hget (by simpa [Term.valsOk] using hvc)), HintClean.none _⟩
  have hnhB : arm'.hasHolePrim = false := hht (arms_get_hole hget (by simpa [Term.hasHolePrim] using hnh))
  -- the arm's embedded unknowns are typed at the pushed state (lead76): the old entries are the entry's at the arm's
  -- start (the run's inversion), and the push changes only the environment
  have hetc' : (Term.matchInd p ty arms).EmbTyped { K₀ with Δ := Δ } ρc stc :=
    Term.EmbTyped.of_oldSame (K := { K₀ with Δ := Δ }) (Δ' := Δ) hetc
      (fun σ hσ => ⟨hρc_below σ (Nat.lt_of_lt_of_le hσ hsz0), rfl⟩) het
  have hetArm : arm'.EmbTyped { K₀ with Δ := Δc } ρc stB :=
    Term.EmbTyped.of_oldSame (K := { K₀ with Δ := Δ }) (Δ' := Δc) (fun σ _ => by rw [← hkB.absTy])
      (fun σ hσ => ⟨rfl, hΔc σ hσ⟩)
      (hetc'.sub (fun σ hσ => by simp only [Term.anyAtom]; exact arms_get_anyAtom hget (hat σ hσ)))
  -- THE INDUCTION HYPOTHESIS at the witness's arm, as written, after its prefix
  obtain ⟨hO, -⟩ := (ih mB (Nat.lt_trans hmB hmn) Δc ρc).1 K₀.uc arm' stB stB' true none vB (some A) sB π (UcEntry.of_none huc) hmB'
    (fun _ => htnB) hneB htdB hpB hrtB hrelB hSB hvarm habB
    hetArm (hcho.of_imp (fun _ h => hho _ (Ochr.Term.arms_get_headOnlyN hget (by simpa [Ochr.Term.headOnlyN] using h))))
    (hintBelow_none _) hecB hnhB (fun e => by cases e) hDB (some E) (hgc.mono hszB) bB hrunB
  obtain ⟨ρa, Δa, πa, ra, sa, hea, hxa, -, haga, -, hpa, -, -, -⟩ := hO
  -- the arm's type is TRUE at the induction hypothesis's assignment
  obtain ⟨hflB, hend⟩ := hbody stB stB' mB bB vB A hkB hrunB
  have hflB' : ((({ K₀ with Δ := Δc } : RunCtx)).D.flags (scopeOf sB) arm').2 = true := by
    rw [scopeOf_rel hrelB]; exact hflB
  obtain ⟨P, hP, hPt⟩ := hRes { K₀ with Δ := Δc } ρc φ _ _ arm' sB sa ra hSB hflB' hxa
  have hA_true : (Value.tyS K₀.dm ({ K₀ with Δ := Δa } : RunCtx).M K₀.Γ ρa A).m = TyM.prop True := by
    have h := haga A rfl (.inl huc)
    unfold StrAgree at h
    rw [h, hP]
    exact congrArg TyM.prop (propext ⟨fun _ => trivial, fun _ => hPt⟩)
  -- the induction hypothesis's assignment extends the entry's
  have hagree_a : ∀ σ, σ < st.absTy.size → ρa σ = ρ σ ∧ Δa σ = Δ σ := fun σ hσ => by
    obtain ⟨e1, e2⟩ := hea.agree σ (Nat.lt_of_lt_of_le hσ hszB)
    exact ⟨e1.trans (hagreec σ hσ).1, e2.trans (hagreec σ hσ).2⟩
  -- the route's end, and `Pre` where the comparison runs
  obtain ⟨hEnd, hpre1⟩ := hend ρa Δa hagree_a hpa
  -- the match's type is the GIVEN type, which the arm's type converts to (N3): one rule, one constructor as several
  have hB_true : (Value.tyS K₀.dm ({ K₀ with Δ := Δa } : RunCtx).M K₀.Γ ρa E).m = TyM.prop True :=
    (hConv m' A E st₁ st₂ b₁ { K₀ with Δ := Δa } ρa hconv hpre1).symm.trans hA_true
  exact ⟨ρa, Δa, hagree_a, hB_true, hEnd⟩

/-- **The step for a match on a proof of a non-subsingleton through `eval`, at the GIVEN type, DERIVED** (docs/31 D340,
restated at main's D157 by lead60, D344; re-pointed at the shared callee's content `proofMatchCore` by lead61, D348;
D320's row "a match on a proof, several constructors or a data field"), over EVERY run. UNTYPED: `⋆` with no type, the
reference's `•` at `prop True` at the same state, the entry's assignment (no extension). TYPED: `proofMatchCore`.
ASSUMES 8 facts: `ProofMatchRunG` (MIXED, the run's bookkeeping, stated), `ArmFieldTyG` (MIXED, stated), `ArmPrefixInvG`
(CHECKER, stated, guarded), `ArmPushPreG` (MIXED, stated), `ArmConvG` (MIXED, N3; read true without code, open at code),
`ErasedResTrueG` (MODEL, read true), `ValsCongrA` (MODEL, named before), `AgreeBelowG` (MIXED, read true). -/
theorem proofMatchStepG_of {K₀ : RunCtx} {φ : Future} (hRun : ProofMatchRunG K₀ φ) (hFT : ArmFieldTyG)
    (hPfx : ArmPrefixInvG) (hPush : ArmPushPreG) (hConv : ArmConvG) (hRes : ErasedResTrueG) (hVC : ValsCongrA)
    (hAB : AgreeBelowG) : ProofMatchStepG K₀ φ := by
  intro n ih Δ ρ p ty arms hns hprop st st' typed hint v T? s π hue hQ hm htl hne htd hp hrt hr hS hv hab het hcho hhb hec hnh _ hD
    given hgc bh hrun
  obtain ⟨hfl2, -⟩ := hQ
  obtain ⟨hvp, hK, hgoal, habs, hlab, hTok, sA, htag, hU, hT, hTM⟩ :=
    hRun Δ ρ n p ty arms st st' typed hint given v T? s π bh hns hprop hfl2 hm htl hne hp hrt hr hS hec.clean hgc hD hrun
  subst hvp
  cases typed with
  | false =>
  -- UNTYPED: the match is not run; `⋆` with no type, at the entry's assignment (no extension at all)
  obtain ⟨rfl, hpE, hrE⟩ := hU rfl
  have hExt0 : Ext { K₀ with Δ := Δ } ρ π st st' ρ Δ π := ⟨habs, hlab, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
  exact ⟨⟨ρ, Δ, π, (.proof, .plain (TyM.prop True)), s, hExt0,
    runT_matchInd_proofErased _ _ p ty arms hfl2 hTok htag hns, by rw [meanV], (fun T h _ => by cases h), rfl, hpE, hrE,
    laterOk_of_not_call (fun _ _ _ e => by cases e), goal_kept hp hExt0 hgoal,
    -- the twelfth change: the run's clause at its extension (`ProofMatchRunG`, per-fact)
    hTM ρ Δ _ hExt0 hpE⟩, hK, Value.KindOf.of_notBorrow fun _ _ e => by cases e⟩
  | true =>
  -- TYPED: at the given type `E`, the shared callee's content
  obtain ⟨E, rfl, rfl, hA⟩ := hT rfl
  obtain ⟨ρa, Δa, hagree_a, hB_true, hpE, hrE⟩ :=
    proofMatchCore hFT hPfx hPush hConv hRes hVC hAB ih hue.none_of_typed hp hrt hr hv hab hec.vals het hcho hnh hgc hA
  have hExt : Ext { K₀ with Δ := Δ } ρ π st st' ρa Δa π := ⟨habs, hlab, hagree_a, fun _ _ => rfl⟩
  refine ⟨⟨ρa, Δa, π, (.proof, .plain (TyM.prop True)), s, hExt,
    runT_matchInd_proofErased _ _ p ty arms hfl2 hTok htag hns, by rw [meanV], ?_, rfl, hpE, hrE,
    laterOk_of_not_call (fun _ _ _ e => by cases e), goal_kept hp hExt hgoal,
    -- the twelfth change: the run's clause at its extension (`ProofMatchRunG`, per-fact)
    hTM ρa Δa _ hExt hpE⟩, hK, Value.KindOf.of_notBorrow fun _ _ e => by cases e⟩
  intro T e _
  cases e
  exact hB_true

/-! ## The ascription's route: an annotated match on a proof (lead61, docs/31 D348)

The surface makes `let r : E = match h {…}` an ascription of the match, and the checker's `.ascribe` runs the match
DIRECTLY (`evalMatchInd fuel' true p ty arms (some A')`), not through `eval`: its step is the ascription's. The
reference's erased ascription runs the annotation on a copy and the match at it, and keeps the result only if `•` is a
member of the annotation's meaning (`SM.strictS`): the annotation must be TRUE at the entry's assignment. -/


/-- **The reference's run of an ascription of a match on a proof of a non-subsingleton, both read as proofs** (MODEL;
PROVED): the annotation's run on a copy gives `TA`; the match gives `•` (D229); `•` is a member of `TA` where `TA` is
the TRUE proposition; the erased wrapper returns `•` at `prop True` at the state it started from. -/
theorem runT_ascribe_proofMatch {K : RunCtx} {ρ : Assignment} {φ : Future} (tl : Bool) (hint : TyS) (p : Place)
    (n : String) (arms : List (Hint × Term)) (A : Term) {s sA sC : SState} {TA : Sem} {RA : TyS}
    (hfl : (K.D.flags (scopeOf s) (.ascribe (.matchInd p n arms) A)).2 = true)
    (hfl2 : (K.D.flags (scopeOf s) (.matchInd p n arms)).2 = true)
    (hT : TagOk K φ p s) (htag : tagOf K φ p indTag s = some (.proof, sA)) (hns : K.D.subsingleton n = false)
    (hA : runT K ρ φ false (.plain TyM.err) A s = some ((TA, RA), sC)) (htrue : TA.asTy = TyM.prop True) :
    runT K ρ φ tl hint (.ascribe (.matchInd p n arms) A) s = some ((.proof, .plain (TyM.prop True)), s) := by
  have hm := runT_matchInd_proofErased (ρ := ρ) false (.plain TA.asTy) p n arms hfl2 hT htag hns
  rw [htrue] at hm
  have hin : Sem.proof ∈ₛ[K.dm.read] TyM.prop True := ⟨⟨trivial⟩, rfl⟩
  have hlab : ∀ X : TyM, (TyS.plain X).label = none := fun _ => rfl
  have hpm : ∀ X : TyM, (TyS.plain X).m = X := fun _ => rfl
  rw [runT]
  simp only [SM.erasedIf, hfl, if_true]
  simp [SM.strictS, SM.onCopy, bind, hA, hm, labTyOk, htrue, hlab, hpm, hin]

/-- **The run of an ASCRIPTION of a match on a proof of a non-subsingleton, inverted** (MIXED; STATED, not proved; lead61,
docs/31 D348): the ascription's route to the rule (`evalCore`'s `.ascribe`: the annotation evaluated, `evalMatchInd …
(some A')` called directly, `expectTy`, the erased restore of the ascription's own `evalAt`). CHECKER: `⋆`, `Kept`, the
goal, the counters; the table reads the inner match as a proof too. UNTYPED: `Pre`, `Rel` at the entry's assignment
after the restore. (Until lead65 also: a type returned TRUE there. That clause LOST (docs/31 D358): an unchecked run has
a boundary, the agreement at `⋆` is not owed there, and nobody read it.)
TYPED: the result's type is the annotation's value `E`, a clean type at the entry; the reference's run of the annotation
on a copy means `E` (the annotation's agreement: the induction hypothesis at `A`); the arms as `ProofMatchArmsAt` says
at `E`, with the END after the ascription's erased restore.
RESTATED (lead108), as `ProofMatchRunG` was: the scrutinee's type is a PROPOSITION (its declaration's sort `0`,
`byTypeMatch`'s test). Without it the premises (`subsingleton` false, the ascription erased) admitted an annotated erased
match on a DATA scrutinee, which the checker's `.ascribe` runs through `evalMatchInd`'s block path, not `evalMatchByType`,
so the typed clause (`ProofMatchArmsAt`, a sort-0 declaration) is false there. `AscribeProofMatchStepG` takes the same
premise and `ascribeProofMatchStepG_of` passes it. -/
def AscribeProofMatchRunG (K₀ : RunCtx) (φ : Future) : Prop :=
  ∀ (Δ : Nat → TyS) (ρ : Assignment) (n : Nat) (p : Place) (ty : String) (arms : List (Hint × Term)) (A : Term)
    (st st' : MState) (typed : Bool) (hint given : Option Value) (v : Value) (T? : Option Value) (s : SState)
    (π : Nat → Nat) (bh : Nat),
    K₀.D.subsingleton ty = false → (K₀.Γ.find? (·.name == ty)).any (·.sort == 0) = true →
    (K₀.D.flags (scopeOf s) (.ascribe (.matchInd p ty arms) A)).2 = true →
    ModeR st → (typed = true → st.tailNext = false) → 0 < st.env.size →
    Pre { K₀ with Δ := Δ } ρ st → RecTie { K₀ with Δ := Δ } ρ st → Rel { K₀ with Δ := Δ } ρ φ π st s →
    Strict.SGood K₀.dm K₀.Γ φ s → StClean st → DecTab K₀.D st' →
    Runs (Ochr.eval n typed (.ascribe (.matchInd p ty arms) A) hint given) st bh (v, T?) st' →
    v = .proof ∧ Kept st st' ∧ st'.goal = st.goal ∧ st.absTy.size ≤ st'.absTy.size ∧ st.nextLoan ≤ st'.nextLoan ∧
    (K₀.D.flags (scopeOf s) (.matchInd p ty arms)).2 = true ∧ TagOk { K₀ with Δ := Δ } φ p s ∧
    ∃ sA : SState, tagOf { K₀ with Δ := Δ } φ p indTag s = some (.proof, sA) ∧
    (typed = false →
      Pre { K₀ with Δ := Δ } ρ (st'.withTempT .proof T?) ∧ Rel { K₀ with Δ := Δ } ρ φ π (st'.withTempT .proof T?) s) ∧
    (typed = true → ∃ (E : Value) (TA : Sem) (RA : TyS) (sC : SState), T? = some E ∧ OptTyClean st.absTy.size (some E) ∧
      runT { K₀ with Δ := Δ } ρ φ false (.plain TyM.err) A s = some ((TA, RA), sC) ∧
      TA.asTy = (Value.tyS K₀.dm ({ K₀ with Δ := Δ } : RunCtx).M K₀.Γ ρ E).m ∧
      ProofMatchArmsAt K₀ φ Δ ρ n p arms st s sA π E fun ρ' Δ' =>
        Pre { K₀ with Δ := Δ' } ρ' (st'.withTempT .proof (some E)) ∧
        Rel { K₀ with Δ := Δ' } ρ' φ π (st'.withTempT .proof (some E)) s) ∧
    -- the twelfth change (lead89, per-fact: the scrutinee's access may refine; the arms' checks run on copies): the
    -- clause at every extension the exit's `Pre` accepts (the untyped run's own, the typed run's witness)
    (∀ (ρ' : Assignment) (Δ' : Nat → TyS) (T : Option Value), Ext { K₀ with Δ := Δ } ρ π st st' ρ' Δ' π →
      Pre { K₀ with Δ := Δ' } ρ' (st'.withTempT .proof T) → TempsMean { K₀ with Δ := Δ } ρ φ π st st' ρ' Δ' π)

/-- **The ascription's step at a match on a proof of a non-subsingleton** (lead61, docs/31 D348): `StepAscribe`'s case at
`u = .matchInd p ty arms` (the brief's form `let r : E = match h {…}`), at the reference states where the table reads the
ascription as a proof and the scrutinee's tag is `•`. -/
def AscribeProofMatchStepG (K₀ : RunCtx) (φ : Future) : Prop :=
  ∀ n, IH K₀ φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (p : Place) (ty : String) (arms : List (Hint × Term)) (A : Term),
    K₀.D.subsingleton ty = false → (K₀.Γ.find? (·.name == ty)).any (·.sort == 0) = true →
    EvalAtIf { K₀ with Δ := Δ } ρ φ n (.ascribe (.matchInd p ty arms) A)
      (fun s => (K₀.D.flags (scopeOf s) (.ascribe (.matchInd p ty arms) A)).2 = true ∧
        ∃ s₁, tagOf { K₀ with Δ := Δ } φ p indTag s = some (.proof, s₁))

/-- **The ascription's step at a match on a proof, DERIVED from the shared callee's content** (lead61, docs/31 D348;
`proofMatchCore`, the orchestrator's RULING-61-T2A). UNTYPED: the reference's success (the general statement's
hypothesis) is `•` at `prop True` at the same state. TYPED: `proofMatchCore` at the annotation's value `E`: `E` TRUE at the
witness's assignment, so at the entry's (`E` names only unknowns below the entry counter, `strAgree_congrA`), so the
reference's annotation is the true proposition and its erased ascription succeeds (`runT_ascribe_proofMatch`). ASSUMES 8
facts: `AscribeProofMatchRunG` (MIXED, stated) and `proofMatchCore`'s 7. -/
theorem ascribeProofMatchStepG_of {K₀ : RunCtx} {φ : Future} (hRun : AscribeProofMatchRunG K₀ φ) (hFT : ArmFieldTyG)
    (hPfx : ArmPrefixInvG) (hPush : ArmPushPreG) (hConv : ArmConvG) (hRes : ErasedResTrueG) (hVC : ValsCongrA)
    (hAB : AgreeBelowG) : AscribeProofMatchStepG K₀ φ := by
  intro n ih Δ ρ p ty arms A hns hprop st st' typed hint v T? s π hue hQ hm htl hne htd hp hrt hr hS hv hab het hcho hhb hec hnh
    hsome hD given hgc bh hrun
  obtain ⟨hfl, -⟩ := hQ
  obtain ⟨hvp, hK, hgoal, habs, hlab, hfl2, hTok, sA, htag, hU, hT, hTM⟩ :=
    hRun Δ ρ n p ty arms A st st' typed hint given v T? s π bh hns hprop hfl hm htl hne hp hrt hr hS hec.clean hD hrun
  subst hvp
  cases typed with
  | false =>
  -- RULING-65-UCENTRY: the unchecked run has a boundary, so nothing is owed at `⋆`
  obtain ⟨hpE, hrE⟩ := hU rfl
  have hExt0 : Ext { K₀ with Δ := Δ } ρ π st st' ρ Δ π := ⟨habs, hlab, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
  have hx : runT { K₀ with Δ := Δ } ρ φ st.tailNext (hintM { K₀ with Δ := Δ } ρ hint) (.ascribe (.matchInd p ty arms) A) s
      = some ((.proof, .plain (TyM.prop True)), s) := by
    have h := hsome rfl
    rw [runT] at h ⊢
    exact erasedIf_eq_of_isSome hfl h
  exact ⟨⟨ρ, Δ, π, (.proof, .plain (TyM.prop True)), s, hExt0, hx, by rw [meanV], (fun _ _ hg => absurd hg hue.not_owed_tok), rfl, hpE, hrE,
    laterOk_of_not_call (fun _ _ _ e => by cases e), goal_kept hp hExt0 hgoal,
    -- the twelfth change: the run's clause at its extension (`ProofMatchRunG`, per-fact)
    hTM ρ Δ _ hExt0 hpE⟩, hK, Value.KindOf.of_notBorrow fun _ _ e => by cases e⟩
  | true =>
  obtain ⟨E, TA, RA, sC, rfl, hEc, hAr, hTA, hA⟩ := hT rfl
  have hvm : (Term.matchInd p ty arms).valsOk (Strict.ValsE { K₀ with Δ := Δ } ρ φ) := by
    simp only [Term.valsOk] at hv; exact hv.1
  have habm : (Term.matchInd p ty arms).absBelow st.absTy.size := fun σ h => hab σ (by
    simp only [Term.anyAtom] at h ⊢; simp [h])
  have hvcm : (Term.matchInd p ty arms).valsOk (EmbOk K₀.Γ) := by
    have h := hec.vals; simp only [Term.valsOk] at h; exact h.1
  have hnhm : (Term.matchInd p ty arms).hasHolePrim = false := by
    simp only [Term.hasHolePrim, Bool.or_eq_false_iff] at hnh; exact hnh.1
  obtain ⟨ρa, Δa, hagree_a, hB_true, hpE, hrE⟩ :=
    proofMatchCore hFT hPfx hPush hConv hRes hVC hAB ih hue.none_of_typed hp hrt hr hvm habm hvcm
    (het.sub fun σ h => by simp only [Term.anyAtom] at h ⊢; simp [h])
    (hcho.of_imp (fun _ h => by simp_all [Ochr.Term.headOnlyN])) hnhm hEc hA
  -- `E` is TRUE at the entry's assignment too: it names only unknowns below the entry counter
  have hE0 : StrAgree { K₀ with Δ := Δ } ρ E (.plain (TyM.prop True)) :=
    strAgree_congrA (K := { K₀ with Δ := Δa }) (ρ := ρa) (n := st.absTy.size)
      (fun T h σ hσ => by cases h; exact (hEc E rfl).1.1 σ hσ)
      (fun σ hσ => ⟨(hagree_a σ hσ).1.symm, (hagree_a σ hσ).2.symm⟩) hB_true
  have hTA' : TA.asTy = TyM.prop True := hTA.trans hE0
  have hExt : Ext { K₀ with Δ := Δ } ρ π st st' ρa Δa π := ⟨habs, hlab, hagree_a, fun _ _ => rfl⟩
  refine ⟨⟨ρa, Δa, π, (.proof, .plain (TyM.prop True)), s, hExt,
    runT_ascribe_proofMatch _ _ p ty arms A hfl hfl2 hTok htag hns hAr hTA', by rw [meanV], ?_, rfl, hpE, hrE,
    laterOk_of_not_call (fun _ _ _ e => by cases e), goal_kept hp hExt hgoal,
    -- the twelfth change: the run's clause at its extension (`ProofMatchRunG`, per-fact)
    hTM ρa Δa _ hExt hpE⟩, hK, Value.KindOf.of_notBorrow fun _ _ e => by cases e⟩
  intro T e _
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
