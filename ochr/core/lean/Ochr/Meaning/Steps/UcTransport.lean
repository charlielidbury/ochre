import Ochr.Meaning.UcCongr
import Ochr.Meaning.Steps.Master
import Ochr.Meaning.Strict.VOkUc

/-!
# The step statements' parts at another boundary (lead64, RULING-64-CONGR, docs/31 D358)

The call in place applies the induction hypothesis at the body with the boundary of the unchecked suffix set
(`RunCtx.uc`). Everything but the relation's skeleton ignores the boundary (`UcCongr`: the reference run, the meaning,
the code meaning); here the transports of the statements' parts, PROVED, named `*_uc` (`KU K u` against `K`), and the
relation at a boundary that erases more (`Rel.widen`) or, once the frames it erases beyond are gone, less (`Rel.narrow`).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-! ## The skeleton at a boundary that erases more -/

theorem eraseIf_eraseIf {c c' : Bool} (h : c = true → c' = true) (x : TyM × DeclInfo) :
    eraseIf c' (eraseIf c x) = eraseIf c' x := by
  cases c <;> cases c' <;> simp_all [eraseIf]

theorem eraseTok_mono {u u' : Option Nat} {env : Env} (h : ∀ f q, tokAt u env f q = true → tokAt u' env f q = true)
    (L : List (List (TyM × DeclInfo))) : eraseTok u' env (eraseTok u env L) = eraseTok u' env L := by
  apply List.ext_getElem?; intro f
  rw [eraseTok_getElem?, eraseTok_getElem?, eraseTok_getElem?]
  cases L[f]? with
  | none => rfl
  | some l =>
    simp only [Option.map_some, Option.some.injEq]
    apply List.ext_getElem?; intro i
    simp only [List.getElem?_map, List.getElem?_zipIdx, Option.map_map, Function.comp_def, Nat.zero_add]
    cases l[i]? with
    | none => rfl
    | some x => simp only [Option.map_some, eraseIf_eraseIf (h f i)]

/-- **A relation's skeleton at a boundary that erases at least the positions another erases** (the same checker
environment): erasing more is weaker. -/
theorem skelAt_mono {u u' : Option Nat} {env : Env} {e₁ e₂ : List SFrame}
    (h : ∀ f q, tokAt u env f q = true → tokAt u' env f q = true) (hs : skelAt u env e₁ = skelAt u env e₂) :
    skelAt u' env e₁ = skelAt u' env e₂ := by
  unfold skelAt at hs ⊢; rw [← eraseTok_mono h, hs, eraseTok_mono h]

/-- A boundary at or below another's erases at least its positions. -/
theorem tokAt_mono {u u' : Option Nat} (h : ∀ f, u.any (· ≤ f) = true → u'.any (· ≤ f) = true) (env : Env) (f q : Nat) :
    tokAt u env f q = true → tokAt u' env f q = true := by
  unfold tokAt; intro ht
  rw [Bool.and_eq_true] at ht ⊢
  exact ⟨h f ht.1, ht.2⟩

/-! ## The relation and the state's meaning ignore the boundary but at the skeleton -/

theorem SM'_uc (K : RunCtx) (u : Option Nat) (ρ : Assignment) (st : MState) : SM' (KU K u) ρ st = SM' K ρ st := by
  unfold SM'; rw [M_uc]

/-- **The relation at a boundary that erases more** (PROVED): erasing more on both sides is weaker. -/
theorem _root_.Ochr.Meaning.Steps.Rel.widen {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st : MState} {s : SState}
    (hr : Rel K ρ φ π st s) (u : Option Nat) (h : ∀ f, K.uc.any (· ≤ f) = true → u.any (· ≤ f) = true) :
    Rel (KU K u) ρ φ π st s := by
  refine ⟨?_, hr.fresh, ?_, hr.inj, hr.sites, hr.holders, hr.records,
    -- lead127 (`Rel.vok`): `VOk` does not read the boundary (`Strict.vok_uc`)
    fun ψ hψ cl v hv => by rw [Strict.vok_uc]; exact hr.vok ψ hψ cl v hv, hr.tempBorrow⟩
  · show skelAt u st.env (SM' (KU K u) ρ st).env = skelAt u st.env s.env
    rw [SM'_uc]; exact skelAt_mono (tokAt_mono h st.env) hr.skel
  · have := hr.sim
    show SimEq π (fun ψ => RelF φ s ψ ∧ TypedLive K s ψ) (MState.mean K.dm (KU K u).M K.Γ ρ st) s
    rw [M_uc]; exact this

/-! ## The statements' other parts ignore the boundary (`_uc`, PROVED) -/

section
variable (K : RunCtx) (u : Option Nat)

theorem fbG_uc : fbG (KU K u) = fbG K := by
  funext ρ φ ds c; unfold fbG; rw [bindsOf_uc, fixCod_uc]

theorem psG_uc : psG (KU K u) = psG K := by
  funext ρ φ ds; unfold psG; rw [runDoms_uc]

theorem outG_uc : outG (KU K u) = outG K := by
  funext ρ φ ds c; unfold outG; rw [codOf_uc, bindsOf_uc]

theorem piTG_uc : piTG (KU K u) = piTG K := by
  funext ρ φ hs ds c; unfold piTG; rw [psG_uc, outG_uc]; rfl

theorem GG_uc : GG (KU K u) = GG K := by
  funext ρ φ hs ds c dec body; unfold GG; rw [fixG_uc, fbG_uc, psG_uc, outG_uc, piTG_uc]; rfl

theorem selfG_uc : selfG (KU K u) = selfG K := by
  funext ρ φ hs ds c dec body; unfold selfG; rw [psG_uc, outG_uc, GG_uc]; rfl

theorem fixEqG_uc (st : MState) : FixEqG (KU K u) st ↔ FixEqG K st := by
  unfold FixEqG; rw [GG_uc, fixBodyWith_uc, fbG_uc, psG_uc, outG_uc, selfG_uc, piTG_uc]

theorem retKindG_uc (st : MState) : RetKindG (KU K u) st ↔ RetKindG K st := by
  unfold RetKindG; rw [fixG_uc, bindsOf_uc, fixCod_uc, runDoms_uc, codOf_uc]

theorem acceptedMeanG_uc (st : MState) : AcceptedMeanG (KU K u) st ↔ AcceptedMeanG K st := by
  unfold AcceptedMeanG
  have e : ∀ Δ : Nat → TyS, ({ KU K u with Δ := Δ } : RunCtx) = KU { K with Δ := Δ } u := fun _ => rfl
  simp only [e, selfG_uc, piTG_uc]

/-- `MemBelow` reads the run's context only through the data model, the decisions' rank and (its last conjunct,
lead149) the declared type's meaning, which the checking mode does not change (`meanV_uc`). -/
theorem memBelow_uc (G : Sem × TyS) (g : GDef) (b : Nat) : MemBelow (KU K u) G g b ↔ MemBelow K G g b := by
  unfold MemBelow; rw [meanV_uc]; rfl

theorem globalsOk_uc (st : MState) : GlobalsOk (KU K u) st ↔ GlobalsOk K st := by
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, hcd, h6, h7, h8, h9, h10⟩
    refine ⟨?_, ?_, ?_, h4, fun n g b e1 e2 => (memBelow_uc K u _ g b).1 (h5 n g b e1 e2), hcd, (fixEqG_uc K u st).1 h6, (acceptedMeanG_uc K u st).1 h7, (retKindG_uc K u st).1 h8, h9, h10⟩
    · simpa only [meanV_uc] using h1
    · simpa only [meanV_uc] using h2
    · intro n g t e1 e2 e3 ρ φ; have := h3 n g t e1 e2 e3 ρ φ; rw [meanV_uc, run_uc] at this; exact this
  · rintro ⟨h1, h2, h3, h4, h5, hcd, h6, h7, h8, h9, h10⟩
    refine ⟨?_, ?_, ?_, h4, fun n g b e1 e2 => (memBelow_uc K u _ g b).2 (h5 n g b e1 e2), hcd, (fixEqG_uc K u st).2 h6, (acceptedMeanG_uc K u st).2 h7, (retKindG_uc K u st).2 h8, h9, h10⟩
    · simpa only [meanV_uc] using h1
    · simpa only [meanV_uc] using h2
    · intro n g t e1 e2 e3 ρ φ; rw [meanV_uc, run_uc]; exact h3 n g t e1 e2 e3 ρ φ

theorem fieldsFaithfulAt_uc (ρ : Assignment) (d : IndDecl) : FieldsFaithfulAt (KU K u) ρ d ↔ FieldsFaithfulAt K ρ d := by
  unfold FieldsFaithfulAt; rw [run_uc]

theorem paramsFaithfulAt_uc (ρ : Assignment) (d : IndDecl) : ParamsFaithfulAt (KU K u) ρ d ↔ ParamsFaithfulAt K ρ d := by
  unfold ParamsFaithfulAt; rw [run_uc]

theorem declFaithful_uc (d : IndDecl) : DeclFaithful (KU K u) d ↔ DeclFaithful K d := by
  constructor
  · intro h Δ ρ; obtain ⟨h1, h2, h3⟩ := h Δ ρ
    exact ⟨(fieldsFaithfulAt_uc { K with Δ := Δ } u ρ d).1 h1, (paramsFaithfulAt_uc { K with Δ := Δ } u ρ d).1 h2,
      ⟨h3.1, h3.2, h3.3, h3.4⟩⟩
  · intro h Δ ρ; obtain ⟨h1, h2, h3⟩ := h Δ ρ
    exact ⟨(fieldsFaithfulAt_uc { K with Δ := Δ } u ρ d).2 h1, (paramsFaithfulAt_uc { K with Δ := Δ } u ρ d).2 h2,
      ⟨h3.1, h3.2, h3.3, h3.4⟩⟩

theorem ctxS_uc (st : MState) : CtxS (KU K u) st ↔ CtxS K st := by
  have hf : DeclsFaithful (KU K u) st.inds ↔ DeclsFaithful K st.inds :=
    ⟨fun h d hd => (declFaithful_uc K u d).1 (h d hd), fun h d hd => (declFaithful_uc K u d).2 (h d hd)⟩
  constructor
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩; exact ⟨h1, h2, hf.1 h3, h4, (globalsOk_uc K u st).1 h5, h6, h7, h8, h9⟩
  · rintro ⟨h1, h2, h3, h4, h5, h6, h7, h8, h9⟩; exact ⟨h1, h2, hf.2 h3, h4, (globalsOk_uc K u st).2 h5, h6, h7, h8, h9⟩

theorem deltaOk_uc (ρ : Assignment) (st : MState) : DeltaOk (KU K u) ρ st ↔ DeltaOk K ρ st := by
  unfold DeltaOk deltaOf; rw [codeMeaning_uc]

theorem asg_uc (ρ : Assignment) (st : MState) : Asg (KU K u) ρ st ↔ Asg K ρ st := by
  constructor
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, (deltaOk_uc K u ρ st).1 h4⟩
    · simpa only [M_uc] using h1
    · simpa only [M_uc] using h2
    · simpa only [M_uc] using h3
  · rintro ⟨h1, h2, h3, h4⟩
    refine ⟨?_, ?_, ?_, (deltaOk_uc K u ρ st).2 h4⟩
    · simpa only [M_uc] using h1
    · simpa only [M_uc] using h2
    · simpa only [M_uc] using h3

/-- **`Pre` ignores the boundary.** -/
theorem pre_uc (ρ : Assignment) (st : MState) : Pre (KU K u) ρ st ↔ Pre K ρ st := by
  constructor
  · rintro ⟨h1, h2, h3⟩; exact ⟨(ctxS_uc K u _).1 h1, h2, (asg_uc K u ρ _).1 h3⟩
  · rintro ⟨h1, h2, h3⟩; exact ⟨(ctxS_uc K u _).2 h1, h2, (asg_uc K u ρ _).2 h3⟩

theorem recTie_uc (ρ : Assignment) (st : MState) : RecTie (KU K u) ρ st ↔ RecTie K ρ st :=
  ⟨fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩, fun ⟨a, b, c, d, e, f⟩ => ⟨a, b, c, d, e, f⟩⟩

theorem ext_uc {ρ ρ' : Assignment} {π π' : Nat → Nat} {st st' : MState} {Δ' : Nat → TyS} :
    Ext (KU K u) ρ π st st' ρ' Δ' π' ↔ Ext K ρ π st st' ρ' Δ' π' :=
  ⟨fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩, fun ⟨a, b, c, d⟩ => ⟨a, b, c, d⟩⟩

theorem hintM_uc (ρ : Assignment) (hint : Option Value) : hintM (KU K u) ρ hint = hintM K ρ hint := by
  unfold hintM; rw [M_uc]

theorem strAgree_uc (ρ : Assignment) (T : Value) (R : TyS) : StrAgree (KU K u) ρ T R ↔ StrAgree K ρ T R := by
  unfold StrAgree; rw [M_uc]

theorem valsP_uc (ρ : Assignment) (φ : Future) : Strict.ValsP (KU K u) ρ φ = Strict.ValsP K ρ φ := by
  funext v; simp only [Strict.ValsP, Strict.Fund, runT_uc]

end

/-! ## The body's boundary, and the relation back at the caller's once the body's frame is popped -/

/-- **The boundary a body run in place runs at** (lead64, RULING-64-CONGR): its own frame `n` and every frame above
are unchecked; an outer boundary `k₀` stays (in a real run `k₀ < n`, the caller's frames; the minimum makes the
definition total without asking it). -/
def bodyUc (u : Option Nat) (n : Nat) : Option Nat := some (min (u.getD n) n)

/-- The body's boundary erases at least what the caller's does. -/
theorem bodyUc_widen (u : Option Nat) (n f : Nat) (h : u.any (· ≤ f) = true) : (bodyUc u n).any (· ≤ f) = true := by
  cases u with
  | none => simp at h
  | some k₀ => simp only [Option.any_some, decide_eq_true_eq] at h ⊢; simp only [bodyUc, Option.getD_some,
      Option.any_some, decide_eq_true_eq]; omega

/-- Below the body's frame, the body's boundary erases no more than the caller's. -/
theorem bodyUc_narrow (u : Option Nat) (n f : Nat) (hf : f < n) (h : (bodyUc u n).any (· ≤ f) = true) :
    u.any (· ≤ f) = true := by
  simp only [bodyUc, Option.any_some, decide_eq_true_eq] at h
  cases u with
  | none => simp only [Option.getD_none] at h; omega
  | some k₀ => simp only [Option.getD_some] at h; simp only [Option.any_some, decide_eq_true_eq]; omega

/-- The body's entry condition: an unchecked run whose boundary is at or below its own frame. -/
theorem ucEntry_body (K : RunCtx) {st : MState} (hn : 0 < st.env.size) :
    UcEntry (KU K (bodyUc K.uc (st.env.size - 1))) false st := by
  show (match bodyUc K.uc (st.env.size - 1) with
    | none => True | some k => false = false ∧ k < st.env.size)
  simp only [bodyUc]; exact ⟨trivial, by omega⟩

/-- **The relation back at the caller's boundary once the body's frames are gone** (PROVED; the converse of
`Rel.widen` at the pop): at a state whose frames lie below `n`, the relation at the body's boundary `bodyUc u n` is the
relation at `u`, since the only frames the body's boundary erases beyond `u`'s are at or above `n`. -/
theorem _root_.Ochr.Meaning.Steps.Rel.narrow {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st : MState} {s : SState} {n : Nat}
    (hr : Rel (KU K (bodyUc K.uc n)) ρ φ π st s) (hsz : st.env.size ≤ n) : Rel K ρ φ π st s := by
  have ht : ∀ f q, tokAt (bodyUc K.uc n) st.env f q = true → tokAt K.uc st.env f q = true := by
    intro f q h
    unfold tokAt at h ⊢
    rw [Bool.and_eq_true] at h ⊢
    refine ⟨?_, h.2⟩
    by_cases hf : f < st.env.size
    · exact bodyUc_narrow K.uc n f (by omega) h.1
    · have : st.env[f]? = none := Array.getElem?_eq_none (by omega)
      have h2 := h.2; rw [this] at h2; cases h2
  refine ⟨?_, hr.fresh, ?_, hr.inj, hr.sites, hr.holders, hr.records,
    -- lead127 (`Rel.vok`): `VOk` does not read the boundary (`Strict.vok_uc`)
    fun ψ hψ cl v hv => by have h := hr.vok ψ hψ cl v hv; rwa [Strict.vok_uc] at h, hr.tempBorrow⟩
  · have hs := hr.skel
    rw [SM'_uc] at hs
    exact skelAt_mono ht hs
  · have := hr.sim
    rw [show (KU K (bodyUc K.uc n)).M = K.M from M_uc K _] at this
    exact this

end Ochr.Meaning.Steps.Form.Master
