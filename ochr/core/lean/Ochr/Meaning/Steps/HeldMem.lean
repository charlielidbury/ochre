import Ochr.Meaning.Steps.ColumnWrite
import Ochr.Meaning.DataModel.ReadMember

/-!
# A temporary's borrowed content is a CLOSED member of the borrow's content type (lead133)

The temporary holder's bridge (lead131's design, item 1(c)): at related states (`Rel`) with the model-side invariant
(`Strict.SGood`), a temporary of the checker holding `.borrow l w` is matched by a reference temporary holding `π l`
(the relation's `sim`), whose content `SGood.holder` gives only OPEN membership of `heldTy (π l)`; the closed reading
of the checker's value (`Rel.vok`, `Strict.VOk true`) makes it CLOSED (`heldMem_of_vok`).

Why it is true, by the kind of the content's meaning (at the error hint a temporary is read at, `Env.hintAt`):
- neither `⊥` nor a tree: open membership IS closed membership (`OMem`'s only other case is `mem`);
- a closed member of SOME type: then of every type it is an open member of (`mem_of_omem_mem`; for a tree by
  `DataModel.mem_of_omem_dat`: a tree records its declaration, so `OMem.dat` is about the tree's own declaration).
By value: a number, `()`, `⋆` and every type value (`MeansTy`, `PiCanon`) mean neither; a constructor value with written
parameters is a closed member of its own type (`IndOk`); one with UNWRITTEN parameters means `err` at the error hint (its
record is read off the hint, which carries none); an unknown is a member of its type (`VOk`); a sealed program's run is a
whole member of its type (`SealedOk`); a closure's run is a member of its type (`CloRunOk`), or, a block head, a `fix`
whose run is `⋆` or a member (`run_fix_tip`); a borrow means its content. What `VOk` does not give is taken as explicit
hypotheses: no loan or mark in the content (a loan means the future at ANOTHER label), no `⊥` at the end of a nested
borrow chain (`VOk` asks nothing of `⊥`), and a global at the chain's end means a closed member of some type (`VOk` asks
nothing of a global: `CtxOk`'s `GlobalsOk.mem` gives it for every global but the definition being checked).
-/

namespace Ochr.Meaning.Steps

open Ochr Ochr.Meaning Ochr.Meaning.Steps.Form

/-- **A meaning that is closed wherever it is open**: neither `⊥` nor a tree, or a closed member of some type. -/
def ClosedTip (R : DataRead) (v : Sem) : Prop :=
  (v ≠ .moved ∧ ∀ n r c fs, v ≠ .dat n r c fs) ∨ ∃ U, v ∈ₛ[R] U

/-- **A closed member of any type that is an open member of `T` is a closed member of `T`** (`⊥` is no member). -/
theorem mem_of_omem_mem {dm : DataModel} {Γ : List IndDecl} {v : Sem} {T U : TyM} (hU : v ∈ₛ[dm.read] U)
    (h : dm.OMem Γ T v) : v ∈ₛ[dm.read] T := by
  cases h with
  | moved => exact absurd (Strict.mem_whole (DataModel.read_wholeFields dm) hU) (by simp [Sem.whole])
  | mem h => exact h
  | succ n h₁ h₂ => exact dm.mem_of_omem_dat hU (.succ n h₁ h₂)
  | dat h₁ h₂ h₃ h₄ => exact dm.mem_of_omem_dat hU (.dat h₁ h₂ h₃ h₄)

/-- **Open membership of a meaning closed wherever it is open is closed membership.** -/
theorem mem_of_omem_tip {dm : DataModel} {Γ : List IndDecl} {v : Sem} {T : TyM} (ht : ClosedTip dm.read v)
    (h : dm.OMem Γ T v) : v ∈ₛ[dm.read] T := by
  rcases ht with ⟨hm, hd⟩ | ⟨U, hU⟩
  · cases h with
    | moved => exact absurd rfl hm
    | mem h => exact h
    | succ => exact absurd rfl (hd _ _ _ _)
    | dat => exact absurd rfl (hd _ _ _ _)
  · exact mem_of_omem_mem hU h

/-- An erased-if run's value is `⋆` (erased) or the run's own, at a type with the same meaning. -/
theorem erasedIf_some {fl : Bool × Bool} {x : SM (Sem × TyS)} {s s' : SState} {v : Sem} {R : TyS}
    (h : SM.erasedIf fl x s = some ((v, R), s')) : v = .proof ∨ ∃ R₀ s₀, x s = some ((v, R₀), s₀) ∧ R₀.m = R.m := by
  unfold SM.erasedIf at h
  split at h
  · split at h
    · cases h; exact .inl rfl
    · cases h
    · cases h
  · unfold SM.stmtIf at h
    split at h
    · obtain ⟨⟨⟨v₀, R₀⟩, s₀⟩, hx, he⟩ := Option.map_eq_some_iff.1 h
      cases he
      exact .inr ⟨R₀, s₀, hx, rfl⟩
    · exact .inr ⟨R, s', h, rfl⟩

/-- **A `fix`'s run is `⋆` or a member of its type** (the reference's own strictness at [Close], `SM.strictS`). -/
theorem run_fix_tip (K : RunCtx) (ρ : Assignment) (φ : Future) {tl : Bool} {hint : TyS} {self : Hint} {hs : List Hint}
    {ds : List Term} {c : Term} {dec : Option Nat} {body : Term} {s s' : SState} {v : Sem} {R : TyS}
    (h : runT K ρ φ tl hint (.fix self hs ds c dec body) s = some ((v, R), s')) :
    v = .proof ∨ v ∈ₛ[K.dm.read] R.m := by
  rw [run_fix_def] at h
  rcases erasedIf_some h with h | ⟨R₀, s₀, hx, hm⟩
  · exact .inl h
  · right
    rw [← hm]
    split at hx
    · unfold SM.strictS at hx
      split at hx
      · split at hx
        · next r s₁ heq hmem =>
          cases hx
          exact hmem
        · cases hx
      · cases hx
    · cases hx


/-- The content at the end of a value's chain of borrows. -/
def borrowTip : Value → Value
  | .borrow _ w => borrowTip w
  | v => v

theorem tip_of_ty {R : DataRead} {v : Sem} {T : TyM} (h : v = .ty T) : ClosedTip R v :=
  by subst h; exact .inl ⟨fun e => (by cases e), fun _ _ _ _ e => (by cases e)⟩

theorem tip_err {R : DataRead} : ClosedTip R .err := .inl ⟨fun e => (by cases e), fun _ _ _ _ e => (by cases e)⟩

theorem tip_proof {R : DataRead} : ClosedTip R .proof := .inl ⟨fun e => (by cases e), fun _ _ _ _ e => (by cases e)⟩

/-- **The meaning of a closed-sound value at the error hint is closed wherever it is open** (lead133), by kind (the
module doc): given no loan or mark, no `⊥` at the end of its borrow chain, and a closed global there. A constructor
value with UNWRITTEN parameters needs no hypothesis: at the error hint its record is read off the hint, which carries
none, so it means `err`. (At a state meeting `Pre` the case is vacuous: (WF10), `WF.lean`, excludes a bare constructor
anywhere in Ω, temporaries included; the lemma does not need it.) -/
theorem tip_of_vok (K : RunCtx) (ρ : Assignment) (ψ : Future) : ∀ (w : Value), Strict.VOk K ρ ψ true w →
    w.hasLoanOrMark = false → borrowTip w ≠ .bot →
    (∀ n, borrowTip w = .gfn n → ClosedTip K.dm.read (K.C.global n).1) →
    ClosedTip K.dm.read (meanV K ρ ψ (.plain TyM.err) w)
  | .zero, _, _, _, _ => by rw [meanV]; exact .inl ⟨fun e => (by cases e), fun _ _ _ _ e => (by cases e)⟩
  | .unit, _, _, _, _ => by rw [meanV]; exact .inl ⟨fun e => (by cases e), fun _ _ _ _ e => (by cases e)⟩
  | .proof, _, _, _, _ => by rw [meanV]; exact tip_proof
  | .tNat, _, _, _, _ => by rw [meanV]; exact tip_of_ty rfl
  | .tUnit, _, _, _, _ => by rw [meanV]; exact tip_of_ty rfl
  | .sort _, _, _, _, _ => by rw [meanV]; exact tip_of_ty rfl
  | .bot, _, _, hb, _ => absurd rfl hb
  | .loan _, _, hl, _, _ => by simp [Value.hasLoanOrMark, Value.anyAtom] at hl
  | .gloan _ _, _, hl, _, _ => by simp [Value.hasLoanOrMark, Value.anyAtom] at hl
  | .gfn n, _, _, _, hg => by rw [meanV]; exact hg n rfl
  | .succ w, hv, _, _, _ => by
    simp only [Strict.VOk] at hv
    have h := hv.2 trivial
    rw [meanV] at h ⊢
    exact .inr ⟨_, h⟩
  | .abs σ, hv, _, _, _ => by simp only [Strict.VOk] at hv; rw [meanV]; exact .inr ⟨_, hv⟩
  | .borrow l w, hv, hl, hb, hg => by
    rw [meanV]
    simp only [Strict.VOk] at hv
    exact tip_of_vok K ρ ψ w hv (by simpa [Value.hasLoanOrMark, Value.anyAtom] using hl) hb hg
  | .tRef A, hv, _, _, _ => by
    simp only [Strict.VOk] at hv
    obtain ⟨T, hT, -⟩ := hv.2
    rw [meanV]; exact tip_of_ty hT
  | .tEq A a b, hv, _, _, _ => by
    simp only [Strict.VOk] at hv
    obtain ⟨T, hT, -⟩ := hv.2.2.2
    exact tip_of_ty hT
  | .tInd n ps, hv, _, _, _ => by
    simp only [Strict.VOk] at hv
    obtain ⟨T, hT, -⟩ := hv.2
    exact tip_of_ty hT
  | .tPi cs t rd, hv, _, _, _ => by
    simp only [Strict.VOk] at hv
    obtain ⟨T, hT, -⟩ := hv.2.2.2.2
    exact tip_of_ty hT
  | .sealed t, hv, _, _, _ => by
    simp only [Strict.VOk] at hv
    obtain ⟨v, R, s', hrun, hw, -, hm⟩ := hv.2.2 (.plain TyM.err)
    rw [meanV, hrun]
    dsimp only
    rw [if_pos hw]
    exact .inr ⟨_, hm⟩
  | .clo cs t rd, hv, _, _, _ => by
    simp only [Strict.VOk] at hv
    obtain ⟨-, -, -, hok⟩ := hv
    have key : ∀ v R s', runT K ρ ψ false (.plain TyM.err) t
        (stateOf 0 (capsState (capsVals K ρ ψ cs) (capsTys K ρ ψ rd))) = some ((v, R), s') →
        ClosedTip K.dm.read v := by
      intro v R s' hrun
      rcases hok with ⟨⟨-, self, hs, ds, c, dec, body, rfl, -⟩, -⟩ | ⟨⟨-, v₀, R₀, s₀, hrun₀, -, hm₀⟩, -⟩
      · rcases run_fix_tip K ρ ψ hrun with h | h
        · subst h; exact tip_proof
        · exact .inr ⟨_, h⟩
      · rw [hrun₀] at hrun; cases hrun; exact .inr ⟨_, hm₀⟩
    rw [meanV]
    split
    · split
      · rename_i heq; exact key _ _ _ heq
      · exact tip_err
    · exact tip_err
  | .ind ty c h ps fs, hv, _, _, _ => by
    simp only [Strict.VOk] at hv
    by_cases hw : Strict.WrittenPs K ty ps
    · exact .inr ⟨_, (hv.2.2 trivial hw (.plain TyM.err)).2⟩
    · have hps : ps = [] := Classical.byContradiction fun hne => hw (.inl hne)
      subst hps
      cases hd : K.Γ.find? (·.name == ty) with
      | none => rw [meanV]; simp only [hd]; exact tip_err
      | some d =>
        have hp : d.params ≠ [] := fun hp => hw (.inr fun d' hd' => by rw [hd] at hd'; cases hd'; exact hp)
        have hpe : d.params.isEmpty = false := by
          cases h' : d.params with
          | nil => exact absurd h' hp
          | cons _ _ => rfl
        have hdat : (TyS.plain TyM.err).data = none := rfl
        rw [meanV]
        simp only [hd, hpe, hdat, List.isEmpty_nil, Bool.not_false, Bool.and_self, if_true]
        exact tip_err

/-- The futures the relation compares at are typed futures of a good reference state (`typedFut_rel`'s converse). -/
theorem typedFut_of_rel {K : RunCtx} {φ : Future} {s : SState} (hs : Strict.SGood K.dm K.Γ φ s) {ψ : Future}
    (h : RelF φ s ψ ∧ TypedLive K s ψ) : TypedFut K φ s ψ :=
  ⟨h.1, fun l hl => by rw [heldTy_eq_holderTy hs hl]; exact (h.2 l hl).2⟩

/-- The consumers' form of the nested-`⊥` hypothesis: a content with no borrow below the root (`StClean`'s
`borrowBelowRoot = false`) has no nested borrow chain at all. -/
theorem noNestedBot_of_borrowBelowRoot {l : Nat} {w : Value} (h : (Value.borrow l w).borrowBelowRoot = false) :
    ∀ l' w', w = .borrow l' w' → borrowTip w' ≠ .bot := by
  intro l' w' e
  subst e
  simp [Value.borrowBelowRoot, Value.hasBorrow, Value.anyAtom] at h

/-- **The temporary holder's bridge** (lead131's design 1(c); lead133): at related states with the model-side
invariant, a temporary of the checker holding `.borrow l w` is matched by a reference temporary of the same frame
holding `π l`, whose content is a CLOSED member of `heldTy (π l)` at every future the relation compares at. From
`SGood.holder` (open membership), `Rel.vok` at the temporary (`VOk true`), `Rel.tempBorrow` (the top is not `⊥`) and
`mem_of_omem_mem`. EXPLICIT HYPOTHESES, not yet carried by the relation: `hlm` (no loan or mark in the content: a loan
means the future at another label), `hnest` (no `⊥` at the end of a nested borrow chain: `noNestedBot_of_borrowBelowRoot`
gives it from `StClean`), `hglob` (a global at the chain's end means a value closed wherever it is open: a closed member
of some type, `GlobalsOk.mem`, or a closure; lead134 weakened it from membership to `ClosedTip`).
SINCE lead134 the first two are the relation's (`Rel.tempBorrow`: `heldMem_of_rel`), the third the context's
(`OpaqueCtx.globals`).
A content with unwritten constructor parameters needs nothing (it means `err` at a temporary), and at a state meeting
`Pre` it cannot occur: (WF10) covers temporaries (`Env.values` over `allPos`). -/
theorem heldMem_of_vok {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st : MState} {s : SState}
    (hr : Rel K ρ φ π st s) (hS : Strict.SGood K.dm K.Γ φ s)
    {f i l : Nat} {fr : Frame} {w : Value} (hf : st.env[f]? = some fr) (ht : fr.temps[i]? = some (.borrow l w))
    (hlm : w.hasLoanOrMark = false) (hnest : ∀ l' w', w = .borrow l' w' → borrowTip w' ≠ .bot)
    (hglob : ∀ n, borrowTip w = .gfn n → ClosedTip K.dm.read (K.C.global n).1) :
    ∃ j, s.shape (.temp f j) = some (π l) ∧
      ∀ ψ, RelF φ s ψ ∧ TypedLive K s ψ → s.valAt (.temp f j) ψ ∈ₛ[K.dm.read] s.heldTy (π l) := by
  have htip : borrowTip w ≠ .bot := by
    cases w with
    | borrow l' w' => exact hnest l' w' rfl
    | bot => exact absurd rfl (hr.tempBot hf ht)
    | _ => intro e; cases e
  have hsh : (MState.mean K.dm K.M K.Γ ρ st).shape (.temp f i) = some l := by
    show Env.shape st.env (.temp f i) = some l
    rw [shape_eq_shapeOf, valAt_temp_lookup, hf]
    simp [ht, shapeOf]
  obtain ⟨j, hj, hval⟩ := hr.sim.2.2.2.1 f i l hsh
  refine ⟨j, hj, fun ψ hψ => ?_⟩
  have hom := hS.holder ψ (typedFut_of_rel hS hψ) (.temp f j) (π l) hj
  have hm : (MState.mean K.dm K.M K.Γ ρ st).val (fun l => ψ (π l)) (.temp f i) =
      meanV K ρ (fun l => ψ (π l)) (.plain TyM.err) w := by
    show Env.mean K.dm K.M K.Γ ρ (fun l => ψ (π l)) st.env (.temp f i) = _
    simp only [Env.mean, hf, Option.bind_some, ht, Env.hintAt]
    rw [meanV_eq_mean, meanV]
  rw [← hval ψ hψ, hm] at hom ⊢
  have hv := hr.vok ψ hψ true (.borrow l w) (.temp hf ht)
  simp only [Strict.VOk] at hv
  exact mem_of_omem_tip (tip_of_vok K ρ (fun l => ψ (π l)) w hv hlm htip hglob) hom

/-- A borrow's content holds no loan or mark where the borrow holds none. -/
theorem lf_of_borrow {l : Nat} {w : Value} (h : (Value.borrow l w).hasLoanOrMark = false) : w.hasLoanOrMark = false := by
  simp only [Value.hasLoanOrMark, Value.anyAtom, Bool.false_or] at h; exact h

/-- **The temporary holder's bridge at the relation alone** (lead134): `heldMem_of_vok` with its first two hypotheses
supplied by `Rel.tempBorrow` (WF-T: no loan or mark; no borrow below the root, so no nested chain) and the third by
the context (every global's meaning closed wherever it is open). -/
theorem heldMem_of_rel {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st : MState} {s : SState}
    (hr : Rel K ρ φ π st s) (hS : Strict.SGood K.dm K.Γ φ s) (hglob : ∀ n, ClosedTip K.dm.read (K.C.global n).1)
    {f i l : Nat} {fr : Frame} {w : Value} (hf : st.env[f]? = some fr) (ht : fr.temps[i]? = some (.borrow l w)) :
    ∃ j, s.shape (.temp f j) = some (π l) ∧
      ∀ ψ, RelF φ s ψ ∧ TypedLive K s ψ → s.valAt (.temp f j) ψ ∈ₛ[K.dm.read] s.heldTy (π l) :=
  heldMem_of_vok hr hS hf ht (lf_of_borrow (hr.tempLF hf ht)) (noNestedBot_of_borrowBelowRoot (hr.tempBBR hf ht))
    fun n _ => hglob n

/-- **`AccessG`'s case (A) EXCLUDED** (lead134, `OPEN.md` row 79): at a reference state related to the checker's by `Rel`,
with the reference's invariant and every global's meaning closed wherever it is open (`OpaqueCtx.globals`), the
reference's STRICT END (`EndOk`) holds at every label whose holder is a TEMPORARY. The reference's temporary holder
is matched by a checker temporary holding the label's borrow (`SimEq`'s last clause), whose content is a closed member
of the label's content type at every typed future (`heldMem_of_rel`); holders are unique (`SGood.uniq`). So the
checker's skipped re-test at a temporary holder inside a private copy (`endBorrow`'s `tyAt` of a temporary is `none`)
loses nothing: the end it skips is strict by the relation. -/
theorem endOk_temp {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st : MState} {s : SState}
    (hr : Rel K ρ φ π st s) (hS : Strict.SGood K.dm K.Γ φ s) (hglob : ∀ n, ClosedTip K.dm.read (K.C.global n).1)
    {L f j : Nat} (hh : s.holderOf L = some (.temp f j)) : EndOk K φ s L := by
  intro r hr' ψ hψ
  rw [hh] at hr'
  cases hr'
  have hsh : s.shape (.temp f j) = some L := by
    have h := List.find?_some hh
    simpa using h
  obtain ⟨i, l, hcl, rfl⟩ := hr.sim.2.2.2.2 f j L hsh
  have hcl' : Env.shape st.env (.temp f i) = some l := hcl
  rw [shape_eq_shapeOf, valAt_temp_lookup] at hcl'
  rcases hf : st.env[f]? with _ | fr
  · rw [hf] at hcl'; simp [shapeOf] at hcl'
  rw [hf] at hcl'
  rcases ht : fr.temps[i]? with _ | v
  · simp [ht, shapeOf] at hcl'
  simp only [Option.bind_some, ht, Option.getD_some] at hcl'
  cases v with
  | borrow l' w =>
    simp only [shapeOf, Option.some.injEq] at hcl'
    subst hcl'
    obtain ⟨j', hj', hmem⟩ := heldMem_of_rel hr hS hglob hf ht
    have e := hS.uniq _ _ _ hsh hj'
    cases e
    exact hmem ψ (typedFut_rel hS hψ)
  | _ => simp [shapeOf] at hcl'

end Ochr.Meaning.Steps
