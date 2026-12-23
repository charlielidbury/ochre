import Ochr.Meaning.Steps.StepValKinds
import Ochr.Meaning.Steps.SealedTypeAgree
import Ochr.Meaning.Levels

/-!
# `ValAgreeG` at a closure, from the soundness invariant (lead118)

`ValAgreeG` (`StepValKinds.lean`, `OPEN.md` row 202) was FALSE AS STATED (lead115) at an embedded closure whose code is
erased and whose recorded Π is false: the checker types it by its Π read off its text, the reference by its code's run
(`True`). RESTATED (lead118) with the soundness premise `(Term.val w).valsOk (Strict.VOk K ρ φ true)` at every run, which
excludes that closure (`CloPiOk`: the closure's meaning is a member of its recorded Π). Here its closure kind is DERIVED
from `ValInvG` (CHECKER, swept: the type the checker returns is `valType?`'s, which at a closure whose code is a `fix` is
its Π-type) and PROVED on the model side at both readings of the code:
- not erased: the code's run returns the Π-type's code (`valAgree_model_clo`, lead109);
- erased: the run is `⋆` at `prop True`; `⋆` is a member of the Π's meaning (`CloPiOk`), so that meaning is a TRUE
  proposition (only a level-0 code has `⋆` as a member, `proof_mem_level`; a Π-type's code at sort 0 is a proposition),
  equal to `prop True` by propositional extensionality.
Every closure is reached since lead158 (22 December): a closure whose code is not a `fix` is no longer sound
(`Strict.VOk`'s `FixCode` clause, the ruling (D)), and a block head is outside the fact's class at every run (the
premise `¬ Strict.BlockHeadV w`, the ruling (C)): `valAgreeG_of` refutes both from its premises. The kinds not reached
(neither a closure nor a sealed program) are one named residue, `ValAgreeRestG` (`ValAgreeRestKind`).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Machine

/-- The checker types a closure whose code is a `fix` by its Π-type (`valType?`'s clause). -/
theorem valType?_cloFix {cs : List Value} {self : Hint} {hs : List Hint} {ds : List Term} {c : Term}
    {dec : Option Nat} {body : Term} {rd : List (DeclInfo × Value)} {k b : Nat} {st st'' : MState} {r : Option Value}
    (h : Runs (Ochr.valType? k (.clo cs (.fix self hs ds c dec body) rd)) st b r st'') :
    r = some (.tPi cs (.pi hs ds c) rd) := by
  cases k with
  | zero => unfold Ochr.valType? at h; exact (runs_exhausted_iff.mp h).elim
  | succ k => unfold Ochr.valType? at h; exact (runs_pure_inv h).1

/-- **`⋆` is a member of a Π-type's code only where that code is the true proposition** (PROVED): at sort 0 the code is
a proposition, and a member of it is a proof (propositional extensionality makes it `prop True`); at sorts 1 to 3 the
code has that level, which `⋆` excludes (`proof_mem_level`); above, the code is `err`, which has no member. -/
theorem proof_mem_piTyAt {dm : DataModel} {l : Nat} {ds : List PiDom} {out : PiCod}
    (h : Sem.proof ∈ₛ[dm.read] piTyAt dm.read l ds out) : piTyAt dm.read l ds out = TyM.prop True := by
  have hl := proof_mem_level dm _ h
  match l, h, hl with
  | 0, h, _ =>
    show TyM.prop _ = TyM.prop True
    obtain ⟨⟨q⟩, -⟩ := h
    exact congrArg TyM.prop (propext ⟨fun _ => trivial, fun _ => q⟩)
  | 1, _, hl => rw [piTyAt_level dm.read ds out 1 (by decide)] at hl; cases hl
  | 2, _, hl => rw [piTyAt_level dm.read ds out 2 (by decide)] at hl; cases hl
  | 3, _, hl => rw [piTyAt_level dm.read ds out 3 (by decide)] at hl; cases hl
  | _ + 4, h, _ => obtain ⟨a, -⟩ := h; exact a.elim

/-- `err` has no member. -/
theorem not_mem_err {R : DataRead} {x : Sem} : ¬ (x ∈ₛ[R] TyM.err) := fun ⟨a, _⟩ => a.elim

/-- (a closure whose code is a `fix`, its Π sound) **The form is its Π-type, at either reading of the code** (PROVED):
where the reference's `.val` succeeds and the closure's meaning is a member of its recorded Π (`CloPiOk`, from `VOk`).
Not erased: `valAgree_model_clo`. Erased: the code's run is `⋆` at `prop True` (`SM.erasedIf`), so `⋆` is a member of
the Π's meaning, which is then `prop True` (`proof_mem_piTyAt`; the Π's run failing means `err`, which has no member). -/
theorem valAgree_vok_clo {K : RunCtx} {ρ : Assignment} {φ : Future} {H : TyS} {cs : List Value} {self : Hint}
    {hs : List Hint} {ds : List Term} {c : Term} {dec : Option Nat} {body : Term} {rd : List (DeclInfo × Value)}
    {s : SState} (hK : ∀ n, (K.C.global n).2.label = none) (he : EmbOk K.Γ (.clo cs (.fix self hs ds c dec body) rd))
    (hpi : Strict.CloPiOk K ρ φ cs (.fix self hs ds c dec body) rd)
    (hsv : (strictVal K.dm.read (.clo cs (.fix self hs ds c dec body) rd)
      (meanV K ρ φ H (.clo cs (.fix self hs ds c dec body) rd),
       { valT K ρ φ H (.clo cs (.fix self hs ds c dec body) rd) with label := none }) s).isSome) :
    (Value.tyS K.dm K.M K.Γ ρ (.tPi cs (.pi hs ds c) rd)).m =
      (valT K ρ φ H (.clo cs (.fix self hs ds c dec body) rd)).m := by
  by_cases hfl : (K.D.flags (scopeOf (stateOf 0 (capsState (capsVals K ρ φ cs) (capsTys K ρ φ rd))))
      (.fix self hs ds c dec body)).2 = false
  · exact valAgree_model_clo hK he hfl hsv
  have hfl' : (K.D.flags (scopeOf (stateOf 0 (capsState (capsVals K ρ φ cs) (capsTys K ρ φ rd))))
      (.fix self hs ds c dec body)).2 = true := by simpa using hfl
  -- the Π-type value's meaning, at the closure's future (it holds no loan: `EmbOk`)
  have hl : ∀ l, (Value.tPi cs (.pi hs ds c) rd).hasLoanM l = true → (fun _ => Sem.err) l = φ l := fun l hl' => by
    have hi : (Value.clo cs (.fix self hs ds c dec body) rd).hasLoanM l = true := by
      unfold Value.hasLoanM at hl' ⊢
      simp only [Value.anyAtom, Term.anyAtom] at hl' ⊢
      cases hA : Value.anyAtomList (· == Value.loan l) cs <;> cases hB : Term.anyAtomList (· == Value.loan l) ds <;>
        cases hC : c.anyAtom (· == Value.loan l) <;> cases hD : Value.anyAtomRd (· == Value.loan l) rd <;>
        simp_all [BEq.beq, Value.beq]
    exact absurd (Value.hasLoan_of_hasLoanM hi) (by rw [EmbOk.hasLoan he l]; simp)
  have hM : (Value.tyS K.dm K.M K.Γ ρ (.tPi cs (.pi hs ds c) rd)).m =
      (meanV K ρ φ (.plain TyM.err) (.tPi cs (.pi hs ds c) rd)).asTy := by
    show (Value.mean K.dm (codeMeaning K) K.Γ ρ (fun _ => .err) (.plain TyM.err) (.tPi cs (.pi hs ds c) rd)).asTy = _
    rw [meanV_eq_mean, meanV_congr K ρ _ φ _ _ hK hl]
  have hmem := hpi self hs ds c dec body rfl
  rw [hM] at hmem ⊢
  -- the captures are members of their recorded types and the code's run succeeds (the reference's `.val` succeeds)
  simp only [strictVal] at hsv
  rw [Strict.meanV_clo'] at hsv hmem
  rcases Classical.em (CapsOk K.dm.read (capsVals K ρ φ cs) (capsTys K ρ φ rd)) with hc | hc
  rotate_left
  · simp [hc] at hsv
  rw [if_pos hc] at hsv hmem
  cases hr : runT K ρ φ false (.plain TyM.err) (.fix self hs ds c dec body)
      (stateOf 0 (capsState (capsVals K ρ φ cs) (capsTys K ρ φ rd))) with
  | none => simp [hr] at hsv
  | some x =>
    obtain ⟨⟨v, R⟩, s'⟩ := x
    -- erased: `⋆` at `prop True`
    have hvR : v = .proof ∧ R = .plain (TyM.prop True) := by
      rw [run_fix_def] at hr
      simp only [SM.erasedIf, hfl', ↓reduceIte] at hr
      split at hr
      · simp only [Option.some.injEq, Prod.mk.injEq] at hr
        exact ⟨hr.1.1.symm, hr.1.2.symm⟩
      · cases hr
      · cases hr
    obtain ⟨rfl, rfl⟩ := hvR
    simp only [hr] at hmem
    simp only [valT, hr]
    rw [meanV, if_pos hc, run_pi_def] at hmem ⊢
    by_cases hPi : PiOk K.dm.read (runDoms K ρ φ (stateOf 0 (capsState (capsVals K ρ φ cs) (capsTys K ρ φ rd))) ds) []
        (codOf K ρ φ (stateOf 0 (capsState (capsVals K ρ φ cs) (capsTys K ρ φ rd)))
          (bindsOf K ρ φ (stateOf 0 (capsState (capsVals K ρ φ cs) (capsTys K ρ φ rd))) ds) (ds.map Term.isRefTy) c)
    · rw [if_pos hPi] at hmem ⊢
      exact proof_mem_piTyAt hmem
    · rw [if_neg hPi] at hmem
      exact absurd hmem not_mem_err

/-- **The kinds `valAgreeG_of` does not reach** (lead118): every open kind but a closure whose code is a `fix`, and,
among those closures, one whose meaning is NOT in its recorded Π (`CloPiOk` fails, so `VOk` makes it an untyped block
head) and whose code is erased. NARROWED (lead143): a sealed program only where its text names the function under
check; NARROWED again (lead149, 21 December): no sealed program (`valAgree_sealed` derives every one from
`SealedTypeAgreeG`, restated without `CurFree`). NARROWED again (lead158, 22 December): no closure. The two closure
classes it held were lead157's states (D) (a closure whose code is not a `fix`: now not sound, `Strict.FixCode`) and
(C) (an erased block head with a false Π: now outside `ValAgreeG`'s class at every run, `¬ Strict.BlockHeadV w`).
`ρ` and `φ` are kept so that the statement's shape does not move. -/
def ValAgreeRestKind (_K : RunCtx) (_ρ : Assignment) (_φ : Future) (w : Value) : Prop :=
  (∀ cs t rd, w ≠ .clo cs t rd) ∧ ∀ t, w ≠ .sealed t

/-- (VA, the rest) **`ValAgreeG` at the kinds not reached** (MIXED; lead118; STATED): `ValAgreeG`'s statement at
`ValAgreeRestKind`. What each kind's model half leans on (`OPEN.md` row 202): `⋆`/`⊥` at the hint, `S u`, a constructor
value and a global other than the function under check PROVED (lead109's lemmas, not yet assembled with their checker
halves); a type value `SortLevelG`; no sealed program (lead149: every one derived from `SealedTypeAgreeG`, whose
one false class, a sealed block taking the function under check as a parameter, moved there with it); no closure
(lead158). Its class premise `¬ Strict.BlockHeadV w` is gone with the closures (lead158: the kind holds no closure). -/
def ValAgreeRestG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (n : Nat) (typed : Bool) (w : Value)
    (hint given : Option Value) (st st' : MState) (bh : Nat) (T : Value) (s : SState) (H : TyS),
    ValAgreeRestKind K ρ φ w →
    ValOpenKind w → UcEntry K typed st → ModeR st → Pre K ρ st → Rel K ρ φ π st s → Strict.SGood K.dm K.Γ φ s →
    (Term.val w).EmbTyped K ρ st → EvalClean K.Γ st (.val w) hint →
    (Term.val w).valsOk (Strict.VOk K ρ φ true) →
    Runs (Ochr.eval n typed (.val w) hint given) st bh (w, some T) st' →
    -- lead161 (R5): as `ValAgreeG`
    DecTab K.D st' →
    (H = hintM K ρ hint ∨ (typed = false ∧ hint = none)) →
    (strictVal K.dm.read w (meanV K ρ φ H w, { valT K ρ φ H w with label := none }) s).isSome →
    AgreeOwed K w →
    (∀ g, w = .gfn g → K.cur.map (·.1) ≠ some g) →
    -- lead170 (the orchestrator's ruling (1), 23 December): as `ValAgreeG`, not `⋆` or `⊥` at a deferred hint
    ¬ ValDeferredHole w hint →
    (Value.tyS K.dm K.M K.Γ ρ T).m = (valT K ρ φ H w).m

/-- **`ValAgreeG` DERIVED** (lead118) from `ValInvG` (CHECKER, swept V07/V08: the type returned is `valType?`'s, or
the hint at `⋆`, a loan or an untyped value), `SealedTypeAgreeG` (lead143; at every sealed program
since lead149, `valAgree_sealed`) and the residue `ValAgreeRestG`: at a closure whose code is a `fix` the
checker's type is its Π-type (`valType?_cloFix`), which means the reference's type of the closure where its meaning is
in that Π (`valAgree_vok_clo`, from `VOk`) or its code is not erased (`valAgree_model_clo`). -/
theorem valAgreeG_of (hVI : ValInvG) (hSTA : SealedTypeAgreeG) (hRest : ValAgreeRestG) : ValAgreeG := by
  intro K ρ φ π n typed w hint given st st' bh T s H hk hue hm hp hr hS het hec hvok h hD hH hsv hag hcur hnb hdh
  have rest : ValAgreeRestKind K ρ φ w → _ := fun hk' =>
    hRest K ρ φ π n typed w hint given st st' bh T s H hk' hk hue hm hp hr hS het hec hvok h hD hH hsv hag hcur hdh
  by_cases hclo : ∃ cs self hs ds c dec body rd, w = .clo cs (.fix self hs ds c dec body) rd
  · obtain ⟨cs, self, hs, ds, c, dec, body, rd, rfl⟩ := hclo
    -- the checker half: the type returned is the Π-type
    have hT : T = .tPi cs (.pi hs ds c) rd := by
      obtain ⟨-, -, -, -, hform⟩ := hVI n typed _ hint given st st' bh _ (some T) hm hdh h
      rcases valInv_type_of (fun _ _ _ _ hr' => valType?_cloFix hr') (fun e => by cases e) (fun _ e => by cases e)
        hform with e | e
      · cases e
      · cases e; rfl
    subst hT
    by_cases hpi : Strict.CloPiOk K ρ φ cs (.fix self hs ds c dec body) rd
    · exact valAgree_vok_clo hp.ctx.noLabel hec.vals.1 hpi hsv
    by_cases hfl : (K.D.flags (scopeOf (stateOf 0 (capsState (capsVals K ρ φ cs) (capsTys K ρ φ rd))))
        (.fix self hs ds c dec body)).2 = false
    · exact valAgree_model_clo hp.ctx.noLabel hec.vals.1 hfl hsv
    have hv : Strict.VOk K ρ φ true (.clo cs (.fix self hs ds c dec body) rd) := hvok.1
    rcases hv.2.2.2.2 with ⟨hu, -⟩ | ⟨-, hpi'⟩
    · -- lead158, the ruling (C): a block head is outside the class at every run
      exact absurd ⟨cs, _, rd, rfl, hu⟩ hnb
    · exact absurd hpi' hpi
  · by_cases hc : ∃ cs t rd, w = .clo cs t rd
    · -- lead158, the ruling (D): a sound closure's code is a `fix` (`Strict.FixCode`)
      obtain ⟨cs, t, rd, rfl⟩ := hc
      have hv : Strict.VOk K ρ φ true (.clo cs t rd) := hvok.1
      obtain ⟨self, hs, ds, c, dec, body, rfl⟩ := hv.2.2.2.1
      exact absurd ⟨cs, self, hs, ds, c, dec, body, rd, rfl⟩ hclo
    · by_cases hs : ∃ t, w = .sealed t
      · obtain ⟨t, rfl⟩ := hs
        exact valAgree_sealed hVI hSTA hm hp het hvok hec.vals.1 hdh h
      · exact rest ⟨fun cs t rd e => hc ⟨cs, t, rd, e⟩, fun t e => hs ⟨t, e⟩⟩

end Ochr.Meaning.Steps.Form.Master
