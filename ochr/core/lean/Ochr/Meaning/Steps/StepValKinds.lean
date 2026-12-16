import Ochr.Meaning.Steps.StepValDerive
import Ochr.Meaning.HintIndep
import Ochr.Meaning.Steps.DropOne

/-!
# `ValKindsG` DERIVED (lead92, docs/31 D437): the embedded value's step from two narrow facts

`ValKindsG` assumed the whole step (`EvalAt ∧ EvalAtO`) at six kinds of embedded value. Read by unfolding, all of it
is PROVED at every value the entry condition admits (`EvalClean.vals`: `EmbOk`) but two things:
- (VA) `ValAgreeG`, MIXED: the type the checker returns means the reference's own type of the value (`valT`), where
  the agreement is owed (`AgreeOwed`). Its checker half is the type's FORM, by kind (row VK01, gating).
- (VR) `ValRefG`, MODEL with a checker premise: at a CHECKED run the reference's `.val` succeeds (its tests: a
  constructor value a member of its type, `⋆` good at the hint, a type at its level, embedded code not `err`). At an
  unchecked run this is `EvalAt`'s entry condition. Its checker half: the kinds and hints of the checked runs (VK02).
The rest is PROVED here: the value returned, the kernel, the frames (`ValInvG`, swept); the meaning at the
reference's own type is the meaning at its hint (`EmbOk` makes the value top-hint-free: `meanV_hintIndep`) and at
any future (no loan: `meanV_congr`); no label; the state with the value in flight meets `Pre` and `Rel`
(`inv_pushEmb`, `asg_withTempT_reach`, `rel_withTempT_emb`).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Machine

/-- The kinds of embedded value whose step `ValKindsG` assumed (the rest are PROVED in `StepValDerive`). -/
def ValOpenKind (w : Value) : Prop :=
  (∃ ty c h ps fs, w = .ind ty c h ps fs) ∨ w.isTyVal = true ∨ (∃ t, w = .sealed t) ∨ w = .proof ∨
  (∃ cs t rd, w = .clo cs t rd) ∨ (∃ g, w = .gfn g) ∨ (∃ u, w = .succ u ∧ ¬ u.Num) ∨ w = .bot

/-- (VC) **An embedded reference to the function under check is never typed** (CHECKER; lead93, RULING-93-4): a run of
`.val (.gfn g)` while `g` is on the [Rec] stack (the function under check, `RecTie.on`) returns no type. D139 is its only
maker (a read of the function under check inlined into a closure's code, allowed only at a call's head), and there the
run is unchecked with its type unread: after D179 such a run returns none. Its truth leans on where the term came from
(D139's closures): the uniform form is a second exclusion among the thirteenth change's entry conditions (a type-checking
run's term embeds no reference to the function under check). Row VK04 (gating). -/
def CurRefUntypedG : Prop :=
  ∀ (n : Nat) (typed : Bool) (g : String) (hint given : Option Value) (st st' : MState) (bh : Nat) (T : Value),
    st.recStack.any (·.fn == .gfn g) = true →
    ¬ Runs (Ochr.eval n typed (.val (.gfn g)) hint given) st bh (.gfn g, some T) st'

/-- (VA) **The type the checker returns at an embedded value means the reference's own type of it** (MIXED; lead92,
docs/31 D437): at a successful run of `.val w` returning `w` at `T`, against the reference's run at the checker's hint
(or, at an unchecked run handed none, at any hint where the reference succeeds), where the agreement is owed. The
checker half (the form of `T` by kind: a constructor value its own parameters, a type value its sort, a sealed
program its own typing, a closure its Π-type, a global its declared type, `⋆` the hint) is row VK01; the model half
(that form means `valT`) is unproved. -/
def ValAgreeG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (n : Nat) (typed : Bool) (w : Value)
    (hint given : Option Value) (st st' : MState) (bh : Nat) (T : Value) (s : SState) (H : TyS),
    ValOpenKind w → UcEntry K typed st → ModeR st → Pre K ρ st → Rel K ρ φ π st s → Strict.SGood K.dm K.Γ φ s →
    (Term.val w).EmbTyped K ρ st → EvalClean K.Γ st (.val w) hint →
    Runs (Ochr.eval n typed (.val w) hint given) st bh (w, some T) st' →
    (H = hintM K ρ hint ∨ (typed = false ∧ hint = none)) →
    (strictVal K.dm.read w (meanV K ρ φ H w, { valT K ρ φ H w with label := none }) s).isSome →
    AgreeOwed K w →
    -- RESTATED (lead93, RULING-93-4): not the function under check, which the checker types by its DECLARED Π and the
    -- model by the stage's WEAKENED Π (`GlobalsOk.memBelow`); as first stated FALSE there (owed at no run of the suite)
    (∀ g, w = .gfn g → K.cur.map (·.1) ≠ some g) →
    (Value.tyS K.dm K.M K.Γ ρ T).m = (valT K ρ φ H w).m

/-- (VR) **At a CHECKED run the reference's `.val` succeeds** (MODEL, with the checker's run as a premise; lead92,
docs/31 D437): its tests at the value (`strictVal`) pass at the checker's hint. At an unchecked run it is `EvalAt`'s
entry condition. The checker half (which kinds a checked run meets, and `⋆`'s hint a proposition) is row VK02. -/
def ValRefG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (n : Nat) (w : Value)
    (hint given : Option Value) (st st' : MState) (bh : Nat) (T? : Option Value) (s : SState),
    ValOpenKind w → K.uc = none → ModeR st → Pre K ρ st → Rel K ρ φ π st s → Strict.SGood K.dm K.Γ φ s →
    (Term.val w).valsOk (Strict.ValsP K ρ φ) → (Term.val w).EmbTyped K ρ st → HintBelow hint st.absTy.size →
    EvalClean K.Γ st (.val w) hint →
    Runs (Ochr.eval n true (.val w) hint given) st bh (w, T?) st' →
    (strictVal K.dm.read w (meanV K ρ φ (hintM K ρ hint) w,
      { valT K ρ φ (hintM K ρ hint) w with label := none }) s).isSome

/-- An embedded value holds no borrow label. -/
theorem heldLabel_of_emb {Γ : List IndDecl} {v : Value} (he : EmbOk Γ v) : Value.heldLabel v = none := by
  cases v with
  | borrow l w => exact absurd rfl (EmbOk.not_borrow he l w)
  | _ => rfl

/-- **The step at an embedded value of an open kind, at the reference's hint `H`** (PROVED from `ValInvG` and
`ValAgreeG`, given the reference's success at `H`): the core both cases of the general statement share. -/
theorem evalAt_val_core (hVI : ValInvG) (hA : ValAgreeG) (hCR : CurRefUntypedG) {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat}
    {n : Nat} {typed : Bool} {w : Value} {hint given : Option Value} {st st' : MState} {bh : Nat} {v : Value}
    {T? : Option Value} {s : SState} {H : TyS}
    (hw : ValOpenKind w) (hue : UcEntry K typed st) (hm : ModeR st) (hp : Pre K ρ st) (hrt : RecTie K ρ st)
    (hr : Rel K ρ φ π st s)
    (hS : Strict.SGood K.dm K.Γ φ s) (hab : (Term.val w).absBelow st.absTy.size) (het : (Term.val w).EmbTyped K ρ st)
    (hec : EvalClean K.Γ st (.val w) hint) (hH : H = hintM K ρ hint ∨ (typed = false ∧ hint = none))
    (hok : (runT K ρ φ st.tailNext H (.val w) s).isSome)
    (h : Runs (Ochr.eval n typed (.val w) hint given) st bh (v, T?) st') :
    OutL K ρ φ π st st' s (runT K ρ φ st.tailNext H (.val w)) v T? (.val w) ∧ Kept st st' ∧ v.KindOf T? := by
  obtain ⟨rfl, hk, hme, hsz, -⟩ := hVI n typed w hint given st st' bh v T? hm h
  have he : EmbOk K.Γ v := hec.vals.1
  obtain ⟨⟨r, s'⟩, hx⟩ := Option.isSome_iff_exists.mp hok
  have hx' := hx
  rw [runT_val_def] at hx'
  have hsome : (strictVal K.dm.read v (meanV K ρ φ H v, { valT K ρ φ H v with label := none }) s).isSome := by
    rw [hx']; rfl
  obtain ⟨rfl, hs⟩ := strictVal_some hx'
  subst s'
  have hab' : ∀ τ, v.hasAbs τ = true → τ < st.absTy.size := fun τ h' => hab τ (by simpa [Term.anyAtom, Value.hasAbs] using h')
  refine outLK_of_outK (fun _ _ _ e => by cases e) ⟨OutG.of_kern (Kern.rfl' st) hk ?_, kept_of_valInv hk hme hsz,
    Value.KindOf.of_notBorrow fun l c e => EmbOk.not_borrow he l c e⟩
  refine ⟨ρ, K.Δ, π, _, s, ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩, hx,
    ?_, ?_, ?_, ⟨hp.ctx.of_eq rfl rfl, inv_pushEmb T? hp.inv he hab', asg_withTempT_reach hp.asg T? het⟩,
    rel_withTempT_emb hr he T?, rfl, TempsMean.refl _ _ _ _ _⟩
  · -- the meaning at the reference's own type is the meaning at its hint, at any future (no loan)
    have hl : ∀ l, v.hasLoanM l = true → (fun l => φ (π l)) l = φ l := fun l hl =>
      absurd (Value.hasLoan_of_hasLoanM hl) (by rw [EmbOk.hasLoan he l]; simp)
    exact (meanV_congr K ρ _ _ _ v hp.ctx.noLabel hl).trans
      (meanV_hintIndep K ρ φ v (topHintFree_of K.Γ v (EmbOk.wf10 he) (EmbOk.wf16 he)) _ _)
  · intro T hT hag
    cases hT
    exact hA K ρ φ π n typed v hint given st st' bh T s H hw hue hm hp hr hS het hec h hH hsome hag
      (fun g hw' hc => by subst hw'; exact absurd h (hCR n typed g hint given st st' bh T (hrt.on g hc)))
  · show none = (Value.heldLabel v).map π
    rw [heldLabel_of_emb he]; rfl

/-- A checked run has no boundary (`UcEntry`). -/
theorem uc_none_of_typed {K : RunCtx} {st : MState} (hue : UcEntry K true st) : K.uc = none := by
  unfold UcEntry at hue
  cases hu : K.uc with
  | none => rfl
  | some k => rw [hu] at hue; exact absurd hue.1 (by decide)

/-- **The step at the embedded values of one open kind** (`ValKindG P`), DERIVED from `ValInvG` (swept), `ValAgreeG`
(MIXED) and `ValRefG` (MODEL): the closed case at the checker's hint (the reference's success there from `ValRefG` at
a checked run, from the entry condition at an unchecked one); the open case at any hint where the reference succeeds. -/
theorem valKindG_of (hVI : ValInvG) (hA : ValAgreeG) (hR : ValRefG) (hCR : CurRefUntypedG) {P : Value → Prop}
    (hP : ∀ w, P w → ValOpenKind w) : ValKindG P := by
  intro K ρ φ n w hw
  refine ⟨?_, ?_⟩
  · intro st st' typed hint v T? s π hue hm htl hne htd hp hrt hr hS hv hab het hhb hec hnh hok hD given hgc bh h
    have hok' : (runT K ρ φ st.tailNext (hintM K ρ hint) (.val w) s).isSome := by
      cases typed with
      | false => exact hok rfl
      | true =>
        obtain ⟨rfl, -⟩ := hVI n true w hint given st st' bh v T? hm h
        rw [runT_val_def]
        exact hR K ρ φ π n v hint given st st' bh T? s (hP v hw) (uc_none_of_typed hue) hm hp hr hS hv het hhb hec h
    exact evalAt_val_core hVI hA hCR (hP w hw) hue hm hp hrt hr hS hab het hec (.inl rfl) hok' h
  · intro _ st st' H v T? s π hue hm hne htd hp hrt hr hS hv hab het hec hnh hok hD given hgc bh h
    exact evalAt_val_core hVI hA hCR (hP w hw) hue hm hp hrt hr hS hab het hec (.inr ⟨rfl, rfl⟩) hok h

/-- **`ValKindsG` DERIVED** (lead92, docs/31 D437) from the inversion and the two narrow facts. -/
theorem valKindsG_of (hVI : ValInvG) (hA : ValAgreeG) (hR : ValRefG) (hCR : CurRefUntypedG) : ValKindsG :=
  ⟨valKindG_of hVI hA hR hCR fun _ h => .inl h,
   valKindG_of hVI hA hR hCR fun _ h => .inr (.inl h),
   valKindG_of hVI hA hR hCR fun _ h => .inr (.inr (.inl h)),
   valKindG_of hVI hA hR hCR fun _ h => .inr (.inr (.inr (.inl h))),
   valKindG_of hVI hA hR hCR fun _ h => .inr (.inr (.inr (.inr (.inl h)))),
   valKindG_of hVI hA hR hCR fun _ h => .inr (.inr (.inr (.inr (.inr (.inl h))))),
   valKindG_of hVI hA hR hCR fun _ h => by
     rcases h with h | h
     · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
     · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h))))))⟩

/-- **`StepVal` DERIVED from four named facts** (lead92, docs/31 D437; lead93): `ValInvG` (CHECKER, swept V07/V08),
`ValAgreeG` (MIXED, its checker half swept VK01; restated at the function under check), `ValRefG` (MODEL at a checked
run, its checker half VK02; FALSE as stated, docs/31 D438), `CurRefUntypedG` (CHECKER, VK04). -/
theorem stepVal_of3 (hVI : ValInvG) (hA : ValAgreeG) (hR : ValRefG) (hCR : CurRefUntypedG) (K : RunCtx) (φ : Future) :
    StepVal K φ :=
  stepVal_of hVI (valKindsG_of hVI hA hR hCR) K φ

end Ochr.Meaning.Steps.Form.Master
