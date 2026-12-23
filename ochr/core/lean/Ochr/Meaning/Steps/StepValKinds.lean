import Ochr.Meaning.Steps.StepValDerive
import Ochr.Meaning.HintIndep
import Ochr.Meaning.Steps.DropOne
import Ochr.Meaning.Strict.VOk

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

/- (VC) `CurRefUntypedG` (fact 205) is DELETED (lead162, 22 December): the embedded value's step reads that the value is not
the function under check from its entry condition, `Term.CurHeadOnly` (`Steps.EntryC`; `CurHeadOnly.curVal_val`,
`CurHeadOnly.val_ne`), and `curVal_false_of_typed` with it. -/

/-- (UCH) **At a run that checks nothing, the function under check is reached only as an embedded head** (CHECKER;
lead149, 21 December; STATED; lead146's report §3 item 5): the head term's evaluation returns `.gfn g`, `g` under check
(on the [Rec] stack), only when the term is that value: no place, `.const` or call holds or returns it at such a run.
The reference's test at the bound (`Run.lean`'s `CurCallOk`) recognises the function under check by the head's SYNTAX,
`.val (.gfn g)`, so an untyped call of it through any other head would go untested. FALSE TODAY (row 298, sweep row
UH01): a sealed block's parameter holds the function at the block's untyped re-run (D187 K1(i)); the ruled repair is
D232 (ii) (a block names the function by its global, never as a parameter). -/
def UcCurHeadG : Prop :=
  ∀ (n : Nat) (f : Term) (hint given : Option Value) (g : String) (st st' : MState) (bh : Nat) (fv : Value)
    (fT : Option Value),
    st.recStack.any (·.fn == .gfn g) = true → (∀ v, f ≠ .val v) →
    Runs (Ochr.eval n false f hint given) st bh (fv, fT) st' → fv ≠ .gfn g

/-- **The table's sort of a function-type value is the checker's** (CHECKER, NOT PROVED, argued true; lead161, the
orchestrator's ruling R5, 22 December; `OPEN.md` row 302). Where the decision table agrees with the CURRENT state
(`DecTab D st`, whose `piSort` clause reads the capture-free form `withLive true (sortOf (.tPi [] t []))` at
`scopeState st sc`), the table's sort of the term `t` in the scope of the captures' recorded readings is the sort the
checker computes for the captured value `.tPi cs t rd` at that state. The scope is the checker's `capReadings cs rd`
(`Decide.lean`), which is also the reference's: `meanV`'s `.tPi` clause runs `t` from
`stateOf 0 (capsState (capsVals cs) (capsTys rd))`, whose `scopeOf` lists the same readings. What it rests on, a fact
of the checker alone (`DecisionsInst.lean`'s "piSort mismatch" obligation): the captured form reads a variable
`var i < |cs|` from its explicit scope, the capture-free form from the one frame `scopeState` builds; both read an
unknown's reading, an inductive's sort and a global's type at the same state `st`. NOT ENOUGH with `ProgTable` alone
(the table is the procedure's at SOME state: a domain naming an unknown is read at another state's unknowns). What
`ValAgreeG`'s case at a function-type value needs (lead160's state (P)); `ValAgreeG` takes `DecTab K.D st'`, which
its consumers hold (`EvalAt`). The READING MODE (lead164's (L), the orchestrator's ruling of 23 December; lead165):
FALSE without `st.liveScope = false`: with the flag set the checker's procedure reads a variable beyond the explicit
scope from the state's top frame (`Decide.placeDecl`'s `liveDecl`), where the table's form at `scopeState st sc` reads
`.other` (`t = Π(e : 0 = 1). var 1` at a state whose top frame's last binding reads `.sort 0`: the checker's sort 0,
the table's none). Its consumers hold the flag from `ModeR.liveScope`. -/
def PiSortTableG : Prop :=
  ∀ (D : Decisions) (st : MState) (fuel b l : Nat) (cs : List Value) (t : Term) (rd : List (DeclInfo × Value))
    (st' : MState),
    DecTab D st → st.liveScope = false → Runs (Ochr.sortOf fuel (.tPi cs t rd)) st b l st' →
    D.piSort ((rd.take cs.length).map (·.1)).reverse t = l

/-- (VA) **The type the checker returns at an embedded value means the reference's own type of it** (MIXED; lead92,
docs/31 D437): at a successful run of `.val w` returning `w` at `T`, against the reference's run at the checker's hint
(or, at an unchecked run handed none, at any hint where the reference succeeds), where the agreement is owed. The
checker half (the form of `T` by kind: a constructor value its own parameters, a type value its sort, a sealed
program its own typing, a closure its Π-type, a global its declared type, `⋆` the hint) is row VK01; the model half
(that form means `valT`) is unproved. RESTATED (lead118, 17 December): with the soundness premise, the embedded value
SOUND (`Strict.VOk`, at every run: since lead123 from the step's own entry, `EntryC`'s `Strict.ValsE`). As stated before it
was FALSE (lead115) at an embedded closure whose code is erased and whose recorded Π is false; `VOk`'s `CloPiOk`
excludes it. DERIVED at a closure whose code is a `fix` (`valAgreeG_of`, `Steps/ValAgreeClo.lean`); the other kinds are
the residue `ValAgreeRestG`. ITS CLASS since lead170 (the orchestrator's ruling (1), 23 December): not `⋆` or `⊥` at a
DEFERRED hint (`ValDeferredHole`, StepValDerive.lean): FALSE there as first stated (lead164's (H)); no run of the suite
meets it (sweep row VK01d). -/
def ValAgreeG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (n : Nat) (typed : Bool) (w : Value)
    (hint given : Option Value) (st st' : MState) (bh : Nat) (T : Value) (s : SState) (H : TyS),
    ValOpenKind w → UcEntry K typed st → ModeR st → Pre K ρ st → Rel K ρ φ π st s → Strict.SGood K.dm K.Γ φ s →
    (Term.val w).EmbTyped K ρ st → EvalClean K.Γ st (.val w) hint →
    -- lead118: the embedded value is sound
    (Term.val w).valsOk (Strict.VOk K ρ φ true) →
    Runs (Ochr.eval n typed (.val w) hint given) st bh (w, some T) st' →
    -- lead161 (the orchestrator's ruling R5, 22 December): the table agrees with the checker at the run's end (`DecTab`,
    -- which every consumer holds through `EvalAt`/`EvalAtO`); with `ProgTable` alone the table is the procedure's at SOME
    -- state, and lead160's state (P) (a function-type value, the table's `piSort` against the checker's `sortOf`) stands
    DecTab K.D st' →
    (H = hintM K ρ hint ∨ (typed = false ∧ hint = none)) →
    (strictVal K.dm.read w (meanV K ρ φ H w, { valT K ρ φ H w with label := none }) s).isSome →
    AgreeOwed K w →
    -- RESTATED (lead93, RULING-93-4): not the function under check, which the checker types by its DECLARED Π and the
    -- model by the stage's WEAKENED Π (`GlobalsOk.memBelow`); as first stated FALSE there (owed at no run of the suite)
    (∀ g, w = .gfn g → K.cur.map (·.1) ≠ some g) →
    -- lead140 (the orchestrator's ruling, 19 December): not a block head; at EVERY run since lead158 (the ruling (C)
    -- of 22 December: lead157's state (C), an erased typed block head with a false Π at an untyped call's head: the
    -- checker types it by its Π, the reference erases it); the class both `stepVal_of3` and `stepVal_untyped` cover
    ¬ Strict.BlockHeadV w →
    -- lead170 (the orchestrator's ruling (1), 23 December): a CLASS restriction: not `⋆` or `⊥` at a DEFERRED hint
    -- (lead164's (H): the checker forces the hint at arguments no premise makes members of their domains)
    ¬ ValDeferredHole w hint →
    (Value.tyS K.dm K.M K.Γ ρ T).m = (valT K ρ φ H w).m

/-- **The kinds of embedded value at which the reference's `.val` test can FAIL** (lead109): `⋆` (good at the hint), a
constructor value (a member of its type, its meaning not `err`), a closure and a sealed program (their meaning not
`err`; a sealed program good at the type it gets), `&A` (its meaning `A`'s: good at its universe only where `A` means a
type) and a Π-type value (its meaning its code's run: good at its universe where that run returns a canonical code or
fails). At every other open kind the test passes at every hint from every state (`strictVal_isSome_of_not_refKind`). -/
def ValRefKind (w : Value) : Prop :=
  w = .proof ∨ (∃ ty c h ps fs, w = .ind ty c h ps fs) ∨ (∃ cs t rd, w = .clo cs t rd) ∨ (∃ t, w = .sealed t) ∨
    (∃ A, w = .tRef A) ∨ (∃ cs t rd, w = .tPi cs t rd)

/-- (VR) **At a CHECKED run the reference's `.val` succeeds, at the kinds where its test can fail** (MODEL, with the
checker's run as a premise; lead92, docs/31 D437; RESTATED by lead109 to the kinds of `ValRefKind`: at the other open
kinds it is PROVED, `strictVal_isSome_of_not_refKind`): its tests at the value (`strictVal`) pass at the checker's hint.
At an unchecked run it is `EvalAt`'s entry condition. STILL FALSE AS STATED at each of its kinds (lead109, by kind; the
entry condition `valsOk ValsP` does not give it: `ValsP` is the fundamental lemma at `.val v`, "IF the reference's run
succeeds THEN its result is good", which a value whose run always fails meets vacuously): from the empty state, `⋆` at
the hint `0 = 1`; `Box.mk(())` with its parameter written `Nat` (the checker types it `Box(Nat)` unread, `valType?`'s
D49 (4)), or a parameterless declaration's constructor with an ill-typed field (`indValType?` reads no field); a
closure whose capture is no member of its recorded type (meaning `err`; the checker types it by its Π unread); a sealed
program whose run fails (the checker reads its type off its text, D182); `&0` (the checker's `sortOf` reads `&_` as
`Sort 1` unread; the reference's meaning `0` is no type). What the entry would have to carry, by kind: the hint's
proposition true at `⋆`; membership of its type at a constructor value; captures members and the code's run succeeding
at a closure; the run succeeding with a whole value good at its type at a sealed program; `A` a type at `&A`; the code's
run returning a canonical code at a Π-type value (not settled: no counterexample found, no theorem that the reference
builds only canonical codes). The checker half (which kinds a checked run meets, and `⋆`'s hint a proposition) is row
VK02. RESTATED (lead117): it takes the embedded value SOUND (`Strict.VOk`, lead116's invariant), which carries exactly
what the entry had to carry at the sealed program, the closure, the constructor value with written parameters, `&A` and
the Π-type value; DERIVED (`valRefG_of`) from the lemmas at those kinds (PROVED) and `ValRefRestG` (the kinds left:
`⋆`, a constructor value with no parameters written, a block head (untyped or typed, lead126)). -/
def ValRefG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (n : Nat) (w : Value)
    (hint given : Option Value) (st st' : MState) (bh : Nat) (T? : Option Value) (s : SState),
    ValRefKind w →
    -- lead140 (the orchestrator's ruling, 19 December): a CLASS restriction, not an entry condition: the embedded
    -- value is not a block head (FALSE AS STATED there, row 238: an untyped block head always means the error value)
    ¬ Strict.BlockHeadV w →
    K.uc = none → ModeR st → Pre K ρ st → Rel K ρ φ π st s → Strict.SGood K.dm K.Γ φ s →
    (Term.val w).valsOk (Strict.ValsP K ρ φ) →
    -- lead117: the embedded value is SOUND (`Strict.VOk`; since lead123 supplied by the step's entry, `EntryC`, `vok_of_E`)
    (Term.val w).valsOk (Strict.VOk K ρ φ true) →
    (Term.val w).EmbTyped K ρ st → HintBelow hint st.absTy.size →
    EvalClean K.Γ st (.val w) hint →
    Runs (Ochr.eval n true (.val w) hint given) st bh (w, T?) st' →
    (strictVal K.dm.read w (meanV K ρ φ (hintM K ρ hint) w,
      { valT K ρ φ (hintM K ρ hint) w with label := none }) s).isSome

/-- **A canonical type is good at its own universe** (lead109): `tyUniv` gives the universe of its level, of which a
canonical code of that level is a member (levels 0 to 2), or the error type (no level, or level 3), where a type is
good as a value with no data. -/
theorem valGood_ty_canon (R : DataRead) (x : Sem) (hx : ∃ T, x = .ty T ∧ T.Canon) :
    ValGood R (x, { tyUniv x with label := none }) := by
  obtain ⟨T, rfl, hc⟩ := hx
  have herr : ∀ U : TyS, U.m = TyM.err → ValGood R (.ty T, { U with label := none }) :=
    fun U hU => .inr (.inr ⟨hU, .inl ⟨T, rfl⟩⟩)
  have hin : ∀ X : TyM, Sem.ty T ∈ₛ[R] X → ValGood R (.ty T, { TyS.plain X with label := none }) :=
    fun X h => .inl h
  simp only [tyUniv]
  cases hl : T.level with
  | none => exact herr _ rfl
  | some l =>
    match l, hl with
    | 0, hl =>
      refine hin _ ?_
      cases T with
      | t0 A c => cases c with
        | prop P => exact Strict.ty_univ0_mem P
        | data d r B => simp only [TyM.level, Code0.level] at hl; split at hl <;> simp at hl
        | _ => simp [TyM.level, Code0.level] at hl
      | t1 A c => cases c with
        | lift => exact hc.elim
        | _ => simp [TyM.level, Code1.level] at hl
      | t2 A c => cases c with
        | lift => exact hc.elim
        | _ => simp [TyM.level, Code2.level] at hl
    | 1, hl =>
      refine hin _ ?_
      cases T with
      | t0 A c => exact Strict.ty_univ1_mem c hl
      | t1 A c => cases c with
        | lift => exact hc.elim
        | _ => simp [TyM.level, Code1.level] at hl
      | t2 A c => cases c with
        | lift => exact hc.elim
        | _ => simp [TyM.level, Code2.level] at hl
    | 2, hl =>
      refine hin _ ?_
      cases T with
      | t0 A c => cases c with
        | data d r B => simp only [TyM.level, Code0.level] at hl; split at hl <;> simp at hl
        | _ => simp [TyM.level, Code0.level] at hl
      | t1 A c => cases c with
        | lift => exact hc.elim
        | _ => exact Strict.ty_univ2_mem _ hl
      | t2 A c => cases c with
        | lift => exact hc.elim
        | _ => simp [TyM.level, Code2.level] at hl
    | l + 3, _ => exact herr _ rfl


/-- A data type's code is canonical. -/
theorem tyR_canon (dm : DataModel) (d : IndDecl) (r : Rec) : (dm.tyR d r).Canon := by
  unfold DataModel.tyR; split <;> trivial

/-! ## `ValRefG` at the kinds a SOUND value carries (lead117; PROVED)

At each kind, the reference's `.val` test passes at EVERY hint, from every state, at a sound value (`Strict.VOk`). -/

section
variable {K : RunCtx} {ρ : Assignment} {φ : Future}

/-- **A sound sealed program passes the reference's `.val` test** (PROVED): its run succeeds whole, not `err`, in its own
type (`SealedOk`), so its meaning is the run's value and the test is that membership. -/
theorem valRef_sealed {t : Term} (hv : Strict.VOk K ρ φ true (.sealed t)) (H : TyS) (s : SState) :
    (strictVal K.dm.read (.sealed t) (meanV K ρ φ H (.sealed t),
      { valT K ρ φ H (.sealed t) with label := none }) s).isSome := by
  obtain ⟨v, R, s', hrun, hwh, hne, hmem⟩ := hv.2.2 H
  have hm : meanV K ρ φ H (.sealed t) = v := by rw [meanV, hrun]; exact if_pos hwh
  have hT : valT K ρ φ H (.sealed t) = R := by simp only [valT, hrun]
  rw [hm, hT]
  simp only [strictVal]
  split
  · exact absurd ‹_› hne
  · split
    · rfl
    · exact absurd (Or.inl hmem) ‹_›

/-- **A sound closure that is not a block head (untyped or typed, lead126) passes the test** (PROVED): its code runs in its captures'
frame to a value that is not `err` (`CloRunOk`), which is its meaning. -/
theorem valRef_clo {cs : List Value} {t : Term} {rd : List (DeclInfo × Value)}
    (hv : Strict.VOk K ρ φ true (.clo cs t rd)) (hh : ¬ Strict.BlockHead cs t) (H : TyS) (s : SState) :
    (strictVal K.dm.read (.clo cs t rd) (meanV K ρ φ H (.clo cs t rd),
      { valT K ρ φ H (.clo cs t rd) with label := none }) s).isSome := by
  rcases hv.2.2.2.2 with ⟨hu, -⟩ | ⟨⟨hcap, v, R, s', hrun, hne, -⟩, -⟩
  · exact absurd hu hh
  have hm : meanV K ρ φ H (.clo cs t rd) = v := by rw [Strict.meanV_clo', if_pos hcap, hrun]
  rw [hm]
  simp only [strictVal]
  split
  · exact absurd ‹_› hne
  · rfl

/-- **A sound constructor value with written parameters passes the test** (PROVED): closed, it is a member of its own
type and not `err` (`IndOk`), which is the strict test. -/
theorem valRef_ind {ty : String} {c : Nat} {h : Hint} {ps fs : List Value}
    (hv : Strict.VOk K ρ φ true (.ind ty c h ps fs)) (hw : Strict.WrittenPs K ty ps) (H : TyS) (s : SState) :
    (strictVal K.dm.read (.ind ty c h ps fs) (meanV K ρ φ H (.ind ty c h ps fs),
      { valT K ρ φ H (.ind ty c h ps fs) with label := none }) s).isSome := by
  obtain ⟨hne, hmem⟩ := hv.2.2.1 rfl hw H
  simp only [strictVal]
  split
  · exact absurd ‹_› hne
  · unfold SM.strictS
    simp only [pure]
    split
    · rfl
    · exact absurd hmem ‹_›

/-- **A sound `&A` passes the test** (PROVED): `A` means a canonical type, good at its own universe
(`valGood_ty_canon`). -/
theorem valRef_tRef {A : Value} (hv : Strict.VOk K ρ φ true (.tRef A)) (H : TyS) (s : SState) :
    (strictVal K.dm.read (.tRef A) (meanV K ρ φ H (.tRef A),
      { valT K ρ φ H (.tRef A) with label := none }) s).isSome := by
  have hx : ∃ T, meanV K ρ φ H (.tRef A) = .ty T ∧ T.Canon := by
    obtain ⟨T, hT, hc, -⟩ := hv.2.1; rw [meanV]; exact ⟨T, hT, hc⟩
  rw [valT_tyUniv _ rfl]
  simp only [strictVal]
  split
  · rfl
  · exact absurd (valGood_ty_canon _ _ hx) ‹_›

/-- **A sound Π-type value passes the test** (PROVED, from `VOk`'s `.tPi` clause: the value means a type, `MeansTy`,
lead161's R3; was `PiCanon`, lead116). -/
theorem valRef_tPi {cs : List Value} {t : Term} {rd : List (DeclInfo × Value)}
    (hv : Strict.VOk K ρ φ true (.tPi cs t rd)) (H : TyS) (s : SState) :
    (strictVal K.dm.read (.tPi cs t rd) (meanV K ρ φ H (.tPi cs t rd),
      { valT K ρ φ H (.tPi cs t rd) with label := none }) s).isSome := by
  have hx : ∃ T, meanV K ρ φ H (.tPi cs t rd) = .ty T ∧ T.Canon := by
    obtain ⟨T, hT, hc, -⟩ := hv.2.2.2.2
    refine ⟨T, ?_, hc⟩
    rw [Strict.meanV_tPi']; rw [Strict.meanV_tPi'] at hT; exact hT
  rw [valT_tyUniv _ rfl]
  simp only [strictVal]
  split
  · rfl
  · exact absurd (valGood_ty_canon _ _ hx) ‹_›

end

/-- **The kinds `VOk` does not carry to the test** (lead117): `⋆` (its soundness is where it sits: lead116's `TokOk`,
`TokHint`, the checker sweep `TokAscribed`), a constructor value with no parameters written whose declaration has some
(its record read off the hint), a block head (untyped or typed, lead126) (`VOk` asks only `CloGood` of its meaning). -/
def ValRefRestKind (K : RunCtx) (w : Value) : Prop :=
  w = .proof ∨ (∃ ty c h ps fs, w = .ind ty c h ps fs ∧ ¬ Strict.WrittenPs K ty ps)

/-- (VR, the rest) **`ValRefG` at the kinds `VOk` does not carry** (MODEL with a checker premise; lead117, row 238;
STATED): `ValRefG`'s statement at `ValRefRestKind`. At `⋆` it is still FALSE AS STATED by lead109's state (the hint
`0 = 1`); what it needs there is `TokHint`. -/
def ValRefRestG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (n : Nat) (w : Value)
    (hint given : Option Value) (st st' : MState) (bh : Nat) (T? : Option Value) (s : SState),
    ValRefRestKind K w → K.uc = none → ModeR st → Pre K ρ st → Rel K ρ φ π st s → Strict.SGood K.dm K.Γ φ s →
    (Term.val w).valsOk (Strict.ValsP K ρ φ) → (Term.val w).valsOk (Strict.VOk K ρ φ true) →
    (Term.val w).EmbTyped K ρ st → HintBelow hint st.absTy.size →
    EvalClean K.Γ st (.val w) hint →
    Runs (Ochr.eval n true (.val w) hint given) st bh (w, T?) st' →
    (strictVal K.dm.read w (meanV K ρ φ (hintM K ρ hint) w,
      { valT K ρ φ (hintM K ρ hint) w with label := none }) s).isSome

/-- **`ValRefG` DERIVED** (lead117) from the kind lemmas (PROVED: `valRef_sealed`, `valRef_clo`, `valRef_ind`,
`valRef_tRef`, `valRef_tPi`) and `ValRefRestG` (the kinds left). -/
theorem valRefG_of (hRest : ValRefRestG) : ValRefG := by
  intro K ρ φ π n w hint given st st' bh T? s hk hnb huc hm hp hr hS hv hvok het hhb hec h
  have hw : Strict.VOk K ρ φ true w := hvok.1
  have rest : ValRefRestKind K w → _ := fun hk' =>
    hRest K ρ φ π n w hint given st st' bh T? s hk' huc hm hp hr hS hv hvok het hhb hec h
  rcases hk with rfl | ⟨ty, c, hd, ps, fs, rfl⟩ | ⟨cs, t, rd, rfl⟩ | ⟨t, rfl⟩ | ⟨A, rfl⟩ | ⟨cs, t, rd, rfl⟩
  · exact rest (.inl rfl)
  · by_cases hwp : Strict.WrittenPs K ty ps
    · exact valRef_ind hw hwp _ s
    · exact rest (.inr ⟨ty, c, hd, ps, fs, rfl, hwp⟩)
  · by_cases hu : Strict.BlockHead cs t
    · exact absurd ⟨cs, t, rd, rfl, hu⟩ hnb
    · exact valRef_clo hw hu _ s
  · exact valRef_sealed hw _ s
  · exact valRef_tRef hw _ s
  · exact valRef_tPi hw _ s

/-- **At the open kinds outside `ValRefKind` the reference's `.val` test passes at every hint from every state**
(lead109; PROVED): a number, a global (the function under check included), `⊥` type themselves untested; `Nat`,
`Unit`, `Eq(A, a, b)`, `Sort l` and `D(ps)` mean canonical codes (or `err`), good at their own universe. -/
theorem strictVal_isSome_of_not_refKind (K : RunCtx) (ρ : Assignment) (φ : Future) (H : TyS) (w : Value) (s : SState)
    (hw : ValOpenKind w) (hk : ¬ ValRefKind w) :
    (strictVal K.dm.read w (meanV K ρ φ H w, { valT K ρ φ H w with label := none }) s).isSome := by
  have hty : ∀ v : Value, v.isTyVal = true → (∃ T, meanV K ρ φ H v = .ty T ∧ T.Canon) →
      (strictVal K.dm.read v (meanV K ρ φ H v, { valT K ρ φ H v with label := none }) s).isSome := by
    intro v hv hc
    have hg := valGood_ty_canon K.dm.read _ hc
    rw [← valT_tyUniv v hv] at hg
    cases v <;> simp only [Value.isTyVal, Bool.false_eq_true] at hv <;> simp [strictVal, hg]
  rcases hw with ⟨ty, c, h, ps, fs, rfl⟩ | hv | ⟨t, rfl⟩ | rfl | ⟨cs, t, rd, rfl⟩ | ⟨g, rfl⟩ | ⟨u, rfl, -⟩ | rfl
  · exact absurd (.inr (.inl ⟨_, _, _, _, _, rfl⟩)) hk
  · refine hty w hv ?_
    cases w <;> simp only [Value.isTyVal, Bool.false_eq_true] at hv
    · refine ⟨_, by rw [meanV], ?_⟩; trivial
    · refine ⟨_, by rw [meanV], ?_⟩; trivial
    · rw [meanV]; split <;> exact ⟨_, rfl, by trivial⟩
    · exact absurd (.inr (.inr (.inr (.inr (.inl ⟨_, rfl⟩))))) hk
    · exact absurd (.inr (.inr (.inr (.inr (.inr ⟨_, _, _, rfl⟩))))) hk
    · rename_i l
      refine ⟨_, by rw [meanV], ?_⟩
      rcases l with _ | _ | _ | l <;> trivial
    · rw [meanV]
      split
      · split
        · exact ⟨_, rfl, tyR_canon _ _ _⟩
        · exact ⟨_, rfl, by trivial⟩
      · exact ⟨_, rfl, by trivial⟩
  · exact absurd (.inr (.inr (.inr (.inl ⟨_, rfl⟩)))) hk
  · exact absurd (.inl rfl) hk
  · exact absurd (.inr (.inr (.inl ⟨_, _, _, rfl⟩))) hk
  · simp [strictVal, pure]
  · simp [strictVal, pure]
  · simp [strictVal, pure]

/-! ## `ValAgreeG`'s MODEL half, by kind (lead109)

Each lemma: where the checker returns the kind's FORM (`ValAgreeG`'s checker half, row VK01), that form means the
reference's own type of the value (`valT`). A kind that leans on another fact takes it as a named premise. -/

/-- (`⋆`, `⊥`) **The form is the hint, not deferred**: it means the reference's type, the hint's meaning. -/
theorem valAgree_model_hint {K : RunCtx} {ρ : Assignment} {φ : Future} {w : Value} (hw : w = .proof ∨ w = .bot)
    {typed : Bool} {hint : Option Value} {T : Value} {H : TyS} (hT : hint = some T) (hd : deferredHint? T = none)
    (hH : H = hintM K ρ hint ∨ (typed = false ∧ hint = none)) :
    (Value.tyS K.dm K.M K.Γ ρ T).m = (valT K ρ φ H w).m := by
  subst hT
  rcases hH with rfl | ⟨-, h⟩
  · rcases hw with rfl | rfl <;> (show _ = (hintM K ρ (some T)).m; simp only [hintM, hd])
  · cases h

/-- (a number `S u`) **The form is `Nat`**. -/
theorem valAgree_model_succ {K : RunCtx} {ρ : Assignment} {φ : Future} {H : TyS} (u : Value) :
    (Value.tyS K.dm K.M K.Γ ρ .tNat).m = (valT K ρ φ H (.succ u)).m := rfl

/-- (a type value) **The form is `Sort l` at the checker's sort `l`**: it means the reference's type, the universe of
the value's meaning's level, by `SortLevelG` (the named premise the row gives). -/
theorem valAgree_model_tyVal (hSL : SortLevelG) {K : RunCtx} {ρ : Assignment} {φ : Future} {H : TyS} {w : Value}
    {st st' : MState} {fuel bh l : Nat} (hp : Pre K ρ st) (hw : w.isTyVal = true) (het : (Term.val w).EmbTyped K ρ st)
    (hs : Runs (Ochr.sortOf fuel w) st bh l st') :
    (Value.tyS K.dm K.M K.Γ ρ (.sort l)).m = (valT K ρ φ H w).m := by
  rw [valT_tyUniv w hw, hSL K ρ φ st st' fuel bh l w H hp hw het hs]
  rfl

/-- (a constructor value, `EmbOk`: its declaration known, not bare) **The form is the type value of its own
parameters, `D(ps)`**: both mean `D` at the parameters' meanings where they are well formed (`paramsOk`), `err`
otherwise; the parameters hold no loan, so the future does not matter. -/
theorem valAgree_model_ind {K : RunCtx} {ρ : Assignment} {φ : Future} {H : TyS} {ty : String} {c : Nat} {h : Hint}
    {ps fs : List Value} (hK : ∀ n, (K.C.global n).2.label = none) (he : EmbOk K.Γ (.ind ty c h ps fs)) :
    (Value.tyS K.dm K.M K.Γ ρ (.tInd ty ps)).m = (valT K ρ φ H (.ind ty c h ps fs)).m := by
  have htop : embBad K.Γ (.ind ty c h ps fs) = false := by
    have h' := he; unfold EmbOk Value.anyAtom at h'; simp only [Bool.or_eq_false_iff] at h'; exact h'.1
  simp only [embBad, Bool.or_eq_false_iff] at htop
  have hbare := htop.1.1.1.1.2
  have hdata := htop.2
  have hl : ∀ l, (Value.tInd ty ps).hasLoanM l = true → (fun _ => Sem.err) l = φ l := fun l hl' => by
    have hi : (Value.ind ty c h ps fs).hasLoanM l = true := by
      unfold Value.hasLoanM Value.anyAtom at hl' ⊢
      simp only [Bool.or_eq_true] at hl' ⊢
      rcases hl' with h1 | h1
      · cases h1
      · exact .inr (.inl h1)
    exact absurd (Value.hasLoan_of_hasLoanM hi) (by rw [EmbOk.hasLoan he l]; simp)
  show (Value.mean K.dm (codeMeaning K) K.Γ ρ (fun _ => .err) (.plain TyM.err) (.tInd ty ps)).asTy =
    (valT K ρ φ H (.ind ty c h ps fs)).m
  rw [meanV_eq_mean, meanV_congr K ρ _ φ _ _ hK hl, meanV]
  cases hd : K.Γ.find? (·.name == ty) with
  | none => simp [dataCtorBad, hd] at hdata
  | some d =>
    have hnb : (ps.isEmpty && !d.params.isEmpty) = false := by
      cases ps with
      | nil => simpa [Value.bareCtor, hd] using hbare
      | cons _ _ => rfl
    simp only [valT, hd, hnb]
    split <;> rfl

/-- (a global other than the function under check) **The form is its declared type** (`lookupGlobal`'s, read off
the state's globals): it means `K.C`'s type of the global, by `GlobalsOk.ty` (from `Pre`). At the function under
check the agreement is not owed (`ValAgreeG`'s premise, RULING-93-4). -/
theorem valAgree_model_gfn {K : RunCtx} {ρ : Assignment} {φ : Future} {H : TyS} {st : MState} {g : String} {gd : GDef}
    (hG : GlobalsOk K st) (hf : st.globals.find? (·.name == g) = some gd) (hc : K.cur.map (·.1) ≠ some g) :
    (Value.tyS K.dm K.M K.Γ ρ gd.ty).m = (valT K ρ φ H (.gfn g)).m := by
  show (Value.mean K.dm (codeMeaning K) K.Γ ρ (fun _ => .err) (.plain TyM.err) gd.ty).asTy = (K.C.global g).2.m
  rw [meanV_eq_mean, hG.ty g gd hf hc ρ]
  rfl

/-- (a closure whose code is a `fix`) **The form is its Π-type**: where the reference's `.val` succeeds (the captures
members of their recorded types, the code's run succeeding) and the code is NOT ERASED at the captures' frame (the
named premise `hfl`), the code's run returns the Π-type's code, which the Π-type value means (the `.fix` clause tests
`PiOk` as `.pi` does, lead94). At an erased code the reference types the closure `True`, its Π a proposition: equal
only where that proposition holds. The captures and the code hold no loan (`EmbOk`): the future does not matter. -/
theorem valAgree_model_clo {K : RunCtx} {ρ : Assignment} {φ : Future} {H : TyS} {cs : List Value} {self : Hint}
    {hs : List Hint} {ds : List Term} {c : Term} {dec : Option Nat} {body : Term} {rd : List (DeclInfo × Value)}
    {s : SState} (hK : ∀ n, (K.C.global n).2.label = none) (he : EmbOk K.Γ (.clo cs (.fix self hs ds c dec body) rd))
    (hfl : (K.D.flags (scopeOf (stateOf 0 (capsState (capsVals K ρ φ cs) (capsTys K ρ φ rd))))
      (.fix self hs ds c dec body)).2 = false)
    (hsv : (strictVal K.dm.read (.clo cs (.fix self hs ds c dec body) rd)
      (meanV K ρ φ H (.clo cs (.fix self hs ds c dec body) rd),
       { valT K ρ φ H (.clo cs (.fix self hs ds c dec body) rd) with label := none }) s).isSome) :
    (Value.tyS K.dm K.M K.Γ ρ (.tPi cs (.pi hs ds c) rd)).m =
      (valT K ρ φ H (.clo cs (.fix self hs ds c dec body) rd)).m := by
  have hl : ∀ l, (Value.tPi cs (.pi hs ds c) rd).hasLoanM l = true → (fun _ => Sem.err) l = φ l := fun l hl' => by
    have hi : (Value.clo cs (.fix self hs ds c dec body) rd).hasLoanM l = true := by
      unfold Value.hasLoanM at hl' ⊢
      simp only [Value.anyAtom, Term.anyAtom] at hl' ⊢
      cases hA : Value.anyAtomList (· == Value.loan l) cs <;> cases hB : Term.anyAtomList (· == Value.loan l) ds <;>
        cases hC : c.anyAtom (· == Value.loan l) <;> cases hD : Value.anyAtomRd (· == Value.loan l) rd <;>
        simp_all [BEq.beq, Value.beq]
    exact absurd (Value.hasLoan_of_hasLoanM hi) (by rw [EmbOk.hasLoan he l]; simp)
  show (Value.mean K.dm (codeMeaning K) K.Γ ρ (fun _ => .err) (.plain TyM.err) (.tPi cs (.pi hs ds c) rd)).asTy = _
  rw [meanV_eq_mean, meanV_congr K ρ _ φ _ _ hK hl]
  simp only [strictVal] at hsv
  rw [meanV] at hsv
  rw [meanV]
  rcases Classical.em (CapsOk K.dm.read (capsVals K ρ φ cs) (capsTys K ρ φ rd)) with hc | hc
  rotate_left
  · simp [hc] at hsv
  rw [if_pos hc] at hsv ⊢
  cases hr : runT K ρ φ false (.plain TyM.err) (.fix self hs ds c dec body)
      (stateOf 0 (capsState (capsVals K ρ φ cs) (capsTys K ρ φ rd))) with
  | none => simp [hr] at hsv
  | some x =>
    obtain ⟨⟨v, R⟩, s'⟩ := x
    simp only [valT, hr]
    rw [run_pi_def]
    rw [run_fix_def] at hr
    simp only [SM.erasedIf, hfl, Bool.false_eq_true, if_false, SM.stmtIf] at hr
    split at hr
    all_goals
      split at hr
      · rename_i hPF
        rw [if_pos hPF.1]
        simp only [SM.strictS] at hr
        split at hr
        · have h2 := congrArg (fun o => o.map (fun x => x.1.2.m)) hr
          simp only [Option.map] at h2
          simp only [Sem.asTy]
          first | exact (Option.some.inj h2).symm | exact Option.some.inj h2 | simp_all
        · simp at hr
      · simp at hr

/-- An embedded value holds no borrow label. -/
theorem heldLabel_of_emb {Γ : List IndDecl} {v : Value} (he : EmbOk Γ v) : Value.heldLabel v = none := by
  cases v with
  | borrow l w => exact absurd rfl (EmbOk.not_borrow he l w)
  | _ => rfl

/-- **An embedded value, sound at the step's own future, is sound at every typed future the relation compares at**
(lead127's `EmbVokG`, PROVED by lead130 from `Strict.vok_of_noLoan`): an embedded value names no label (`EmbOk`), so
its soundness reads the future at no loan and holds at every future if at one (under the context condition `hK`,
`CtxOk.noLabel`). -/
theorem embVok {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {s : SState} {v : Value}
    (hK : ∀ n, (K.C.global n).2.label = none) (he : EmbOk K.Γ v) (h : Strict.VOk K ρ φ true v) :
    VokAt K ρ φ π s true v := fun _ _ =>
  Strict.vok_of_noLoan hK (fun l => by
    cases hl : v.hasLoanM l
    · rfl
    · exact absurd (Value.hasLoan_of_hasLoanM hl) (by rw [EmbOk.hasLoan he l]; simp)) h _

/-- **The step at an embedded value of an open kind, at the reference's hint `H`** (PROVED from `ValInvG` and
`ValAgreeG`, given the reference's success at `H`): the core both cases of the general statement share. -/
theorem evalAt_val_core (hVI : ValInvG) (hA : ValAgreeG) {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat}
    {n : Nat} {typed : Bool} {w : Value} {hint given : Option Value} {st st' : MState} {bh : Nat} {v : Value}
    {T? : Option Value} {s : SState} {H : TyS}
    (hw : ValOpenKind w) (hue : UcEntry K typed st) (hm : ModeR st) (hp : Pre K ρ st) (hrt : RecTie K ρ st)
    (hr : Rel K ρ φ π st s)
    (hS : Strict.SGood K.dm K.Γ φ s) (hab : (Term.val w).absBelow st.absTy.size) (het : (Term.val w).EmbTyped K ρ st)
    (hcho : (Term.val w).CurHeadOnly K) (hec : EvalClean K.Γ st (.val w) hint) (hvok : (Term.val w).valsOk (Strict.VOk K ρ φ true))
    (hH : H = hintM K ρ hint ∨ (typed = false ∧ hint = none))
    (hok : (runT K ρ φ st.tailNext H (.val w) s).isSome)
    (h : Runs (Ochr.eval n typed (.val w) hint given) st bh (v, T?) st') (hD : DecTab K.D st')
    (hnb : ¬ Strict.BlockHeadV w) (hdh : ¬ ValDeferredHole w hint) :
    OutL K ρ φ π st st' s (runT K ρ φ st.tailNext H (.val w)) v T? (.val w) ∧ Kept st st' ∧ v.KindOf T? := by
  obtain ⟨rfl, hk, hme, hsz, -⟩ := hVI n typed w hint given st st' bh v T? hm hdh h
  have he : EmbOk K.Γ v := hec.vals.1
  obtain ⟨⟨r, s'⟩, hx⟩ := Option.isSome_iff_exists.mp hok
  have hx' := hx
  rw [runT_val_def' (hv := curVal_of_runT_val (by rw [hx']; rfl))] at hx'
  have hsome : (strictVal K.dm.read v (meanV K ρ φ H v, { valT K ρ φ H v with label := none }) s).isSome := by
    rw [hx']; rfl
  obtain ⟨rfl, hs⟩ := strictVal_some hx'
  subst s'
  have hab' : ∀ τ, v.hasAbs τ = true → τ < st.absTy.size := fun τ h' => hab τ (by simpa [Term.anyAtom, Value.hasAbs] using h')
  refine outLK_of_outK (fun _ _ _ e => by cases e) ⟨OutG.of_kern (Kern.rfl' st) hk ?_, kept_of_valInv hk hme hsz,
    Value.KindOf.of_notBorrow fun l c e => EmbOk.not_borrow he l c e⟩
  refine ⟨ρ, K.Δ, π, _, s, ⟨Nat.le_refl _, Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩, hx,
    ?_, ?_, ?_, ⟨hp.ctx.of_eq rfl rfl, inv_pushEmb T? hp.inv he hab', asg_withTempT_reach hp.asg T? het⟩,
    rel_withTempT_emb hr he T? (embVok hp.ctx.noLabel he hvok.1), rfl, TempsMean.refl _ _ _ _ _⟩
  · -- the meaning at the reference's own type is the meaning at its hint, at any future (no loan)
    have hl : ∀ l, v.hasLoanM l = true → (fun l => φ (π l)) l = φ l := fun l hl =>
      absurd (Value.hasLoan_of_hasLoanM hl) (by rw [EmbOk.hasLoan he l]; simp)
    exact (meanV_congr K ρ _ _ _ v hp.ctx.noLabel hl).trans
      (meanV_hintIndep K ρ φ v (topHintFree_of K.Γ v (EmbOk.wf10 he) (EmbOk.wf16 he)) _ _)
  · intro T hT hag
    cases hT
    exact hA K ρ φ π n typed v hint given st st' bh T s H hw hue hm hp hr hS het hec hvok h hD hH hsome hag
      -- lead162: the value is not the function under check, by the entry condition (fact 205 is deleted)
      hcho.val_ne hnb hdh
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
theorem valKindG_of (hVI : ValInvG) (hA : ValAgreeG) (hR : ValRefG) {P : Value → Prop}
    (hP : ∀ w, P w → ValOpenKind w) (hNB : ∀ w, P w → ¬ Strict.BlockHeadV w) : ValKindG P := by
  intro K ρ φ n w hw
  refine ⟨?_, ?_⟩
  · intro st st' typed hint v T? s π hdh hue hm htl hne htd hp hrt hr hS hv hab het hcho hhb hec hnh hok hD given hgc bh h
    have hok' : (runT K ρ φ st.tailNext (hintM K ρ hint) (.val w) s).isSome := by
      cases typed with
      | false => exact hok rfl
      | true =>
        obtain ⟨rfl, -⟩ := hVI n true w hint given st st' bh v T? hm hdh h
        -- lead162: the value is not the function under check, by the entry condition (`Term.CurHeadOnly`)
        rw [runT_val_def' (hv := hcho.curVal_val)]
        rcases Classical.em (ValRefKind v) with hk | hk
        · exact hR K ρ φ π n v hint given st st' bh T? s hk (hNB v hw) (uc_none_of_typed hue) hm hp hr hS (valsP_of_E hv)
            (vok_of_E hv) het hhb hec h
        · exact strictVal_isSome_of_not_refKind K ρ φ _ v s (hP v hw) hk
    exact evalAt_val_core hVI hA (hP w hw) hue hm hp hrt hr hS hab het hcho hec
      (vok_of_E hv) (.inl rfl) hok' h hD (hNB w hw) hdh
  · intro _ st st' H v T? s π hue hm hne htd hp hrt hr hS hv hab het hcho hec hnh hok hD given hgc bh h
    exact evalAt_val_core hVI hA (hP w hw) hue hm hp hrt hr hS hab het hcho hec
      (vok_of_E hv) (.inr ⟨rfl, rfl⟩) hok h hD (hNB w hw) not_valDeferredHole_none

/-- **`ValKindsG` DERIVED** (lead92, docs/31 D437) from the inversion and the two narrow facts. -/
theorem valKindsG_of (hVI : ValInvG) (hA : ValAgreeG) (hR : ValRefG) :
    ValKindsG :=
  ⟨valKindG_of hVI hA hR (fun _ h => .inl h) (fun _ h hb => by obtain ⟨_, _, _, rfl, -⟩ := hb; simp [Value.isTyVal] at h),
   valKindG_of hVI hA hR (fun _ h => .inr (.inl h)) (fun _ h hb => by obtain ⟨_, _, _, rfl, -⟩ := hb; simp [Value.isTyVal] at h),
   valKindG_of hVI hA hR (fun _ h => .inr (.inr (.inl h))) (fun _ h hb => by obtain ⟨_, _, _, rfl, -⟩ := hb; simp [Value.isTyVal] at h),
   valKindG_of hVI hA hR (fun _ h => .inr (.inr (.inr (.inl h)))) (fun _ h hb => by obtain ⟨_, _, _, rfl, -⟩ := hb; simp [Value.isTyVal] at h),
   -- lead140: a closure that is not a block head (the class `stepVal_of3` covers)
   valKindG_of hVI hA hR (fun _ h => .inr (.inr (.inr (.inr (.inl h.1))))) (fun _ h => h.2),
   valKindG_of hVI hA hR (fun _ h => .inr (.inr (.inr (.inr (.inr (.inl h)))))) (fun _ h hb => by obtain ⟨_, _, _, rfl, -⟩ := hb; simp [Value.isTyVal] at h),
   valKindG_of hVI hA hR (fun _ h => by
     rcases h with h | h
     · exact .inr (.inr (.inr (.inr (.inr (.inr (.inl h))))))
     · exact .inr (.inr (.inr (.inr (.inr (.inr (.inr h)))))))
     (fun _ h hb => by obtain ⟨_, _, _, rfl, -⟩ := hb; rcases h with ⟨_, e, _⟩ | e <;> cases e)⟩

/-- **`StepVal` DERIVED from four named facts** (lead92, docs/31 D437; lead93): `ValInvG` (CHECKER, swept V07/V08),
`ValAgreeG` (MIXED, its checker half swept VK01; restated at the function under check), `ValRefG` (MODEL at a checked
run, its checker half VK02; FALSE as stated, docs/31 D438; DERIVED since lead117, `valRefG_of`). STATEMENT CHANGED (lead162, 22 December, the orchestrator's permission for this one named fact): the
hypothesis `CurRefUntypedG` (fact 205, CHECKER, false as stated) is REMOVED: that the embedded value is not the function
under check is now the step's own entry condition, `Term.CurHeadOnly` (`EntryC`). The embedded value's soundness, which `ValRefG` and `ValAgreeG` read, is the step's own entry condition since
lead123 (`EntryC`'s `Strict.ValsE`, `vok_of_E`): the entry facts `ValSoundG`/`ValSoundUG` (rows 239, 240) are gone.
ITS CLASS (lead140, 19 December, the orchestrator's ruling): embedded values that are NOT BLOCK HEADS (`StepValNB`:
`¬ Strict.BlockHeadV w`), a restriction of the class of runs the step covers, of the same kind as the split between
`stepVal_untyped` and this step, stated openly; not an entry condition and not a model change. At a block head `ValRefG`
is FALSE AS STATED (row 238: an untyped block head always means the error value; the checker builds one only at a
sealed call's head, `closeBlock`, and runs that call untyped); the sweep's report row VK06 counts the excluded runs.
ITS SECOND CLASS PREMISE (lead170, 23 December; the orchestrator's ruling (1), which ALLOWS this one change to this
named theorem's statement, as it allowed the block-head one): the embedded value is not `⋆` or `⊥` at a DEFERRED hint
(`ValDeferredHole`; `StepValNB`'s conclusion is `EvalAtR` at the hints outside it). `ValAgreeG` is FALSE there as first
stated (lead164's (H): the checker forces `⋄hint(P, ws)` at arguments no premise makes members of `P`'s domains) and
`ValInvG`'s kernel conjunct doubtful (the forcing may make unknowns). No run of the whole suite is in the class (sweep
row VK01d); the excluded case is its own class, stated only (it needs the hint's premise `HintOk` and the induction
hypothesis at the forcing, lead165). -/
theorem stepVal_of3 (hVI : ValInvG) (hA : ValAgreeG) (hR : ValRefG) (K : RunCtx) (φ : Future) : StepValNB K φ :=
  stepVal_of hVI (valKindsG_of hVI hA hR) K φ

/-! ## The step split by the run flag (lead109): an UNTYPED run needs no `ValRefG`

`ValRefG` is read only at a type-checking run (`valKindG_of`'s closed case at `typed = true`): 91 of the step's 30,230
covered runs on the whole suite. At an untyped run the reference's success is `EvalAt`'s own entry condition. -/

/-- **`EvalAt` at the UNTYPED flag** (lead109): `EvalAt`'s text with `typed := false` (`evalAt_untyped`). -/
def EvalAtU (K : RunCtx) (ρ : Assignment) (φ : Future) (n : Nat) (t : Term) : Prop :=
  ∀ (st st' : MState) (hint : Option Value) (v : Value) (T? : Option Value) (s : SState) (π : Nat → Nat),
    UcEntry K false st → ModeR st → (false = true → st.tailNext = false) → 0 < st.env.size →
    (st.tailDecl = none ∨ (st.tailDecl = some (K.D.declOf (DecideScope.topReadings st) t) ∧ ReadsAt st t)) →
    EntryC K ρ φ π st s t (HintBelow hint st.absTy.size → EvalClean K.Γ st t hint →
    t.hasHolePrim = false →
    (false = false → (runT K ρ φ st.tailNext (hintM K ρ hint) t s).isSome) →
    DecTab K.D st' →
    ∀ (given : Option Value), OptTyClean st.absTy.size given →
    ∀ bh, Runs (Ochr.eval n false t hint given) st bh (v, T?) st' →
    OutL K ρ φ π st st' s (runT K ρ φ st.tailNext (hintM K ρ hint) t) v T? t ∧ Kept st st' ∧ v.KindOf T?)

theorem evalAt_untyped {K : RunCtx} {ρ : Assignment} {φ : Future} {n : Nat} {t : Term} (h : EvalAt K ρ φ n t) :
    EvalAtU K ρ φ n t :=
  fun st st' hint v T? s π => h st st' false hint v T? s π

/-- **`EvalAtU` at the hints of a class `Q`** (lead170, for the orchestrator's ruling (1)): `EvalAtU`'s text with one
premise more, `Q hint`, as `EvalAtR` is `EvalAt`'s. -/
def EvalAtUR (Q : Option Value → Prop) (K : RunCtx) (ρ : Assignment) (φ : Future) (n : Nat) (t : Term) : Prop :=
  ∀ (st st' : MState) (hint : Option Value) (v : Value) (T? : Option Value) (s : SState) (π : Nat → Nat), Q hint →
    UcEntry K false st → ModeR st → (false = true → st.tailNext = false) → 0 < st.env.size →
    (st.tailDecl = none ∨ (st.tailDecl = some (K.D.declOf (DecideScope.topReadings st) t) ∧ ReadsAt st t)) →
    EntryC K ρ φ π st s t (HintBelow hint st.absTy.size → EvalClean K.Γ st t hint →
    t.hasHolePrim = false →
    (false = false → (runT K ρ φ st.tailNext (hintM K ρ hint) t s).isSome) →
    DecTab K.D st' →
    ∀ (given : Option Value), OptTyClean st.absTy.size given →
    ∀ bh, Runs (Ochr.eval n false t hint given) st bh (v, T?) st' →
    OutL K ρ φ π st st' s (runT K ρ φ st.tailNext (hintM K ρ hint) t) v T? t ∧ Kept st st' ∧ v.KindOf T?)

theorem evalAtR_untyped {Q : Option Value → Prop} {K : RunCtx} {ρ : Assignment} {φ : Future} {n : Nat} {t : Term}
    (h : EvalAtR Q K ρ φ n t) : EvalAtUR Q K ρ φ n t :=
  fun st st' hint v T? s π hq => h st st' false hint v T? s π hq

/-- The step at the embedded values of one open kind, at an UNTYPED run (both cases), from `ValInvG`, `ValAgreeG`
and the entry condition `Term.CurHeadOnly` (lead162; before, `CurRefUntypedG`): no `ValRefG`. Its class excludes a block head (lead158, the ruling (C))
and, since lead170 (ruling (1)), `⋆` or `⊥` at a deferred hint (`ValDeferredHole`). -/
theorem valKindGU_of (hVI : ValInvG) (hA : ValAgreeG) {P : Value → Prop}
    (hP : ∀ w, P w → ValOpenKind w) (hNB : ∀ w, P w → ¬ Strict.BlockHeadV w) :
    ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (n : Nat) (w : Value), P w →
      EvalAtUR (fun hint => ¬ ValDeferredHole w hint) K ρ φ n (.val w) ∧ EvalAtO K ρ φ n (.val w) := by
  intro K ρ φ n w hw
  refine ⟨?_, ?_⟩
  · intro st st' hint v T? s π hdh hue hm htl hne htd hp hrt hr hS hv hab het hcho hhb hec hnh hok hD given hgc bh h
    exact evalAt_val_core hVI hA (hP w hw) hue hm hp hrt hr hS hab het hcho hec
      (vok_of_E hv) (.inl rfl) (hok rfl) h hD (hNB w hw) hdh
  · intro _ st st' H v T? s π hue hm hne htd hp hrt hr hS hv hab het hcho hec hnh hok hD given hgc bh h
    exact evalAt_val_core hVI hA (hP w hw) hue hm hp hrt hr hS hab het hcho hec
      (vok_of_E hv) (.inr ⟨rfl, rfl⟩) hok h hD (hNB w hw) not_valDeferredHole_none

/-- The step for an embedded value at an UNTYPED run: `StepVal` with `EvalAt` at the untyped flag, restricted, openly,
to the class of runs whose embedded value is NOT A BLOCK HEAD (lead158; the orchestrator's ruling (C) of 22 December,
as `StepValNB` is at a type-checking run since lead140), and, since lead170 (the orchestrator's ruling (1), 23
December), not `⋆` or `⊥` at a deferred hint (`ValDeferredHole`, a premise on the hint: `EvalAtUR`). -/
def StepValU (K : RunCtx) (φ : Future) : Prop :=
  ∀ n, IH K φ n → ∀ Δ ρ w, ¬ Strict.BlockHeadV w →
    EvalAtUR (fun hint => ¬ ValDeferredHole w hint) { K with Δ := Δ } ρ φ n (.val w) ∧
      EvalAtO { K with Δ := Δ } ρ φ n (.val w)

/-- **The step at an embedded value in a run that is NOT type-checking** (lead109), DERIVED from three facts, WITHOUT
`ValRefG`: `ValInvG` (CHECKER, swept), `ValAgreeG` (MIXED; owed here only where the untyped run RETURNS a type, which
it does where its context wants one, D179: at a value that is not `⋆`; never at `⋆`, where `UcEntry` gives the run a
boundary and nothing is owed, `UcEntry.not_owed_tok`). STATEMENT CHANGED (lead162, 22 December, as `stepVal_of3`'s): the hypothesis
`CurRefUntypedG` (fact 205) is REMOVED, replaced by the entry condition `Term.CurHeadOnly`. The type-checking run's step stays `stepVal_of3`. The embedded value's soundness, which the restated
`ValAgreeG` reads, comes from the step's own entry (`EntryC`, lead123; before: the entry fact `ValSoundUG`).
ITS CLASS (lead158, 22 December; the orchestrator's ruling (C)): embedded values that are NOT BLOCK HEADS
(`¬ Strict.BlockHeadV w`, a premise of `StepValU`), as `stepVal_of3`'s since lead140. The statement CHANGED to take it
(this step is not one of the twelve named theorems; nothing in the tree consumes it). Why: lead157's state (C), an
erased typed block head whose recorded Π is false, evaluated untyped at the head of its sealed call: the checker types
it by its Π (`False`), the reference erases it (`True`); `ValAgreeG` is false there. The reference reads a block call's
head by its text (`SM.blockCall`, `RunCtx.headRun`), so that call's step needs no agreement at the head. The whole suite
has no embedded value that is a block head (sweep row VK06: 0 of 39,417 covered evaluations); the map credits this step
only off the sweep's tag `val block head`. -/
theorem stepVal_untyped (hVI : ValInvG) (hA : ValAgreeG) (K : RunCtx)
    (φ : Future) :
    StepValU K φ := by
  intro n _ Δ ρ w hnb
  rcases Classical.em (ValOpenKind w) with hw | hw
  · exact valKindGU_of hVI hA (P := fun w => ValOpenKind w ∧ ¬ Strict.BlockHeadV w) (fun _ h => h.1)
      (fun _ h => h.2) _ _ _ _ _ ⟨hw, hnb⟩
  · have hfull : EvalAtR (fun hint => ¬ ValDeferredHole w hint) { K with Δ := Δ } ρ φ n (.val w) ∧
        EvalAtO { K with Δ := Δ } ρ φ n (.val w) := by
      cases w with
      | zero => exact ⟨(evalAt_val_num hVI .zero).toR, .of_hintEq (evalAt_val_num hVI .zero) (runT_val_hintEq_num .zero)⟩
      | succ u =>
        by_cases hu : u.Num
        · exact ⟨(evalAt_val_num hVI (.succ hu)).toR,
            .of_hintEq (evalAt_val_num hVI (.succ hu)) (runT_val_hintEq_num (.succ hu))⟩
        · exact (hw (.inr (.inr (.inr (.inr (.inr (.inr (.inl ⟨u, rfl, hu⟩)))))))).elim
      | unit => exact ⟨(evalAt_val_unit hVI).toR, .of_hintEq (evalAt_val_unit hVI) (fun _ _ => by
          funext s; rw [runT_val_def, runT_val_def, meanV, meanV]; rfl)⟩
      | abs σ => exact ⟨(evalAt_val_abs hVI).toR, .of_hintEq (evalAt_val_abs hVI) (fun _ _ => by
          funext s; rw [runT_val_def, runT_val_def, meanV, meanV]; rfl)⟩
      | borrow l u => exact ⟨(evalAt_val_label (.inl ⟨l, u, rfl⟩)).toR, evalAtO_val_label (.inl ⟨l, u, rfl⟩)⟩
      | loan l => exact ⟨(evalAt_val_label (.inr (.inl ⟨l, rfl⟩))).toR, evalAtO_val_label (.inr (.inl ⟨l, rfl⟩))⟩
      | gloan l u => exact ⟨(evalAt_val_label (.inr (.inr ⟨l, u, rfl⟩))).toR, evalAtO_val_label (.inr (.inr ⟨l, u, rfl⟩))⟩
      | ind ty c h ps fs => exact (hw (.inl ⟨_, _, _, _, _, rfl⟩)).elim
      | sealed t => exact (hw (.inr (.inr (.inl ⟨_, rfl⟩)))).elim
      | proof => exact (hw (.inr (.inr (.inr (.inl rfl))))).elim
      | clo cs t rd => exact (hw (.inr (.inr (.inr (.inr (.inl ⟨_, _, _, rfl⟩)))))).elim
      | gfn g => exact (hw (.inr (.inr (.inr (.inr (.inr (.inl ⟨_, rfl⟩))))))).elim
      | bot => exact (hw (.inr (.inr (.inr (.inr (.inr (.inr (.inr rfl)))))))).elim
      | tNat | tUnit | tEq | tRef | tPi | sort | tInd => exact (hw (.inr (.inl rfl))).elim
    exact ⟨evalAtR_untyped hfull.1, hfull.2⟩

end Ochr.Meaning.Steps.Form.Master
