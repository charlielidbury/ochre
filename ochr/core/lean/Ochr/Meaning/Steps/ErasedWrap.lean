import Ochr.Meaning.Steps.MasterPlace
import Ochr.Meaning.Steps.MasterCall
import Ochr.Meaning.Steps.FragEnd
import Ochr.Meaning.Steps.ColumnWrite
import Ochr.Meaning.Steps.ColumnPlumbAux
import Ochr.Meaning.Steps.ProofVarAttack

/-!
# The erased wrapper, and its first instance: a read of a proof VARIABLE (lead58, 2026-11-30; docs/31 D322)

Where the reference ERASES a proof (`SM.erasedIf` at flags `(_, true)`) its result is `•` at `prop True`, so `EvalAt`'s
type agreement (`StrAgree T r.2`) says: **the type the checker gives the proof means the TRUE proposition** (docs/31
D320). This file states the wrapper (`ErasedProofAt`: `EvalAt` at the reference states where the table reads the term
as a proof, D320's (R1)–(R5)), and proves its first instance:
* `ProofVarTrueG` (D320, generalised to every frame): at a related good state, a binding holding `⋆` has a stored type
  meaning `prop True`. PROVED from one named fact, `ProofBindG` (below).
* the erased place step at a direct proof variable, from E1 (`evalAt`'s erased path inverted at a read of a variable),
  E3 (`Pre` across the restore with `⋆` in flight) and `ProofVarTrueG`.
The checker's side is pinned at D320's attack terms in `Steps/ProofVarAttack.lean`.
-/

namespace Ochr.Meaning.Steps.Form.Erased

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master
open Classical

/-! ## The model: `•` is a member only of a true proposition -/

/-- **A proposition with `⋆` as a member is the TRUE proposition** (MODEL; E4's first small fact, D320): its carrier is
inhabited, so it is `prop True` by `propext`. (Stated at a proposition's code: a lifted code `t1 _ (lift (prop P))` also
has `⋆` as a member and is not `prop True` as a term; that the checker's proof types mean propositions at their own
level is `ProofBindG`'s.) -/
theorem prop_eq_true_of_mem {R : DataRead} {P : Prop} (h : Sem.proof ∈ₛ[R] TyM.prop P) : TyM.prop P = TyM.prop True := by
  obtain ⟨a, _⟩ := h
  exact congrArg TyM.prop (propext ⟨fun _ => trivial, fun _ => a.down⟩)

/-- A proposition is not the error type. -/
theorem prop_ne_err (P : Prop) : TyM.prop P ≠ TyM.err := fun e => by
  have := congrArg TyM.isErr e
  simp [TyM.isErr, TyM.prop, TyM.err] at this

/-- **A good value at a proposition that is `•`**: the proposition is the true one (`GoodVal`'s second case, `err`, is not
a proposition). -/
theorem goodVal_proof_prop {dm : DataModel} {Γ : List IndDecl} {P : Prop}
    (h : Strict.GoodVal dm Γ .proof (TyM.prop P)) : TyM.prop P = TyM.prop True := by
  rcases h with h | ⟨h, -⟩
  · exact prop_eq_true_of_mem (Strict.mem_of_pmem_proof h)
  · exact absurd h (prop_ne_err P)

/-! ## A binding holding `⋆`: its type is TRUE (`ProofVarTrueG`) -/

/-- **A binding holding `⋆`** (MIXED; READ TRUE, unproved; the one fact `ProofVarTrueG` rests on): at a state meeting
`Pre`, a binding whose value is `⋆` (i) is not a function's binding of itself (CHECKER: only a `by` function's binding of
itself carries a mark, and it holds the global, `.gfn`; D148), and (ii) its REFERENCE type (`Env.hintAt`: the stored
type's code, or a deferred type's `paramTy`) is a PROPOSITION's code at the assignment (MODEL READING OF A CHECKER TYPE:
a binding is a proof exactly when its type is a proposition, since the typed check rejects a binding whose declared
type's class is not its type's and its value's, D35, `⋆` being a proof; and each former of a proposition means one:
`Eq` through `mkEqM`, an inductive declared in `Prop` through `DataModel.tyR` (`prop (Nonempty …)`), a Π into a
proposition through `piProp`, an unknown or a sealed program of type `Prop` through a member of `Prop`'s code, a
canonical code of level `0`, `prop_of_level_zero`; a deferred type is a parameter type or codomain of a function type,
read at the arguments). Clause (ii) excludes the error type, which `Strict.GoodVal` allows at a value with no data (a
type of no universe), and a lifted code; it is the level clause D320's E4 named. A binding holding `⋆` with neither a
stored nor a deferred type does not occur (`Binding.ty`: `none` only for an unknown slot, `⊥`). Guarded at the attack
terms (`Steps/ProofVarAttack`: every read binding holds `⋆`, unmarked).
RESTATED (lead65, the general statement's sixth change, docs/31 D358): WITHOUT ITS UNCHECKED HALF. Only at a position
the relation does not erase (`tokAt K.uc st.env f j = false`: a binding of a CHECKED frame, below the boundary). A proof
binding of the unchecked suffix is a parameter of a body run in place (its type deferred, `lazyTy`, read at arguments
no run checked against their domains, so the code may be `err`) or a `let` of the suffix; the relation erases its type
there and its only consumer (`ProofVarTrueG`) reads it only at a checked frame. -/
def ProofBindG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (st : MState) (f j : Nat) (b : Binding),
    Pre K ρ st → st.env[f]?.bind (·.binds[j]?) = some b → b.val = .proof → tokAt K.uc st.env f j = false →
    b.recUid = none ∧ ∃ P : Prop, (Env.hintAt K.dm K.M K.Γ ρ st.env (.bind f j)).m = TyM.prop P

/-- **E4 at a read of a proof binding: the binding's type means the TRUE proposition** (docs/31 D320, RESTATED by lead58,
D322): at the binding's REFERENCE type (`Env.hintAt`: its stored type's code, or, at a binding whose type is deferred,
`lazyTy = (P, w̄, j)`, the function type's parameter type at the arguments, `CodeMeaning.paramTy`), at every frame, its
unused flag hypothesis dropped. As D320 wrote it (the stored type `b.ty = some T`) it did not cover a proof parameter of
a data function whose body runs IN PLACE: the call binds the parameters untyped, deferred (`Machine.runBody`'s
`lazyTy := some (piTy, ws, i)`), and a read of the parameter whose type is wanted (`let q = h`) computes it there
(`bindTy?`); pinned in `Steps/ProofVarAttack` (`C1`). The stored form is the corollary `proofVarTrue_stored`.
RESTATED (lead65, the general statement's sixth change, docs/31 D358): at a position the relation does not erase
(`tokAt K.uc st.env f j = false`: no boundary, or the binding's frame below it). A proof binding of the unchecked suffix is
erased in the skeleton, so the relation says nothing of its type, and nothing is owed there: an unchecked run certifies
nothing (D357). Every consumer reads it under the agreement's guard (`AgreeOwed` at `⋆` is `K.uc = none`). -/
def ProofVarTrueG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st : MState) (s : SState) (f j : Nat) (b : Binding),
    Pre K ρ st → Rel K ρ φ π st s → Strict.SGood K.dm K.Γ φ s →
    st.env[f]?.bind (·.binds[j]?) = some b → b.val = .proof → tokAt K.uc st.env f j = false →
    (Env.hintAt K.dm K.M K.Γ ρ st.env (.bind f j)).m = TyM.prop True

/-- The reference binding at a position of the checker's: the skeleton gives one, whose type's code is the checker's
binding's reference type's. -/
theorem skel_bind {K : RunCtx} {ρ : Assignment} {st : MState} {s : SState}
    (hsk : (SM' K ρ st).env.map (fun fr => fr.binds.map bindSkel) = s.env.map (fun fr => fr.binds.map bindSkel))
    {f j : Nat} {b : Binding} (hb : st.env[f]?.bind (·.binds[j]?) = some b) :
    ∃ sb : SBinding, s.env[f]?.bind (·.binds[j]?) = some sb ∧
      sb.ty.m = (Binding.refTy K.dm K.M K.Γ ρ st.env f j b).m := by
  rw [skel_eq] at hsk
  have h2 := congrArg (fun L => L[f]?.bind (·[j]?)) hsk
  cases hfr : st.env[f]? with
  | none => rw [hfr] at hb; cases hb
  | some fr =>
    rw [hfr] at hb
    simp only [Option.bind_some] at hb
    simp only [List.getElem?_map, List.getElem?_zipIdx, Array.getElem?_toList, hfr, Option.map_some,
      Option.bind_some, hb, Nat.zero_add] at h2
    cases hsf : s.env[f]? with
    | none => rw [hsf] at h2; cases h2
    | some sfr =>
      rw [hsf] at h2
      simp only [Option.map_some, Option.bind_some, List.getElem?_map] at h2
      cases hsb : sfr.binds[j]? with
      | none => rw [hsb] at h2; cases h2
      | some sb =>
        rw [hsb] at h2
        simp only [Option.map_some, Option.some.injEq, bindSkel, Prod.mk.injEq] at h2
        exact ⟨sb, by simp [hsb], h2.1.symm⟩

/-- **`ProofVarTrueG` PROVED, from `ProofBindG`** (assumes 1 fact: `ProofBindG`, read true). The skeleton (`Rel.skel`)
makes the reference binding's type the checker's stored type's code, `prop P` (`ProofBindG` (ii)); the relation's
meanings (`Rel.sim`, at the typed future `SState.typedFuture`) make its value `meanV ⋆ = •`; the reference state's
goodness (`SGood.bind`) makes `•` a good value at `prop P`, so `P` holds and `prop P = prop True`. Nothing about how the
binding was made is used: a parameter (its domain's meaning at the argument), a `let` of a proof (the erased run's
`prop True`), a closure's capture, a proof local of a match's rewritten arm all reach it through the relation. -/
theorem proofVarTrueG_of (hPB : ProofBindG) : ProofVarTrueG := by
  intro K ρ φ π st s f j b hp hr hS hb hv ht
  obtain ⟨hu, P, hP⟩ := hPB K ρ st f j b hp hb hv ht
  obtain ⟨hpos, hty⟩ := rel_bind_refTy hr hb ht
  -- the reference binding's type is `prop P`
  rw [Binding.refTy_unmarked K.dm K.M K.Γ ρ st.env f j b hu, hP] at hty
  -- its value is `•` at the typed future
  have hTF := typedFuture_typed hr hS
  have hval : s.valAt (.bind f j) (s.typedFuture φ) = .proof := by
    have := hr.sim.1 (s.typedFuture φ) (typedFut_rel hS hTF) (.bind f j) (fun h => by cases h)
    rw [← this]
    show Env.mean K.dm K.M K.Γ ρ _ st.env (.bind f j) = _
    simp only [Env.mean, hb, hv, Value.mean]
  have hg := hS.bind (s.typedFuture φ) hTF f j hpos
  rw [hval, hty] at hg
  rw [hP]
  exact goodVal_proof_prop hg

/-- **The stored form** (D320's statement): a binding holding `⋆` at a stored type `T` has `⟦T⟧ = prop True`. -/
theorem proofVarTrue_stored (h : ProofVarTrueG) {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat}
    {st : MState} {s : SState} {f j : Nat} {b : Binding} {T : Value}
    (hp : Pre K ρ st) (hr : Rel K ρ φ π st s) (hS : Strict.SGood K.dm K.Γ φ s)
    (hb : st.env[f]?.bind (·.binds[j]?) = some b) (hT : b.ty = some T) (hv : b.val = .proof)
    (ht : tokAt K.uc st.env f j = false) :
    (Value.tyS K.dm K.M K.Γ ρ T).m = TyM.prop True := by
  have := h K ρ φ π st s f j b hp hr hS hb hv ht
  simp only [Env.hintAt, hb, hT] at this
  exact this

/-! ## `⋆` in flight -/

/-- `⋆` names no label, holds no borrow, no site, no holder. -/
theorem inertO_proof : Value.InertO .proof :=
  ⟨fun _ => by simp only [Value.anyAtom]; rfl, fun _ => rfl, fun _ _ _ => by simp [Value.sitesOf], rfl⟩

/-- `⋆` in flight names no unknown (`refd_withTempT_inert` at `⋆`, which is not `Inert`: its own atom is `⋆`). -/
theorem refd_withTempT_proof {st : MState} (T? : Option Value) :
    ∀ σ, (st.withTempT .proof T?).norm.Refd σ → st.norm.Refd σ := by
  intro σ h
  induction h with
  | val w hw hab =>
    rcases values_withTempT_norm st .proof T? w hw with hw | rfl
    · exact .val w hw hab
    · cases hab
  | ty f i b T hb hT hab =>
    rw [binds_withTempT_norm] at hb
    exact .ty f i b T hb hT hab
  | lazyTy f i b P ws j hb hT hab =>
    rw [binds_withTempT_norm] at hb
    exact .lazyTy f i b P ws j hb hT hab
  | goal G hG hab => exact .goal G hG hab
  | neutral n σ' hn hab => exact .neutral n σ' hn hab
  | eta σ' w he hab => exact .eta σ' w he hab
  | dep σ' T _ hT hab ih => exact .dep σ' T ih hT hab

/-- **The invariant with `⋆` in flight** (CHECKER; READ TRUE, unproved: `Machine/InvSteps.invPushInert` at a `Bland`
value, which `⋆` is not as `InvEnv.lean` defines it (numbers, `()`, `⊥`); `⋆` holds no borrow, loan, unknown, sealed
program or constructor, so each clause of `Inv` reads it as it reads `()`). For the machine lane: widen `Value.Bland`. -/
def InvPushProofG : Prop :=
  ∀ (D : Decisions) (Γ : List IndDecl) (st : MState) (T? : Option Value),
    Inv D Γ st.norm → Inv D Γ (st.withTempT .proof T?).norm

/-- `Pre` with `⋆` in flight. -/
theorem Pre.withTempT_proof (hIP : InvPushProofG) {K : RunCtx} {ρ : Assignment} {st : MState} (hp : Pre K ρ st)
    (T? : Option Value) : Pre K ρ (st.withTempT .proof T?) :=
  ⟨hp.ctx.of_eq rfl rfl, hIP K.D K.Γ st T? hp.inv,
    hp.asg.of_refd rfl rfl rfl rfl rfl (refd_withTempT_proof T?)⟩

/-! ## The erased wrapper (D158, D320): the statement -/

/-- **The step for a term the table reads as a PROOF** (the erased wrapper, docs/31 D158, D320; stated by lead58, D322):
`EvalAt` at the reference states where the table reads `t` as a proof. Unfolded at such a state `s`, its conclusion
`OutL` is D320's (R1)–(R5), with nothing else: (R1) `runT … t s = some ((•, prop True), s)` is `OutL`'s `x s = some
(r, s')` because `SM.erasedIf` returns that pair or fails; (R2) `meanV … r.2 v = •`, i.e. `v = ⋆` (`meanV` is `•` only
at `⋆`); (R3) `StrAgree T (prop True)`: **the checker's type means the TRUE proposition**; (R4) deleted with `OutL`'s
type-wanted clause (lead60, D342; its call-level copies in `CallFnG`, `CallConcl`, `CallUnderCheckG` by lead62, D355);
(R5) `Ext`, `Pre`, `Rel` at `s` itself, `Kept`, the goal's meaning. Every proof former's step is this at its own term; `ErasedCallG` (`MasterCall`) is it at a call of a global.
The decomposition D320 proposed (the inner `evalCore` one depth down, E1 the inversion, E2 the token, E3 `Pre` across the
restore, E4 the truth) is the PROOF of an instance, not part of the statement: `stepPlace_proofVar` below. -/
def ErasedProofAt (K : RunCtx) (ρ : Assignment) (φ : Future) (n : Nat) (t : Term) : Prop :=
  EvalAtIf K ρ φ n t (fun s => (K.D.flags (scopeOf s) t).2 = true)

/-- `EvalAt` from the wrapper and the step where the table does not read the term as a proof. -/
theorem evalAt_of_erasedProof {K : RunCtx} {ρ : Assignment} {φ : Future} {n : Nat} {t : Term}
    (h₁ : ErasedProofAt K ρ φ n t) (h₂ : EvalAtIf K ρ φ n t (fun s => ¬ (K.D.flags (scopeOf s) t).2 = true)) :
    EvalAt K ρ φ n t :=
  evalAt_of_split _ h₁ h₂

/-! ## Its instance at a read of a proof VARIABLE: the facts -/

/-- **E1: `evalAt`'s erased path at a read of a variable, inverted** (CHECKER; STATED, guarded in
`Steps/ProofVarAttack`, not proved). Where the table reads `x` as a proof (`D.flags` at the top frame's readings, aligned
by `DecTab`), `eval` runs `evalCore` on a private copy (`inStatement`), whose `.place` clause returns the binding's value
(`readPlace` of a proof: a copy, nothing lent there, no access ends anything) and, typed or wanted, its type
(`placeType`/`placeType?`, i.e. `bindTy?`: the stored type, or the deferred one computed); `restoreKeep` and
`env := before` put back the environment and the goal. The after-the-fact classification (`leafProof`) asserts the
binding's reading is a proof. Two cases: (a) no type computed, or the stored one returned (`bindTy?`'s first line;
`repackCheck` returns at once at `⋆`, `hasDependent` false): the copy changed nothing the kernel holds (`Kern`);
(b) the binding's type is deferred and was computed (`bindTy?`'s `paramTypes`/`declCallType`, which may make unknowns
whose types `restoreKeep` keeps): the copy's names survive, the environment and goal are the entry's. -/
def ErasedVarInvG : Prop :=
  ∀ (n : Nat) (typed : Bool) (x : Nat) (hint : Option Value) {given : Option Value} (st st' : MState) (bh : Nat)
    (v : Value) (T? : Option Value) (D : Decisions),
    ModeR st → DecTab D st' → 0 < st.env.size →
    (st.tailDecl = none ∨ st.tailDecl = some (D.declOf (DecideScope.topReadings st) (.place (.var x)))) →
    (D.flags (DecideScope.topReadings st) (.place (.var x))).2 = true →
    Runs (Ochr.eval n typed (.place (.var x)) hint given) st bh (v, T?) st' →
    ∃ (fr : Frame) (b : Binding), st.env[st.env.size - 1]? = some fr ∧ x < fr.binds.size ∧
      fr.binds[fr.binds.size - 1 - x]? = some b ∧ v = b.val ∧ b.decl.isProof = true ∧
      Kept st st' ∧ st'.goal = st.goal ∧
      (((T? = none ∨ T? = b.ty) ∧ Kern st st') ∨ (b.ty = none ∧ b.lazyTy.isSome ∧ T?.isSome))

/-- **E2, the state: a binding read as a proof holds `⋆`, or a global function at a Π reading** (CHECKER, an invariant of
the checker's states; SWEPT: `lake exe sweep --evalat` row F15r, gating; lead79, RULING-79-PBV, docs/31 D401).
Replaces `ProofBindValG` ("holds `⋆`"), which was FALSE at the OWN-NAME SLOT of every recursive lemma with `by`: the
table reads the slot as a proof (`pi(prop)`: `DeclInfo.isProof (.pi r) = r.isProof`) and the slot holds the global itself
(`Regress/ProofBindSelf.lean`: `def L (n : Nat) : Eq(Nat, n, n) by n := match n { Z => refl, S m => L(m) }`; 20 gated
states on four blocks). Every other binding read as a proof is made at `⋆`: a parameter at the generic call (`checkFix`),
an argument of a call run in place (a proof argument's value is `⋆`, D42), a `let` of a proof (erased, `⋆`), a proof field
of a match's rewritten arm (`(⋆ : T)`, D153/D154), a capture of a proof, `clone` of a proof (D116). It is the shape
the checker's own root test admits (`Machine.fitsWhy`'s (F2): D159's exemption of a global at a function-type proof
reading), less the unknowns and sealed programs that test lets through, which no binding read as a proof holds (F15r: 0).
Not a lemma of `Form.Inv`: no clause of `ShapeFacts` speaks of a proof reading's content (only (C⋆), the converse). -/
-- RESTATED (lead79, docs/31 D403/D406): `⊥` added (a proof field local holds `⊥` at `Propositions.S1c`, a gated state).
-- Main's D162 (merged by lead80, docs/31 D408): the own-name slot of a recursive lemma now holds `⋆`, flagged a proof, and
-- the root test's exemption is deleted, so the third disjunct (a global at a Π reading) holds at no reached state; row F15r
-- now tests "`⋆` or `⊥`". The statement itself is narrowed by the invariant's clause (e1).
def ProofBindShapeG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (st : MState) (f j : Nat) (b : Binding),
    Pre K ρ st → st.env[f]?.bind (·.binds[j]?) = some b → b.decl.isProof = true →
    b.val = .proof ∨ b.val = .bot ∨ ∃ g r, b.val = .gfn g ∧ b.decl = .pi r

/-- **E2, the read: a plain-mode read of a variable read as a proof never reads a global function** (CHECKER, a fact
about the runs of accepted programs; SWEPT: row F15c, gating; lead79, RULING-79-PBV, docs/31 D401). The one binding read
as a proof that holds a global is a recursive lemma's own-name slot (`ProofBindShapeG`), and `checkFix` rejects a body in
which the own name occurs other than as the head of a call (`headOnly`, Machine.lean's `checkFix`, "[Rec] … occurs in its
own body other than as the head of a call (fix L1)"), whose read is in head mode, which `EvalAt` excludes. That
guarantee is a PASS over the body's text BEFORE the run, not part of the read: the read of `.place (.var x)` itself reads
the binding whatever it holds. So, quantified over every state meeting `Pre`, this is false at a hand-built state reading
the own-name slot in plain mode (nothing in `EvalAt`'s entry conditions excludes that term); it is true at every state an
accepted program's check reaches. To make it a theorem: an entry condition on the term (the function under check's slot
read only as a call's head), or the model's change in which the slot holds `⋆` (then `ProofBindShapeG` is "holds `⋆`"
and this fact goes). -/
-- RESTATED (lead79, D406): nor a binding holding `⊥` (with `ProofBindShapeG`'s `⊥`); row F15c: every such read returns `⋆`.
-- Main's D162 (merged by lead80, docs/31 D408): the slot holds `⋆`, so the global case follows from "a binding read as a
-- proof holds `⋆` or `⊥`" (the invariant's clause (e1), to come), and this fact goes with it.
def ProofReadSelfFreeG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (n : Nat) (typed : Bool) (x : Nat) (hint : Option Value) {given : Option Value}
    (st st' : MState) (bh : Nat) (v : Value) (T? : Option Value) (b : Binding),
    Pre K ρ st → ModeR st → st.env[st.env.size - 1]?.bind (fun fr => fr.binds[fr.binds.size - 1 - x]?) = some b →
    b.decl.isProof = true → Runs (Ochr.eval n typed (.place (.var x)) hint given) st bh (v, T?) st' →
    b.val ≠ .bot ∧ ∀ g, b.val ≠ .gfn g

/-- **The reference's read of a variable holding `•` succeeds** (MODEL with the relation; READ TRUE, unproved; (R1)'s
content at a variable): at a related good state, the reference's guarded read of `x` (the `.place` clause under
`SM.erasedIf`, run on a copy) succeeds with `•`. Its access ends nothing: nothing is lent at a proof binding (a borrow
of a proof is ill-typed, [T-Ref]: `&A` needs `A : Type₀`; `Rel.sites` makes the reference's sites the checker's), so the
strict end test (`ContentOk`) holds vacuously; the value read is `•` (`Rel.sim`), whole, and good at its type
(`SGood`: `ReadGood`).
RESTATED (lead65, RULING-65-T4, docs/31 D359; the family turned round): at a CHECKED run only (`K.uc = none`). At an
unchecked run the general statement's entry condition gives the reference's success outright, and the erased wrapper's
success is `•` at `prop True` at the entry state (`erasedIf_eq_of_isSome`), so the step reads it off there. -/
def RefReadProofG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st : MState) (s : SState) (x : Nat) (fr : Frame)
    (b : Binding) (c : Bool),
    K.uc = none → Pre K ρ st → Rel K ρ φ π st s → Strict.SGood K.dm K.Γ φ s →
    st.env[st.env.size - 1]? = some fr → x < fr.binds.size → fr.binds[fr.binds.size - 1 - x]? = some b →
    b.val = .proof →
    ∃ (R : TyS) (s' : SState), SM.guarded (ContentOk K φ (.var x)) (readPlace K φ (.var x) c) s = some ((.proof, R), s')

/-- **E3 at a deferred type computed** (MIXED; READ TRUE, unproved): E1's case (b), a proof binding whose type is
deferred (`lazyTy = (P, w̄, j)`: a parameter of a call run in place, or a `let` of a call whose type was deferred) read
with its type wanted. The copy computed the type (`bindTy?`) and `restoreKeep` kept the types of the unknowns it made:
under an extension typing them, the restored state with `⋆` in flight meets `Pre` and is related to the same reference
state (D320's E3: `Pre` across the restore; `Rel.private_copy` for the relation), and the computed type means the
binding's reference type, `CodeMeaning.paramTy` at the record (the content of `LaterOk`, D183, at a read instead of a
call). Reached: `Steps/ProofVarAttack`'s `C1`.
RESTATED (lead65, the general statement's sixth change, docs/31 D358): WITHOUT ITS UNCHECKED HALF. The agreement of the
computed type with the binding's reference type is concluded only at no boundary (`K.uc = none`), the only place the
step reads it (under the agreement's guard at `⋆`); at an unchecked run (where a deferred binding is made: a body run in
place, a `let` of a call) the computed type is the generic type at the instance, read at arguments no run checked, and
nothing is owed of it. `Ext`, `Pre`, `Rel` across the restore are concluded at every run, as before. -/
def ErasedVarLazyG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (n : Nat) (typed : Bool) (x : Nat) (hint : Option Value)
    {given : Option Value}
    (st st' : MState) (bh : Nat) (T : Value) (s : SState) (fr : Frame) (b : Binding),
    ModeR st → 0 < st.env.size → Pre K ρ st → Rel K ρ φ π st s → Strict.SGood K.dm K.Γ φ s → DecTab K.D st' →
    st.env[st.env.size - 1]? = some fr → x < fr.binds.size → fr.binds[fr.binds.size - 1 - x]? = some b →
    b.val = .proof → b.ty = none →
    Runs (Ochr.eval n typed (.place (.var x)) hint given) st bh (.proof, some T) st' →
    ∃ (ρ' : Assignment) (Δ' : Nat → TyS), Ext K ρ π st st' ρ' Δ' π ∧
      Pre { K with Δ := Δ' } ρ' (st'.withTempT .proof (some T)) ∧
      Rel { K with Δ := Δ' } ρ' φ π (st'.withTempT .proof (some T)) s ∧
      (K.uc = none →
        StrAgree { K with Δ := Δ' } ρ' T (Env.hintAt K.dm K.M K.Γ ρ st.env (.bind (st.env.size - 1) (fr.binds.size - 1 - x))))

/-- The erased wrapper, where it succeeds (moved here from `ProofMatchDerive` by lead65), gives `•` at `prop True` at the state it started from. -/
theorem erasedIf_eq_of_isSome {fl : Bool × Bool} {x : SM (Sem × TyS)} {s : SState} (hfl : fl.2 = true)
    (h : (SM.erasedIf fl x s).isSome) : SM.erasedIf fl x s = some ((.proof, .plain (TyM.prop True)), s) := by
  unfold SM.erasedIf at h ⊢
  rw [if_pos hfl] at h ⊢
  revert h
  rcases x s with _ | ⟨⟨v, R⟩, s'⟩
  · intro h; cases h
  · cases v <;> simp

/-! ## Its instance at a read of a proof VARIABLE: the step -/

section
variable {K : RunCtx} {φ : Future}

/-- **The erased place step at a direct proof variable** (the wrapper's first instance; docs/31 D322), typed or untyped,
at every tail flag. ASSUMES 7 facts: `ErasedVarInvG` (E1, CHECKER, stated, guarded), `ProofBindShapeG` and `ProofReadSelfFreeG` (E2's
state and read, CHECKER, swept; they replace `ProofBindValG`, FALSE as stated: lead79, docs/31 D401), `InvPushProofG` (CHECKER, read true), `ProofBindG` (MIXED, read true; gives `ProofVarTrueG`, PROVED from it),
`RefReadProofG` (MODEL with the relation, read true), `ErasedVarLazyG` (E3 at a deferred type computed, MIXED, read
true). No induction hypothesis (a read has no sub-run). Where no type is computed or the stored one is returned (E1 (a))
the checker's kernel is unchanged, so E3 is not needed there: the extension is the identity, `Pre` and `Rel` move by the
kernel with `⋆` in flight. -/
theorem stepPlace_proofVar (hE1 : ErasedVarInvG) (hE2 : ProofBindShapeG) (hE2r : ProofReadSelfFreeG) (hPB : ProofBindG)
    (hRR : RefReadProofG)
    (hIP : InvPushProofG) (hLz : ErasedVarLazyG) :
    ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (x : Nat),
      ErasedProofAt { K with Δ := Δ } ρ φ n (.place (.var x)) := by
  intro n _ Δ ρ x st st' typed hint v T? s π hue hQ hm _ hne htd hp _ hr hS _ _ _ _ _ _ hok hD _ _ bh h
  have hQ' : (K.D.flags (DecideScope.topReadings st) (.place (.var x))).2 = true := by
    rw [← scopeOf_rel hr]; exact hQ
  obtain ⟨fr, b, hfr, hx, hb, rfl, hdp, hkept, hgoal, hcase⟩ :=
    hE1 n typed x hint st st' bh v T? K.D hm hD hne htd hQ' h
  have hb' : st.env[st.env.size - 1]?.bind (·.binds[fr.binds.size - 1 - x]?) = some b := by
    rw [hfr]; exact hb
  have hbv : b.val = .proof := by
    have hR := hE2r _ ρ n typed x hint st st' bh b.val T? b hp hm (by rw [hfr]; exact hb) hdp h
    rcases hE2 _ ρ st _ _ b hp hb' hdp with h' | h' | ⟨g, _, hg, _⟩
    · exact h'
    · exact absurd h' hR.1
    · exact absurd hg (hR.2 g)
  -- the truth is owed only at no boundary (`AgreeOwed` at `⋆`), where the binding is not erased
  have htrue (hu : K.uc = none) := proofVarTrueG_of hPB _ ρ φ π st s _ _ b hp hr hS hb' hbv (by simp [hu])
  have hrun : runT { K with Δ := Δ } ρ φ st.tailNext (hintM { K with Δ := Δ } ρ hint) (.place (.var x)) s =
      some ((.proof, .plain (TyM.prop True)), s) := by
    have hQ2 : (K.D.flags (scopeOf s) (.place (.var x))).2 = true := hQ
    cases typed with
    | false =>
      -- UNCHECKED: the reference's success is the entry condition's (lead65, RULING-65-T4)
      have hs := hok rfl
      rw [runT] at hs ⊢
      exact erasedIf_eq_of_isSome hQ2 hs
    | true =>
      -- CHECKED: the reference's read succeeds (`RefReadProofG`)
      obtain ⟨R, s'', hrd⟩ :=
        hRR _ ρ φ π st s x fr b (K.D.copy (K.D.placeDecl (scopeOf s) (.var x))) hue.none_of_typed hp hr hS hfr hx hb hbv
      rw [runT]
      show SM.erasedIf _ _ s = _
      simp only [SM.erasedIf]
      rw [hrd, if_pos hQ2]
  have h' := h
  rw [hbv] at h' ⊢
  rcases hcase with ⟨hT, hk⟩ | ⟨hty, -, hTs⟩
  · refine ⟨⟨ρ, Δ, π, (.proof, .plain (TyM.prop True)), s,
      ⟨hk.absTy ▸ Nat.le_refl _, hk.nextLoan ▸ Nat.le_refl _, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩,
      hrun, rfl, ?_, rfl, Pre.withTempT_proof hIP (hp.of_kern hk) T?, rel_withTempT_inertO (hr.of_kern hk) inertO_proof T?,
      laterOk_of_not_call (fun _ _ _ e => by cases e), by rw [hgoal]⟩, hkept⟩
    · intro T e hg
      have ht1 := htrue (hg.resolve_right (by simp [tokVal]))
      rcases hT with hT | hT
      · rw [hT] at e; cases e
      · rw [e] at hT
        show (Value.tyS _ _ _ ρ T).m = TyM.prop True
        simp only [Env.hintAt, hb', ← hT] at ht1
        exact ht1
  · obtain ⟨T, rfl⟩ : ∃ T, T? = some T := Option.isSome_iff_exists.mp hTs
    obtain ⟨ρ', Δ', he, hp', hr', hag⟩ :=
      hLz _ ρ φ π n typed x hint st st' bh T s fr b hm hne hp hr hS hD hfr hx hb hbv hty h'
    refine ⟨⟨ρ', Δ', π, (.proof, .plain (TyM.prop True)), s, he, hrun, rfl, ?_, rfl, hp', hr',
      laterOk_of_not_call (fun _ _ _ e => by cases e), goal_kept hp he hgoal⟩, hkept⟩
    intro T' e hg
    cases e
    have hu : K.uc = none := hg.resolve_right (by simp [tokVal])
    exact (hag hu).trans (htrue hu)

end

end Ochr.Meaning.Steps.Form.Erased
