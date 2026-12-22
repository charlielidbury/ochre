import Ochr.Meaning.Steps.ProofMatchStep
import Ochr.Meaning.Steps.RewriteRule

/-!
# The match on a proof: the induction hypothesis at the checker's REWRITTEN arm (lead59, 2026-11-30; docs/31 D337)

`Machine.evalMatchByType` checks each arm of a match on a proof of a proposition that is not a subsingleton as
`t_c* = bindDataFields … c a`: `let g_j = σ_j` at a data field (a fresh unknown), `let g_j = (⋆ : T_j)` at a proof field
(D153: every field of a proposition with several constructors; D154: every field of a dependent constructor with a data
field), then the arm with the field places renamed. The step for the match (`ProofMatchStepG`) needs the induction
hypothesis at `t_c*` (that is what the checker runs, one `eval`), at the assignment EXTENDED by a witness's fields.

**Finding (this file, Lean): one entry condition of the induction hypothesis is FALSE there.** `EvalAt` asks
`t.valsOk (Strict.ValsP K ρ φ)`: the fundamental lemma at every embedded value, at EVERY hint (`ValsP v = Fund K ρ φ
(.val v)`). The reference's `.val` clause types `⋆` (and every type value) by the HINT it is run at, unchecked
(`Run.lean`'s `.val`, `strictVal`'s last case), so at the hint `Nat` it returns `•` at `Nat`, not a good result:
`ValsP ⋆` is false at every good reference state (`not_valsP_proof`), so is `ValsP` at a type value such as `Nat`'s
(`not_valsP_tNat`), and so `valsOk` fails at every rewritten arm that binds a proof field.
**CLOSED by the model's eleventh change (lead78, docs/31 D396):** the reference's `.val` now TESTS such a value at the
hint (it fails where the result is not good), so `ValsP` there is a theorem (`Strict.valsP_of_hintTested`) and the arm
has the entry condition (`valsOk_proofLocal`). `not_valsP_proof`/`not_valsP_tNat` stand as records against the old
clause (`oldValRes`).
The guards at the end pin that the checker makes exactly such a term at the simplest match on a proof with two
constructors (`OrArm`) and at one whose proof field's type is an equation (`EqArm`).
-/

namespace Ochr.Meaning.Steps.Form.Erased

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master

/-- The OLD `.val` clause at a value it types by the hint (before the model's eleventh change, docs/31 D396): the
meaning at the hint, typed by the hint, UNTESTED. Kept to state the records below against it. -/
noncomputable def oldValRes (K : RunCtx) (ρ : Assignment) (φ : Future) (hint : TyS) (v : Value) : Res :=
  (meanV K ρ φ hint v, { hint with label := none })

theorem nat_ne_err : TyM.nat ≠ TyM.err := fun e => by
  have := congrArg TyM.isErr e
  simp [TyM.isErr, TyM.nat, TyM.err] at this

/-- **RECORD (D337): under the OLD clause, `ValsP ⋆` was FALSE** (MODEL; PROVED): the old clause passed `⋆` through
at the hint `Nat`, giving `•` at `Nat`, which is neither a member, nor moved, nor at the error type; `Fund` asks a good
result at every hint. Under the eleventh change (docs/31 D396) the run at `Nat` FAILS instead, and `ValsP ⋆` is a
theorem (`Strict.valsP_of_hintTested`). -/
theorem not_valsP_proof (K : RunCtx) (ρ : Assignment) (φ : Future) :
    ¬ Strict.GoodRes K.dm.read (oldValRes K ρ φ (.plain TyM.nat) .proof) := by
  intro h1
  unfold oldValRes at h1; rw [meanV] at h1
  rcases h1 with h1 | h1 | ⟨h1, -⟩
  · obtain ⟨a, ha⟩ := h1; cases ha
  · cases h1
  · exact nat_ne_err h1

/-- **RECORD (D337): under the OLD clause, `ValsP` at a type value was FALSE** (MODEL; PROVED; `Nat`'s code as the
instance): a type value is typed by the hint too, and a type's code is not a number. A theorem under the eleventh
change (`Strict.valsP_of_hintTested`). -/
theorem not_valsP_tNat (K : RunCtx) (ρ : Assignment) (φ : Future) :
    ¬ Strict.GoodRes K.dm.read (oldValRes K ρ φ (.plain TyM.nat) .tNat) := by
  intro h1
  unfold oldValRes at h1; rw [meanV] at h1
  rcases h1 with h1 | h1 | ⟨h1, -⟩
  · obtain ⟨a, ha⟩ := h1; cases ha
  · cases h1
  · exact nat_ne_err h1

/-- **The entry condition on embedded values HOLDS at a rewritten arm binding a proof field** (PROVED; the D337
finding, `not_valsOk_proofLocal` under the old clause, CLOSED by the eleventh change, docs/31 D396): `let g = (⋆ : T);
u` (what `bindDataFields` makes at a proof field) has `valsOk ValsP` wherever `T` and `u` have it. -/
theorem valsOk_proofLocal {K : RunCtx} {ρ : Assignment} {φ : Future} (x : Hint) {T u : Term}
    (hT : T.valsOk (Strict.ValsP K ρ φ)) (hu : u.valsOk (Strict.ValsP K ρ φ)) :
    (Term.letIn x (.ascribe (.val .proof) T) u).valsOk (Strict.ValsP K ρ φ) :=
  ⟨⟨⟨Strict.valsP_of_hintTested rfl, trivial⟩, hT⟩, hu⟩

end Ochr.Meaning.Steps.Form.Erased

/-! ## The checker makes such a term (guarded) -/

open Ochr.Test in
#guard_msgs (drop warning) in
ochr PMArm {
  inductive Or2 (P : Prop) (Q : Prop) : Prop := inl(p : P) | inr(q : Q)
  def OrArm (P : Prop) (h : Or2(P, P)) : P := match h { inl(a) => a, inr(b) => b, }
  def EqArm (n : Nat) (h : Or2(Eq(Nat, n, Z), Eq(Nat, n, Z))) : Eq(Nat, n, Z) := match h { inl(a) => a, inr(b) => b, }
}

namespace Ochr.Meaning.Steps.ProofMatchArmG

open Ochr

#guard (Ochr.Test.runWith (some Prelude) "PMArm" PMArm {} (located := false)).allAsExpected

/-- The checker's state at the entry of a body with two parameters (the frame: `self`'s slot, then the parameters). -/
def entryArm (nm : String) : Option MState :=
  let r := Ochr.Test.runWith (some Prelude) "PMArm" PMArm { recordStates := true } (located := true)
  match r.rows.find? (·.name == nm) with
  | some row => (row.trace.toList.filterMap fun e => match e with
      | .state _ _ _ st => if st.env.size == 2 && st.env[1]!.binds.size == 3 then some st else none
      | _ => none).head?
  | none => none

/-- Arm `c` of a body that is a match, as the surface resolves it. -/
def armArm (nm : String) (c : Nat) : Term :=
  let p := Ochr.Test.libOf {} 2000000 PMArm ++ PMArm.decls
  match PMArm.decls.find? (·.name == nm) with
  | some d => match Ochr.Surface.resolveProgram p d with
    | .ok (.defn df) => match df.body with
      | .matchInd _ _ arms => (arms[c]?.map (·.2)).getD .zero
      | _ => .zero
    | _ => .zero
  | none => .zero

/-- What the typed check runs for arm `c` (`bindDataFields` at `Or2`'s constructor `c`, at the scrutinee's parameters
read from the entry state's binding of `h`). -/
def boundArm (nm : String) (c : Nat) : Option Term :=
  (entryArm nm).bind fun st => match st.inds.find? (·.name == "Or2"), st.env[1]!.binds[2]!.ty with
    | some d, some (.tInd _ ps) => match runMachine (Ochr.bindDataFields 1000 (.var 0) d ps c (armArm nm c)) st 100000 with
      | (.ok t _, _, _) => some t
      | _ => none
    | _, _ => none

-- `OrArm`: each arm's proof field is let-bound to `⋆` at the unknown `P`
#guard [0, 1].all fun c => match boundArm "OrArm" c with
  | some (.letIn _ (.ascribe (.val .proof) (.val (.abs _))) (.place (.var 0))) => true
  | _ => false
-- `EqArm`: each arm's proof field is let-bound to `⋆` at an EQUATION, an embedded type value
#guard [0, 1].all fun c => match boundArm "EqArm" c with
  | some (.letIn _ (.ascribe (.val .proof) (.val (.tEq _ _ _))) (.place (.var 0))) => true
  | _ => false

end Ochr.Meaning.Steps.ProofMatchArmG

/-! ## The repair (P), ruled (docs/31 D338): the induction hypothesis at the arm AS WRITTEN, after the binding prefix

The checker's run of `t_c* = let g_1 = u_1; …; let g_k = u_k; arm'` pushes each `g_j` (its `letIn` clause: `eval` of
`u_j`, `pushBind`, then `eval` of the rest) and runs `eval … arm'` at a state whose new bindings hold `σ_j` (a data field)
or `⋆` (a proof field) at `T_j`. The induction hypothesis is applied there, at `arm'` (its embedded values are the
original arm's, so `valsOk` holds), from the reference state after the tag's access WITH THE WITNESS'S LOCALS PUSHED. -/

namespace Ochr.Meaning.Steps.Form.Erased

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master

/-- **A local of a rewritten arm** (`bindDataFields`): its name, its type `T_j`, its value (`σ_j` at a data field, `⋆` at
a proof field), and the proof flag and reading the checker's `let` gives the binding. -/
structure ArmLocal where
  hint : Hint
  ty : Value
  val : Value
  proof : Bool
  decl : DeclInfo

/-- The right-hand side `bindDataFields` writes for a local: `(⋆ : T_j)` at a proof field, the value itself otherwise. -/
def ArmLocal.term (l : ArmLocal) : Term :=
  match l.val with
  | .proof => .ascribe (.val .proof) (.val l.ty)
  | v => .val v

/-- The arm `bindDataFields` writes: the locals let-bound, in order, around the renamed arm. -/
def armLets : List ArmLocal → Term → Term
  | [], b => b
  | l :: ls, b => .letIn l.hint l.term (armLets ls b)

/-- The checker's environment with the locals pushed, in order (each `letIn`'s `pushBind`). -/
def pushArmE (env : Env) : List ArmLocal → Env
  | [] => env
  | l :: ls => pushArmE (Env.pushBindE env l.hint (some l.ty) l.val l.proof l.decl) ls

/-- **The binding prefix of a rewritten arm, inverted** (CHECKER ALONE; STATED; guarded below at `OrL`, `EqL`, `ExL`,
`NestL`, `NoUseL`, `Q`): a successful typed run of `armLets ls body` (each local `σ_j` at its type in the state, or `⋆`)
runs `eval m true body none` at less fuel from a state whose kernel is the start's with the locals pushed (the `letIn`
clause: the right-hand side's run changes no kernel field, an embedded unknown being read and `(⋆ : T_j)` being erased,
on a private copy), in the plain mode, with no tail flag and the reading handed down the body's own, and the body's
type is the arm's (`letIn` returns its tail's). Every clause is about the checker's states and runs alone. -/
-- (D157, lead60: the arm runs at the match's GIVEN type, which a typed `let` hands its tail: the prefix passes it on)
def ArmPrefixInvG : Prop :=
  ∀ (n : Nat) (ls : List ArmLocal) (body : Term) {given : Option Value} (st st' : MState) (bh : Nat) (v A : Value)
    (D : Decisions),
    ModeR st → 0 < st.env.size → st.tailNext = false → DecTab D st' →
    (∀ l ∈ ls, l.val = .proof ∨ ∃ σ, l.val = .abs σ ∧ st.absTy[σ]? = some l.ty) →
    Runs (Ochr.eval n true (armLets ls body) none given) st bh (v, some A) st' →
    ∃ (m : Nat) (stB stB' : MState) (bB : Nat) (vB : Value), m < n ∧
      Kern { st with env := pushArmE st.env ls } stB ∧ ModeR stB ∧ stB.tailNext = false ∧
      -- lead82, RULING-82-READS: a fact that hands a reading down says the reading is a SUCCESSFUL one (the procedure's
      -- reading of the body succeeds at the body's start scope, `Master.ReadsAt`; `EvalAt`'s entry condition); row Q12
      (stB.tailDecl = none ∨
        (stB.tailDecl = some (D.declOf (DecideScope.topReadings stB) body) ∧ Master.ReadsAt stB body)) ∧ DecTab D stB' ∧
      Runs (Ochr.eval m true body none given) stB bB (vB, some A) stB'

end Ochr.Meaning.Steps.Form.Erased

namespace Ochr.Meaning.Steps.Form

open Ochr Ochr.Meaning Ochr.Meaning.Steps

/-- **`rel_pushBind_inert` at a value holding no label, borrow, site or holder** (`Value.InertO`; unknowns and `⋆`
allowed; the proof is `rel_pushBind_inert`'s, whose only use of `Inert` beyond `InertO` was the freshness of labels). -/
theorem rel_pushBind_inertO {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st : MState}
    {s : SState} (hr : Rel K ρ φ π st s) (hne : 0 < st.env.size) (h : Hint) (T : Value) {v : Value}
    (hv : v.InertO) (p : Bool) (d : DeclInfo) (R : TyS) (hR : (Value.tyS K.dm K.M K.Γ ρ T).m = R.m) (c : Sem)
    (hc : ∀ (φ' : Future) (hint : TyS), Value.mean K.dm K.M K.Γ ρ φ' hint v = c)
    (hvok : VokAt K ρ φ π s false v) :
    Rel K ρ φ π { st with env := Env.pushBindE st.env h (some T) v p d }
      (s.pushBind { ty := R, val := fun _ => c, decl := d }) := by
  generalize hb : ({ ty := R, val := fun _ => c, decl := d } : SBinding) = b
  have hbv : b.val = fun _ => c := by rw [← hb]
  have hbs : bindSkel b = (R.m, d) := by rw [← hb]; rfl
  -- the two top frames, aligned by the skeleton
  obtain ⟨fr, hfr⟩ : ∃ fr, st.env[st.env.size - 1]? = some fr :=
    ⟨_, Array.getElem?_eq_getElem (by omega : st.env.size - 1 < st.env.size)⟩
  obtain ⟨frs, hfrs, htop, hlen⟩ := skel_align K ρ st s hr.skel fr hfr
  have hnew : Pos.bind s.topIdx frs.binds.length = Pos.bind (st.env.size - 1) fr.binds.size := by rw [htop, hlen]
  -- the reference's new position holds nothing, so liveness, holders and their types are kept
  have hsh : s.shape (Pos.bind s.topIdx frs.binds.length) = none := by
    cases e : s.shape (Pos.bind s.topIdx frs.binds.length) with
    | none => rfl
    | some l => exact absurd (hr.holders _ l e) (newS_not_mem s frs hfrs)
  have hlive : ∀ l, (s.pushBind b).Live l ↔ s.Live l := live_pushBind' s b frs hfrs hsh
  have hhty : ∀ l, holderTy (s.pushBind b) l = holderTy s l := holderTy_pushBind s b frs hfrs hsh
  have hF : ∀ ψ, (RelF φ (s.pushBind b) ψ ∧ TypedLive K (s.pushBind b) ψ) → RelF φ s ψ ∧ TypedLive K s ψ :=
    fun ψ hψ => ⟨fun l hl => hψ.1 l (fun h' => hl ((hlive l).mp h')),
      fun l hl => by have := hψ.2 l ((hlive l).mpr hl); rwa [hhty] at this⟩
  -- the checker's new position holds a number: no borrow, no site
  have hlv : ∀ l, liveLoan (Env.pushBindE st.env h (some T) v p d) l = liveLoan st.env l :=
    fun l => liveLoan_pushBindE st.env h (some T) v p d fr hfr hne l (hv.holdsBorrow l)
  have hvshape : Env.shape (Env.pushBindE st.env h (some T) v p d) (.bind (st.env.size - 1) fr.binds.size) = none := by
    simp only [Env.shape, valAt_pushBindE_new st.env h (some T) v p d fr hfr]; exact hv.shape
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_,
    -- lead127 (`Rel.vok`): a held value is held before, or the pushed binding's content, sound by `hvok`
    fun ψ hψ cl w hw => (HeldAt.of_modifyBinds (g := fun bs => bs.push { hint := h, ty := some T, val := v, proof := p, decl := d }) hw).elim (hr.vok ψ (hF ψ hψ) cl w) (fun ⟨hcl, fr0, i, b0, hf0, hb0, e⟩ => by
      subst hcl e
      rw [Array.getElem?_push] at hb0
      split at hb0
      · cases hb0; exact hvok ψ (hF ψ hψ)
      · exact hr.vok ψ (hF ψ hψ) false _ (.bind hf0 hb0)),
    fun f i fr w hf ht => by
      obtain ⟨fr0, hf0, et⟩ := temps_of_modifyBinds (g := fun bs => bs.push { hint := h, ty := some T, val := v, proof := p, decl := d }) hf
      exact hr.tempBorrow f i fr0 w hf0 (by rw [← et]; exact ht)⟩
  · -- skel
    exact skelAt_push_of (skel_pushBindE K ρ st h T v p d fr hfr) (by rw [sskel_pushBind, htop])
      (fun f q hne => tokAt_pushBindE_old _ _ h (some T) v p d fr hfr f q (by rwa [skel_topLen K ρ st fr hfr] at hne))
      (by rw [hbs, hR]) hr.skel
  · -- fresh
    intro l hl ho
    obtain ⟨w, hw, ha⟩ := ho
    rcases mem_values_pushBindE st.env h (some T) v p d fr hfr hne hw with rfl | hw
    · exact Bool.noConfusion (ha.symm.trans (hv.occurs l))
    · exact hr.fresh l hl ⟨w, hw, ha⟩
  · -- the bindings' meanings
    intro ψ hψ q hq
    show Env.mean K.dm K.M K.Γ ρ _ (Env.pushBindE st.env h (some T) v p d) q = (s.pushBind b).valAt q ψ
    by_cases hqn : q = .bind (st.env.size - 1) fr.binds.size
    · subst hqn
      rw [mean_pushBindE_new K.dm K.M K.Γ ρ st.env h v p d fr hfr _ T, hc, ← hnew,
        valAt_pushBind_new s b frs hfrs, hbv]
    · rw [mean_pushBindE_ne K.dm K.M K.Γ ρ st.env h (some T) v p d fr hfr _ q hqn,
        valAt_pushBind_ne s b frs hfrs q (by rw [hnew]; exact hqn)]
      exact hr.sim.1 ψ (hF ψ hψ) q hq
  · -- holders at bindings, checker to reference
    intro q l hq hs
    change Env.shape (Env.pushBindE st.env h (some T) v p d) q = some l at hs
    by_cases hqn : q = .bind (st.env.size - 1) fr.binds.size
    · subst hqn; rw [hvshape] at hs; cases hs
    · rw [shape_pushBindE_ne st.env h (some T) v p d fr hfr q hqn] at hs
      exact hr.sim.2.1 q l hq hs
  · -- holders at bindings, reference to checker
    intro q l' hq hs
    obtain ⟨l, h1, h2⟩ := hr.sim.2.2.1 q l' hq hs
    have hqn : q ≠ .bind (st.env.size - 1) fr.binds.size := by
      rintro rfl
      have hs' : s.shape (Pos.bind s.topIdx frs.binds.length) = some l' := by rw [hnew]; exact hs
      rw [hsh] at hs'; cases hs'
    refine ⟨l, ?_, h2⟩
    show Env.shape (Env.pushBindE st.env h (some T) v p d) q = some l
    rw [shape_pushBindE_ne st.env h (some T) v p d fr hfr q hqn]; exact h1
  · -- borrows in flight, checker to reference
    intro f i l hs
    have hqn : Pos.temp f i ≠ .bind (st.env.size - 1) fr.binds.size := by intro e; cases e
    change Env.shape (Env.pushBindE st.env h (some T) v p d) (.temp f i) = some l at hs
    rw [shape_pushBindE_ne st.env h (some T) v p d fr hfr _ hqn] at hs
    obtain ⟨j, hj, hjv⟩ := hr.sim.2.2.2.1 f i l hs
    refine ⟨j, hj, fun ψ hψ => ?_⟩
    show Env.mean K.dm K.M K.Γ ρ _ (Env.pushBindE st.env h (some T) v p d) (.temp f i) =
      (s.pushBind b).valAt (.temp f j) ψ
    rw [mean_pushBindE_ne K.dm K.M K.Γ ρ st.env h (some T) v p d fr hfr _ _ hqn,
      valAt_pushBind_ne s b frs hfrs _ (by intro e; cases e)]
    exact hjv ψ (hF ψ hψ)
  · -- borrows in flight, reference to checker
    intro f j l' hs
    obtain ⟨i, l, h1, h2⟩ := hr.sim.2.2.2.2 f j l' hs
    refine ⟨i, l, ?_, h2⟩
    show Env.shape (Env.pushBindE st.env h (some T) v p d) (.temp f i) = some l
    rw [shape_pushBindE_ne st.env h (some T) v p d fr hfr _ (by intro e; cases e)]; exact h1
  · -- inj
    intro l l' hl hl' hπ
    have hl1 : liveLoan (Env.pushBindE st.env h (some T) v p d) l = true := hl
    have hl2 : liveLoan (Env.pushBindE st.env h (some T) v p d) l' = true := hl'
    rw [hlv] at hl1 hl2
    exact hr.inj l l' hl1 hl2 hπ
  · -- sites
    intro l hl x
    have hl1 : liveLoan (Env.pushBindE st.env h (some T) v p d) l = true := hl
    rw [hlv] at hl1
    show x ∈ s.lent (π l) ↔ x ∈ Env.sitesOf (Env.pushBindE st.env h (some T) v p d) l
    rw [sitesOf_pushBindE st.env h (some T) v p d fr hfr hne l (fun pos path => hv.sitesOf l pos path)]
    exact hr.sites l hl1 x
  · -- holders
    intro q l hs
    obtain ⟨A, B, h1, h2⟩ := positions_pushBind' s b frs hfrs
    have hq := hr.holders q l hs
    rw [h1] at hq; rw [h2]
    rcases List.mem_append.mp hq with hq | hq
    · exact List.mem_append_left _ hq
    · exact List.mem_append_right _ (List.mem_cons_of_mem _ hq)
  · -- records
    intro l hl
    rw [hhty]
    exact hr.records l ((hlive l).mp hl)

end Ochr.Meaning.Steps.Form

namespace Ochr.Meaning.Steps.Form.Erased

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master

/-! ### The pushed reference state: related and good (PROVED from the witness) -/

/-- A local's value's meaning: `ρ σ` at an unknown, `•` at `⋆`. -/
def localSem (ρ : Assignment) : Value → Sem
  | .abs σ => ρ σ
  | _ => .proof

/-- A local holds an unknown or the token (what `bindDataFields` writes). -/
def ArmLocal.Ok (l : ArmLocal) : Prop := l.val = .proof ∨ ∃ σ, l.val = .abs σ

/-- **The reference's binding for a local**, at an assignment: the type's meaning, the value's meaning, the checker's
reading. -/
noncomputable def refLocal (K : RunCtx) (ρ : Assignment) (l : ArmLocal) : SBinding :=
  { ty := Value.tyS K.dm K.M K.Γ ρ l.ty, val := fun _ => localSem ρ l.val, decl := l.decl }

/-- The reference state with bindings pushed, in order. -/
def pushArmS (s : SState) : List SBinding → SState
  | [] => s
  | b :: bs => pushArmS (s.pushBind b) bs

theorem inertO_abs (σ : Nat) : Value.InertO (.abs σ) :=
  ⟨fun _ => by simp only [Value.anyAtom]; rfl, fun _ => rfl, fun _ _ _ => by simp [Value.sitesOf], rfl⟩

theorem ArmLocal.Ok.inertO {l : ArmLocal} (h : l.Ok) : l.val.InertO := by
  rcases h with e | ⟨σ, e⟩ <;> rw [e]
  · exact inertO_proof
  · exact inertO_abs σ

theorem ArmLocal.Ok.mean {l : ArmLocal} (h : l.Ok) (K : RunCtx) (ρ : Assignment) (φ' : Future) (hint : TyS) :
    Value.mean K.dm K.M K.Γ ρ φ' hint l.val = localSem ρ l.val := by
  rcases h with e | ⟨σ, e⟩ <;> rw [e] <;> rfl

theorem size_pushBindE (env : Env) (h : Hint) (ty : Option Value) (v : Value) (p : Bool) (d : DeclInfo) :
    (Env.pushBindE env h ty v p d).size = env.size := by
  simp [Env.pushBindE]

/-- **The relation at the pushed states** (PROVED): the checker's state with the locals pushed is related to the
reference's with each local's meaning pushed at its type's meaning (`rel_pushBind_inertO`, local by local). -/
theorem rel_pushArm {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} :
    ∀ (ls : List ArmLocal) {st : MState} {s : SState}, Rel K ρ φ π st s → 0 < st.env.size → (∀ l ∈ ls, l.Ok) →
      -- lead127 (`Rel.vok`): the locals pushed are sound at the open reading
      (∀ l ∈ ls, ∀ ψ, Strict.VOk K ρ ψ false l.val) →
      Rel K ρ φ π { st with env := pushArmE st.env ls } (pushArmS s (ls.map (refLocal K ρ)))
  | [], st, s, hr, _, _, _ => hr
  | l :: ls, st, s, hr, hne, hok, hvk => by
    have hl := hok l (by simp)
    have h1 := rel_pushBind_inertO hr hne l.hint l.ty hl.inertO l.proof l.decl (Value.tyS K.dm K.M K.Γ ρ l.ty) rfl
      (localSem ρ l.val) (hl.mean K ρ) (VokAt.of_all (hvk l (by simp)))
    have h2 := rel_pushArm ls h1 (by simpa [size_pushBindE] using hne) (fun l' hl' => hok l' (by simp [hl']))
      (fun l' hl' => hvk l' (by simp [hl']))
    exact h2

theorem env_ne_nil_pushBind {s : SState} (b : SBinding) (h : s.env ≠ []) : (s.pushBind b).env ≠ [] := by
  simp only [SState.pushBind, ne_eq, List.modify_eq_nil_iff]; exact h

/-- **The pushed reference state is good** (PROVED), where each local's meaning is a good value at its type's meaning
(what the witness gives, below): label-free bindings (`sgood_pushBindShaped` at no label). -/
theorem sgood_pushArm {K : RunCtx} {ρ : Assignment} {φ : Future} :
    ∀ (ls : List ArmLocal) {s : SState}, Strict.SGood K.dm K.Γ φ s → s.env ≠ [] →
      (∀ l ∈ ls, Strict.GoodRes K.dm.read (localSem ρ l.val, Value.tyS K.dm K.M K.Γ ρ l.ty)) →
      Strict.SGood K.dm K.Γ φ (pushArmS s (ls.map (refLocal K ρ)))
  | [], s, hs, _, _ => hs
  | l :: ls, s, hs, hne, hg => by
    have hlab : (refLocal K ρ l).ty.label = none := rfl
    have h1 : Strict.SGood K.dm K.Γ φ (s.pushBind (refLocal K ρ l)) := by
      have := Strict.sgood_pushBindShaped (K := K) (φ := φ) hs (refLocal K ρ l) (v := localSem ρ l.val) rfl
        (hg l (by simp)) (fun l' h => by rw [hlab] at h; cases h) (fun l' h => by rw [hlab] at h; cases h) hne
      have he : pushBindShaped s (refLocal K ρ l) = s.pushBind (refLocal K ρ l) := by simp [pushBindShaped, hlab]
      rwa [he] at this
    exact sgood_pushArm ls h1 (env_ne_nil_pushBind _ hne) (fun l' hl' => hg l' (by simp [hl']))

/-- **A telescope's fit, field by field**: in a fitting telescope, field `j` fits its shape at the earlier fields'
small readings. -/
theorem fitsM_get (S : DataLib.Sig) (d : IndDecl) (r : Rec) (c : Nat) :
    ∀ (n i : Nat) (e : List Small) (fs : List Sem), DataLib.FitsM S d r c i n e fs →
      ∀ (j : Nat) (hj : j < fs.length),
        DataLib.FitsOneM S (S.shape d r c (i + j) (e ++ (fs.take j).map Sem.small)) fs[j]
  | 0, _, _, fs, hf, j, hj => by
    have : fs = [] := hf
    subst this; simp at hj
  | n + 1, i, e, fs, hf, j, hj => by
    obtain ⟨f, fs', rfl, h1, h2⟩ := hf
    cases j with
    | zero => simpa using h1
    | succ j =>
      have := fitsM_get S d r c n (i + 1) (e ++ [f.small]) fs' h2 j (by simpa using hj)
      have ha : i + 1 + j = i + (j + 1) := by omega
      rw [ha] at this
      simpa [List.take_succ_cons, List.map_cons, List.append_assoc] using this

/-- A member of a proposition's code is a proof of it, and then `•` is a member. -/
theorem proof_mem_prop {R : DataRead} {P : Prop} {x : Sem} (h : x ∈ₛ[R] TyM.prop P) : Sem.proof ∈ₛ[R] TyM.prop P := by
  obtain ⟨a, _⟩ := h
  exact ⟨a, rfl⟩

/-- **Each local's meaning is good at its type's meaning, from a WITNESS** (MODEL; PROVED): `fs` the fields of a
witness of constructor `c` of `D` at the record `r` (`proof_witness`'s `FitsM`), each local standing for a field `i`
whose checker type means the data model's field type there (`fieldTyR d r c i (fs.take i)`, not the error type, its
shape's leaf canonical: `RecLeafOk`, from the declaration's faithfulness), a data local's unknown sent to that field,
a proof local's type a proposition: then a data local's value is a member of its type (the witness's field fits its
shape, `fitsOneM_mem`), and a proof local's type is TRUE (its field is a member of it), so `•` is a member. -/
theorem localsMem_of_witness {K : RunCtx} {ρ : Assignment} {d : IndDecl} {r : Rec} {c : Nat} {fs : List Sem}
    (hf : DataLib.FitsM K.dm.sig d r c 0 (DataLib.arity d c) [] fs) (ls : List ArmLocal)
    (hloc : ∀ l ∈ ls, ∃ (i : Nat) (hi : i < fs.length),
      (Value.tyS K.dm K.M K.Γ ρ l.ty).m = K.dm.fieldTyR d r c i (fs.take i) ∧
      K.dm.fieldTyR d r c i (fs.take i) ≠ TyM.err ∧ K.dm.LeafOk (K.dm.sig.shape d r c i ((fs.take i).map Sem.small)) ∧
      (∀ σ, l.val = .abs σ → ρ σ = fs[i]) ∧ (l.val = .proof → ∃ P : Prop, (Value.tyS K.dm K.M K.Γ ρ l.ty).m = TyM.prop P))
    (hok : ∀ l ∈ ls, l.Ok) :
    ∀ l ∈ ls, localSem ρ l.val ∈ₛ[K.dm.read] (Value.tyS K.dm K.M K.Γ ρ l.ty).m := by
  intro l hl
  obtain ⟨i, hi, hty, hne, hleaf, hdat, hprf⟩ := hloc l hl
  have hfit := fitsM_get K.dm.sig d r c (DataLib.arity d c) 0 [] fs hf i hi
  simp only [Nat.zero_add, List.nil_append] at hfit
  have hmem : fs[i] ∈ₛ[K.dm.read] K.dm.fieldTyR d r c i (fs.take i) :=
    K.dm.fitsOneM_mem _ _ hfit hne hleaf
  rcases hok l hl with e | ⟨σ, e⟩
  · obtain ⟨P, hP⟩ := hprf e
    rw [e, hP]
    rw [hty] at hP
    rw [hP] at hmem
    exact proof_mem_prop hmem
  · rw [e, hty]
    show ρ σ ∈ₛ[K.dm.read] _
    rw [hdat σ e]; exact hmem

/-- The same, as goodness. -/
theorem localsGood_of_witness {K : RunCtx} {ρ : Assignment} {d : IndDecl} {r : Rec} {c : Nat} {fs : List Sem}
    (hf : DataLib.FitsM K.dm.sig d r c 0 (DataLib.arity d c) [] fs) (ls : List ArmLocal)
    (hloc : ∀ l ∈ ls, ∃ (i : Nat) (hi : i < fs.length),
      (Value.tyS K.dm K.M K.Γ ρ l.ty).m = K.dm.fieldTyR d r c i (fs.take i) ∧
      K.dm.fieldTyR d r c i (fs.take i) ≠ TyM.err ∧ K.dm.LeafOk (K.dm.sig.shape d r c i ((fs.take i).map Sem.small)) ∧
      (∀ σ, l.val = .abs σ → ρ σ = fs[i]) ∧ (l.val = .proof → ∃ P : Prop, (Value.tyS K.dm K.M K.Γ ρ l.ty).m = TyM.prop P))
    (hok : ∀ l ∈ ls, l.Ok) :
    ∀ l ∈ ls, Strict.GoodRes K.dm.read (localSem ρ l.val, Value.tyS K.dm K.M K.Γ ρ l.ty) :=
  fun l hl => .inl (localsMem_of_witness hf ls hloc hok l hl)

/-- **The locals `bindDataFields` makes, and what their types mean** (MIXED; STATED, not proved; the one named piece under
`localsGood_of_witness`). CHECKER part: the rewritten arm is `armLets ls arm'`, each local an unknown or `⋆`
(`ArmLocal.Ok`), standing for field `is[j]` of constructor `c` in order, the data locals' unknowns fresh and distinct,
typed in the end state at the local's type. MIXED part (the field types' evaluation simulated, `fieldTele` run at the
scrutinee's parameters and the earlier generic fields, against the declaration's faithfulness, `FieldsFaithfulAt`): at
every witness `fs` of `D` at the scrutinee's record `r` and every assignment sending each data local's unknown to its
field (and agreeing below the start), each local's type means the data model's field type at the earlier fields, which is
not the error type, its shape's leaf canonical (`RecordsFaithfulAt.leafOk` at the scrutinee's parameters), and a proof
local's type is a proposition. A proof field is `⋆` in the checker and `•` in the witness (`FitsOneM`'s `prf`), so the
earlier fields of a dependent constructor mean the same on both sides; that a leaf-shaped proof field's encoding is `•`
too is part of what is assumed. -/
def ArmFieldTyG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (m : Nat) (p : Place) (d : IndDecl) (ps : List Value) (c : Nat) (a : Term)
    (st st₁ : MState) (b : Nat) (t : Term) (r : Rec),
    Pre K ρ st → Runs (Ochr.bindDataFields m p d ps c a) st b t st₁ →
    (Value.tyS K.dm K.M K.Γ ρ (.tInd d.name ps)).m = K.dm.tyR d r →
    ∃ (ls : List ArmLocal) (arm' : Term) (is : List Nat), t = armLets ls arm' ∧
      -- lead165 (ruling (M)): the split is THE one `bindDataFields` makes: its body is the written arm with its free
      -- places rewritten (`arm.mapFreePlace … 0`; where nothing is bound, `t = a` and the rewrite is the identity)
      (∃ f : Nat → Place → Place, arm' = a.mapFreePlace f 0) ∧ is.length = ls.length ∧
      (∀ l ∈ ls, l.Ok) ∧
      (∀ (j j' : Nat) (l l' : ArmLocal) (σ : Nat), ls[j]? = some l → ls[j']? = some l' → l.val = .abs σ →
        l'.val = .abs σ → j = j') ∧
      (∀ l ∈ ls, ∀ σ, l.val = .abs σ → st.absTy.size ≤ σ ∧ st₁.absTy[σ]? = some l.ty) ∧
      ∀ (fs : List Sem) (ρc : Assignment) (Δc : Nat → TyS),
        DataLib.FitsM K.dm.sig d r c 0 (DataLib.arity d c) [] fs → (∀ σ, σ < st.absTy.size → ρc σ = ρ σ) →
        (∀ (j i σ : Nat) (l : ArmLocal), ls[j]? = some l → is[j]? = some i → l.val = .abs σ → ρc σ = fs.getD i .err) →
        ∀ (j i : Nat) (l : ArmLocal), ls[j]? = some l → is[j]? = some i → ∃ (_ : i < fs.length),
          (Value.tyS K.dm ({ K with Δ := Δc } : RunCtx).M K.Γ ρc l.ty).m = K.dm.fieldTyR d r c i (fs.take i) ∧
          K.dm.fieldTyR d r c i (fs.take i) ≠ TyM.err ∧
          K.dm.LeafOk (K.dm.sig.shape d r c i ((fs.take i).map Sem.small)) ∧
          (l.val = .proof → ∃ P : Prop, (Value.tyS K.dm ({ K with Δ := Δc } : RunCtx).M K.Γ ρc l.ty).m = TyM.prop P)

/-- **`QZ`'s returned type is TRUE at the witness's assignment** (MODEL; PROVED): the stored type
`Eq(Nat, σ0, 0)` (guarded below) means the TRUE proposition where `σ0` means `0`, which every witness of `ExZ` gives
(its field `e : Eq(Nat, n, Z)` is true, so `n` is `0`). So the step's concluded assignment, sending `σ0` to the
witness's `n`, meets the type agreement, and the `let` that then references `σ0` meets `Asg` (`0 ∈ Nat`). -/
theorem qz_type_true {K : RunCtx} {ρ : Assignment} (h0 : ρ 0 = .el0 Nat 0) :
    (Value.tyS K.dm K.M K.Γ ρ (.tEq .tNat (.abs 0) .zero)).m = TyM.prop True := by
  rw [tyS_tEq_m]
  have hA : Value.mean K.dm K.M K.Γ ρ (fun _ => .err) (.plain TyM.err) .tNat = .ty TyM.nat := rfl
  have ha : ∀ T, Value.mean K.dm K.M K.Γ ρ (fun _ => .err) T (.abs 0) = .el0 Nat 0 := fun _ => h0
  have hb : ∀ T, Value.mean K.dm K.M K.Γ ρ (fun _ => .err) T .zero = .el0 Nat 0 := fun _ => rfl
  rw [ha, hb, hA]
  have hok : EqOk K.dm.read (.ty TyM.nat) (.el0 Nat 0) (.el0 Nat 0) := ⟨rfl, .inr ⟨0, rfl⟩, .inr ⟨0, rfl⟩⟩
  rw [if_pos hok]
  exact congrArg TyM.prop (propext ⟨fun _ => trivial, fun _ => rfl⟩)

end Ochr.Meaning.Steps.Form.Erased

/-! ### The prefix fact attacked on the real checker -/

open Ochr.Test in
#guard_msgs (drop warning) in
ochr PMPre {
  inductive Or2 (P : Prop) (Q : Prop) : Prop := inl(p : P) | inr(q : Q)
  inductive Ex : Prop := Wit(w : Nat, h : Eq(Nat, w, w))
  -- D157 (main, merged by lead60): a match on a proof of a non-subsingleton outside tail position is checked against a
  -- GIVEN type; the five bodies the prefix fact is guarded at carry the annotation their authors would write
  def OrL (P : Prop) (h : Or2(P, P)) : P := (let r : P = match h { inl(a) => a, inr(b) => b, }; r)
  def EqL (n : Nat) (h : Or2(Eq(Nat, n, Z), Eq(Nat, n, Z))) : Eq(Nat, n, Z) := (let r : Eq(Nat, n, Z) = match h { inl(a) => a, inr(b) => b, }; r)
  def ExL (e : Ex) : True := (let r : True = match e { Wit(w, h) => (let k : Eq(Nat, w, w) = h; refl), }; r)
  def NestL (P : Prop) (h : Or2(P, P)) (g : Or2(P, P)) : P := (let r : P = match h { inl(a) => match g { inl(c) => a, inr(d) => d, }, inr(b) => b, }; r)
  def NoUseL (P : Prop) (h : Or2(P, True)) : True := (let r : True = match h { inl(a) => refl, inr(b) => refl, }; r)
  -- D157: no given type, rejected ("annotate …"); the escaping witness (`QZ`, `QZ2`) is gone with the inferred type
  reject def Q (e : Ex) : Nat := (let q = match e { Wit(w, h) => h, }; let z = Z; z)
  inductive ExZ : Prop := WZ(n : Nat, e : Eq(Nat, n, Z))
  reject def QZ (h : ExZ) : Nat := (let q = match h { WZ(n, e) => e, }; let z = Z; z)
  reject def QZ2 (h : ExZ) : Nat := (let q = match h { WZ(n, e) => e, }; let q2 = match h { WZ(m, f) => f, }; let z = Z; z)
}

namespace Ochr.Meaning.Steps.ProofMatchArmG

open Ochr

#guard (Ochr.Test.runWith (some Prelude) "PMPre" PMPre {} (located := false)).allAsExpected

/-- Every state the checker records (entry of a located term) while checking `nm`, with whether it is an exit. -/
def statesOf (nm : String) : List (Bool × MState) :=
  let r := Ochr.Test.runWith (some Prelude) "PMPre" PMPre { recordStates := true } (located := true)
  match r.rows.find? (·.name == nm) with
  | some row => row.trace.toList.filterMap fun e => match e with
      | .state _ ex _ st => some (ex, st)
      | _ => none
  | none => []

/-- The body's entry state: the first recorded state whose top frame holds exactly `np + 1` bindings. -/
def entryP (nm : String) (np : Nat) : Option MState :=
  ((statesOf nm).filterMap fun (ex, st) =>
    if !ex && st.env.size == 2 && st.env[1]!.binds.size == np + 1 then some st else none).head?

/-- The entry states of terms run with `k` more bindings than the body's entry (the arms' bodies, after the prefix),
each with the entry state. -/
def armStates (nm : String) (np k : Nat) : List (MState × MState) :=
  match entryP nm np with
  | some st0 => (statesOf nm).filterMap fun (ex, st) =>
      if !ex && st.env.size == 2 && st.env[1]!.binds.size == np + 1 + k then some (st0, st) else none
  | none => []

/-- The arm bodies' entry states: the top frame is the entry's plus locals named `names`, in order. -/
def armEntries (nm : String) (np : Nat) (names : List String) : List MState :=
  (statesOf nm).filterMap fun (ex, st) =>
    if !ex && st.env.size == 2 && st.env[1]!.binds.size == np + 1 + names.length &&
        (st.env[1]!.binds.toList.drop (np + 1)).map (·.hint.name) == names then some st else none

def showB' (b : Binding) : String × Value × Option Value := (b.hint.name, b.val, b.ty)

/-- Two bindings alike in every field. -/
def bindEq (b b' : Binding) : Bool :=
  b.hint.name == b'.hint.name && b.ty == b'.ty && b.val == b'.val && b.proof == b'.proof && b.decl == b'.decl &&
    b.cap == b'.cap && b.recUid == b'.recUid && b.lazyTy == b'.lazyTy

def bindsEq (bs bs' : List Binding) : Bool := bs.length == bs'.length && (bs.zip bs').all fun (b, b') => bindEq b b'

/-- **The prefix fact's conclusion at the recorded arm bodies**: the frame below and the entry frame's bindings as at the
body's entry, the new bindings the locals (`σ_j` at its own stored type, or `⋆`; stored types; unmarked, not captures,
not deferred), and the kernel's records and goal those of the entry. -/
def prefixOk (nm : String) (np : Nat) (names : List String) : Bool :=
  match entryP nm np with
  | none => false
  | some st0 =>
    let arms := armEntries nm np names
    !arms.isEmpty && arms.all fun st =>
      bindsEq st.env[0]!.binds.toList st0.env[0]!.binds.toList && st.env[0]!.temps == st0.env[0]!.temps &&
      bindsEq (st.env[1]!.binds.toList.take (np + 1)) st0.env[1]!.binds.toList && st.env[1]!.temps == st0.env[1]!.temps &&
      (st.env[1]!.binds.toList.drop (np + 1)).all (fun b => b.recUid.isNone && b.lazyTy.isNone && !b.cap &&
        b.ty.isSome && (b.val == .proof || match b.val with
          | .abs σ => st.absTy[σ]? == b.ty
          | _ => false)) &&
      st.goal == st0.goal && st.refs == st0.refs && st.neutrals == st0.neutrals && st.etaRefs == st0.etaRefs &&
      st.absTy.size == st.nextAbs

-- the prefix fact's conclusion at every recorded arm body: two constructors with a proof field each (`OrL`; at an
-- equation, `EqL`), a dependent constructor with a data field whose proof field's type names the data local's unknown
-- (`ExL`, `Q`: `h : Eq(Nat, σ0, σ0)`, normalised to `⊤`), a nested match on a SECOND proof inside an arm (`NestL`: the
-- outer local and the inner one, both arms of the inner match), arms that use no field (`NoUseL`)
#guard [prefixOk "OrL" 2 ["p"], prefixOk "OrL" 2 ["q"], prefixOk "EqL" 2 ["p"], prefixOk "EqL" 2 ["q"],
  prefixOk "ExL" 1 ["w", "h"], prefixOk "NestL" 3 ["p"], prefixOk "NestL" 3 ["p", "p"], prefixOk "NestL" 3 ["p", "q"],
  prefixOk "NestL" 3 ["q"], prefixOk "NoUseL" 2 ["p"], prefixOk "NoUseL" 2 ["q"]].all id
-- the locals' values and types: `⋆` at `σ0` (`P`), at `Eq(Nat, σ0, 0)`; the data local an unknown at `Nat`
#guard (armEntries "OrL" 2 ["p"]).all fun st => match st.env[1]!.binds[3]? with
  | some b => b.val == .proof && b.ty == some (.abs 0) && b.proof
  | none => false
#guard (armEntries "EqL" 2 ["q"]).all fun st => match st.env[1]!.binds[3]? with
  | some b => b.val == .proof && b.ty == some (.tEq .tNat (.abs 0) .zero)
  | none => false
#guard (armEntries "ExL" 1 ["w", "h"]).all fun st => match st.env[1]!.binds[2]?, st.env[1]!.binds[3]? with
  | some w, some h => w.val == .abs 0 && w.ty == some .tNat && !w.proof && h.val == .proof && h.ty == some (.tInd "True" [])
  | _, _ => false

/-! ### The step's END at `QZ` (the ruling's condition (3))

`Ex := Wit(w : Nat, h : Eq(Nat, w, w))` does NOT make the returned type name the arm's unknown: `Eq(Nat, σ0, σ0)` is
normalised to `⊤` (`Q` above: `q : ⊤`). `ExZ := WZ(n : Nat, e : Eq(Nat, n, Z))` does: after
`let q = match h { WZ(n, e) => e, }` the unknown `σ0 : Nat` survives the erased run (its type kept by `restoreKeep`) and
`q`'s stored type `Eq(Nat, σ0, 0)` names it, so the `let` makes it referenced. A second match on the SAME proof (`QZ2`)
makes a NEW unknown `σ1`, unrelated to `σ0` by any record. -/

/-- The bindings and the unknowns' types at every recorded state of `nm`'s check. -/
def statesBT (nm : String) : List (List (String × Value × Option Value) × List Value) :=
  (statesOf nm).filterMap fun (_, st) =>
    if st.env.size == 2 then some ((st.env[1]!.binds.toList.drop 1).map showB', st.absTy.toList) else none

-- D157: a RECORD about a checker that no longer exists (it inferred the match's type from its arms). On main before
-- D157, `QZ`'s check reached `q : Eq(Nat, σ0, 0)` and `QZ2`'s `q2 : Eq(Nat, σ1, 0)`; now both are rejected before `q` is
-- bound, so no recorded state binds it (`qz_type_true` above stays as the record of why that case was satisfiable)
#guard !((statesBT "QZ").any fun (bs, _) => bs.any fun (x, _, _) => x == "q")
#guard !((statesBT "QZ2").any fun (bs, _) => bs.any fun (x, _, _) => x == "q")
#guard (statesBT "Q").all fun (bs, _) => bs.all fun (x, _, T) => x != "q" || T == some (.tInd "True" [])

end Ochr.Meaning.Steps.ProofMatchArmG

/-! ## FINDING (docs/31 D338): an UNTYPED match on a proof whose type is wanted returns no type

`evalMatchByType` does not run a match on a proof of a non-subsingleton in an untyped run (`!typed && !large`: `⋆`, no
type), even where the context wants the type (`let`'s `demand true`: `wantTy`). The wrapper's (R4) (`OutL`'s
`w → T? = none → r.2.m = err`, with `w = TyWanted`) then asks the reference's type to be `err`, and it is `prop True`:
`ProofMatchStepG` (`EvalAtIf` at the match, every `typed`) is FALSE at such a run. Reached by an ACCEPTED program: `C`
runs `D`'s body in place (untyped, `runBody`), and `let q = match h {…}` binds `q` to `⋆` with NO type, stored or
deferred, so lead58's `ProofBindG` ("a binding holding `⋆` has a proposition's code as its reference type") is FALSE
there too: `Env.hintAt` reads such a binding at `err` (`hintAt_untyped`). -/

open Ochr.Test in
#guard_msgs (drop warning) in
ochr PMUnt {
  inductive Or2 (P : Prop) (Q : Prop) : Prop := inl(p : P) | inr(q : Q)
  -- D157 (main, merged by lead60): `D` and `D2` are now rejected at their definition (no given type), so no accepted
  -- program runs such a match in place, and `C`, `C2` are rejected for want of them. The finding is a RECORD about a
  -- checker that no longer exists; D158 makes a typeless `let` an internal error in every run besides.
  reject def D (P : Prop) (h : Or2(P, P)) : Nat := (let q = match h { inl(a) => a, inr(b) => b, }; Z)
  reject def C (u : Nat) : Nat := D(True, inl(refl))
  reject def D2 (P : Prop) (h : Or2(P, P)) : Nat := (let q = match h { inl(a) => a, inr(b) => b, }; let k = q; Z)
  reject def C2 (u : Nat) : Nat := D2(True, inl(refl))
}

namespace Ochr.Meaning.Steps.ProofMatchArmG

open Ochr

#guard (Ochr.Test.runWith (some Prelude) "PMUnt" PMUnt {} (located := false)).allAsExpected

/-- The deep log (every evaluation at call depth above 0, private copies included) of a definition's check. -/
def deepU (nm : String) : List LogEntry :=
  let r := Ochr.Test.runWith (some Prelude) "PMUnt" PMUnt { recordDeep := true, recordDeepPrivate := true }
    (located := true)
  match r.rows.find? (·.name == nm) with
  | some row => row.trace.toList
  | none => []

/-- The deep entries and exits, with the wanted and deferral flags, the mode, and the top frame's bindings. -/
def deepRows (nm : String) : List (Bool × Option (Value × Option Value) × Bool × Bool × Bool × List Binding) :=
  (deepU nm).filterMap fun e => match e with
    | .deep ex fl st => some (ex, fl, st.wantTy, st.deferCallTy,
        !st.headEval && !st.copying && !st.inPlace, (st.env.toList.getLast?.map (·.binds.toList)).getD [])
    | _ => none

-- D157: flipped. Before, `D`'s body ran in place with the type wanted, exited `⋆` with no type, and bound `q` (and `k`)
-- with neither a stored nor a deferred type; now no state of `C`'s or `C2`'s check binds either
#guard !((deepRows "C").any fun (_, _, _, _, _, bs) => bs.any fun b => b.hint.name == "q")
#guard !((deepRows "C2").any fun (_, _, _, _, _, bs) => bs.any fun b => b.hint.name == "k")

end Ochr.Meaning.Steps.ProofMatchArmG

namespace Ochr.Meaning.Steps.Form.Erased

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-- **A binding with neither a stored nor a deferred type is read at the error type** (PROVED): so at `q` above
`ProofBindG`'s clause (ii), "its reference type is a proposition's code", fails (`prop_ne_err`). -/
theorem hintAt_untyped {K : RunCtx} {ρ : Assignment} {env : Env} {f j : Nat} {b : Binding}
    (hb : env[f]?.bind (·.binds[j]?) = some b) (hT : b.ty = none) (hL : b.lazyTy = none) :
    (Env.hintAt K.dm K.M K.Γ ρ env (.bind f j)).m = TyM.err := by
  simp only [Env.hintAt, hb, hT, hL]; rfl

theorem not_prop_hintAt_untyped {K : RunCtx} {ρ : Assignment} {env : Env} {f j : Nat} {b : Binding}
    (hb : env[f]?.bind (·.binds[j]?) = some b) (hT : b.ty = none) (hL : b.lazyTy = none) :
    ¬ ∃ P : Prop, (Env.hintAt K.dm K.M K.Γ ρ env (.bind f j)).m = TyM.prop P := by
  rintro ⟨P, hP⟩
  rw [hintAt_untyped hb hT hL] at hP
  exact prop_ne_err P hP.symm

end Ochr.Meaning.Steps.Form.Erased
