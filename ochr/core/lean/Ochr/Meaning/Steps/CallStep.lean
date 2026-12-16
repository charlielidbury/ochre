import Ochr.Meaning.Steps.CallStartInv
import Ochr.Meaning.Steps.UnderCheck
import Ochr.Meaning.Steps.CallPtUnchecked
import Ochr.Meaning.Steps.ArgsHeldU

/-!
# The step for a call of an accepted global, in place: what it assumes (lead39, 2026-11-28; docs/31 D241)

The brief's task 2. `CallFnG` (`MasterCall`) at a head `g` that is an ACCEPTED global (not under check, not of class
proof) whose body forms no function, function type or `Id` (`Term.frameFree`): the checker's `callFn` runs the body in
place, or closes the call off when the body is stuck. This file states, classed, the facts about the checker's run it
needs, and assembles the branch from them and the model's C1 (`callInPlace_of`, whose start is now proved,
`CallStartInv.callStartG`).

The facts, read against today's checker (`Machine.callFn`, `runBody`, `runBodyCore`, `popFrame`; main through D138):
- `CallRanSimG` (MIXED; the paper's case 1, steps 1 to 5 but the link): the checker's run is simulated by the reference's
  run IN PLACE (`CallRef.runCallRef`: the result label reserved and lent at a borrow codomain, the callee's frame pushed,
  the body, the pop) when the body ran, and by `callOf` when it closed off. Its parts, by reading:
  (i) the front: [Call-type] (typed) and [Rec] (typed) change no reference state; [Lend]'s marks for a label `g₀`
  reserved from the counter are the reference's `callPre` (the fills at the borrow arguments' sites), the renaming
  extended `g₀ ↦ s.nextLoan` (CHECKER: `callFn` reserves `g₀` with `freshLoan` before the body and marks with
  `lendEnv (.mark l g₀)`; pinned by `CallGAttack`'s `Kr`: `borrow_1 0`, `b ↦ lent_1 loan_1`);
  (ii) the push (C2): `runBodyCore` binds `self` at its Π-type and each parameter at its type at the arguments (a
  borrow parameter's at the call point, the others deferred, `lazyTy`), the head and arguments taken off the caller's
  temporaries (D115); the reference's `callFrame` binds them at the binders read at the forming state: equal by
  statement transfer (C2), and the hint (`hintLater`/`declCallType`) means the codomain at the arguments (N9);
  (iii) the body, by the induction hypothesis (`EvalAt` untyped, tail flag set), its (E4) from C1's `callOf` side;
  (iv) the pop (`pushTempAt` at the call's type, `popFrame`, `popTemp`) against `popCallFrame`, the result's label kept
  and every other label of the frame or made by the body ended in both;
  (v) the tail (`callFn` after `r`): the result renamed into `g₀` (`lendEnv (.into k g₀)`, D99) against `runCallRef`'s
  `endInto`; η at `Unit` (`etaUnit res`) against the reference's `Unit` reading; the deferred type (`callTyLater`).
  The closed-off half is lead29's/lead31's `CallClosedG` (D206), unchanged.
- `CallPtLocalG` (MIXED): at a related call point, the reference's state meets C1's hypotheses: goodness, locality,
  well-founded lending (from the checker's acyclic loans through the relation, N5), every site at a position, the
  borrow arguments' labels live and distinct, labelled exactly at the borrow parameters; and AT A TYPED CALL ONLY (lead65,
  RULING-65-T4, docs/31 D359) the arguments members of the domains ([Call-type]), `BorrowArgsTyped` (the reference's own
  strict test) and `ArgsHeld` (D240: from `BorrowArgsTyped` and the round trip of codes). At an UNCHECKED call these
  three are read off the reference's success (`callPtMembers_of`: `domMembers_of_callOf`, `bat_of_refCall`, PROVED;
  `ArgsHeldUG`, MODEL).
- `AcceptedGlobalG` (MODEL, a clause of the context): an accepted global's meaning is the `.fix` clause's closure at its
  forming state, a member of its type, its body's embedded values good (from `GlobalsOk.fn`, `.mem` and the `.fix`
  clause, `run_fix_def`; by reading).
- `OccursLiveG` (was CHECKER, (WF2)): every label occurring in a checker state after a call is live. PROVED from `Pre`
  (`occursLiveG_holds`, lead81, docs/31 D413): a loan by (L′), a borrow by (WF1).
And the model's: `CallPopG` (read, D230), `FixEqG` (from `RecDescG`, `FnGoodG`: `FixEqDesc.fixEqG_of`).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.CallInPlace
  Ochr.Meaning.Steps.Form.FrameEnd

/-- **`CallFnG`'s conclusion at a reference run `x` of the call** (`refCall`, the run in place, `callOf`), with the goal's
meaning kept (the goal clause, lead48, docs/31 D290) and (lead90, the twelfth change DERIVED, docs/31 D433) the waiting
temporaries' clause below the EXIT's profile: `CallConclT` (`Steps/UnderCheck.lean`) at the model clause. The in-place
path concludes it through `CallExitG` (the front's clause in checker form, `CallEntry.temps`; the body's, the induction
hypothesis's); the closed-off facts conclude the checker form, `CallConcl.of_same` the model clause from it. -/
def CallConcl (K : RunCtx) (φ : Future) (Δ : Nat → TyS) (ρ : Assignment) (π : Nat → Nat) (stc st₁ : MState)
    (x : SM Res) (sc : SState) (v : Value) (T? : Option Value) (cf : CallFlags) (typed : Bool) : Prop :=
  CallConclT (fun ρ' Δ' π' => TempsMeanBelow (profM st₁) { K with Δ := Δ } ρ φ π stc st₁ ρ' Δ' π') K φ Δ ρ π stc st₁ x
    sc v T? cf typed

/-- **The model clause of a closed-off call, PROVED from its checker form** (lead90, RULING-90-1 (2)): the same value at
the same position means what it meant (stability (α), under the branch's own extension, bounded by `Pre` at the call
point); the exit's profile lies within the floor. -/
theorem CallConcl.of_same {K : RunCtx} {φ : Future} {Δ : Nat → TyS} {ρ : Assignment} {π : Nat → Nat}
    {stc st₁ : MState} {x : SM Res} {sc : SState} {v : Value} {T? : Option Value} {cf : CallFlags} {typed : Bool}
    {F : List Nat} (h : CallConclT (fun _ _ _ => True) K φ Δ ρ π stc st₁ x sc v T? cf typed)
    (hp : Pre { K with Δ := Δ } ρ stc) (hF : ∀ f, (profM st₁).getD f 0 ≤ F.getD f 0) (hs : TempsSame F stc st₁) :
    CallConcl K φ Δ ρ π stc st₁ x sc v T? cf typed :=
  let ⟨ρ', Δ', π', r, s', he, hx, hm, ha, hl, hp', hr, hd, hg, _⟩ := h
  ⟨ρ', Δ', π', r, s', he, hx, hm, ha, hl, hp', hr, hd, hg, TempsMeanBelow.of_same hp he (hs.mono hF)⟩

/-- **The call's floor covers its exit's profile** (`profM_callFn`, PROVED): at a clean call point the head and the
arguments are taken off the top frame. -/
theorem callFn_floor {nf : Nat} {typed : Bool} {fT : Option Value} {ws : Array Value} {tys : Array (Option Value)}
    {hd : Bool} {cls? recUid? : Option Nat} {res : DeclInfo} {fills : Array Bool} {want defer : Bool}
    {resTy : Option Value} {stc st₁ : MState} {b : Nat} {a : Value × Option Value} (hcpc : CallPtClean stc tys)
    (h : Runs (Ochr.callFn nf typed fT ws.size tys hd cls? recUid? res fills want defer resTy) stc b a st₁) :
    ∀ f, (profM st₁).getD f 0 ≤ (Machine.subTop (ws.size + 1) (profM stc)).getD f 0 := fun f => by
  rw [profM_callFn (refsLF_of_clean hcpc.1) h]; exact Nat.le_refl _

/-- **The checker's call of an accepted global, simulated in place or closed off** (MIXED; the parts (i) to (v) of the
module docstring, and `CallClosedG`). At a body in the frame-free fragment (lead40, docs/31 D244: the hypothesis
`frameFree` added, which the in-place branch has and C1 needs, for the body's (E4)); assembled from the induction
hypothesis and named facts in `Steps/CallRanSim` (`callRanSimG_of`). At a clean call point (`CallPtClean`, lead55, docs/31
D312), handed to `CallEnterG`, which states the body's start clean; its proof applies no `MachineClean` itself. -/
def CallRanSimG (K : RunCtx) (φ : Future) : Prop :=
  ∀ n, IH K φ (n + 1) → ∀ (Δ : Nat → TyS) (ρ : Assignment) (π : Nat → Nat) (g : String) (hd typed : Bool)
    (fT : Option Value) (ws : Array Value) (tys : Array (Option Value)) (cf : CallFlags) (stc st₁ : MState)
    (sc : SState) (asR : List Res) (v : Value) (T? : Option Value) (bh : Nat)
    (gd : GDef) (self : Hint) (hs : List Hint) (ds : List Term) (c : Term) (dec : Option Nat) (body : Term),
    K.cur.map (·.1) ≠ some g → stc.recStack.any (·.fn == .gfn g) = false → GlobalsOk K stc →
    stc.globals.find? (·.name == g) = some gd → gd.fn? = some (.fix self hs ds c dec body) → lG K hs ds c ≠ 0 →
    body.frameFree = true → RecTie { K with Δ := Δ } ρ stc → CallPtClean stc tys →
    ModeR stc → stc.tailNext = false → 0 < stc.env.size →
    CallPt { K with Δ := Δ } ρ φ π stc sc g ws tys (K.C.global g) asR →
    fT = (stc.globals.find? (·.name == g)).map (·.ty) →
    (typed = false → (refCall { K with Δ := Δ } (K.C.global g) asR sc).isSome) →
    DecTab K.D st₁ →
    Runs (Ochr.callFn n typed fT ws.size tys hd none none cf.res cf.fills cf.want cf.defer none) stc bh (v, T?) st₁ →
    (CallConcl K φ Δ ρ π stc st₁ (runCallRef { K with Δ := Δ } ρ φ (K.C.global g) [] (.fix self hs ds c dec body) [] asR)
        sc v T? cf typed ∨
      CallConcl K φ Δ ρ π stc st₁ (callOf K.dm.read (K.C.global g) asR) sc v T? cf typed) ∧
    Kept stc st₁

/-- **The reference's call point meets C1's hypotheses** (MIXED; see the module docstring). RESTATED (lead65,
RULING-65-T4, docs/31 D359; the family turned round): at the call point of a run of `callFn` at the flag `typed`, its
three membership clauses (the arguments members of the domains, `DomMembers`; the reference's strict test
`BorrowArgsTyped`; the labels held at the parameters' content types, `ArgsHeld`) are asserted only at a TYPED call, where
the checker's [Call-type] compared each argument with its domain. At an UNCHECKED call neither run checks them; they are
read off the reference's success there, which the call's entry condition gives (`typed = false → refCall … isSome`):
`domMembers_of_callOf`, `bat_of_refCall` (PROVED, `Steps/CallPtUnchecked`) and `ArgsHeldUG` (MODEL). The rest (goodness,
locality, well-founded lending, sites, live and distinct labels, labels exactly at the borrow parameters) at every call
point, as before. -/
def CallPtLocalG (K : RunCtx) (φ : Future) : Prop :=
  ∀ (Δ : Nat → TyS) (ρ : Assignment) (π : Nat → Nat) (g : String) (ws : Array Value) (tys : Array (Option Value))
    (stc : MState) (sc : SState) (asR : List Res) (gd : GDef) (self : Hint) (hs : List Hint) (ds : List Term) (c : Term)
    (dec : Option Nat) (body : Term) (n : Nat) (hd typed : Bool) (fT : Option Value) (cf : CallFlags) (st₁ : MState)
    (bh : Nat) (v : Value) (T? : Option Value),
    stc.globals.find? (·.name == g) = some gd → gd.fn? = some (.fix self hs ds c dec body) →
    CallPt { K with Δ := Δ } ρ φ π stc sc g ws tys (K.C.global g) asR →
    Runs (Ochr.callFn n typed fT ws.size tys hd none none cf.res cf.fills cf.want cf.defer none) stc bh (v, T?) st₁ →
    Strict.SGood K.dm K.Γ φ (callPre c asR sc) ∧ SState.RInv (fun _ => False) (callPre c asR sc) ∧
    LendWF (callPre c asR sc) ∧
    (∀ l (y : Site), y ∈ (callPre c asR sc).lent l → y.pos ∈ (callPre c asR sc).positions) ∧
    (∀ a ∈ asR, ∀ l, a.2.label = some l → (callPre c asR sc).Live l) ∧ (argLabels asR).Nodup ∧
    (∀ (i : Nat) (a : Res) (d : PiDom), asR[i]? = some a → (psG { K with Δ := Δ } ρ φ ds)[i]? = some d →
      (a.2.label.isSome = d.isRef)) ∧
    (typed = true →
      DomMembers K.dm.read (psG { K with Δ := Δ } ρ φ ds) (asR.map (·.1)) ∧
      BorrowArgsTyped K.dm.read (K.C.global g) asR sc ∧ ArgsHeld { K with Δ := Δ } ρ φ ds c asR (callPre c asR sc))

/-- **`CallPtLocalG` as stated before lead65** (kept as the record): the three membership clauses at EVERY call point,
an unchecked one included, where neither run checks them. -/
def CallPtLocalG_allRuns (K : RunCtx) (φ : Future) : Prop :=
  ∀ (Δ : Nat → TyS) (ρ : Assignment) (π : Nat → Nat) (g : String) (ws : Array Value) (tys : Array (Option Value))
    (stc : MState) (sc : SState) (asR : List Res) (gd : GDef) (self : Hint) (hs : List Hint) (ds : List Term) (c : Term)
    (dec : Option Nat) (body : Term),
    stc.globals.find? (·.name == g) = some gd → gd.fn? = some (.fix self hs ds c dec body) →
    CallPt { K with Δ := Δ } ρ φ π stc sc g ws tys (K.C.global g) asR →
    Strict.SGood K.dm K.Γ φ (callPre c asR sc) ∧ SState.RInv (fun _ => False) (callPre c asR sc) ∧
    LendWF (callPre c asR sc) ∧
    (∀ l (y : Site), y ∈ (callPre c asR sc).lent l → y.pos ∈ (callPre c asR sc).positions) ∧
    (∀ a ∈ asR, ∀ l, a.2.label = some l → (callPre c asR sc).Live l) ∧ (argLabels asR).Nodup ∧
    DomMembers K.dm.read (psG { K with Δ := Δ } ρ φ ds) (asR.map (·.1)) ∧
    (∀ (i : Nat) (a : Res) (d : PiDom), asR[i]? = some a → (psG { K with Δ := Δ } ρ φ ds)[i]? = some d →
      (a.2.label.isSome = d.isRef)) ∧
    BorrowArgsTyped K.dm.read (K.C.global g) asR sc ∧ ArgsHeld { K with Δ := Δ } ρ φ ds c asR (callPre c asR sc)

/-- **The labels at an unchecked call are held at their parameters' content types** (MODEL; READ TRUE; lead65,
RULING-65-T4, docs/31 D359): at an accepted global's call point whose arguments are members of the domains and whose
strict test passes (both read off the reference's success at an unchecked call: `domMembers_of_callOf`,
`bat_of_refCall`), each borrow argument's label is held at its parameter's content type as the closure's binder reads
it (`ArgsHeld`). The strict test reads the content types off the function type's telescope CODE (`refTysOf`: the toTy of
each borrow domain's code), the binder off its meaning (`paramBind`): they agree by the round trip of codes,
`toTy (codeOf T) = T` at a canonical type that fits the level (`Lvl.Fits.toTy_code`), which a borrow domain meets: its
content is in `Type₀` (D66, [T-Ref] at the definition's typed check), a level-0 code, canonical and fitting every data
sort. A property of the global's TYPE, established at its acceptance; nothing about the run (D240 named the route). -/
-- SUPERSEDED (lead70): not provable as stated (handoff 66, item 1); restated as `ArgsHeldU.ArgsHeldUR` and PROVED
-- (`ArgsHeldU.argsHeldUR`); its consumers now take the one named fact `ArgsHeldU.BorrowDomsCanonG`. Kept as a record.
def ArgsHeldUG (K : RunCtx) (φ : Future) : Prop :=
  ∀ (Δ : Nat → TyS) (ρ : Assignment) (π : Nat → Nat) (g : String) (ws : Array Value) (tys : Array (Option Value))
    (stc : MState) (sc : SState) (asR : List Res) (gd : GDef) (self : Hint) (hs : List Hint) (ds : List Term) (c : Term)
    (dec : Option Nat) (body : Term),
    stc.globals.find? (·.name == g) = some gd → K.cur.map (·.1) ≠ some g → gd.fn? = some (.fix self hs ds c dec body) →
    GlobalsOk K stc → CallPt { K with Δ := Δ } ρ φ π stc sc g ws tys (K.C.global g) asR →
    DomMembers K.dm.read (psG { K with Δ := Δ } ρ φ ds) (asR.map (·.1)) →
    BorrowArgsTyped K.dm.read (K.C.global g) asR sc →
    ArgsHeld { K with Δ := Δ } ρ φ ds c asR (callPre c asR sc)

/-- **An accepted global's meaning is its `.fix` closure at its forming state** (MODEL; a clause of the context, by
reading from `GlobalsOk.fn`, `.mem` and `run_fix_def`), at every `Δ`; its body's embedded values are good. -/
def AcceptedGlobalG (K : RunCtx) (st : MState) : Prop :=
  ∀ (g : String) (gd : GDef) (self : Hint) (hs : List Hint) (ds : List Term) (c : Term) (dec : Option Nat) (body : Term),
    st.globals.find? (·.name == g) = some gd → K.cur.map (·.1) ≠ some g → gd.fn? = some (.fix self hs ds c dec body) →
    ∀ (Δ : Nat → TyS) (ρ : Assignment) (φ : Future),
      (K.C.global g).1 = selfG { K with Δ := Δ } ρ φ hs ds c dec body ∧
      (K.C.global g).2.m = piTG { K with Δ := Δ } ρ φ hs ds c ∧
      (K.C.global g).1 ∈ₛ[K.dm.read] (K.C.global g).2.m ∧ body.valsOk (Strict.ValsP { K with Δ := Δ } ρ φ)

/-- A head that is no value is no sealed block's head (lead102: `valsOkHead` asks nothing there). -/
theorem valsOkHead_of_valFree (P : Value → Prop) {f : Term} (h : f.valFree = true) : f.valsOkHead P :=
  Term.valsOkHead_of_none (by cases f <;> simp_all [blockHead?, Term.valFree])

mutual
/-- **A value-free term meets `valsOk` at every predicate** (`Term.valFree` mirrors `Term.valsOk`). -/
theorem valsOk_of_valFree (P : Value → Prop) : ∀ (t : Term), t.valFree = true → t.valsOk P
  | .val _, h => by simp [Term.valFree] at h
  | .assign _ t, h | .succ t, h | .ref t, h => by
    simp only [Term.valFree] at h; simp only [Term.valsOk]; exact valsOk_of_valFree P t h
  | .letIn _ t u, h | .seq t u, h | .cong t u, h | .ascribe t u, h => by
    simp only [Term.valFree, Bool.and_eq_true] at h; simp only [Term.valsOk]
    exact ⟨valsOk_of_valFree P t h.1, valsOk_of_valFree P u h.2⟩
  | .matchNat _ z u, h => by
    simp only [Term.valFree, Bool.and_eq_true] at h; simp only [Term.valsOk]
    exact ⟨valsOk_of_valFree P z h.1, valsOk_of_valFree P u h.2⟩
  | .pi _ ds c, h => by
    simp only [Term.valFree, Bool.and_eq_true] at h; simp only [Term.valsOk]
    exact ⟨valsOkList_of_valFree P ds h.1, valsOk_of_valFree P c h.2⟩
  | .fix _ _ ds c _ b, h => by
    simp only [Term.valFree, Bool.and_eq_true] at h; simp only [Term.valsOk]
    exact ⟨valsOkList_of_valFree P ds h.1.1, valsOk_of_valFree P c h.1.2, valsOk_of_valFree P b h.2⟩
  | .call f as _, h => by
    simp only [Term.valFree, Bool.and_eq_true] at h; simp only [Term.valsOk]
    exact ⟨valsOk_of_valFree P f h.1, valsOkList_of_valFree P as h.2, valsOkHead_of_valFree P h.1⟩
  | .eq a b c, h | .id a b c, h => by
    simp only [Term.valFree, Bool.and_eq_true] at h; simp only [Term.valsOk]
    exact ⟨valsOk_of_valFree P a h.1.1, valsOk_of_valFree P b h.1.2, valsOk_of_valFree P c h.2⟩
  | .prim _ as, h | .tind _ as, h => by
    simp only [Term.valFree] at h; simp only [Term.valsOk]; exact valsOkList_of_valFree P as h
  | .ctor _ _ _ ps as, h => by
    simp only [Term.valFree, Bool.and_eq_true] at h; simp only [Term.valsOk]
    exact ⟨valsOkList_of_valFree P ps h.1, valsOkList_of_valFree P as h.2⟩
  | .matchInd _ _ arms, h => by
    simp only [Term.valFree] at h; simp only [Term.valsOk]; exact valsOkArms_of_valFree P arms h
  | .place _, _ | .borrow _, _ | .const _, _ | .sort _, _ | .nat, _ | .zero, _ | .unit, _ | .tt, _ => by
    simp [Term.valsOk]
termination_by structural t => t

theorem valsOkList_of_valFree (P : Value → Prop) : ∀ (ts : List Term), Term.valFreeList ts = true → Term.valsOkList P ts
  | [], _ => by simp [Term.valsOkList]
  | t :: ts, h => by
    simp only [Term.valFreeList, Bool.and_eq_true] at h; simp only [Term.valsOkList]
    exact ⟨valsOk_of_valFree P t h.1, valsOkList_of_valFree P ts h.2⟩
termination_by structural ts => ts

theorem valsOkArms_of_valFree (P : Value → Prop) :
    ∀ (arms : List (Hint × Term)), Term.valFreeArms arms = true → Term.valsOkArms P arms
  | [], _ => by simp [Term.valsOkArms]
  | (_, t) :: ts, h => by
    simp only [Term.valFreeArms, Bool.and_eq_true] at h; simp only [Term.valsOkArms]
    exact ⟨valsOk_of_valFree P t h.1, valsOkArms_of_valFree P ts h.2⟩
termination_by structural arms => arms
end

/-- **`AcceptedGlobalG` at the call point, from `GlobalsOk` there** (docs/31 D253): its meaning part is
`GlobalsOk.accepted`, its last conjunct (the body's embedded values good) holds because the code holds none
(`GlobalsOk.codeValFree`). Replaces the every-state hypothesis `∀ st, AcceptedGlobalG K st`, FALSE at every context. -/
theorem acceptedGlobalG_of {K : RunCtx} {st : MState} (h : GlobalsOk K st) : AcceptedGlobalG K st := by
  intro g gd self hs ds c dec body hf hcur hfn Δ ρ φ
  obtain ⟨h1, h2, h3⟩ := h.accepted g gd self hs ds c dec body hf hcur hfn Δ ρ φ
  have hvf := h.codeValFree g gd _ hf hfn
  simp only [Term.valFree, Bool.and_eq_true] at hvf
  exact ⟨h1, h2, h3, valsOk_of_valFree _ body hvf.2⟩

/-- **The call point's clauses at every flag** (lead65, RULING-65-T4, docs/31 D359): `CallPtLocalG`'s, with its three
membership clauses at a TYPED call from it and at an UNCHECKED call read off the reference's success, which the call's
entry condition supplies however the caller obtained it (the call in place's body, the comparison's generic call):
`DomMembers` (`domMembers_of_callOf`, PROVED: the reference's data call decodes every argument at its domain's code),
`BorrowArgsTyped` (`bat_of_refCall`, PROVED: `refCall`'s own strict test), `ArgsHeld` (`ArgsHeldUG`, MODEL). The
conclusion is the old `CallPtLocalG`'s, so its consumers read it unchanged. -/
theorem callPtMembers_of {K : RunCtx} {φ : Future} (hpt : CallPtLocalG K φ) (hBC : ArgsHeldU.BorrowDomsCanonG K φ)
    {Δ : Nat → TyS} {ρ : Assignment} {π : Nat → Nat} {g : String} {ws : Array Value} {tys : Array (Option Value)}
    {stc : MState} {sc : SState} {asR : List Res} {gd : GDef} {self : Hint} {hs : List Hint} {ds : List Term}
    {c : Term} {dec : Option Nat} {body : Term} {n : Nat} {hd typed : Bool} {fT : Option Value} {cf : CallFlags}
    {st₁ : MState} {bh : Nat} {v : Value} {T? : Option Value}
    (hcur : K.cur.map (·.1) ≠ some g) (hG : GlobalsOk K stc) (hl0 : lG K hs ds c ≠ 0)
    (hfind : stc.globals.find? (·.name == g) = some gd) (hfn : gd.fn? = some (.fix self hs ds c dec body))
    (hcp : CallPt { K with Δ := Δ } ρ φ π stc sc g ws tys (K.C.global g) asR)
    (hrun : Runs (Ochr.callFn n typed fT ws.size tys hd none none cf.res cf.fills cf.want cf.defer none) stc bh (v, T?) st₁)
    (hok : typed = false → (refCall { K with Δ := Δ } (K.C.global g) asR sc).isSome) :
    Strict.SGood K.dm K.Γ φ (callPre c asR sc) ∧ SState.RInv (fun _ => False) (callPre c asR sc) ∧
    LendWF (callPre c asR sc) ∧
    (∀ l (y : Site), y ∈ (callPre c asR sc).lent l → y.pos ∈ (callPre c asR sc).positions) ∧
    (∀ a ∈ asR, ∀ l, a.2.label = some l → (callPre c asR sc).Live l) ∧ (argLabels asR).Nodup ∧
    DomMembers K.dm.read (psG { K with Δ := Δ } ρ φ ds) (asR.map (·.1)) ∧
    (∀ (i : Nat) (a : Res) (d : PiDom), asR[i]? = some a → (psG { K with Δ := Δ } ρ φ ds)[i]? = some d →
      (a.2.label.isSome = d.isRef)) ∧
    BorrowArgsTyped K.dm.read (K.C.global g) asR sc ∧ ArgsHeld { K with Δ := Δ } ρ φ ds c asR (callPre c asR sc) := by
  obtain ⟨hgood, hloc, hlw, hsites, hlive, hnd, hlab, hT⟩ :=
    hpt Δ ρ π g ws tys stc sc asR gd self hs ds c dec body n hd typed fT cf st₁ bh v T? hfind hfn hcp hrun
  have key : DomMembers K.dm.read (psG { K with Δ := Δ } ρ φ ds) (asR.map (·.1)) ∧
      BorrowArgsTyped K.dm.read (K.C.global g) asR sc ∧ ArgsHeld { K with Δ := Δ } ρ φ ds c asR (callPre c asR sc) := by
    cases typed with
    | true => exact hT rfl
    | false =>
      have hsucc := hok rfl
      have hbt := bat_of_refCall hsucc
      rw [refCall_eq_callOf hbt] at hsucc
      obtain ⟨⟨r, s'⟩, hx⟩ := Option.isSome_iff_exists.mp hsucc
      obtain ⟨-, hty, -, -⟩ := acceptedGlobalG_of hG g gd self hs ds c dec body hfind hcur hfn Δ ρ φ
      have hdom := domMembers_of_callOf K.dm.read (lG { K with Δ := Δ } hs ds c) _ _ _ asR sc s' r hl0 hty hx
      -- lead70: `ArgsHeldUG` restated and PROVED (`ArgsHeldU.argsHeldUR`); its one named fact is the borrow domains'
      -- canonicity (`BorrowDomsCanonG`)
      exact ⟨hdom, hbt, ArgsHeldU.argsHeldUR K φ Δ ρ g stc sc asR gd self hs ds c dec body hfind hcur hfn hG hl0
        (hok rfl) hlab (hBC Δ ρ stc g gd self hs ds c dec body _ hfind hcur hfn hG hdom)⟩
  exact ⟨hgood, hloc, hlw, hsites, hlive, hnd, key.1, hlab, key.2.1, key.2.2⟩

/-- **Every label occurring in a checker state after a call is live** (was CHECKER; (WF2) outside a sealed program's run).
PROVED from `Pre` by `occursLiveG_holds` below (lead81, docs/31 D413). -/
def OccursLiveG (K : RunCtx) : Prop :=
  ∀ (Δ : Nat → TyS) (ρ : Assignment) (st : MState), Pre { K with Δ := Δ } ρ st →
    ∀ l, st.Occurs l → liveLoan st.env l = true

/-! ### `OccursLiveG` from the invariant (lead81, docs/31 D413)

The clause (e3) of RULING-79-B3, "every borrow labelled `l` anywhere in Ω is found by `findBorrow`", is ALREADY a
consequence of (WF1): a borrow is the whole value of a position, never inside data, a sealed program, a closure or
another borrow's content, so a borrow atom anywhere in a value of Ω is that position's own root, which `findBorrow`
finds. The loan half is (L′) (`ShapeFacts.loans`). So `OccursLiveG` needs no new clause and no named fact. -/

mutual
/-- `anyAtom` of a disjunction is the disjunction of the `anyAtom`s. -/
theorem anyAtom_orEq (P Q : Value → Bool) :
    ∀ (v : Value), v.anyAtom (fun a => P a || Q a) = (v.anyAtom P || v.anyAtom Q) := by
    intro v; cases v <;> simp only [Value.anyAtom] <;>
      (try simp only [anyAtom_orEq P Q, anyAtomList_orEq P Q, anyAtomRd_orEq P Q, Term.anyAtom_orEq P Q]) <;>
      (try simp only [Bool.or_assoc, Bool.or_comm, Bool.or_left_comm, Bool.false_or])

theorem anyAtomList_orEq (P Q : Value → Bool) :
    ∀ (vs : List Value), Value.anyAtomList (fun a => P a || Q a) vs = (Value.anyAtomList P vs || Value.anyAtomList Q vs)
  | [] => by simp [Value.anyAtomList]
  | v :: vs => by
    simp only [Value.anyAtomList, anyAtom_orEq P Q v, anyAtomList_orEq P Q vs]
    simp only [Bool.or_assoc, Bool.or_left_comm]

theorem anyAtomRd_orEq (P Q : Value → Bool) :
    ∀ (rd : List (DeclInfo × Value)), Value.anyAtomRd (fun a => P a || Q a) rd = (Value.anyAtomRd P rd || Value.anyAtomRd Q rd)
  | [] => by simp [Value.anyAtomRd]
  | (_, v) :: rd => by
    simp only [Value.anyAtomRd, anyAtom_orEq P Q v, anyAtomRd_orEq P Q rd]
    simp only [Bool.or_assoc, Bool.or_left_comm]

theorem Term.anyAtom_orEq (P Q : Value → Bool) :
    ∀ (t : Term), t.anyAtom (fun a => P a || Q a) = (t.anyAtom P || t.anyAtom Q) := by
    intro t; cases t <;> simp only [Term.anyAtom] <;>
      (try simp only [anyAtom_orEq P Q, Term.anyAtom_orEq P Q, Term.anyAtomList_orEq P Q, Term.anyAtomArms_orEq P Q]) <;>
      (try simp only [Bool.or_assoc, Bool.or_comm, Bool.or_left_comm, Bool.false_or])

theorem Term.anyAtomList_orEq (P Q : Value → Bool) :
    ∀ (ts : List Term), Term.anyAtomList (fun a => P a || Q a) ts = (Term.anyAtomList P ts || Term.anyAtomList Q ts)
  | [] => by simp [Term.anyAtomList]
  | t :: ts => by
    simp only [Term.anyAtomList, Term.anyAtom_orEq P Q t, Term.anyAtomList_orEq P Q ts]
    simp only [Bool.or_assoc, Bool.or_left_comm]

theorem Term.anyAtomArms_orEq (P Q : Value → Bool) :
    ∀ (as : List (Hint × Term)), Term.anyAtomArms (fun a => P a || Q a) as = (Term.anyAtomArms P as || Term.anyAtomArms Q as)
  | [] => by simp [Term.anyAtomArms]
  | (_, t) :: as => by
    simp only [Term.anyAtomArms, Term.anyAtom_orEq P Q t, Term.anyAtomArms_orEq P Q as]
    simp only [Bool.or_assoc, Bool.or_left_comm]
end


theorem liveLoan_of_borrowAtom {env : Env} (h1 : WF1 env) {v : Value} (hv : v ∈ Env.values env) {l : Nat}
    (ha : v.anyAtom (fun a => match a with | .borrow l' _ => l' == l | _ => false) = true) : liveLoan env l = true := by
  obtain ⟨p, hp, rfl⟩ := Machine.mem_values_iff.mp hv
  have hb := h1.1 p hp
  have hB : ∀ x : Value, x.anyAtom (fun a => match a with | .borrow l' _ => l' == l | _ => false) = true →
      x.hasBorrow = true := fun x hx => by
    unfold Value.hasBorrow; exact Value.anyAtom_mono (fun a h => by cases a <;> simp_all) x hx
  cases hval : valAt env p with
  | borrow m w =>
    rw [hval] at hb ha
    rw [Value.anyAtom.eq_def] at ha
    simp only [Bool.or_eq_true] at ha
    rcases ha with ha | ha
    · simp only [beq_iff_eq] at ha; subst ha
      unfold liveLoan findBorrow
      rw [List.find?_isSome]
      exact ⟨p, hp, by simp [hval, Value.holdsBorrow]⟩
    · exact absurd (hB w ha) hb
  | _ => rw [hval] at hb ha; exact absurd (hB _ ha) hb

theorem occursLive_of_inv {D : Decisions} {Γ : List IndDecl} {st : MState} (hi : Inv D Γ st) :
    ∀ l, st.Occurs l → liveLoan st.env l = true := by
  rintro l ⟨v, hv, ha⟩
  rw [anyAtom_orEq] at ha
  rcases Bool.or_eq_true_iff.mp ha with ha | ha
  · exact hi.2.2.2.2.2.2.2.2.2.2.2.2.1.loans v hv l ha
  · exact liveLoan_of_borrowAtom hi.1 hv ha

/-- **`OccursLiveG` PROVED** (lead81, docs/31 D413): from `Pre`'s invariant at the kernel, (L′) and (WF1). -/
theorem occursLiveG_holds (K : RunCtx) : OccursLiveG K := by
  intro Δ ρ st hpre l ho
  have := occursLive_of_inv hpre.inv l ((occurs_norm st l).mpr ho)
  rwa [show st.norm.env = st.env.erase from rfl, liveLoan_erase] at this

/-- **The step for a call of an accepted global with a frame-free body** (`CallFnG`'s statement at such a head):
the checker's run is simulated by the reference's call, `refCall` (its strict test, then the callee's meaning applied).
At a clean call point (`CallPtClean`, lead55, docs/31 D312), passed on to `CallRanSimG`. -/
def CallAcceptedFF (K : RunCtx) (φ : Future) : Prop :=
  ∀ n, IH K φ (n + 1) → ∀ (Δ : Nat → TyS) (ρ : Assignment) (π : Nat → Nat) (g : String) (hd typed : Bool)
    (fT : Option Value) (ws : Array Value) (tys : Array (Option Value)) (cf : CallFlags) (stc st₁ : MState)
    (sc : SState) (asR : List Res) (v : Value) (T? : Option Value) (bh : Nat)
    (gd : GDef) (self : Hint) (hs : List Hint) (ds : List Term) (c : Term) (dec : Option Nat) (body : Term),
    K.cur.map (·.1) ≠ some g → stc.recStack.any (·.fn == .gfn g) = false → GlobalsOk K stc →
    stc.globals.find? (·.name == g) = some gd → gd.fn? = some (.fix self hs ds c dec body) → lG K hs ds c ≠ 0 →
    body.frameFree = true → RecTie { K with Δ := Δ } ρ stc → CallPtClean stc tys →
    ModeR stc → stc.tailNext = false → 0 < stc.env.size →
    CallPt { K with Δ := Δ } ρ φ π stc sc g ws tys (K.C.global g) asR →
    fT = (stc.globals.find? (·.name == g)).map (·.ty) →
    (typed = false → (refCall { K with Δ := Δ } (K.C.global g) asR sc).isSome) →
    DecTab K.D st₁ →
    Runs (Ochr.callFn n typed fT ws.size tys hd none none cf.res cf.fills cf.want cf.defer none) stc bh (v, T?) st₁ →
    CallConcl K φ Δ ρ π stc st₁ (refCall { K with Δ := Δ } (K.C.global g) asR) sc v T? cf typed ∧ Kept stc st₁

/-- **The in-place branch, assembled** (docs/31 D241): from the checker-side simulation `CallRanSimG`, the call point's
reference facts `CallPtLocalG`, the occurring labels' liveness (`OccursLiveG`, PROVED), the context's `AcceptedGlobalG`, and the
model's C1 (`callInPlace_of`, its start PROVED, `callStartG`), which assumes the pop `CallPopG` and the fixpoint equation
`FixEqG`. The run in place and `callOf` agree (C1), so the relation the checker's state has with the run in place's
result transfers to `callOf`'s, which is `refCall`'s once its strict test passes (`BorrowArgsTyped`). -/
theorem callAcceptedFF_of {K : RunCtx} {φ : Future} (hsim : CallRanSimG K φ) (hpt : CallPtLocalG K φ)
    (hBC : ArgsHeldU.BorrowDomsCanonG K φ)
    (hpop : ∀ Δ ρ, CallPopG { K with Δ := Δ } ρ φ) (hfc : ∀ Δ, Strict.FundCtx { K with Δ := Δ })
    (hGΔ : ∀ Δ st, GlobalsOk K st → GlobalsOk { K with Δ := Δ } st) :
    CallAcceptedFF K φ := by
  intro n ih Δ ρ π g hd typed fT ws tys cf stc st₁ sc asR v T? bh gd self hs ds c dec body hcur hns hG hfind hfn hl0
    hff hrt hcpc hm htn hsz hcp hfT hok hD hrun
  obtain ⟨hdisj, hkept⟩ := hsim n ih Δ ρ π g hd typed fT ws tys cf stc st₁ sc asR v T? bh gd self hs ds c dec body hcur
    hns hG hfind hfn hl0 hff hrt hcpc hm htn hsz hcp hfT hok hD hrun
  obtain ⟨hgood, hloc, hlw, hsites, hlive, hnd, hdom, hlab, hbt, hheld⟩ :=
    callPtMembers_of hpt hBC hcur hG hl0 hfind hfn hcp hrun hok
  have hrefCall : refCall { K with Δ := Δ } (K.C.global g) asR sc = callOf K.dm.read (K.C.global g) asR sc := by
    unfold refCall; exact if_pos hbt
  refine ⟨?_, hkept⟩
  rcases hdisj with ⟨ρ', Δ', π', r, s', hext, hx, hmean, hstr, hlabel, hpre, hrel, hdefer, hgl⟩ | hcl
  · obtain ⟨hselfV, hselfT, hmem, hv⟩ := acceptedGlobalG_of hG g gd self hs ds c dec body hfind hcur hfn Δ ρ φ
    have hIP := callInPlace_of { K with Δ := Δ } ρ φ (callStartG _ ρ φ) (hpop Δ ρ) (hfc Δ) stc
      (hGΔ Δ stc hG) g gd self hs ds c dec body hfind hcur hfn hv hff asR sc hselfV hselfT hmem hgood hloc hlw hsites
      hlive hnd hdom hlab hbt hheld
    rw [hx] at hIP
    cases hco : callOf K.dm.read (K.C.global g) asR sc with
    | none => rw [hco] at hIP; exact hIP.elim
    | some p =>
      obtain ⟨r', s''⟩ := p
      rw [hco] at hIP
      obtain ⟨hrr, htr⟩ := hIP
      subst hrr
      exact ⟨ρ', Δ', π', r, s'', hext, by rw [hrefCall, hco], hmean, hstr, hlabel, hpre,
        htr _ _ _ _ (occursLiveG_holds K Δ' ρ' _ hpre) hrel, hdefer, hgl⟩
  · obtain ⟨ρ', Δ', π', r, s', hext, hx, hrest⟩ := hcl
    exact ⟨ρ', Δ', π', r, s', hext, by rw [hrefCall]; exact hx, hrest⟩

/-! ## The step for a call of a global, composed (the brief's task 3; docs/31 D241) -/

-- `CurOnStackG` (every state's [Rec] stack holds `K.cur`'s global) is DELETED (lead47, R1, docs/31 D284): false whenever
-- a function is under check (a state with an empty stack refutes it, D253 item 3), so the call step's derivation was
-- vacuous there. Its one use, the in-place branch's "the callee is not under check", is the tie's `on` at the call
-- point, an entry condition `EvalAt` carries (`RecTie`).

/-- **A call's head `g` is a global with a `fix` code** (CHECKER: `CallPt.temps` holds `.gfn g`, which `evalCall` makes
only for a global function, `lookupGlobal`'s `fn?`), and the call is unerased only where the callee's sort is not `Prop`
(MIXED: the aligned decision `K.D.flags` against the model's sort `lG`). -/
def GlobalFixG (K : RunCtx) (φ : Future) : Prop :=
  ∀ (Δ : Nat → TyS) (ρ : Assignment) (π : Nat → Nat) (g : String) (ws : Array Value) (tys : Array (Option Value))
    (stc : MState) (sc : SState) (asR : List Res),
    CallPt { K with Δ := Δ } ρ φ π stc sc g ws tys (K.C.global g) asR →
    ∃ gd self hs ds c dec body, stc.globals.find? (·.name == g) = some gd ∧ gd.fn? = some (.fix self hs ds c dec body) ∧
      lG K hs ds c ≠ 0

/-- **`CallFnG` with what it needs** (docs/31 D241; R1, D284): `CallFnG`'s statement (the tie `RecTie` at the call point,
which `EvalAt` carries since R1 and `CallFnG` takes), the context's `GlobalsOk`, and a callee that is under check or
whose body is frame-free (the frame property is proved for such bodies only, `runFrameI_frameFree`). At a clean call point
(`CallPtClean`, lead55, docs/31 D312), as `CallFnG`, passed on to the in-place branch. -/
def CallFnGW (K : RunCtx) (φ : Future) : Prop :=
  ∀ n, IH K φ (n + 1) → ∀ (Δ : Nat → TyS) (ρ : Assignment) (π : Nat → Nat) (g : String) (hd typed : Bool)
    (fT : Option Value) (ws : Array Value) (tys : Array (Option Value)) (cf : CallFlags) (stc st₁ : MState)
    (sc : SState) (asR : List Res) (v : Value) (T? : Option Value) (bh : Nat),
    RecTie { K with Δ := Δ } ρ stc → CallPtClean stc tys → GlobalsOk K stc →
    (∀ gd self hs ds c dec body, stc.globals.find? (·.name == g) = some gd → gd.fn? = some (.fix self hs ds c dec body) →
      K.cur.map (·.1) ≠ some g → body.frameFree = true) →
    ModeR stc → stc.tailNext = false → 0 < stc.env.size →
    CallPt { K with Δ := Δ } ρ φ π stc sc g ws tys (K.C.global g) asR →
    fT = (stc.globals.find? (·.name == g)).map (·.ty) →
    (typed = false → (refCall { K with Δ := Δ } (K.C.global g) asR sc).isSome) →
    DecTab K.D st₁ →
    Runs (Ochr.callFn n typed fT ws.size tys hd none none cf.res cf.fills cf.want cf.defer none) stc bh (v, T?) st₁ →
    CallConcl K φ Δ ρ π stc st₁ (refCall { K with Δ := Δ } (K.C.global g) asR) sc v T? cf typed ∧ Kept stc st₁

/-- **The step's call phase, composed** (docs/31 D241; R1, D284): from the step for a call of the function under check
(`CallUnderCheckG`, D205), the in-place branch (`CallAcceptedFF`, assembled above), the checker fact that the head is a
global with a `fix` code (`GlobalFixG`), and the tie at the call point, which tells the branches apart (`cur`: a global on
the stack is `K.cur`'s; `on`: `K.cur`'s global is on the stack, the role `CurOnStackG` played, false as a fact about
every state). -/
theorem callFnGW_of {K : RunCtx} {φ : Future} (hU : CallUnderCheckG K φ) (hA : CallAcceptedFF K φ)
    (hF : GlobalFixG K φ) : CallFnGW K φ := by
  intro n ih Δ ρ π g hd typed fT ws tys cf stc st₁ sc asR v T? bh hrt hcpc hG hff hm htn hsz hcp hfT hok hD hrun
  have hrc : RecCurG K stc := hrt.cur
  have hrr : typed = true → RecRankG K ρ stc := fun _ => hrt.rank
  cases hst : stc.recStack.any (·.fn == .gfn g) with
  | true =>
    obtain ⟨⟨g', b⟩, hcur, hg'⟩ := Option.map_eq_some_iff.1 (hrc g hst)
    have hcur' : K.cur = some (g, b) := by rw [hcur]; simp only at hg'; rw [hg']
    -- lead90 (RULING-90-1 (2)): the closed-off fact's checker form, the rename's premise from `Pre` at the call point
    obtain ⟨hc, hts, hkept⟩ := hU n ih Δ ρ π g b hd typed fT ws tys cf stc st₁ sc asR v T? bh hcur' hst hrr hm htn hsz
      hcp hfT hok hD (labelsOwned_of_pre hcp.pre _) hrun
    exact ⟨CallConcl.of_same hc hcp.pre (callFn_floor hcpc hrun) hts, hkept⟩
  | false =>
    have hcur : K.cur.map (·.1) ≠ some g := fun e => by rw [hrt.on g e] at hst; cases hst
    obtain ⟨gd, self, hs, ds, c, dec, body, hfind, hfn, hl0⟩ := hF Δ ρ π g ws tys stc sc asR hcp
    exact hA n ih Δ ρ π g hd typed fT ws tys cf stc st₁ sc asR v T? bh gd self hs ds c dec body hcur hst hG hfind hfn
      hl0 (hff gd self hs ds c dec body hfind hfn hcur) hrt hcpc hm htn hsz hcp hfT hok hD hrun

end Ochr.Meaning.Steps.Form.Master
