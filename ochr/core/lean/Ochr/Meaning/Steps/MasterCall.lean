import Ochr.Meaning.Steps.MasterUntyped
import Ochr.Meaning.Steps.FrameFrag

/-!
# The general step for a call of a global: the statement and what it assumes (lead29, 2026-11-22; docs/31 D200)

`StepCallG` is the part of `Master.StepCall` whose head is a global's name, `g(ā)` (`.call (.const g) as hd`): `EvalAt`
for it, from the induction hypothesis, at every fuel, context and assignment, typed or untyped, erased or not. It covers
the callee's body run to a value in place (`runBody`, untyped, in tail position) and the call closed off (`closeCall`),
borrow arguments, a declared result that is a borrow ([Lend], `into`), a recursive callee (the definition being checked
called by its own name, `K.cur`), an erased call, and the call as a `let`'s right-hand side, whose type is deferred
(`LaterOk`, D183).

The reference's run of the call (`runT`'s `.call` clause, at a global head) is: the head's meaning `K.C.global g` (the
`.const` clause, no state change), the arguments (`runArgs`), then the strict test that each borrow argument's label
holds its parameter's content type, and the callee's meaning applied (`callOf`): `refCall` below. It never runs the
callee's body. The checker runs the head, the arguments (each a temporary of the caller's frame, D115), and then
`callFn`: [Call-type] (typed), [Rec] (typed), [Lend], and the body in place or [Close].

**The statement is assembled from two phases** (`stepCallG_of`, to be proved from the facts below):
- `CallHeadArgsG` (mixed): up to the CALL POINT (the head and the arguments evaluated and held as temporaries), the
  checker's run is simulated by the reference's `runArgs`, and the two call points are related (`CallPt`);
- `CallFnG` (mixed): from related call points, `callFn` is simulated by `refCall`. It splits in three
  (`CallFnGFrom`): the body run in place (`CallRanG`), closed off (`CallClosedG`), a proof value or a proof-class callee
  (`CallProofG`); the first is where the context's clauses are consumed: the callee's meaning (`GlobalsOk.fn`, and
  `memBelow` for `K.cur`), the frame property (`FrameFrag.RunFrameS`, D129, which does NOT cover a body that reads its
  own binding: `RunFrameSelfG` below), the label kind of the callee's result (`RetKindG`, ruling R3), and the recursion's
  rank (`RecRankG`).
- The erased call (the table erases it) is D158's wrapper at a call: `ErasedCallG`.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

open Classical in
/-- **The reference's call after its head and arguments** (`runT`'s `.call` clause, its last part): the strict test that
each borrow argument's label is live and holds its parameter's content type, then the callee's meaning applied. -/
noncomputable def refCall (K : RunCtx) (fv : Res) (as : List Res) : SM Res :=
  fun s => if BorrowArgsTyped K.dm.read fv as s then callOf K.dm.read fv as s else none

/-- **The step for a call of a global** (lead29's Task 1): `EvalAt` at `g(ā)`, every global name `g`, every argument
list and head flag, from the induction hypothesis. The part of `StepCall` whose head is `.const g`; the rest of
`StepCall` (a head that is a place, a closure, an embedded value) shares `CallFnG` and differs in the head's run. -/
def StepCallG (K : RunCtx) (φ : Future) : Prop :=
  ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (g : String) (as : List Term) (hd : Bool),
    EvalAt { K with Δ := Δ } ρ φ n (.call (.const g) as hd)

/-! ## The call point -/

/-- **Related call points** (D115): the checker's top frame ends with the head `gfn g` and the arguments `ws` as its
last temporaries, each argument evaluated at the type `tys[i]` (or none); the reference has the head's meaning `fv`
and the arguments' results `as`, in its state `sc`. The two states meet `Pre`/`Rel` (the temporaries counted by the
relation's holder clause, as every value in flight), the reference's is good, and each argument's value means the
reference's result, carries its label (renamed), and its type agrees. -/
structure CallPt (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (stc : MState) (sc : SState)
    (g : String) (ws : Array Value) (tys : Array (Option Value)) (fv : Res) (as : List Res) : Prop where
  temps : ∃ fr base, stc.env.back? = some fr ∧ fr.temps = base ++ #[.gfn g] ++ ws
  head : fv = K.C.global g
  pre : Pre K ρ stc
  rel : Rel K ρ φ π stc sc
  good : Strict.SGood K.dm K.Γ φ sc
  len : as.length = ws.size ∧ tys.size = ws.size
  mean : ∀ (i : Nat) (w : Value) (r : Res), ws[i]? = some w → as[i]? = some r → meanV K ρ (fun l => φ (π l)) r.2 w = r.1
  label : ∀ (i : Nat) (w : Value) (r : Res), ws[i]? = some w → as[i]? = some r → r.2.label = (Value.heldLabel w).map π
  ty : ∀ (i : Nat) (r : Res) (T : Value), as[i]? = some r → tys[i]? = some (some T) → StrAgree K ρ T r.2

/-- The flags `evalAt` reads for a call, and what `callFn` is handed by `evalCall` (D80, D82, D130): the call's declared
result reading `res`, the fills of the borrow arguments lending a `Unit` place, whether the type is wanted, and whether
the call's type is deferred (`deferHere`, the entry's flag). -/
structure CallFlags where
  res : DeclInfo
  fills : Array Bool
  want : Bool
  defer : Bool

/-- **The call point is clean** (lead55, docs/31 D312): the state (the head and the arguments held as its last
temporaries, so they are clean values) and the arguments' returned types, which [Call-type] compares with the domains by
`conv` (whose `MachineClean` field asks both sides clean). `CallHeadArgsG` concludes it; `CallFnG` and its in-place chain
take it, since the body's start, where the induction hypothesis is applied, is reached from it. -/
def CallPtClean (stc : MState) (tys : Array (Option Value)) : Prop :=
  StClean stc ∧ ∀ (i : Nat) (T : Value), tys[i]? = some (some T) → TyClean stc.absTy.size T

/-! ## The two phases -/

/-- **Up to the call point** (MIXED; to be assembled from the induction hypothesis at the head and at each argument, the
checker's inversion of `evalCall`'s loop, and the per-argument hint sites of D172/D179). From an `evalCore` state meeting
`CoreSimK`'s entry conditions for `g(ā)`, unerased by the table, a successful run of the call reaches the call point
`stc` (head and arguments held as temporaries, D115) and then runs `callFn` (`evalCall`'s last line; the head is a
`.const`, so no [Rec] mark and no `given`) at a smaller fuel, ending in a state with `st'`'s kernel and mode; and the
reference's arguments, run from any related good state, reach a call point related to `stc` (`CallPt`), under an
extension. `callFn` is handed `deferHere` and `wantHere` (D130), what `OutL` reads through `TyWanted` and `LaterOk`.
With the goal's meaning kept to the call point (the goal clause, lead48, docs/31 D290: the head and the arguments are
evaluations, each of which concludes it by the induction hypothesis; the pushes of temporaries do not write the goal).
From a CLEAN start (`EvalClean`, lead55, docs/31 D312) it concludes the call point CLEAN (`CallPtClean`: the state and the
arguments' returned types), as the goal clause: no run of a block function ends at the call point in the step, so the fact
that hands the state over states it. Its eventual proof is the inversion of `evalCall`'s loop plus `MachineClean` at the
runs the loop makes, and nothing more: `eval` at the head (hint none) and at each argument (the head's value and type,
and each returned value and type, clean by `eval`'s postcondition), `argHint` at each argument's hint (a clean type,
the new field), `pushTemp` of the head and of each argument, the private copy of a statement argument (`stmtArgIf`:
restored), the flag writes (`headEval`, `inPlace`, `demand`: no kernel field) and `callTemps` (a read). 
GAINS (lead90, docs/31 D433) the waiting temporaries' clause to the call point (`TempsMean` from the entry to `stc`):
each the head's or an argument's run's own clause (the induction hypothesis's), the pushes above them. MIXED: read.-/
def CallHeadArgsG (K : RunCtx) (φ : Future) : Prop :=
  ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (g : String) (as : List Term) (hd : Bool)
    (st st' : MState) (typed : Bool) (hint : Option Value) (v : Value) (T? : Option Value) (s : SState)
    (π : Nat → Nat) (bh : Nat),
    ModeR st → (typed = true → st.curTail = false) → st.tailNext = false → st.tailDecl = none →
    Pre { K with Δ := Δ } ρ st → RecTie { K with Δ := Δ } ρ st → Rel { K with Δ := Δ } ρ φ π st s →
    Strict.SGood K.dm K.Γ φ s →
    (Term.call (.const g) as hd).valsOk (Strict.ValsE { K with Δ := Δ } ρ φ) →
    (Term.call (.const g) as hd).absBelow st.absTy.size → (Term.call (.const g) as hd).EmbTyped { K with Δ := Δ } ρ st →
    (Term.call (.const g) as hd).CurHeadOnly { K with Δ := Δ } →
    HintBelow hint st.absTy.size →
    EvalClean K.Γ st (.call (.const g) as hd) hint → (Term.call (.const g) as hd).hasHolePrim = false →
    K.D.flags (scopeOf s) (.call (.const g) as hd) = (false, false) → DecTab K.D st' →
    Runs (Ochr.evalCore n typed (.call (.const g) as hd) hint) st bh (v, T?) st' →
    ∃ (m : Nat) (stc st₁ : MState) (fT : Option Value) (ws : Array Value) (tys : Array (Option Value)) (cf : CallFlags)
      (bh' : Nat),
      m + 1 < n ∧ cf.defer = st.deferHere ∧ cf.want = st.wantHere ∧ Kept st stc ∧ stc.tailNext = false ∧
      fT = (stc.globals.find? (·.name == g)).map (·.ty) ∧ as.length = ws.size ∧
      Runs (Ochr.callFn m typed fT as.length tys hd none none cf.res cf.fills cf.want cf.defer none) stc bh' (v, T?) st₁ ∧
      Kern st₁ st' ∧ ModeEq st₁ st' ∧ CallPtClean stc tys ∧
      ∃ (ρc : Assignment) (Δc : Nat → TyS) (πc : Nat → Nat) (asR : List Res) (sc : SState),
        Ext { K with Δ := Δ } ρ π st stc ρc Δc πc ∧
        hintM { K with Δ := Δc } ρc stc.goal = hintM { K with Δ := Δ } ρ st.goal ∧
        runArgs { K with Δ := Δ } ρ φ false (K.C.global g).2.m [] as s = some (asR, sc) ∧
        CallPt { K with Δ := Δc } ρc φ πc stc sc g ws tys (K.C.global g) asR ∧
        -- lead90: the waiting temporaries to the call point (each the head's or an argument's run's own clause, the
        -- pushes of the head and the arguments above them)
        TempsMean { K with Δ := Δ } ρ φ π st stc ρc Δc πc

/-- **The call itself** (MIXED): from related call points of a call of the global `g`, `callFn`'s successful run is
simulated by `refCall` (the borrow arguments' strict test and the callee's meaning applied): `OutL`'s content at the
call (`Out`, the deferred type a `let` reads, the promised type) and `Kept`. Its induction hypothesis is at the fuel
`callFn` runs at plus one (the body runs in place two levels down, `runBody` → `runBodyCore` → `eval`). For an untyped
run, the reference's call succeeds (`hok`, which an untyped `EvalAt`'s entry condition gives through `runArgs`). At the
call point it takes the [Rec] stack's tie (`RecTie`, R1, docs/31 D284), which `EvalAt` carries to there (`Kept.stack`):
it tells a call of the function under check (closed off at once) from a call of an accepted global (run in place). Proved
from its three branches by `CallFnGFrom`. It concludes the goal's meaning kept (the goal clause, lead48, docs/31 D290: at
the in-place branch it is the body's own clause, from the induction hypothesis: an untyped run makes no split, and its
writes of the goal, a recorded neutral's replacement or an η-refinement, keep the goal's meaning; a closed-off call
writes no goal, [Close] substituting its fills with `types := false`). At a CLEAN call point (`CallPtClean`, lead55,
docs/31 D312), which `CallHeadArgsG` concludes: the in-place branch applies the induction hypothesis at the body, from the
state `CallEnterG` hands over, which it states clean from this (`CallEntry.clean`). Nothing of `MachineClean` is used here
directly: the closed-off branch applies no induction hypothesis. 
GAINS (lead90, docs/31 D433; `CallTempsG` deleted) the waiting temporaries' clause below the exit's profile
(`CallConcl`'s), DERIVED through `CallFnGW`: the closed-off facts' checker form (`CallConcl.of_same`), the in-place
path's front, body and exit.-/
def CallFnG (K : RunCtx) (φ : Future) : Prop :=
  ∀ n, IH K φ (n + 1) → ∀ (Δ : Nat → TyS) (ρ : Assignment) (π : Nat → Nat) (g : String) (hd typed : Bool)
    (fT : Option Value) (ws : Array Value) (tys : Array (Option Value)) (cf : CallFlags) (stc st₁ : MState)
    (sc : SState) (asR : List Res) (v : Value) (T? : Option Value) (bh : Nat),
    RecTie { K with Δ := Δ } ρ stc → CallPtClean stc tys → ModeR stc → stc.tailNext = false → 0 < stc.env.size →
    CallPt { K with Δ := Δ } ρ φ π stc sc g ws tys (K.C.global g) asR →
    fT = (stc.globals.find? (·.name == g)).map (·.ty) →
    -- lead155: at a run that is not type-checking the reference's success at the call carries its test at the bound
    (typed = false → (refCall { K with Δ := Δ } (K.C.global g) asR sc).isSome ∧ CurCallOk K (.const g) (asR.map (·.1))) →
    DecTab K.D st₁ →
    Runs (Ochr.callFn n typed fT ws.size tys hd none none cf.res cf.fills cf.want cf.defer none) stc bh (v, T?) st₁ →
    -- lead155: the reference's test at the bound passes (a call of the function under check: its rank below the bound,
    -- by [Rec] at a type-checking run, `recCheck_rank_lt`; given at any other; vacuous at any other global)
    CurCallOk K (.const g) (asR.map (·.1)) ∧
    (∃ (ρ' : Assignment) (Δ' : Nat → TyS) (π' : Nat → Nat) (r : Res) (s' : SState),
      Ext { K with Δ := Δ } ρ π stc st₁ ρ' Δ' π' ∧ refCall { K with Δ := Δ } (K.C.global g) asR sc = some (r, s') ∧
      meanV { K with Δ := Δ' } ρ' (fun l => φ (π' l)) r.2 v = r.1 ∧
      (∀ T, T? = some T → StrAgree { K with Δ := Δ' } ρ' T r.2) ∧
      r.2.label = (Value.heldLabel v).map π' ∧
      Pre { K with Δ := Δ' } ρ' (st₁.withTempT v T?) ∧ Rel { K with Δ := Δ' } ρ' φ π' (st₁.withTempT v T?) s' ∧
      (cf.defer = true → ∀ caps hs ds cod rd ws', st₁.callTyLater = some (.tPi caps (.pi hs ds cod) rd, ws') →
        ({ K with Δ := Δ' }).M.paramTy ρ' (.tPi caps (.pi hs ds cod) rd) ws' ds.length = r.2) ∧
      hintM { K with Δ := Δ' } ρ' st₁.goal = hintM { K with Δ := Δ } ρ stc.goal ∧
      -- lead90: the waiting temporaries below the exit's profile (`CallConcl`'s clause; DERIVED through `CallFnGW`)
      TempsMeanBelow (profM st₁) { K with Δ := Δ } ρ φ π stc st₁ ρ' Δ' π') ∧
    Kept stc st₁ ∧ v.KindOf T?

/-- `EvalAt` with one more hypothesis on the reference state (here: whether the table erases the term there). -/
def EvalAtIf (K : RunCtx) (ρ : Assignment) (φ : Future) (n : Nat) (t : Term) (Q : SState → Prop) : Prop :=
  ∀ (st st' : MState) (typed : Bool) (hint : Option Value) (v : Value) (T? : Option Value) (s : SState)
    (π : Nat → Nat),
    UcEntry K typed st → Q s → ModeR st → (typed = true → st.tailNext = false) → 0 < st.env.size →
    (st.tailDecl = none ∨ (st.tailDecl = some (K.D.declOf (DecideScope.topReadings st) t) ∧ ReadsAt st t)) →
    EntryC K ρ φ π st s t (HintBelow hint st.absTy.size → EvalClean K.Γ st t hint →
    t.hasHolePrim = false → (typed = false → (runT K ρ φ st.tailNext (hintM K ρ hint) t s).isSome) →
    DecTab K.D st' →
    ∀ (given : Option Value), OptTyClean st.absTy.size given →
    ∀ bh, Runs (Ochr.eval n typed t hint given) st bh (v, T?) st' →
    OutL K ρ φ π st st' s (runT K ρ φ st.tailNext (hintM K ρ hint) t) v T? t ∧ Kept st st' ∧ v.KindOf T?)

/-- An `EvalAtIf` at a split of the reference states is `EvalAt`. -/
theorem evalAt_of_split {K : RunCtx} {ρ : Assignment} {φ : Future} {n : Nat} {t : Term} (Q : SState → Prop)
    (h₁ : EvalAtIf K ρ φ n t Q) (h₂ : EvalAtIf K ρ φ n t (fun s => ¬ Q s)) : EvalAt K ρ φ n t := by
  intro st st' typed hint v T? s π hue
  by_cases hq : Q s
  · exact h₁ st st' typed hint v T? s π hue hq
  · exact h₂ st st' typed hint v T? s π hue hq

/-- **The erased call** (D158's wrapper at a call; not built): `EvalAt` for `g(ā)` where the table erases it (a call of
a global returning a type, or a proof: `evalAt` runs it on a private copy, `inStatement`; the reference on a copy,
`SM.erasedIf`, `⋆` for a proof). -/
def ErasedCallG (K : RunCtx) (φ : Future) : Prop :=
  ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (g : String) (as : List Term) (hd : Bool),
    EvalAtIf { K with Δ := Δ } ρ φ n (.call (.const g) as hd)
      (fun s => ¬ K.D.flags (scopeOf s) (.call (.const g) as hd) = (false, false))

/-- **`eval` around `evalCore` at a call** (CHECKER; `EvalInvD` excludes calls: there `evalAt` reads the flags `callFn`
set, `getFlags`, and its pre-pass reads no reading of the call's head). The same transport, for a call: `evalCore`
starts at a state with `st`'s kernel and mode, its tail flag `curTail` the entry's `tailNext`, the deferral flag
consumed into `deferHere` (D130), the wanted flag into `wantHere`; and ends with `st'`'s kernel and mode.

RESTATED (lead93, RULING-93-2 A): at a call the erasure pre-pass does NOT erase (the table's flags `(false, false)` at the
state's top readings, which every consumer holds: the reference's `flags (scopeOf s)` at `Rel`, `scopeOf_rel`). As first
stated (no flags premise) it was FALSE at 14 covered runs of the whole suite (Functions.RunG, RunI, RunPow, …: a call
read as a sort, erased by the pre-pass, runs `evalCore` on a private copy and `evalAt` restores `before`: "another kernel
at the exit"); the development blocks have none, which is why the row gated. That erased path is `ErasedCallG`'s. At a
call read `.any` (none on the suite) the flags premise holds by default and the fact leans on `callFn`'s flags. -/
def EvalInvDCall : Prop :=
  ∀ (n : Nat) (typed : Bool) (f : Term) (as : List Term) (hd : Bool) (hint : Option Value) {given : Option Value}
    (st st' : MState) (bh : Nat) (v : Value) (T? : Option Value) (D : Decisions),
    ModeR st → DecTab D st' → (st.tailDecl = none ∨ st.tailDecl = some (D.declOf (DecideScope.topReadings st) (.call f as hd))) →
    (D.declOf (DecideScope.topReadings st) (.call f as hd)).isProof = false →
    D.flags (DecideScope.topReadings st) (.call f as hd) = (false, false) →
    Runs (Ochr.eval (n + 2) typed (.call f as hd) hint given) st bh (v, T?) st' →
    ∃ (st₀ st₁ : MState) (bh' : Nat), Kern st st₀ ∧ ModeEq st st₀ ∧ st₀.curTail = st.tailNext ∧
      st₀.tailNext = false ∧ st₀.tailDecl = none ∧
      Runs (Ochr.evalCore n typed (.call f as hd) hint given) st₀ bh' (v, T?) st₁ ∧ Kern st₁ st' ∧ ModeEq st₁ st' ∧
      st₀.deferCallTy = false ∧ st₀.deferHere = st.deferCallTy ∧ st₀.callTyLater = none ∧
      st₀.wantHere = (typed || st.wantTy)

/-! ## The clauses of the context and the entry conditions the call needs

`CallFnG` splits by `callFn`'s three outcomes at a global head (its inversion is a fact about the checker alone, to be
stated with the branches): the body run in place (`runBody`, untyped, in tail position, at the declared codomain's
hint, the frame popped), closed off (`closeCall`, the row read off the declared codomain), a proof-class callee (its
borrow arguments ended, `⋆`). The first branch is where the context is consumed:
- the callee's meaning: `GlobalsOk.fn` (`K.C.global g` is the closure of its `fix` term) for an earlier global, and
  `GlobalsOk.memBelow` (the stage at the bound) for the definition being checked, `K.cur`;
- the frame property: `FrameFrag.RunFrameS` (D129), which relates the reference's run of the body IN PLACE (the callee's
  frame on the caller's state, which the induction hypothesis at the body relates to the checker's) with its run in the
  closure (`fixBodyAt`, whose result `callOf` applies). It is stated for bodies that do not read their own binding,
  which a recursive callee's body does (`R(m)` is `.call (.place self) …`): the recursive callee needs it at a body that
  reads `self`, with `SelfRel` relating the two `self`s (in place `K.C.global g`, in the closure the stage below);
- the label kind of the callee's result: `RetKindG` (below; ruling R3);
- the recursion's rank: `RecRankG` (an entry condition), needed at typed call sites only. Under main's D135 (ruling
  (C)) a call of the function being checked never runs its body: it closes off at once, so no in-place run of a body
  under its own check exists, and the former checker fact `RecCheckedG` ([Rec] at every call, typed or not) is moot
  and deleted (lead31; docs/31 D204).
-/

-- `RetKindG` moved to `Steps/Statements.lean` (lead43, docs/31 D253): a clause of `GlobalsOk`.

-- `RecRankG` moved to `Steps/Master.lean` (lead47, R1, docs/31 D284): a clause of the tie `RecTie`, which `EvalAt` and
-- `TailAt` take and every step carries (D247's plan).

/-! ## The composition, at the class of states the other steps use -/

open Classical in
/-- **The reference's run of a call of a global the table does not erase** is its arguments' run followed by
`refCall` (`runT`'s `.call` clause: `SM.erasedIf (false, false)` is the run itself, and a global's head is
`pure (K.C.global g)`, `SM.headOf` of a non-place). -/
theorem runT_callConst (K : RunCtx) (ρ : Assignment) (φ : Future) (tl : Bool) (hint : TyS) (g : String)
    (as : List Term) (hd : Bool) (s : SState) (hfl : K.D.flags (scopeOf s) (.call (.const g) as hd) = (false, false)) :
    runT K ρ φ tl hint (.call (.const g) as hd) s =
      (runArgs K ρ φ false (K.C.global g).2.m [] as >>= fun asR =>
        fun s => if BorrowArgsTyped K.dm.read (K.C.global g) asR s ∧ CurCallOk K (.const g) (asR.map (·.1))
          then callOf K.dm.read (K.C.global g) asR s else none) s := by
  rw [runT]
  -- lead155: the head reads the global's pair (`RunCtx.headRun_const_run`); the test at the bound reads a constant
  -- head too (`Term.callsGfn`), so it stays in the statement
  simp only [hfl, SM.erasedIf, SM.stmtIf, Bool.false_eq_true, if_false, SM.headOf, RunCtx.headRun_const_run, blockHead?]
  rfl

theorem IH.mono {K : RunCtx} {φ : Future} {n m : Nat} (h : IH K φ n) (hmn : m ≤ n) : IH K φ m :=
  fun k hk Δ ρ => h k (Nat.lt_of_lt_of_le hk hmn) Δ ρ

/-- **The unerased call of a global, from the two phases** (the composition `StepCallGFrom` asks, at the class of
states the other proved steps use: a frame, and the table not reading the call as a proof). PROVED from
`EvalInvDCall` (checker), `CallHeadArgsG` and `CallFnG` (mixed), all three unproved. Concludes `Out` and `Kept`;
`CallFnG`'s deferred and promised types are not yet carried to `OutL` (they need `evalAt`'s bookkeeping after
`evalCore` to keep `callTyLater`, which `EvalInvDCall` does not yet say). -/
theorem stepCallG_unerased {K : RunCtx} {φ : Future} (hE : EvalInvDCall) (hH : CallHeadArgsG K φ) (hF : CallFnG K φ) :
    ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (g : String) (as : List Term) (hd : Bool),
      EvalSimK { K with Δ := Δ } ρ φ n (.call (.const g) as hd)
        (fun st => 0 < st.env.size ∧
          (K.D.declOf (DecideScope.topReadings st) (.call (.const g) as hd)).isProof = false) := by
  intro n ih Δ ρ g as hd st st' typed hint v T? s π hue hP _ hm htl htd hp hrt hr hS hv hab het hcho hhb hec hnh hfl hok hD given hgc bh h
  by_cases hn : n < 3
  · exact absurd h (Machine.evalLow n typed _ hint st st' bh _ hn (fun w e => by cases e))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 2 := ⟨n - 3, by omega⟩
  obtain ⟨st₀, st₁, bh', hk₀, hm₀, hct, htn, htd₀, h₀, hk₁, hm₁, -, -, -, -⟩ :=
    hE (m + 1) typed (.const g) as hd hint st st' bh v T? K.D hm hD (htd.imp id And.left) hP.2
      (by rw [← scopeOf_rel hr]; exact hfl) h
  -- a call does not read the given type (D157)
  rw [GivenFree.call] at h₀
  have hD₁ : DecTab K.D st₁ := DecTab.of_kern hk₁.symm hD
  obtain ⟨m', stc, st₂, fT, ws, tys, cf, bh'', hlt, -, -, hkc, htnc, hfT, hlen, hrun, hk₂, hm₂, hcpc,
      ρc, Δc, πc, asR, sc, hext, hgc, hargs, hpt, htmH⟩ :=
    hH (m + 1) (ih.mono (by omega)) Δ ρ g as hd st₀ st₁ typed hint v T? s π bh'
      (hm.of_modeEq hm₀) (fun e => hct.trans (htl e)) htn htd₀ (hp.of_kern hk₀) (hrt.of_kern hk₀) (hr.of_kern hk₀) hS hv
      (by rw [← hk₀.absTy]; exact hab) (het.of_absTy hk₀.absTy.symm) hcho (by rw [← hk₀.absTy]; exact hhb) (hec.of_kern hk₀) hnh hfl hD₁ h₀
  have hrunT' : ∀ tl h', runT { K with Δ := Δ } ρ φ tl h' (.call (.const g) as hd) s =
      (open Classical in if CurCallOk K (.const g) (asR.map (·.1)) then refCall { K with Δ := Δc } (K.C.global g) asR sc
        else none) := by
    intro tl h'
    rw [runT_callConst _ ρ φ tl h' g as hd s hfl]
    simp only [Bind.bind, hargs]
    show _ = (open Classical in if CurCallOk K (.const g) (asR.map (·.1)) then refCall { K with Δ := Δc } (K.C.global g) asR sc else none)
    unfold refCall
    by_cases hc : CurCallOk K (.const g) (asR.map (·.1))
    · rw [if_pos hc]
      by_cases hb : BorrowArgsTyped K.dm.read (K.C.global g) asR sc
      · rw [if_pos ⟨hb, hc⟩, if_pos hb]
      · rw [if_neg (fun h => hb h.1), if_neg hb]
    · rw [if_neg hc, if_neg (fun h => hc h.2)]
  have hrunT : CurCallOk K (.const g) (asR.map (·.1)) → ∀ tl h', runT { K with Δ := Δ } ρ φ tl h' (.call (.const g) as hd) s =
      refCall { K with Δ := Δc } (K.C.global g) asR sc := fun hc tl h' => by rw [hrunT', if_pos hc]
  have hsz : 0 < stc.env.size := by
    rw [hkc.size, ← ColumnC.size_of_erase hk₀.env]; exact hP.1
  have hD₂ : DecTab K.D st₂ := DecTab.of_kern hk₂.symm hD₁
  have hok' : typed = false → (refCall { K with Δ := Δc } (K.C.global g) asR sc).isSome ∧
      CurCallOk K (.const g) (asR.map (·.1)) := by
    intro e
    have h1 := hok e
    rw [hrunT' st.tailNext (hintM { K with Δ := Δ } ρ hint)] at h1
    by_cases hc : CurCallOk K (.const g) (asR.map (·.1))
    · rw [if_pos hc] at h1; exact ⟨h1, hc⟩
    · rw [if_neg hc] at h1; cases h1
  obtain ⟨hcc, ⟨ρ', Δ', π', r, s', hext', hx, hm', ha, hl, hp', hr', -, hg', htmF⟩, hkept, hkind⟩ :=
    hF m' (ih.mono (by omega)) Δc ρc πc g hd typed fT ws tys cf stc st₂ sc asR v T? bh''
      ((hrt.of_kern hk₀).move hkc.stack hext.abs fun σ hσ => (hext.agree σ hσ).1) hcpc
      ((hm.of_modeEq hm₀).of_modeEq hkc.mode) htnc hsz hpt hfT hok' hD₂
      (by rw [← hlen]; exact hrun)
  have hO : OutG { K with Δ := Δ } ρ φ π st₀ st₂ s
      (runT { K with Δ := Δ } ρ φ st.tailNext (hintM { K with Δ := Δ } ρ hint) (.call (.const g) as hd)) v T? :=
    ⟨ρ', Δ', π', r, s', hext.trans hext', by rw [hrunT hcc]; exact hx, hm', (fun T e _ => ha T e), hl, hp', hr', hg'.trans hgc,
      -- the twelfth change, DERIVED (lead90; `CallTempsG` deleted): the head's and the arguments' clause to the call point
      -- (`CallHeadArgsG`), then the call's below its exit's profile (`CallFnG`), which covers the entry's positions (an
      -- evaluation keeps the profile, `machineTemps`)
      TempsMean.trans_below (fun f => by
          rw [profM_of_eraseEq hk₂.env]
          exact profM_le_of_evalCore (refsLF_of_clean (hec.of_kern hk₀).clean) h₀ f)
        htmH htmF⟩
  exact ⟨OutG.of_kern hk₀ (hk₂.trans hk₁) hO,
    ((((Kept.of_kern hk₀ hm₀).trans hkc).trans hkept).trans (Kept.of_kern hk₂ hm₂)).trans (Kept.of_kern hk₁ hm₁), hkind⟩

/-- **The statement to prove next** (`stepCallG_of`): the step for a call of a global from the two phases, the
transport and the erased wrapper. -/
def StepCallGFrom (K : RunCtx) (φ : Future) : Prop :=
  EvalInvDCall → CallHeadArgsG K φ → CallFnG K φ → ErasedCallG K φ → StepCallG K φ

end Ochr.Meaning.Steps.Form.Master
