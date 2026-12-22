import Ochr.Meaning.Conv.ComposeFO
import Ochr.Meaning.Steps.MasterCall
import Ochr.Meaning.Steps.TopLeafConv
import Ochr.Meaning.Steps.ProofMatchDerive

/-!
# N3 inside the induction: `ConvAt` (conv3, 2026-12-01)

**The question** (the brief's task 1, (A)): the premise of [Conv-fun] (`PremFn`: two functions whose generic calls
observe alike are alike) was an assumed fact of every step that compares. Its soundness needs the simulation (II) at
the generic call, i.e. the general induction's own hypothesis. Can the induction discharge it where a step calls
`conv`?

**The answer built here, for values that hold no code** (`convAt_fo`): yes, at the fuel, the assignments, the context
and the reference states the generic call needs, with the following found on the way (each is a clause below):
- (i) FUEL: a comparison at fuel `m` runs the generic call at a fuel two below (`conv` → `convFn` → `convFnRun` →
  `callFn`); the machine half now records it (`Refine.conv_refine_fuel`, PROVED), so `IH K φ n` covers every comparison
  at fuel `m ≤ n` (`CallFnG` asks `IH` at the call's fuel plus one).
- (ii) THE ASSIGNMENT: `IH` ranges over every `Δ` and `ρ`, so `CallFnG` applies at every extension of the comparison's
  assignment to the generic unknowns. The two sides' calls are run one after the other (`g`'s from the state `f`'s
  private run left, names kept), so the second is applied at the extension the FIRST produced, and both observations
  are read under the second's: the two extensions compose (`Ext.trans`) instead of being merged.
- (iii) THE CONTEXT: the [Rec] stack's tie at the generic call point is the comparison's, moved (`RecTie.move`; the
  stack is kept by `convFnRun`), PROVED here. The function under check (`K.cur`) is the exception: its meaning is a
  member of its type only below the rank bound (`memBelow`), the generic unknowns are above it, so the reference's call
  at them may fail and `CallFnG`'s untyped entry condition cannot be met. Its generic call closes off (D135), and a
  comparison of it with another global never succeeds (`CurApartG`, a checker fact).
- (iv) THE REFERENCE SIDE: the reference never compares; at the generic call point the reference state is BUILT (one
  frame holding the cells of the borrow parameters, the arguments' meanings as results), `GenPtG`.
- (v) A FINDING about the class: the observations of two first-order functions may hold code (a global returning a
  closure, or stuck on its argument), so N3 for values without code needs N3 at the observations, code included:
  `conv_sound_fo'`'s `PremFn` hid N3 for code. The induction here takes N3 at smaller fuel for pairs holding code as a
  hypothesis (`CodeAt`, task 4's), and proves the first-order pairs itself.
- (vi) A FINDING about `CallFnG`'s form: it asks the head's type handed to `callFn` to be the global's (`evalCall`'s
  call); `convFnRun` hands `none` (`funType?` then reads the same type): the checker fact `GenRunG` states the run with
  the type, read true.
- (vii) The generic call is UNTYPED (`callFn … false`): N3 rests on the UNCHECKED half of the induction hypothesis.
-/

namespace Ochr.Meaning.Conv
open Ochr Ochr.Meaning Ochr.Meaning.Strict Ochr.Meaning.Steps Ochr.Meaning.Steps.Form
open Ochr.Meaning.Steps.Form.Master

/-! ## The statement -/

/-- **What a step holds where it calls `conv`**: `Pre` at the assignment, the [Rec] stack's tie, a clean state, the
plain mode, no tail flag, and the decision table aligned at the comparison's end. -/
structure ConvEntry (K : RunCtx) (ρ : Assignment) (st st' : MState) : Prop where
  pre : Pre K ρ st
  tie : RecTie K ρ st
  clean : StClean st
  mode : ModeR st
  tail : st.tailNext = false
  dec : DecTab K.D st'

/-- **N3 at fuel `n`, as a step consumes it** (conv3): at every `Δ`, assignment and renaming of labels (the future a
step reads a value at is `φ ∘ π`), a successful comparison at a fuel `m ≤ n` of two values whose pair is in the class
`Q`, from a state meeting `ConvEntry`, changes only names and makes the two values alike. -/
def ConvAt (K : RunCtx) (φ : Future) (n : Nat) (Q : Value → Value → Prop) : Prop :=
  ∀ (Δ : Nat → TyS) (ρ : Assignment) (π : Nat → Nat) (m : Nat) (st st' : MState) (v w : Value) (bh : Nat),
    m ≤ n → ConvEntry { K with Δ := Δ } ρ st st' → Q v w →
    Runs (Ochr.conv m v w) st bh true st' →
    NamesKept st st' ∧ Alike { K with Δ := Δ } ρ (fun l => φ (π l)) v w

/-- Pairs of values that hold no code. -/
def FOPair (v w : Value) : Prop := FO v ∧ FO w

/-- Pairs at least one of which holds code: task 4's class. -/
def CodePair (v w : Value) : Prop := ¬ (FO v ∧ FO w)

/-- **N3 at code, below `n`** (task 4's statement; ASSUMED here): at every fuel below `n`, for pairs holding code. -/
def CodeAt (K : RunCtx) (φ : Future) (n : Nat) : Prop := ∀ m, m < n → ConvAt K φ m CodePair

theorem ConvAt.mono {K : RunCtx} {φ : Future} {n n' : Nat} {Q : Value → Value → Prop} (h : ConvAt K φ n Q)
    (hn : n' ≤ n) : ConvAt K φ n' Q :=
  fun Δ ρ π m st st' v w bh hm => h Δ ρ π m st st' v w bh (Nat.le_trans hm hn)

/-- Both classes together give every pair. -/
theorem ConvAt.all {K : RunCtx} {φ : Future} {n : Nat} (h₁ : ConvAt K φ n FOPair) (h₂ : ConvAt K φ n CodePair) :
    ConvAt K φ n (fun _ _ => True) := by
  intro Δ ρ π m st st' v w bh hm he _ hr
  by_cases hq : FO v ∧ FO w
  · exact h₁ Δ ρ π m st st' v w bh hm he hq hr
  · exact h₂ Δ ρ π m st st' v w bh hm he hq hr

/-! ## [Conv-fun]'s premise asked only at first-order pairs

`Ctor.convV_alike_fo` asks `PremFn` at every pair; inside a derivation between first-order values it is used only at
two globals. The same proof, asking it only there. -/

/-- [Conv-fun]'s premise sound at pairs of values that hold no code (two globals' names). -/
def PremFnFO (K : RunCtx) (ρ : Assignment) (φ : Future) (G : Premises) : Prop :=
  ∀ f g, FO f → FO g → isFnV f = true → isFnV g = true → G.fn f g → Alike K ρ φ f g

theorem PremFn.fo {K : RunCtx} {ρ : Assignment} {φ : Future} {G : Premises} (h : PremFn K ρ φ G) :
    PremFnFO K ρ φ G := fun f g _ _ _ _ hfg => h f g hfg

section
variable {K : RunCtx} {ρ : Assignment} {φ : Future} {G : Premises} {gs : List GDef}

mutual
theorem convV_alike_foP (hp : PremFnFO K ρ φ G) (hu : UnitOk K ρ φ FO) :
    ∀ {v w : Value}, ConvV Syn.machine G gs v w → FO v → FO w → Alike K ρ φ v w
  | _, _, .refl h, pv, _ => FO.beq_alike pv h
  | _, _, .unit _ _ d, pv, pw =>
    alike_of_unitTop_Q hu pv pw (convH_alike_foP hp hu d (FO.unitTop _ pv) (FO.unitTop _ pw))

theorem convH_alike_foP (hp : PremFnFO K ρ φ G) (hu : UnitOk K ρ φ FO) :
    ∀ {v w : Value}, ConvH Syn.machine G gs v w → FO v → FO w → Alike K ρ φ v w
  | _, _, .refl h, pv, _ => FO.beq_alike pv h
  | _, _, .succ d, .succ pa, .succ pb => alike_succ (convV_alike_foP hp hu d pa pb)
  | _, _, .tRef d, .tRef pa, .tRef pb => alike_tRef (convV_alike_foP hp hu d pa pb)
  | _, _, .tInd d, .tInd pa, .tInd pb => alike_tInd (convL_alike_foP hp hu d pa pb)
  | _, _, .tEq d1 d2 d3, .tEq p1 p2 p3, .tEq q1 q2 q3 =>
    alike_tEq (convV_alike_foP hp hu d1 p1 q1) (convV_alike_foP hp hu d2 p2 q2)
      (convV_alike_foP hp hu d3 p3 q3)
  | _, _, .borrow d, .borrow pa, .borrow pb => alike_borrow (convV_alike_foP hp hu d pa pb)
  | _, _, .ind _ d, .ind pa, .ind pb => alike_ind (convL_alike_foP hp hu d pa pb)
  | _, _, .sealed _, pv, _ => nomatch pv
  | _, _, .piCong _ _ _, pv, _ => nomatch pv
  | _, _, .pi _, pv, _ => nomatch pv
  | _, _, .fn hf hg _ _ _ _ h, pv, pw => hp _ _ pv pw hf hg h

theorem convL_alike_foP (hp : PremFnFO K ρ φ G) (hu : UnitOk K ρ φ FO) :
    ∀ {as bs : List Value}, ConvL Syn.machine G gs as bs → (∀ a ∈ as, FO a) → (∀ b ∈ bs, FO b) →
      AlikeL K ρ φ as bs
  | _, _, .nil, _, _ => trivial
  | _, _, .cons d ds, pa, pb =>
    ⟨convV_alike_foP hp hu d (pa _ (List.mem_cons_self ..)) (pb _ (List.mem_cons_self ..)),
      convL_alike_foP hp hu ds (fun a h => pa a (List.mem_cons_of_mem _ h))
        (fun b h => pb b (List.mem_cons_of_mem _ h))⟩
end

end

/-! ## What a comparison keeps (names only) -/

theorem NamesKept.recStack {a b : MState} (h : NamesKept a b) : b.recStack = a.recStack := by rw [h.1]
theorem NamesKept.tailNext {a b : MState} (h : NamesKept a b) : b.tailNext = a.tailNext := by rw [h.1]
theorem NamesKept.modeR {a b : MState} (h : NamesKept a b) (hm : ModeR a) : ModeR b := by
  rw [h.1]; exact ⟨hm.headEval, hm.copying, hm.inPlace, hm.liveScope⟩
theorem NamesKept.absSize {a b : MState} (h : NamesKept a b) : a.absTy.size ≤ b.absTy.size := h.2.2.2.1
theorem NamesKept.loan {a b : MState} (h : NamesKept a b) : a.nextLoan ≤ b.nextLoan := h.2.2.1

theorem NamesKept.tablesGrow {a b : MState} (h : NamesKept a b) : TablesGrow a b where
  globals := by rw [h.1]
  inds := by rw [h.1]
  size := h.2.2.2.2.2.1
  old := h.2.2.2.2.2.2
  nextAbs := h.2.1
  nextLoan := h.2.2.1

/-! ## [Conv-fun]'s generic observation, inverted (the checker's half)

`convFnRun (k + 1) f g pf …` (Machine.lean, `convFnRun`) builds the generic state from the state it starts at (one fresh
frame 0; the generic arguments as temporaries of frame 0, a borrow parameter's cell bound in frame 0), then for each
function `obs`: on a private copy, the function and the arguments pushed as the last temporaries, `callFn k false none …
false` (untyped, not a head, the result's reading `cd`, the fills), the result made whole (`wholeReturned`), observed
(`obsResult`, D38) and frame 0's cells read; `f`'s under `withRuntime` first, then `g`'s from the state `f`'s left (names
kept); finally `conv k` on the two results and `convList k` on the two cell lists. -/

/-- The head's type `evalCall` hands `callFn` at a global's call: the global's recorded type. -/
def fTOf (stc : MState) (x : String) : Option Value := (stc.globals.find? (·.name == x)).map (·.ty)

/-- `obs`'s tail, after the call: the result made whole, observed, and frame 0's cells read. -/
def obsTail (k : Nat) (r : Value) (R : Option Value) (σw? : Option Nat) : M (Value × List Value) := do
  Ochr.wholeReturned r
  let r' ← Ochr.obsResult k r R σw?
  pure (r', (← get).env[0]!.binds.toList.map (·.val))

/-- **A generic call point of `x`** made from `st₁`: `x`'s name and the generic arguments are the top frame's last
temporaries; the stack, the globals and the tail flag are `st₁`'s, the unknowns only grew, and the plain mode is kept
(`withRuntime` clears `copying`; head evaluation and in-place are not touched). -/
structure GenPoint (st₁ stc : MState) (x : String) (ws : Array Value) : Prop where
  temps : ∃ fr base, stc.env.back? = some fr ∧ fr.temps = base ++ #[.gfn x] ++ ws
  size : 0 < stc.env.size
  stack : stc.recStack = st₁.recStack
  globals : stc.globals = st₁.globals
  abs : st₁.absTy.size ≤ stc.absTy.size
  loan : st₁.nextLoan ≤ stc.nextLoan
  tail : stc.tailNext = st₁.tailNext
  mode : ModeR st₁ → ModeR stc

/-- What a successful `convFnRun (k + 1)` of the globals `a`, `b` ran (the data). -/
structure GenData where
  ws : Array Value
  tys : Array (Option Value)
  cf : CallFlags
  σw? : Option Nat
  stf : MState
  rf : Value
  Rf : Option Value
  stf₃ : MState
  of : Value
  cellsf : List Value
  stf₄ : MState
  stg : MState
  rg : Value
  Rg : Option Value
  stg₃ : MState
  og : Value
  cellsg : List Value
  stg₄ : MState
  stx : MState
  sty : MState
  stz : MState

/-- **What a successful `convFnRun (k + 1)` of the globals `a`, `b` from `st₁` ran** (the runs). -/
structure GenOk (k : Nat) (a b : String) (st₁ : MState) (D : GenData) : Prop where
  ptf : GenPoint st₁ D.stf a D.ws
  callf : ∃ bh, Runs (Ochr.callFn k false (fTOf D.stf a) D.ws.size D.tys false none none D.cf.res D.cf.fills
    D.cf.want D.cf.defer none) D.stf bh (D.rf, D.Rf) D.stf₃
  obsf : ∃ bh, Runs (obsTail k D.rf D.Rf D.σw?) D.stf₃ bh (D.of, D.cellsf) D.stf₄
  ptg : GenPoint st₁ D.stg b D.ws
  /-- `g`'s call point sees the names `f`'s run made -/
  after : D.stf₄.absTy.size ≤ D.stg.absTy.size ∧ D.stf₄.nextLoan ≤ D.stg.nextLoan
  callg : ∃ bh, Runs (Ochr.callFn k false (fTOf D.stg b) D.ws.size D.tys false none none D.cf.res D.cf.fills
    D.cf.want D.cf.defer none) D.stg bh (D.rg, D.Rg) D.stg₃
  obsg : ∃ bh, Runs (obsTail k D.rg D.Rg D.σw?) D.stg₃ bh (D.og, D.cellsg) D.stg₄
  /-- the comparison of the observations starts at the generic state, the names both runs made kept -/
  cmp : D.stx.recStack = st₁.recStack ∧ D.stx.tailNext = st₁.tailNext ∧ (ModeR st₁ → ModeR D.stx) ∧
    D.stg₄.absTy.size ≤ D.stx.absTy.size ∧ st₁.absTy.size ≤ D.stx.absTy.size
  conv : ∃ bh, Runs (Ochr.conv k D.of D.og) D.stx bh true D.sty
  cells : ∃ bh, Runs (Ochr.convList k D.cellsf D.cellsg) D.sty bh true D.stz

/-- **`convFnRun` inverted** (CHECKER; READ TRUE against Machine.lean's `convFnRun`; unproved): a successful run of the
generic observation of two globals is at a fuel `k + 1` and ran what `GenOk` lists. (As first written it took any
first-order second side and concluded it a global: FALSE, a generic run against an unknown function `.abs σ` succeeds,
the call closing off; the derivation's [Conv-fun] asks both sides function values, `isFnV`, so `PremFnFO` asks it.) The head's type handed to `callFn`
is stated as the global's (`fTOf`): `convFnRun` hands `none`, and `funType?` at a global's name with no type handed
reads exactly that type (`lookupGlobal`), so the two runs are the same run (finding (vi): `CallFnG` is stated for the
handed type only). -/
def GenRunG : Prop :=
  ∀ (fuel : Nat) (a b : String) (pf : Value) (cs : List Value) (hs : List Hint) (ds : List Term) (c : Term)
    (st₁ st₂ : MState) (bh : Nat),
    Runs (Ochr.convFnRun fuel (.gfn a) (.gfn b) pf cs hs ds c) st₁ bh true st₂ →
    ∃ k, fuel = k + 1 ∧ ∃ D : GenData, GenOk k a b st₁ D

/-! ## The named facts the generic call needs -/

/-- **A good assignment of the generic unknowns**: it agrees with the comparison's below the comparison's counter, and
meets the generic call point (`Asg`: each referenced unknown, the generic ones included, means a member of its type). -/
structure GenGood (K : RunCtx) (Δ : Nat → TyS) (ρ : Assignment) (st stc : MState) (Δ' : Nat → TyS) (ρ' : Assignment) :
    Prop where
  agree : ∀ σ, σ < st.absTy.size → ρ' σ = ρ σ ∧ Δ' σ = Δ σ
  asg : Asg { K with Δ := Δ' } ρ' stc.norm

/-- **The generic call points are related call points** (MIXED; READ TRUE, unproved; the brief's (iv)): at every good
assignment of the generic unknowns, `f`'s call point is related to a reference state BUILT for it (one frame holding
the borrow parameters' cells at the arguments' contents, the arguments' meanings as the reference's results), clean,
the reference's call succeeds (CHECKER + MODEL: `BorrowArgsTyped` holds of the built state, and an accepted global's
meaning, a member of its type by `GlobalsOk.fn`, applies to member arguments; NOT at the function under check, whose
meaning is a member only below the rank bound: hence the two exclusions), and the table is aligned at the call's end;
the same at `g`'s call point under every extension of that assignment (`g`'s run is applied at the extension `f`'s
produced); and the state the observations are compared at meets `Pre` and is clean under every extension of that. -/
def GenPtG (K : RunCtx) (φ : Future) : Prop :=
  ∀ (Δ : Nat → TyS) (ρ : Assignment) (st st' st₁ : MState) (k : Nat) (a b : String) (D : GenData),
    ConvEntry { K with Δ := Δ } ρ st st' → NamesKept st st₁ → GenOk k a b st₁ D →
    (∀ bd, K.cur ≠ some (a, bd)) → (∀ bd, K.cur ≠ some (b, bd)) →
    ∀ (Δ₁ : Nat → TyS) (ρ₁ : Assignment), GenGood K Δ ρ st D.stf Δ₁ ρ₁ →
      ∃ (πf : Nat → Nat) (scf : SState) (asf : List Res),
        CallPt { K with Δ := Δ₁ } ρ₁ φ πf D.stf scf a D.ws D.tys (K.C.global a) asf ∧ CallPtClean D.stf D.tys ∧
        (refCall { K with Δ := Δ₁ } (K.C.global a) asf scf).isSome ∧ DecTab K.D D.stf₃ ∧
        ∀ (Δ₂ : Nat → TyS) (ρ₂ : Assignment) (π₂ : Nat → Nat),
          Steps.Form.Ext { K with Δ := Δ₁ } ρ₁ πf D.stf D.stf ρ₂ Δ₂ π₂ →
          (∃ (scg : SState) (asg : List Res),
            CallPt { K with Δ := Δ₂ } ρ₂ φ π₂ D.stg scg b D.ws D.tys (K.C.global b) asg ∧
            CallPtClean D.stg D.tys ∧ (refCall { K with Δ := Δ₂ } (K.C.global b) asg scg).isSome ∧
            DecTab K.D D.stg₃) ∧
          ∀ (Δ₃ : Nat → TyS) (ρ₃ : Assignment) (π₃ : Nat → Nat),
            Steps.Form.Ext { K with Δ := Δ₂ } ρ₂ π₂ D.stg D.stg ρ₃ Δ₃ π₃ →
            Pre { K with Δ := Δ₃ } ρ₃ D.stx ∧ StClean D.stx ∧ DecTab K.D D.stz

/-- **A function is its observation at the generic call** (MIXED; READ TRUE, unproved; the paper's CV5): if at every
good assignment of the generic unknowns both calls are simulated (`CallFnG`'s conclusions, `g`'s at the extension
`f`'s produced) and the two observations (results and cells) are alike under the final extension, the two globals are
alike. Its parts: the observation's tail simulated (`wholeReturned`, `obsResult`'s write through a returned borrow and
its end of every borrow, against the reference's ends: the end-all step; CHECKER + MODEL); the reference's call result
read as the function's value at the argument list (`callOf`, MODEL); every member argument list of the Π-type's
domains reached by a good assignment (MODEL: the generic unknowns are typed at the domains `convFnRun` evaluated, which
mean the model's telescope: `PremPi`'s transfer, docs/31 D210); and a member of a Π-type determined by its values at
every member argument list (MODEL: the carrier is a dependent function type of the domains' carriers). -/
def ObsExtG (K : RunCtx) (φ : Future) : Prop :=
  ∀ (Δ : Nat → TyS) (ρ : Assignment) (π : Nat → Nat) (st st' st₁ : MState) (k : Nat) (a b : String) (D : GenData),
    ConvEntry { K with Δ := Δ } ρ st st' → NamesKept st st₁ → GenOk k a b st₁ D → a ≠ b →
    (∀ (Δ₁ : Nat → TyS) (ρ₁ : Assignment), GenGood K Δ ρ st D.stf Δ₁ ρ₁ →
      ∃ (πf : Nat → Nat) (scf : SState) (asf : List Res) (ρf : Assignment) (Δf : Nat → TyS) (πf' : Nat → Nat)
        (rF : Res) (sF : SState) (scg : SState) (asg : List Res) (ρg : Assignment) (Δg : Nat → TyS)
        (πg : Nat → Nat) (rG : Res) (sG : SState),
        CallPt { K with Δ := Δ₁ } ρ₁ φ πf D.stf scf a D.ws D.tys (K.C.global a) asf ∧
        refCall { K with Δ := Δ₁ } (K.C.global a) asf scf = some (rF, sF) ∧
        Steps.Form.Ext { K with Δ := Δ₁ } ρ₁ πf D.stf D.stf₃ ρf Δf πf' ∧
        meanV { K with Δ := Δf } ρf (fun l => φ (πf' l)) rF.2 D.rf = rF.1 ∧
        Pre { K with Δ := Δf } ρf (D.stf₃.withTempT D.rf D.Rf) ∧
        Rel { K with Δ := Δf } ρf φ πf' (D.stf₃.withTempT D.rf D.Rf) sF ∧
        CallPt { K with Δ := Δf } ρf φ πf' D.stg scg b D.ws D.tys (K.C.global b) asg ∧
        refCall { K with Δ := Δf } (K.C.global b) asg scg = some (rG, sG) ∧
        Steps.Form.Ext { K with Δ := Δf } ρf πf' D.stg D.stg₃ ρg Δg πg ∧
        meanV { K with Δ := Δg } ρg (fun l => φ (πg l)) rG.2 D.rg = rG.1 ∧
        Pre { K with Δ := Δg } ρg (D.stg₃.withTempT D.rg D.Rg) ∧
        Rel { K with Δ := Δg } ρg φ πg (D.stg₃.withTempT D.rg D.Rg) sG ∧
        Alike { K with Δ := Δg } ρg (fun l => φ (πg l)) D.of D.og ∧
        AlikeL { K with Δ := Δg } ρg (fun l => φ (πg l)) D.cellsf D.cellsg) →
    Alike { K with Δ := Δ } ρ (fun l => φ (π l)) (.gfn a) (.gfn b)

/-- **The function under check is never identified with another global by [Conv-fun]** (CHECKER; READ TRUE, unproved;
the brief's (iii)): at a state tied to the function under check, a successful generic observation of two different
globals names neither. Its generic call closes off at once (D135, `underCheck`) to the sealed call of itself at the
generic arguments; the other global was checked before it and cannot name it; so nothing it observes converts to that
sealed call. Needed because the induction hypothesis is NOT available there: the reference's call of `K.cur` at the
generic unknowns, which are above the rank bound, need not succeed. ATTACKED (`AttackCur.lean`, 18 verdicts: the
function under check is a value only as the head of its own closed-off call, fix L1; every comparison reaching it
through sealed heads is rejected). THE ARGUMENT (task 4; not proved: over the 30k the orchestrator set, since its parts
(1) and (2) are facts about whole machine functions): (1) `f`'s generic observation is a sealed program whose text is a
call headed `f` (`callFn`'s `underCheck` branch, `closeCall`, `obsResult` of a sealed value); (2) no global before `f`
names `f` in its code (the globals table is checked in order); (3) a derivation of `⌈f(…)⌉ ≡ o_g` in the least
relation therefore contains a derivation of `f ≡ X` for a global `X` named in `o_g`'s head, which is not `f` by (2),
of SMALLER height; by induction on the height, no derivation of `f ≡ X` (`X ≠ f`) exists. Part (3) is about the
relation alone (`Rules.lean`) and is short; (1) needs `GenRunG`'s inversion extended into `callFn`'s closed-off branch;
(2) needs an invariant of the globals table the proof line does not state. -/
def CurApartG (K : RunCtx) : Prop :=
  ∀ (Δ : Nat → TyS) (ρ : Assignment) (st₁ : MState) (fuel : Nat) (a b : String) (pf : Value) (cs : List Value)
    (hs : List Hint) (ds : List Term) (c : Term) (st₂ : MState) (bh : Nat),
    RecTie { K with Δ := Δ } ρ st₁ → Runs (Ochr.convFnRun fuel (.gfn a) (.gfn b) pf cs hs ds c) st₁ bh true st₂ →
    a ≠ b → ∀ bd, K.cur ≠ some (a, bd) ∧ K.cur ≠ some (b, bd)

/-- **A comparison's exit keeps `Pre` and cleanliness** (MIXED; READ TRUE, unproved): the state after a comparison is the
state before but for names (`NamesKept`: counters, appended types of fresh unknowns), which nothing in it references. -/
def NamesPreG (K : RunCtx) : Prop :=
  ∀ (Δ : Nat → TyS) (ρ : Assignment) (st st₁ : MState), Pre { K with Δ := Δ } ρ st → StClean st → NamesKept st st₁ →
    Pre { K with Δ := Δ } ρ st₁ ∧ StClean st₁

/-- The entry conditions after a comparison. -/
theorem ConvEntry.names {K : RunCtx} {Δ : Nat → TyS} {ρ : Assignment} {st st₁ st' st'' : MState}
    (hN : NamesPreG K) (he : ConvEntry { K with Δ := Δ } ρ st st'') (hk : NamesKept st st₁)
    (hg : TablesGrow st' st'') : ConvEntry { K with Δ := Δ } ρ st₁ st' := by
  obtain ⟨hp, hc⟩ := hN Δ ρ st st₁ he.pre he.clean hk
  exact ⟨hp, he.tie.move hk.recStack hk.absSize (fun _ _ => rfl), hc, hk.modeR he.mode,
    hk.tailNext.trans he.tail, DecTab.back he.dec hg⟩

/-- `convList` keeps names. -/
theorem convList_namesKept {k : Nat} {vs ws : List Value} {st st' : MState} {bh : Nat} {b : Bool}
    (h : Runs (Ochr.convList k vs ws) st bh b st') : NamesKept st st' :=
  ((allOK StateRel.names (fun _ => True) k (fun _ _ => trivial)).2.1 st st st' vs ws bh b (NamesKept.refl st) h).1

/-- A pair class, pointwise on two lists (lists of different lengths: no condition). -/
def PairL (P : Value → Value → Prop) : List Value → List Value → Prop
  | [], [] => True
  | v :: vs, w :: ws => P v w ∧ PairL P vs ws
  | _, _ => True

theorem pairL_true : ∀ (vs ws : List Value), PairL (fun _ _ => True) vs ws
  | [], [] => trivial
  | _ :: vs, _ :: ws => ⟨trivial, pairL_true vs ws⟩
  | [], _ :: _ => trivial
  | _ :: _, [] => trivial

/-- **N3 on lists, from N3 on values**: a successful `convList` at fuel `k`, from a state meeting the entry conditions,
makes two lists pointwise in the class `P` alike pointwise, given `ConvAt` at `k` for `P`. -/
theorem alikeL_of_convList {K : RunCtx} {φ : Future} {P : Value → Value → Prop} (hN : NamesPreG K) :
    ∀ (k : Nat), ConvAt K φ k P →
    ∀ {Δ : Nat → TyS} {ρ : Assignment} {π : Nat → Nat} {vs ws : List Value} {st st' : MState} {bh : Nat},
      ConvEntry { K with Δ := Δ } ρ st st' → PairL P vs ws → Runs (Ochr.convList k vs ws) st bh true st' →
      AlikeL { K with Δ := Δ } ρ (fun l => φ (π l)) vs ws
  | 0, _, _, _, _, vs, ws, st, st', bh, _, _, h => by
    unfold Ochr.convList at h
    split at h
    · trivial
    · exact (runs_exhausted_false h).elim
    · obtain ⟨h1, -⟩ := runs_pure_inv h; cases h1
  | k + 1, hc, Δ, ρ, π, vs, ws, st, st', bh, he, hP, h => by
    unfold Ochr.convList at h
    split at h
    · trivial
    · obtain ⟨x, st₁, b₁, h1, h2⟩ := Runs.bind_inv h
      obtain ⟨y, st₂, b₂, h3, h4⟩ := Runs.bind_inv h2
      obtain ⟨hb, rfl⟩ := runs_pure_inv h4
      have hb' : (x && y) = true := hb.symm
      simp only [Bool.and_eq_true] at hb'
      obtain ⟨rfl, rfl⟩ := hb'
      have k₂ := convList_namesKept h3
      have e₁ : ConvEntry { K with Δ := Δ } ρ st st₁ := ConvEntry.names hN he (NamesKept.refl st) k₂.tablesGrow
      obtain ⟨k₁, al⟩ := hc Δ ρ π k st st₁ _ _ _ (Nat.le_succ k) e₁ hP.1 h1
      exact ⟨al, alikeL_of_convList hN k (hc.mono (Nat.le_succ k)) (ConvEntry.names hN he k₁ (TablesGrow.refl _))
        hP.2 h3⟩
    · obtain ⟨h1, -⟩ := runs_pure_inv h; cases h1

/-! ## [Conv-fun]'s premise from the induction hypothesis -/

theorem alike_refl {K : RunCtx} {ρ : Assignment} {φ : Future} (v : Value) : Alike K ρ φ v v :=
  fun _ _ _ _ _ _ => rfl

/-- **[Conv-fun]'s premise at first-order pairs, from the induction hypothesis** (conv3; the brief's task 1). At a
comparison at fuel `m ≤ N` from a state meeting the entry conditions, every generic observation the derivation uses
(`machPremisesRF … (· < m)`) of two values that hold no code makes them alike. DERIVED from: the induction hypothesis
`IH K φ N` (applied through `CallFnG`, the call step, at the generic call's fuel `k + 1 ≤ N`, at each good assignment
`ρ₁` for `f` and at the extension `f`'s call produced for `g`), N3 at every pair below `N` (`hc`: at the observations,
which may hold code), and the named facts `GenRunG` (C), `GenPtG` (X), `ObsExtG` (X), `CurApartG` (C), `NamesPreG` (X).
The [Rec] stack's tie, the mode, the tail flag and the frame at both call points and at the comparison of the
observations are DERIVED here from the comparison's own entry conditions. -/
theorem premFnFO_of {K : RunCtx} {φ : Future} (hF : CallFnG K φ) (hR : GenRunG) (hP : GenPtG K φ)
    (hO : ObsExtG K φ) (hC : CurApartG K) (hN : NamesPreG K) {N : Nat} (ih : IH K φ N)
    {P : Value → Value → Prop} (hc : ∀ k, k < N → ConvAt K φ k P)
    (hobs : ∀ k a b st₁ (D : GenData), GenOk k a b st₁ D → P D.of D.og ∧ PairL P D.cellsf D.cellsg)
    {Δ : Nat → TyS} {ρ : Assignment} {π : Nat → Nat} {m : Nat} {st st' : MState} (hm : m ≤ N)
    (he : ConvEntry { K with Δ := Δ } ρ st st') :
    PremFnFO { K with Δ := Δ } ρ (fun l => φ (π l)) (machPremisesRF NamesKept (· < m) st) := by
  intro f g pf pg hff hfg' hfg
  obtain ⟨st₁, st₂, fuel, bh, pfT, cs, hs, ds, c, rd, hk, hft, hpf, hrun, hlt⟩ := hfg
  obtain ⟨a, rfl⟩ : ∃ a, f = .gfn a := by
    cases pf <;> simp [isFnV] at hff ⊢
  obtain ⟨b, rfl⟩ : ∃ b, g = .gfn b := by
    cases pg <;> simp [isFnV] at hfg' ⊢
  obtain ⟨k, rfl, D, hD⟩ := hR fuel a b pfT cs hs ds c st₁ st₂ bh hrun
  by_cases hab : a = b
  · subst hab; exact alike_refl _
  have tie₁ : RecTie { K with Δ := Δ } ρ st₁ := he.tie.move hk.recStack hk.absSize (fun _ _ => rfl)
  have hcur := hC Δ ρ st₁ (k + 1) a b pfT cs hs ds c st₂ bh tie₁ hrun hab
  have ihk : IH K φ (k + 1) := ih.mono (by omega)
  have hkN : k < N := by omega
  have mode₁ : ModeR st₁ := hk.modeR he.mode
  have tail₁ : st₁.tailNext = false := hk.tailNext.trans he.tail
  have abs₁ := hk.absSize
  refine hO Δ ρ π st st' st₁ k a b D he hk hD hab fun Δ₁ ρ₁ hgood => ?_
  obtain ⟨πf, scf, asf, hcpf, hclf, hokf, hdf, hrest⟩ :=
    hP Δ ρ st st' st₁ k a b D he hk hD (fun bd => (hcur bd).1) (fun bd => (hcur bd).2) Δ₁ ρ₁ hgood
  -- `f`'s call: the induction hypothesis through the call step, at the good assignment
  obtain ⟨bf, hcallf⟩ := hD.callf
  have tief : RecTie { K with Δ := Δ₁ } ρ₁ D.stf :=
    he.tie.move (hD.ptf.stack.trans hk.recStack) (Nat.le_trans abs₁ hD.ptf.abs) fun σ hσ => (hgood.agree σ hσ).1
  -- lead156: the reference's test at the bound is vacuous at both calls: neither global is under check (`CurApartG`)
  have hcok : ∀ x, (∀ bd, K.cur ≠ some (x, bd)) → ∀ l, CurCallOk K (.const x) l := fun x hx _ n bd hc hn => by
    have e : x = n := by simpa [Term.callsGfn] using hn
    subst e; exact absurd hc (hx bd)
  obtain ⟨-, ⟨ρf, Δf, πf', rF, sF, hextf, hreff, hmf, -, -, hpref, hrelf, -, -⟩, -⟩ :=
    hF k ihk Δ₁ ρ₁ πf a false false (fTOf D.stf a) D.ws D.tys D.cf D.stf D.stf₃ scf asf D.rf D.Rf bf tief hclf
      (hD.ptf.mode mode₁) (hD.ptf.tail.trans tail₁) hD.ptf.size hcpf rfl
      (fun _ => ⟨hokf, hcok a (fun bd => (hcur bd).1) _⟩) hdf hcallf
  -- `g`'s call: at the extension `f`'s call produced
  have hextf0 : Steps.Form.Ext { K with Δ := Δ₁ } ρ₁ πf D.stf D.stf ρf Δf πf' :=
    ⟨Nat.le_refl _, Nat.le_refl _, hextf.agree, hextf.ren⟩
  obtain ⟨⟨scg, asg, hcpg, hclg, hokg, hdg⟩, hcmp⟩ := hrest Δf ρf πf' hextf0
  obtain ⟨bg, hcallg⟩ := hD.callg
  have agf : ∀ σ, σ < st.absTy.size → ρf σ = ρ σ := fun σ hσ =>
    ((hextf.agree σ (Nat.lt_of_lt_of_le hσ (Nat.le_trans abs₁ hD.ptf.abs))).1).trans (hgood.agree σ hσ).1
  have tieg : RecTie { K with Δ := Δf } ρf D.stg :=
    he.tie.move (hD.ptg.stack.trans hk.recStack) (Nat.le_trans abs₁ hD.ptg.abs) agf
  obtain ⟨-, ⟨ρg, Δg, πg, rG, sG, hextg, hrefg, hmg, -, -, hpreg, hrelg, -, -⟩, -⟩ :=
    hF k ihk Δf ρf πf' b false false (fTOf D.stg b) D.ws D.tys D.cf D.stg D.stg₃ scg asg D.rg D.Rg bg tieg hclg
      (hD.ptg.mode mode₁) (hD.ptg.tail.trans tail₁) hD.ptg.size hcpg rfl
      (fun _ => ⟨hokg, hcok b (fun bd => (hcur bd).2) _⟩) hdg hcallg
  -- the comparison of the observations: N3 below `N`, at the final extension
  have hextg0 : Steps.Form.Ext { K with Δ := Δf } ρf πf' D.stg D.stg ρg Δg πg :=
    ⟨Nat.le_refl _, Nat.le_refl _, hextg.agree, hextg.ren⟩
  obtain ⟨hprex, hclx, hdz⟩ := hcmp Δg ρg πg hextg0
  obtain ⟨bx, hconvx⟩ := hD.conv
  obtain ⟨by', hcells⟩ := hD.cells
  have hkx := conv_namesKept hconvx
  have hkl := convList_namesKept hcells
  have agg : ∀ σ, σ < st.absTy.size → ρg σ = ρ σ := fun σ hσ =>
    ((hextg.agree σ (Nat.lt_of_lt_of_le hσ (Nat.le_trans abs₁ hD.ptg.abs))).1).trans (agf σ hσ)
  have hexz : ConvEntry { K with Δ := Δg } ρg D.stx D.stz :=
    ⟨hprex, he.tie.move (hD.cmp.1.trans hk.recStack) (Nat.le_trans abs₁ hD.cmp.2.2.2.2) agg, hclx,
      hD.cmp.2.2.1 mode₁, hD.cmp.2.1.trans tail₁, hdz⟩
  have hexy : ConvEntry { K with Δ := Δg } ρg D.stx D.sty :=
    { hexz with dec := DecTab.back hdz hkl.tablesGrow }
  obtain ⟨hPo, hPc⟩ := hobs k a b st₁ D hD
  obtain ⟨-, halo⟩ := hc k hkN Δg ρg πg k D.stx D.sty D.of D.og bx (Nat.le_refl k) hexy hPo hconvx
  have hcl := alikeL_of_convList (π := πg) hN k (hc k hkN) (ConvEntry.names hN hexz hkx (TablesGrow.refl _)) hPc
    hcells
  exact ⟨πf, scf, asf, ρf, Δf, πf', rF, sF, scg, asg, ρg, Δg, πg, rG, sG, hcpf, hreff, hextf, hmf, hpref, hrelf,
    hcpg, hrefg, hextg, hmg, hpreg, hrelg, halo, hcl⟩

/-! ## N3 at fuel `n` for values that hold no code, inside the induction -/

/-- The library's hypotheses of the unit laws, at every `Δ`, assignment and future (`Compose.LibDecls`: CHECKER, the
`Prelude`'s shapes, and MODEL, `And`'s parameters are propositions; `Compose.LibAnd`: MODEL, read true). -/
def LibAt (K : RunCtx) : Prop :=
  ∀ (Δ : Nat → TyS) (ρ : Assignment) (φ : Future), LibDecls { K with Δ := Δ } ∧ LibAnd { K with Δ := Δ } ρ φ

/-- **N3 inside the induction, for values that hold no code** (conv3; the brief's task 1). At every fuel `N`, from the
induction hypothesis at `N` and N3 at code below `N`, every successful comparison at a fuel `m ≤ N` of two values that
hold no code, from a state meeting the entry conditions, changes only names and makes them alike. By induction on
`N`: the observations inside a comparison at fuel `m` are compared at a fuel below `m`. DERIVED from `CallFnG` (the call
step, through which the hypothesis is applied), `GenRunG` (C), `GenPtG` (X), `ObsExtG` (X), `CurApartG` (C), `NamesPreG`
(X), `LibAt` (C+M); the hypotheses `IH K φ N` and `CodeAt K φ N`. `PremFn` is GONE: no assumed fact of this theorem is
about a comparison. -/
theorem convAt_fo {K : RunCtx} {φ : Future} (hF : CallFnG K φ) (hR : GenRunG) (hP : GenPtG K φ)
    (hO : ObsExtG K φ) (hC : CurApartG K) (hN : NamesPreG K) (hL : LibAt K) :
    ∀ N, IH K φ N → CodeAt K φ N → ConvAt K φ N FOPair := by
  intro N
  induction N using Nat.strongRecOn with
  | ind N IHN =>
    intro ih hcode Δ ρ π m st st' v w bh hm he hq h
    have hall : ∀ k, k < N → ConvAt K φ k (fun _ _ => True) := fun k hk =>
      (IHN k hk (ih.mono (Nat.le_of_lt hk)) (fun j hj => hcode j (Nat.lt_trans hj hk))).all (hcode k hk)
    obtain ⟨d, hk⟩ := conv_refine_fuel m st st' v w bh h
    obtain ⟨hd, ha⟩ := hL Δ ρ (fun l => φ (π l))
    exact ⟨hk, convV_alike_foP (premFnFO_of hF hR hP hO hC hN ih hall
      (fun _ _ _ _ D _ => ⟨trivial, pairL_true D.cellsf D.cellsg⟩) hm he)
      (unitOk_fo (libOk_of hd ha) hd.andP) d hq.1 hq.2⟩

/-- **Every fuel**: with the induction's conclusion at every fuel (`master`'s), N3 for values that hold no code at
every fuel, given N3 at code at every fuel. -/
theorem convAt_fo_all {K : RunCtx} {φ : Future} (hF : CallFnG K φ) (hR : GenRunG) (hP : GenPtG K φ)
    (hO : ObsExtG K φ) (hC : CurApartG K) (hN : NamesPreG K) (hL : LibAt K) (ih : ∀ N, IH K φ N)
    (hcode : ∀ N, ConvAt K φ N CodePair) : ∀ N, ConvAt K φ N FOPair :=
  fun N => convAt_fo hF hR hP hO hC hN hL N (ih N) (fun m _ => hcode m)

/-! ## The consumers, restated: a type compared with a type -/

/-- **Two types a successful comparison identifies mean the same type** (conv3's corollary for the consumers that
compare types: an arm's type against the match's, the leaf's type against the goal, an ascription): from `ConvAt` at
first-order pairs, at the error hint, given both hold no code, no `Prop` constructor value, and each means a type with a
level. -/
theorem tyEq_of_convAt {K : RunCtx} {φ : Future} {n m : Nat} (hc : ConvAt K φ n FOPair) {Δ : Nat → TyS}
    {ρ : Assignment} {st st' : MState} {A B : Value} {bh : Nat} (hm : m ≤ n)
    (hK : ∀ g, (K.C.global g).2.label = none)
    (he : ConvEntry { K with Δ := Δ } ρ st st') (fA : FO A) (fB : FO B)
    (nA : NoProp { K with Δ := Δ } A) (nB : NoProp { K with Δ := Δ } B)
    (lfA : ∀ l, A.hasLoanM l → False) (lfB : ∀ l, B.hasLoanM l → False)
    (lA : (Value.tyM K.dm (codeMeaning { K with Δ := Δ }) K.Γ ρ (fun _ => .err) A).level.isSome = true)
    (lB : (Value.tyM K.dm (codeMeaning { K with Δ := Δ }) K.Γ ρ (fun _ => .err) B).level.isSome = true)
    (h : Runs (Ochr.conv m A B) st bh true st') :
    (Value.tyS K.dm (codeMeaning { K with Δ := Δ }) K.Γ ρ A).m =
      (Value.tyS K.dm (codeMeaning { K with Δ := Δ }) K.Γ ρ B).m := by
  obtain ⟨-, hal⟩ := hc Δ ρ (fun l => l) m st st' A B bh hm he ⟨fA, fB⟩ h
  have cA := meanV_congr { K with Δ := Δ } ρ (fun l => φ l) (fun _ => .err) (.plain TyM.err) A hK
    (fun l hl => (lfA l hl).elim)
  have cB := meanV_congr { K with Δ := Δ } ρ (fun l => φ l) (fun _ => .err) (.plain TyM.err) B hK
    (fun l hl => (lfB l hl).elim)
  have e := hal (.plain TyM.err) TyM.err nA nB
    (by rw [cA]; exact Top.Leaf.fit_err_of_level (by rw [← meanV_eq_mean]; exact lA))
    (by rw [cB]; exact Top.Leaf.fit_err_of_level (by rw [← meanV_eq_mean]; exact lB))
  rw [cA, cB] at e
  show (Value.mean ({ K with Δ := Δ } : RunCtx).dm (codeMeaning { K with Δ := Δ }) ({ K with Δ := Δ } : RunCtx).Γ ρ
      (fun _ => .err) (.plain TyM.err) A).asTy =
    (Value.mean ({ K with Δ := Δ } : RunCtx).dm (codeMeaning { K with Δ := Δ }) ({ K with Δ := Δ } : RunCtx).Γ ρ
      (fun _ => .err) (.plain TyM.err) B).asTy
  rw [meanV_eq_mean, meanV_eq_mean, e]

/-! ## The two consumers, restated as corollaries (values that hold no code)

`ProofMatchDerive.ArmConvG` and `TopLeaf.LeafConvG` are stated at EVERY context, every fuel, from `Pre` alone. N3 from
the induction is per context (the `K` whose 32 steps hold), at a fuel the hypothesis covers, from the entry conditions,
and needs of the two types: no code, no `Prop` constructor value, a level, no loan (a type is read under the constant
future; the comparison's claim is at `φ ∘ π`, and a loan-free value's meaning does not depend on the future,
`meanV_congr`, given that no global's type carries a label, `hK`). The restated forms below take exactly that. -/

/-- **N3 at the arms' comparison, restated** (the consumer's form inside the induction at fuel `n`). -/
def ArmConvAt (K : RunCtx) (n : Nat) : Prop :=
  ∀ (m : Nat) (A B : Value) (st₁ st₂ : MState) (b : Nat) (Δ : Nat → TyS) (ρ : Assignment),
    m ≤ n → ConvEntry { K with Δ := Δ } ρ st₁ st₂ → FO A → FO B →
    NoProp { K with Δ := Δ } A → NoProp { K with Δ := Δ } B →
    (∀ l, A.hasLoanM l = true → False) → (∀ l, B.hasLoanM l = true → False) →
    (Value.tyM K.dm (codeMeaning { K with Δ := Δ }) K.Γ ρ (fun _ => .err) A).level.isSome = true →
    (Value.tyM K.dm (codeMeaning { K with Δ := Δ }) K.Γ ρ (fun _ => .err) B).level.isSome = true →
    Runs (Ochr.conv m A B) st₁ b true st₂ →
    (Value.tyS K.dm (codeMeaning { K with Δ := Δ }) K.Γ ρ A).m =
      (Value.tyS K.dm (codeMeaning { K with Δ := Δ }) K.Γ ρ B).m

/-- **`ArmConvAt` DERIVED** from `ConvAt` at first-order pairs (and the globals' types carrying no label). -/
theorem armConvAt_of {K : RunCtx} {φ : Future} {n : Nat} (hc : ConvAt K φ n FOPair)
    (hK : ∀ g, (K.C.global g).2.label = none) : ArmConvAt K n :=
  fun _ _ _ _ _ _ _ _ hm he fA fB nA nB lfA lfB lA lB h =>
    tyEq_of_convAt hc hm hK he fA fB nA nB lfA lfB lA lB h

/-- **The induction's conclusion at every fuel**, as the hypothesis the consumers outside the induction (the leaf, at the
top) hold: `master`'s. Since the boundary of the unchecked suffix (lead63–lead65, docs/31 D358) `master` takes the steps at
every boundary (`∀ u, AllSteps { K with uc := u } φ`), and so does this (lead66's rebase). -/
theorem ih_all {K : RunCtx} {φ : Future} (hs : ∀ u, AllSteps { K with uc := u } φ) : ∀ N, IH K φ N :=
  fun _ m _ Δ ρ => master hs m Δ ρ

/-- **The leaf's comparison, with its entry conditions** (CHECKER + MIXED; the restated `LeafGoalPopG`, read true where
that one is): the comparison `fixCont` makes, of the leaf's type against the goal, after `bodyReturns` and the pop
(`popBody`), starts from a state meeting the entry conditions under an EXTENSION of every assignment meeting the leaf's
state (the pop's ends re-run sealed programs and may close off again, naming fresh unknowns: the same assignment is the
wrong form; as first written here it said the same assignment). -/
def LeafGoalPopAt (K : RunCtx) : Prop :=
  ∀ (n : Nat) (name : String) (start : Option Env) (v T : Value) (stl stk : MState) (bk : Nat),
    Runs (Top.fixCont n name start v T) stl bk () stk →
    ∀ (Δ : Nat → TyS) (ρ : Assignment), Pre { K with Δ := Δ } ρ (stl.withTempT v (some T)) →
      ∃ (Δ' : Nat → TyS) (ρ' : Assignment) (st₂ st₃ : MState) (b : Nat),
        (∀ σ, σ < stl.absTy.size → ρ' σ = ρ σ ∧ Δ' σ = Δ σ) ∧
        Runs (Ochr.conv n T (stl.goal.getD .bot)) st₂ b true st₃ ∧ ConvEntry { K with Δ := Δ' } ρ' st₂ st₃

/-- **The leaf's side conditions, restated** (MIXED; `LeafSideG`'s, at one context, at every extension agreeing below the
leaf's counter, plus: the types loan-free and naming only unknowns below the leaf's counter, and the leaf's type not
D124's deferred hint; READ TRUE where `LeafSideG` is: the leaf's type is the body's returned type and the goal is the
state's, both CLEAN (`TyClean`: no loan, unknowns below the counter; `KeepsClean`'s clean value and type, `StClean`'s
goal), so loan-freedom comes from cleanliness, NOT from the stored-type clause: the leaf's type is not stored). -/
def LeafSideAt (K : RunCtx) : Prop :=
  ∀ (n : Nat) (name : String) (start : Option Env) (v T : Value) (stl stk : MState) (bk : Nat),
    Runs (Top.fixCont n name start v T) stl bk () stk →
    ∀ (Δ : Nat → TyS) (ρ : Assignment), Pre { K with Δ := Δ } ρ (stl.withTempT v (some T)) →
      ∃ g, stl.goal = some g ∧ deferredHint? g = none ∧ deferredHint? T = none ∧ FO T ∧ FO g ∧
        HintBelow (some T) stl.absTy.size ∧ HintBelow (some g) stl.absTy.size ∧
        (∀ l, T.hasLoanM l = true → False) ∧ (∀ l, g.hasLoanM l = true → False) ∧
        ∀ (Δ' : Nat → TyS) (ρ' : Assignment), (∀ σ, σ < stl.absTy.size → ρ' σ = ρ σ ∧ Δ' σ = Δ σ) →
          NoProp { K with Δ := Δ' } T ∧ NoProp { K with Δ := Δ' } g ∧
          (Value.tyM K.dm (codeMeaning { K with Δ := Δ' }) K.Γ ρ' (fun _ => .err) T).level.isSome = true ∧
          (Value.tyM K.dm (codeMeaning { K with Δ := Δ' }) K.Γ ρ' (fun _ => .err) g).level.isSome = true

/-- **The leaf's type against the goal, at one context** (`LeafConvG` restated: the same conclusion at the contexts whose
induction holds). DERIVED from the 32 steps (`AllSteps K φ`, through `master`), N3 at code at every fuel, `LeafGoalPopAt`,
`LeafSideAt`, `hK`, and `convAt_fo`'s facts. `N3Hyps` (with `PremFn` at every state and context) is GONE. The comparison
is under the pop's extension; both types name only unknowns below the leaf's counter, so their meanings are the same
under it (`hintM_congrA`). -/
theorem leafConvAt_of {K : RunCtx} {φ : Future} (hs : ∀ u, AllSteps { K with uc := u } φ) (hF : CallFnG K φ) (hR : GenRunG)
    (hP : GenPtG K φ) (hO : ObsExtG K φ) (hC : CurApartG K) (hN : NamesPreG K) (hL : LibAt K)
    (hcode : ∀ N, ConvAt K φ N CodePair) (hK : ∀ g, (K.C.global g).2.label = none)
    (hp : LeafGoalPopAt K) (hsd : LeafSideAt K) :
    ∀ (n : Nat) (name : String) (start : Option Env) (v T : Value) (stl stk : MState) (bk : Nat),
      Runs (Top.fixCont n name start v T) stl bk () stk →
      ∀ (Δ : Nat → TyS) (ρ : Assignment), Pre { K with Δ := Δ } ρ (stl.withTempT v (some T)) →
        (Value.tyS K.dm (codeMeaning { K with Δ := Δ }) K.Γ ρ T).m = (hintM { K with Δ := Δ } ρ stl.goal).m := by
  intro n name start v T stl stk bk hk Δ ρ hpre
  obtain ⟨Δ', ρ', st₂, st₃, b, hag, hconv, he⟩ := hp n name start v T stl stk bk hk Δ ρ hpre
  obtain ⟨g, hg, hdh, hdT, fT, fg, hbT, hbg, lfT, lfg, hrest⟩ := hsd n name start v T stl stk bk hk Δ ρ hpre
  obtain ⟨nT, ng, lT, lg⟩ := hrest Δ' ρ' hag
  rw [hg, Option.getD_some] at hconv
  have hc := convAt_fo_all hF hR hP hO hC hN hL (ih_all hs) hcode n
  have e := tyEq_of_convAt hc (Nat.le_refl n) hK he fT fg nT ng lfT lfg lT lg hconv
  have cT := hintM_congrA (K := { K with Δ := Δ }) hbT hag
  have cg := hintM_congrA (K := { K with Δ := Δ }) hbg hag
  rw [hintM_of_none hdT, hintM_of_none hdT] at cT
  rw [hintM_of_none hdh, hintM_of_none hdh] at cg
  rw [hg, hintM_of_none hdh, ← cT, ← cg]
  exact e

end Ochr.Meaning.Conv
