import Ochr.Meaning.Steps.CallRanSim

/-!
# The call through a place: the statements (lead68, 2026-12-01; docs/31 D373)

Every decomposed call statement before this file is for a GLOBAL head, `g(ā)` (`.call (.const g) as hd`: `CallHeadArgsG`,
`CallPt` with `gfn g` among the temporaries and `fv = K.C.global g`, `CallFnG`, `CallStartG` at `formG`). This file states
the twins for a head that is a PLACE, `f(ā)` with `f` a local holding a closure (`.call (.place p) as hd`), in the form
the global's have, at closures that capture no proof (docs/31 D370, D372: a closure whose code reads a captured proof is
outside the general statement until the checker stops inlining it; it has since main's D161, merged by lead72, docs/31
D382: a captured proof's read is a read of its capture slot, and at `C5` the stored body embeds no value,
`CloProofCap.valsOk_capBodyC5D161`).

* `CallPtV`: the call point at a head VALUE (`CallPt` with `gfn g` generalised to the value `fv` the checker holds and
  `K.C.global g` to the reference's head read `fvR`): the head's meaning is the reference's head, the head's type code
  agrees with the reference's, and the reference's head is a MEMBER of its type (what the reference's own head read
  checks, `ReadGood` at a whole value; no `GlobalsOk`).
* `CallHeadArgsPlaceG`: the head read in place and the arguments, to the call point (`CallHeadArgsG`'s twin).
* `CallStartCloG`: the start of a closure's body in place WITH CAPTURES (`CallStartG` at `formG` generalised to the
  closure value's forming state, `capFrame`: its captures at their recorded types). At no capture it IS `CallStartG`
  (`callStartClo_nil`), PROVED.

The closure's meaning is read at the binding as `meanV`'s `.clo` clause reads the checker's value (its code run from
`capFrame`), never as the reference's `.fix` clause formed it: the statements survive RULING-67-R2.
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.CallInPlace
open Ochr.Meaning.Steps.Form.FrameEnd

/-! ## A closure value's frame, and the two starts of its body -/

section
variable (K : RunCtx) (ρ : Assignment) (φ : Future)

/-- **A closure value's forming state** (`meanV`'s `.clo` clause; `runBodyRef`'s `s₀`): one frame holding its captures at
their recorded types, the label counter `0`. At no capture it is a global's, `formG` (`capFrame_nil`). -/
noncomputable def capFrame (cs : List Value) (rd : List (DeclInfo × Value)) : SState :=
  stateOf 0 (capsState (capsVals K ρ φ cs) (capsTys K ρ φ rd))

/-- The closure's binders, body hint and codomain reading (the `.fix` clause's `fb`, at `capFrame`; `fbG` at no capture). -/
noncomputable def fbC (cs : List Value) (rd : List (DeclInfo × Value)) (ds : List Term) (c : Term) :
    List PBind × (List Sem → TyS) × DeclInfo :=
  (bindsOf K ρ φ (capFrame K ρ φ cs rd) ds,
    fixCod K ρ φ (capFrame K ρ φ cs rd) (bindsOf K ρ φ (capFrame K ρ φ cs rd) ds) (ds.map Term.isRefTy) c,
    K.D.typeDecl (K.D.teleDecls (scopeOf (capFrame K ρ φ cs rd)) ds) c)

/-- Its domains, codomain, sort and function type (`psG`, `outG`, `lG`, `piTG` at `capFrame`). -/
noncomputable def psC (cs : List Value) (rd : List (DeclInfo × Value)) (ds : List Term) : List PiDom :=
  runDoms K ρ φ (capFrame K ρ φ cs rd) ds
noncomputable def outC (cs : List Value) (rd : List (DeclInfo × Value)) (ds : List Term) (c : Term) : PiCod :=
  codOf K ρ φ (capFrame K ρ φ cs rd) (bindsOf K ρ φ (capFrame K ρ φ cs rd) ds) (ds.map Term.isRefTy) c
noncomputable def lC (cs : List Value) (rd : List (DeclInfo × Value)) (hs : List Hint) (ds : List Term) (c : Term) : Nat :=
  K.D.piSort (scopeOf (capFrame K ρ φ cs rd)) (.pi hs ds c)
noncomputable def piTC (cs : List Value) (rd : List (DeclInfo × Value)) (hs : List Hint) (ds : List Term) (c : Term) : TyM :=
  piTyAt K.dm.read (lC K ρ φ cs rd hs ds c) (psC K ρ φ cs rd ds) (outC K ρ φ cs rd ds c)

/-- **The in-place state after the push, with captures** (`runBodyRef`'s `callFrame`: the captures at their recorded
types, the own-name slot, the parameters). `inStart` at no capture. -/
noncomputable def inStartC (fres : Res) (cs : List Value) (rd : List (DeclInfo × Value)) (dec : Option Nat)
    (ds : List Term) (c : Term) (args : List Res) (s : SState) : SState :=
  callFrame K ρ φ cs rd fres dec (fbC K ρ φ cs rd ds c).2.2 (fbC K ρ φ cs rd ds c).1 args s

/-- **The closure's state after the push, with captures** (the `.fix` clause's `fixBodyWith` from `capFrame`: under a
fresh bottom frame, the slot, then the parameters by `fixStep`). `clStart` at no capture. -/
noncomputable def clStartC (cs : List Value) (rd : List (DeclInfo × Value)) (dec : Option Nat) (ds : List Term) (c : Term)
    (piT : TyM) (selfM : Sem) (args : List Sem) : SState :=
  ((args.zip (psC K ρ φ cs rd ds)).foldl (fixStep (fbC K ρ φ cs rd ds c))
    ((capFrame K ρ φ cs rd).under.pushBind (selfSlot dec selfM (.plain piT) (fbC K ρ φ cs rd ds c).2.2), [], [])).1

/-- `ArgsHeld` at the closure's binders. -/
def ArgsHeldC (cs : List Value) (rd : List (DeclInfo × Value)) (ds : List Term) (c : Term) (args : List Res)
    (s : SState) : Prop :=
  ∀ (j : Nat) (a : Res) (k : Nat), args[j]? = some a → a.2.label = some k →
    s.heldTy k = (paramBind (fbC K ρ φ cs rd ds c).1 ((args.take j).map (·.1)) a).ty.m

theorem capFrame_nil : capFrame K ρ φ [] [] = formG := by
  simp [capFrame, capsVals, capsTys, capsState, formG]

theorem fbC_nil (ds : List Term) (c : Term) : fbC K ρ φ [] [] ds c = fbG K ρ φ ds c := by
  simp only [fbC, fbG, capFrame_nil]
theorem psC_nil (ds : List Term) : psC K ρ φ [] [] ds = psG K ρ φ ds := by simp only [psC, psG, capFrame_nil]
theorem outC_nil (ds : List Term) (c : Term) : outC K ρ φ [] [] ds c = outG K ρ φ ds c := by
  simp only [outC, outG, capFrame_nil]
theorem lC_nil (hs : List Hint) (ds : List Term) (c : Term) : lC K ρ φ [] [] hs ds c = K.D.piSort (scopeOf formG) (.pi hs ds c) := by
  have := capFrame_nil K ρ φ
  simp only [lC]
  rw [show capFrame K ρ φ [] [] = formG from this]

theorem inStartC_nil (fres : Res) (dec : Option Nat) (ds : List Term) (c : Term) (args : List Res) (s : SState) :
    inStartC K ρ φ fres [] [] dec ds c args s = inStart K ρ φ fres dec ds c args s := by
  simp only [inStartC, inStart, fbC_nil]

theorem clStartC_nil (dec : Option Nat) (ds : List Term) (c : Term) (piT : TyM) (selfM : Sem) (args : List Sem) :
    clStartC K ρ φ [] [] dec ds c piT selfM args = clStart K ρ φ dec ds c piT selfM args := by
  simp only [clStartC, clStart, fbC_nil, psC_nil, capFrame_nil]

theorem argsHeldC_nil (ds : List Term) (c : Term) (args : List Res) (s : SState) :
    ArgsHeldC K ρ φ [] [] ds c args s ↔ ArgsHeld K ρ φ ds c args s := by
  simp only [ArgsHeldC, ArgsHeld, fbC_nil]

end

/-! ## (c) The start of a closure's body in place, with captures -/

section
variable (K : RunCtx) (ρ : Assignment) (φ : Future)

/-- **The start of a closure's body in place, at its captures `cs`, `rd`** (MODEL): `CallStartG` with the forming state
`formG` generalised to the closure value's `capFrame`. In place (`inStartC`, the checker's `runBodyCore` prefix:
`pushFrame`, `pushCaps cs rd`, `takeCallTemps`, `pushSelf`, the parameters) and in the closure (`clStartC`: `capFrame`
under a fresh bottom frame, the slot, `fixStep` over the arguments), the two top frames are laid out alike (captures,
slot, parameters); the captures are members of their recorded types (`CapsOk`, what `meanV`'s `.clo` clause tests).
At no capture it is `CallStartG`'s statement (`callStartCloAt_nil`, PROVED). -/
def CallStartCloAt (cs : List Value) (rd : List (DeclInfo × Value)) : Prop :=
  ∀ (hs : List Hint) (dec : Option Nat) (ds : List Term) (c : Term) (selfM : Sem) (piT : TyM) (args : List Res)
    (s : SState),
    CapsOk K.dm.read (capsVals K ρ φ cs) (capsTys K ρ φ rd) →
    piT = piTC K ρ φ cs rd hs ds c → selfM ∈ₛ[K.dm.read] piT →
    Strict.SGood K.dm K.Γ φ s → SState.RInv (fun _ => False) s → LendWF s →
    (∀ l (y : Site), y ∈ s.lent l → y.pos ∈ s.positions) →
    (∀ a ∈ args, ∀ l, a.2.label = some l → s.Live l) → (argLabels args).Nodup →
    DomMembers K.dm.read (psC K ρ φ cs rd ds) (args.map (·.1)) →
    (∀ (i : Nat) (a : Res) (d : PiDom), args[i]? = some a → (psC K ρ φ cs rd ds)[i]? = some d →
      (a.2.label.isSome = d.isRef)) →
    ArgsHeldC K ρ φ cs rd ds c args s →
    FrameStart (inStartC K ρ φ (selfM, .plain piT) cs rd dec ds c args s) (argLabels args) ∧
    FrameInv K φ (callRen (argLabels args) s.nextLoan) (inStartC K ρ φ (selfM, .plain piT) cs rd dec ds c args s)
      (argLabels args) (inStartC K ρ φ (selfM, .plain piT) cs rd dec ds c args s)
      (clStartC K ρ φ cs rd dec ds c piT selfM (args.map (·.1)))

/-- **(c) at every closure** (MODEL; OPEN, owed in general: `CallStartInv`'s two folds started from a top frame holding
the captures). -/
def CallStartCloG : Prop := ∀ (cs : List Value) (rd : List (DeclInfo × Value)), CallStartCloAt K ρ φ cs rd

/-- **(c) at no capture IS `CallStartG`** (PROVED, from `CallStartInv.callStartG`): a closure formed in a body that
captures nothing (program `A`) starts its body in place as a global's does. -/
theorem callStartCloAt_nil : CallStartCloAt K ρ φ [] [] := by
  intro hs dec ds c selfM piT args s _ hpi hself hg hloc hl hsites hlive hnd hdom hlab hbt
  rw [inStartC_nil, clStartC_nil]
  have hpi' : piT = piTyAt K.dm.read (K.D.piSort (scopeOf formG) (.pi hs ds c)) (psG K ρ φ ds) (outG K ρ φ ds c) := by
    rw [hpi, piTC, lC_nil, psC_nil, outC_nil]
  exact callStartG K ρ φ hs dec ds c selfM piT args s hpi' hself hg hloc hl hsites hlive hnd
    (by rw [← psC_nil]; exact hdom) (fun i a d ha hd => hlab i a d ha (by rw [psC_nil]; exact hd))
    ((argsHeldC_nil K ρ φ ds c args s).1 hbt)

end

/-! ## (b) The call point at a head value -/

/-- **Related call points at a head VALUE** (`CallPt` with the head `gfn g` generalised to the value `fv` the checker
holds, and the reference's `K.C.global g` to its head read `fvR`): the checker's top frame ends with `fv` and the
arguments; the head's meaning is the reference's head (at a closure, by `meanV`'s `.clo` clause: its code run from its
`capFrame`); the head's type code (`fT`, what `callFn` reads the Π-type from) agrees with the reference's head type where
the agreement is owed; the reference's head is a MEMBER of its type (the reference's head read checks it: `ReadGood` at
a whole value, `headMem_of_read`; a global's from acceptance). The rest is `CallPt`'s, verbatim. -/
structure CallPtV (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (stc : MState) (sc : SState)
    (fv : Value) (fT : Option Value) (ws : Array Value) (tys : Array (Option Value)) (fvR : Res) (as : List Res) :
    Prop where
  temps : ∃ fr base, stc.env.back? = some fr ∧ fr.temps = base ++ #[fv] ++ ws
  head : meanV K ρ (fun l => φ (π l)) fvR.2 fv = fvR.1
  headTy : ∀ T, fT = some T → AgreeOwed K fv → StrAgree K ρ T fvR.2
  headMem : fvR.1 ∈ₛ[K.dm.read] fvR.2.m
  -- (RULING-69-FN, docs/31 D376) NO `headOwn` clause: at a closure head the head type IS the closure's own Π-type,
  -- by `headOwn_of_mem` (`Steps/CloOwnType.lean`) from `headMem` at a canonical head type (a function's meaning now
  -- carries its own code, so membership pins it); RULING-68-T1's clause, and the relation clause that would have
  -- carried it, are gone.
  pre : Pre K ρ stc
  rel : Rel K ρ φ π stc sc
  good : Strict.SGood K.dm K.Γ φ sc
  len : as.length = ws.size ∧ tys.size = ws.size
  mean : ∀ (i : Nat) (w : Value) (r : Res), ws[i]? = some w → as[i]? = some r → meanV K ρ (fun l => φ (π l)) r.2 w = r.1
  label : ∀ (i : Nat) (w : Value) (r : Res), ws[i]? = some w → as[i]? = some r → r.2.label = (Value.heldLabel w).map π
  ty : ∀ (i : Nat) (r : Res) (T : Value), as[i]? = some r → tys[i]? = some (some T) → StrAgree K ρ T r.2

/-- A global's call point is a call point at the value `gfn g` (given the global's membership and its type's agreement,
which acceptance gives: `GlobalsOk`). -/
theorem CallPtV.of_callPt {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {stc : MState} {sc : SState}
    {g : String} {fT : Option Value} {ws : Array Value} {tys : Array (Option Value)} {as : List Res}
    (h : CallPt K ρ φ π stc sc g ws tys (K.C.global g) as)
    (hty : ∀ T, fT = some T → StrAgree K ρ T (K.C.global g).2)
    (hmem : (K.C.global g).1 ∈ₛ[K.dm.read] (K.C.global g).2.m) :
    CallPtV K ρ φ π stc sc (.gfn g) fT ws tys (K.C.global g) as :=
  ⟨h.temps, by simp only [meanV], fun T e _ => hty T e, hmem, h.pre, h.rel, h.good,
    h.len, h.mean, h.label, h.ty⟩

/-! ## (a) The head read in place and the arguments, to the call point -/

/-- **Up to the call point, at a place head** (MIXED; `CallHeadArgsG`'s twin). From an `evalCore` state meeting
`CoreSimK`'s entry conditions for `f(ā)` with `f` the place `p`, unerased by the table, a successful run reaches the call
point `stc` (the head's value `fv`, read IN PLACE: `evalCall`'s `inPlace`, a copy, and the arguments, held as the last
temporaries) and then `callFn` at a smaller fuel, with the head's returned type `fT` and its binding's [Rec] mark `ru`
(`callRecUid`; at a `let`-bound local, `none`); the reference reads the head in place (`readPlace … true`, guarded by
`ContentOk`, as `runT`'s `.call` clause at a place) and runs the arguments at the head's type, reaching a call point
related to `stc` (`CallPtV`), under an extension, the goal's meaning kept, the call point clean. -/
def CallHeadArgsPlaceG (K : RunCtx) (φ : Future) : Prop :=
  ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (p : Place) (as : List Term) (hd : Bool)
    (st st' : MState) (typed : Bool) (hint : Option Value) (v : Value) (T? : Option Value) (s : SState)
    (π : Nat → Nat) (bh : Nat),
    ModeR st → (typed = true → st.curTail = false) → st.tailNext = false → st.tailDecl = none →
    Pre { K with Δ := Δ } ρ st → RecTie { K with Δ := Δ } ρ st → Rel { K with Δ := Δ } ρ φ π st s →
    Strict.SGood K.dm K.Γ φ s →
    (Term.call (.place p) as hd).valsOk (Strict.ValsE { K with Δ := Δ } ρ φ) →
    (Term.call (.place p) as hd).absBelow st.absTy.size → (Term.call (.place p) as hd).EmbTyped { K with Δ := Δ } ρ st →
    (Term.call (.place p) as hd).CurHeadOnly { K with Δ := Δ } →
    HintBelow hint st.absTy.size →
    EvalClean K.Γ st (.call (.place p) as hd) hint → (Term.call (.place p) as hd).hasHolePrim = false →
    K.D.flags (scopeOf s) (.call (.place p) as hd) = (false, false) → DecTab K.D st' →
    Runs (Ochr.evalCore n typed (.call (.place p) as hd) hint) st bh (v, T?) st' →
    ∃ (m : Nat) (stc st₁ : MState) (fv : Value) (fT : Option Value) (ru : Option Nat) (ws : Array Value)
      (tys : Array (Option Value)) (cf : CallFlags) (bh' : Nat),
      m + 1 < n ∧ cf.defer = st.deferHere ∧ cf.want = st.wantHere ∧ Kept st stc ∧ stc.tailNext = false ∧
      as.length = ws.size ∧
      Runs (Ochr.callFn m typed fT as.length tys hd none ru cf.res cf.fills cf.want cf.defer none) stc bh' (v, T?) st₁ ∧
      Kern st₁ st' ∧ ModeEq st₁ st' ∧ CallPtClean stc tys ∧
      ∃ (ρc : Assignment) (Δc : Nat → TyS) (πc : Nat → Nat) (fvR : Res) (asR : List Res) (sh sc : SState),
        Ext { K with Δ := Δ } ρ π st stc ρc Δc πc ∧
        hintM { K with Δ := Δc } ρc stc.goal = hintM { K with Δ := Δ } ρ st.goal ∧
        SM.guarded (ContentOk { K with Δ := Δ } φ p) (readPlace { K with Δ := Δ } φ p true) s = some (fvR, sh) ∧
        runArgs { K with Δ := Δ } ρ φ false fvR.2.m [] as sh = some (asR, sc) ∧
        CallPtV { K with Δ := Δc } ρc φ πc stc sc fv fT ws tys fvR asR ∧
        -- lead90: the waiting temporaries to the call point (as `CallHeadArgsG`'s)
        TempsMean { K with Δ := Δ } ρ φ π st stc ρc Δc πc

/-! ## The call itself at a head value -/

/-- **The call at a head value** (MIXED; `CallFnG`'s twin): from related call points at the checker's head value `fv`
(`CallPtV`), `callFn`'s successful run is simulated by `refCall` at the reference's head `fvR`. It splits by `fv` as
`callFn` does: a closure (`.clo cs t rd`) runs its body in place (`CallFnCloG`'s branch: the start with captures
`CallStartCloG`, the induction hypothesis at the body at its boundary `bodyUc`, the success from the head's membership
and the frame property, NO `GlobalsOk`); a global's name (`.gfn g`, a local holding a global) is `CallFnG`'s case where
`fvR` is the global's meaning; a neutral or sealed head closes off; `⋆` is a proof's call. -/
def CallFnVG (K : RunCtx) (φ : Future) : Prop :=
  ∀ n, IH K φ (n + 1) → ∀ (Δ : Nat → TyS) (ρ : Assignment) (π : Nat → Nat) (fv : Value) (hd typed : Bool)
    (ru : Option Nat) (fT : Option Value) (ws : Array Value) (tys : Array (Option Value)) (cf : CallFlags)
    (stc st₁ : MState) (sc : SState) (fvR : Res) (asR : List Res) (v : Value) (T? : Option Value) (bh : Nat),
    RecTie { K with Δ := Δ } ρ stc → CallPtClean stc tys → ModeR stc → stc.tailNext = false → 0 < stc.env.size →
    CallPtV { K with Δ := Δ } ρ φ π stc sc fv fT ws tys fvR asR →
    (typed = false → (refCall { K with Δ := Δ } fvR asR sc).isSome) →
    DecTab K.D st₁ →
    Runs (Ochr.callFn n typed fT ws.size tys hd none ru cf.res cf.fills cf.want cf.defer none) stc bh (v, T?) st₁ →
    (∃ (ρ' : Assignment) (Δ' : Nat → TyS) (π' : Nat → Nat) (r : Res) (s' : SState),
      Ext { K with Δ := Δ } ρ π stc st₁ ρ' Δ' π' ∧ refCall { K with Δ := Δ } fvR asR sc = some (r, s') ∧
      meanV { K with Δ := Δ' } ρ' (fun l => φ (π' l)) r.2 v = r.1 ∧
      (∀ T, T? = some T → StrAgree { K with Δ := Δ' } ρ' T r.2) ∧
      r.2.label = (Value.heldLabel v).map π' ∧
      Pre { K with Δ := Δ' } ρ' (st₁.withTempT v T?) ∧ Rel { K with Δ := Δ' } ρ' φ π' (st₁.withTempT v T?) s' ∧
      (cf.defer = true → ∀ caps hs ds cod rd ws', st₁.callTyLater = some (.tPi caps (.pi hs ds cod) rd, ws') →
        ({ K with Δ := Δ' }).M.paramTy ρ' (.tPi caps (.pi hs ds cod) rd) ws' ds.length = r.2) ∧
      hintM { K with Δ := Δ' } ρ' st₁.goal = hintM { K with Δ := Δ } ρ stc.goal ∧
      -- lead90: the waiting temporaries below the exit's profile (`CallFnG`'s clause; here MIXED, read)
      TempsMeanBelow (profM st₁) { K with Δ := Δ } ρ φ π stc st₁ ρ' Δ' π') ∧
    Kept stc st₁ ∧ v.KindOf T?

/-- **The reference's run of a call through a place the table does not erase**: the head read in place, the
arguments at its type, then `refCall` (`runT`'s `.call` clause: `SM.headOf` of a place is the guarded read). -/
theorem runT_callPlace (K : RunCtx) (ρ : Assignment) (φ : Future) (tl : Bool) (hint : TyS) (p : Place)
    (as : List Term) (hd : Bool) (s : SState) (hfl : K.D.flags (scopeOf s) (.call (.place p) as hd) = (false, false)) :
    runT K ρ φ tl hint (.call (.place p) as hd) s =
      (SM.guarded (ContentOk K φ p) (readPlace K φ p true) >>= fun fvR =>
        runArgs K ρ φ false fvR.2.m [] as >>= fun asR => refCall K fvR asR) s := by
  rw [runT]
  simp only [hfl, SM.erasedIf, SM.stmtIf, Bool.false_eq_true, if_false, SM.headOf]
  -- lead147: the reference's test at the bound is vacuous at a place head
  open Classical in simp only [blockHead?, and_iff_left (curCallOk_of_not_gfn (K := K) (f := Term.place p) (fun _ => rfl))]
  rfl

/-- **The unerased call through a place, from the two phases** (DERIVED FROM 3 NAMED FACTS: `EvalInvDCall` (checker),
`CallHeadArgsPlaceG` and `CallFnVG` (mixed), all three unproved; `stepCallG_unerased`'s twin, at the same class of states:
a frame, the table not reading the call as a proof). Concludes `Out` and `Kept`. -/
theorem stepCallPlace_unerased {K : RunCtx} {φ : Future} (hE : EvalInvDCall) (hH : CallHeadArgsPlaceG K φ)
    (hF : CallFnVG K φ) :
    ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (p : Place) (as : List Term) (hd : Bool),
      EvalSimK { K with Δ := Δ } ρ φ n (.call (.place p) as hd)
        (fun st => 0 < st.env.size ∧
          (K.D.declOf (DecideScope.topReadings st) (.call (.place p) as hd)).isProof = false) := by
  intro n ih Δ ρ p as hd st st' typed hint v T? s π hue hP _ hm htl htd hp hrt hr hS hv hab het hcho hhb hec hnh hfl hok hD given hgc bh h
  by_cases hn : n < 3
  · exact absurd h (Machine.evalLow n typed _ hint st st' bh _ hn (fun w e => by cases e))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 2 := ⟨n - 3, by omega⟩
  obtain ⟨st₀, st₁, bh', hk₀, hm₀, hct, htn, htd₀, h₀, hk₁, hm₁, -, -, -, -⟩ :=
    hE (m + 1) typed (.place p) as hd hint st st' bh v T? K.D hm hD (htd.imp id And.left) hP.2
      (by rw [← scopeOf_rel hr]; exact hfl) h
  rw [GivenFree.call] at h₀
  have hD₁ : DecTab K.D st₁ := DecTab.of_kern hk₁.symm hD
  obtain ⟨m', stc, st₂, fv, fT, ru, ws, tys, cf, bh'', hlt, -, -, hkc, htnc, hlen, hrun, hk₂, hm₂, hcpc,
      ρc, Δc, πc, fvR, asR, sh, sc, hext, hgc, hhead, hargs, hpt, htmH⟩ :=
    hH (m + 1) (ih.mono (by omega)) Δ ρ p as hd st₀ st₁ typed hint v T? s π bh'
      (hm.of_modeEq hm₀) (fun e => hct.trans (htl e)) htn htd₀ (hp.of_kern hk₀) (hrt.of_kern hk₀) (hr.of_kern hk₀) hS hv
      (by rw [← hk₀.absTy]; exact hab) (het.of_absTy hk₀.absTy.symm) hcho (by rw [← hk₀.absTy]; exact hhb) (hec.of_kern hk₀) hnh hfl hD₁ h₀
  have hrunT : ∀ tl h', runT { K with Δ := Δ } ρ φ tl h' (.call (.place p) as hd) s =
      refCall { K with Δ := Δc } fvR asR sc := by
    intro tl h'
    rw [runT_callPlace _ ρ φ tl h' p as hd s hfl]
    simp only [Bind.bind, hhead, Option.bind_some, hargs]
    rfl
  have hsz : 0 < stc.env.size := by
    rw [hkc.size, ← ColumnC.size_of_erase hk₀.env]; exact hP.1
  have hD₂ : DecTab K.D st₂ := DecTab.of_kern hk₂.symm hD₁
  have hok' : typed = false → (refCall { K with Δ := Δc } fvR asR sc).isSome := by
    intro e; rw [← hrunT st.tailNext (hintM { K with Δ := Δ } ρ hint)]; exact hok e
  obtain ⟨⟨ρ', Δ', π', r, s', hext', hx, hm', ha, hl, hp', hr', -, hg', htmF⟩, hkept, hkind⟩ :=
    hF m' (ih.mono (by omega)) Δc ρc πc fv hd typed ru fT ws tys cf stc st₂ sc fvR asR v T? bh''
      ((hrt.of_kern hk₀).move hkc.stack hext.abs fun σ hσ => (hext.agree σ hσ).1) hcpc
      ((hm.of_modeEq hm₀).of_modeEq hkc.mode) htnc hsz hpt hok' hD₂
      (by rw [← hlen]; exact hrun)
  have hO : OutG { K with Δ := Δ } ρ φ π st₀ st₂ s
      (runT { K with Δ := Δ } ρ φ st.tailNext (hintM { K with Δ := Δ } ρ hint) (.call (.place p) as hd)) v T? :=
    ⟨ρ', Δ', π', r, s', hext.trans hext', by rw [hrunT]; exact hx, hm', (fun T e _ => ha T e), hl, hp', hr', hg'.trans hgc,
      -- the twelfth change (lead90; `CallTempsG` deleted): the head's and the arguments' clause to the call point, then
      -- the call's below its exit's profile, which covers the entry's positions (`machineTemps`)
      TempsMean.trans_below (fun f => by
          rw [profM_of_eraseEq hk₂.env]
          exact profM_le_of_evalCore (refsLF_of_clean (hec.of_kern hk₀).clean) h₀ f)
        htmH htmF⟩
  exact ⟨OutG.of_kern hk₀ (hk₂.trans hk₁) hO,
    ((((Kept.of_kern hk₀ hm₀).trans hkc).trans hkept).trans (Kept.of_kern hk₂ hm₂)).trans (Kept.of_kern hk₁ hm₁), hkind⟩

/-! ## (iii) Where the reference's success at a local closure's body comes from -/

/-- **C1 at a closure** (MODEL; OPEN: `callInPlace_of`'s twin with captures, at its hypotheses, to be derived from
`CallStartCloG`, the frame property at a frame-free body (`runFrameI_frameFree`, PROVED) and the pop (`CallPopG`'s twin);
at a closure without `by`, every local one since D136, the fixpoint equation is `fixG_none`, a definition): the call in
place of the closure value `.clo cs (fix …) rd` (`runCallRef`) and `callOf` of the reference's head agree, where the
head means the closure (`CallPtV.head`), is a member of its type (`.headMem`), and its type is the closure's own Π-type
(`hty`, at the future the head's meaning is read at: `headOwn_of_mem` (`Steps/CloOwnType.lean`, PROVED) gives it from the
head's membership at a canonical head type, at every binding alike (RULING-69-FN: a function's meaning carries its own
code); at a token head the call is the token). Its body holds no embedded value it may
not hold (`valsOk`): this EXCLUDED a closure whose code reads a captured proof (docs/31 D370, D372) until the checker's
inlining was deleted (main's D161, merged by lead72, docs/31 D382: the read is now a read of the capture slot, so the
condition no longer excludes such a closure by itself). -/
def CallInPlaceCloG (K : RunCtx) (φ : Future) : Prop :=
  ∀ (ρ : Assignment) (π : Nat → Nat) (fvR : Res) (cs : List Value) (rd : List (DeclInfo × Value)) (self : Hint)
    (hs : List Hint) (ds : List Term) (c : Term) (dec : Option Nat) (body : Term) (args : List Res) (s : SState),
    dec = none → body.valsOk (Strict.ValsP K ρ φ) → body.frameFree = true →
    meanV K ρ (fun l => φ (π l)) fvR.2 (.clo cs (.fix self hs ds c dec body) rd) = fvR.1 →
    fvR.1 ∈ₛ[K.dm.read] fvR.2.m → fvR.2.m = piTC K ρ (fun l => φ (π l)) cs rd hs ds c →
    Strict.SGood K.dm K.Γ φ (callPre c args s) → SState.RInv (fun _ => False) (callPre c args s) →
    LendWF (callPre c args s) →
    (∀ l (y : Site), y ∈ (callPre c args s).lent l → y.pos ∈ (callPre c args s).positions) →
    (∀ a ∈ args, ∀ l, a.2.label = some l → (callPre c args s).Live l) → (argLabels args).Nodup →
    DomMembers K.dm.read (psC K ρ φ cs rd ds) (args.map (·.1)) →
    (∀ (i : Nat) (a : Res) (d : PiDom), args[i]? = some a → (psC K ρ φ cs rd ds)[i]? = some d →
      (a.2.label.isSome = d.isRef)) →
    BorrowArgsTyped K.dm.read fvR args s → ArgsHeldC K ρ φ cs rd ds c args (callPre c args s) →
    InPlaceAgree φ (runCallRef K ρ φ fvR cs (.fix self hs ds c dec body) rd args s) (callOf K.dm.read fvR args s)

/-- **A member function's call at member arguments succeeds** (MODEL; read true: `ApplyMem.callOfL_mem`, `_ref`;
`CallOfOkG` is its case at a global's meaning, where acceptance gives the membership): at a typed call through a place
the membership is the head read's (`headMem_of_read`), the arguments' from their typed checks. -/
def CallOfOkVG (K : RunCtx) : Prop :=
  ∀ (fvR : Res) (l : Nat) (ps : List PiDom) (out : PiCod) (args : List Res) (s : SState),
    fvR.2.m = piTyAt K.dm.read l ps out → fvR.1 ∈ₛ[K.dm.read] fvR.2.m → DomMembers K.dm.read ps (args.map (·.1)) →
    BorrowArgsTyped K.dm.read fvR args s →
    (callOf K.dm.read fvR args s).isSome

/-- `refCall` succeeds exactly where the strict test passes and `callOf` succeeds. -/
theorem callOf_isSome_of_refCall {K : RunCtx} {fvR : Res} {args : List Res} {s : SState}
    (h : (refCall K fvR args s).isSome) : (callOf K.dm.read fvR args s).isSome := by
  unfold refCall at h
  split at h
  · exact h
  · cases h

/-- **The body's run in place succeeds where the call in place does, with captures** (`body_isSome_of_runCallRef`'s
twin; PROVED). -/
theorem body_isSome_of_runCallRefC (K : RunCtx) (ρ : Assignment) (φ : Future) (fres : Res) (cs : List Value)
    (rd : List (DeclInfo × Value)) (self : Hint) (hs : List Hint) (ds : List Term) (c : Term) (dec : Option Nat)
    (body : Term) (args : List Res) (s : SState)
    (h : (runCallRef K ρ φ fres cs (.fix self hs ds c dec body) rd args s).isSome) :
    (runT K ρ φ true ((fbC K ρ φ cs rd ds c).2.1 (args.map (·.1))) body
      (inStartC K ρ φ fres cs rd dec ds c args (callPre c args s))).isSome := by
  have key : ∀ s', (runBodyRef K ρ φ fres cs (.fix self hs ds c dec body) rd args s').isSome →
      (runT K ρ φ true ((fbC K ρ φ cs rd ds c).2.1 (args.map (·.1))) body
        (inStartC K ρ φ fres cs rd dec ds c args s')).isSome := by
    intro s' h'
    unfold runBodyRef at h'
    simp only at h'
    split at h'
    · rename_i r R s₁ heq
      have e : runT K ρ φ true ((fbC K ρ φ cs rd ds c).2.1 (args.map (·.1))) body
          (inStartC K ρ φ fres cs rd dec ds c args s') = some ((r, R), s₁) := heq
      rw [e]; rfl
    · simp at h'
  cases c with
  | ref U =>
    apply key
    have e : callPre (.ref U) args s = (s.freshLoan.2).setLent s.freshLoan.1
        (((args.filterMap (·.2.label)).flatMap s.lent).map fun x : Site => { x with fill := true }) := rfl
    rw [e]
    unfold runCallRef at h
    simp only at h
    cases hb : runBodyRef K ρ φ fres cs (.fix self hs ds (.ref U) dec body) rd args
      ((s.freshLoan.2).setLent s.freshLoan.1
        (((args.filterMap (·.2.label)).flatMap s.lent).map fun x : Site => { x with fill := true })) with
    | none => rw [hb] at h; simp at h
    | some p => rfl
  | _ => exact key s h

/-- **(iii) The reference's success at a local closure's body run in place** (PROVED from C1's conclusion at the call
and the reference's call's success): the reference's call through the place succeeds (`refCall`; at an UNCHECKED call
it is the call's own entry condition, carried by `stepCallPlace_unerased`'s `hok'`; at a CHECKED one, `CallOfOkVG` from
the head's membership, `headMem_of_read`); C1 (`CallInPlaceCloG`, at the call point's data) makes the call in place
succeed with it; so the body's run in place does, from the pushed frame with the captures (`inStartC`): the unchecked
entry condition of the induction hypothesis at the body. No `GlobalsOk`: the head's meaning and membership are the call
point's (`CallPtV.head`, `.headMem`). -/
theorem bodyOk_of_refCall {K : RunCtx} {φ : Future} (ρ : Assignment) (fvR : Res) (cs : List Value)
    (rd : List (DeclInfo × Value)) (self : Hint) (hs : List Hint) (ds : List Term) (c : Term) (dec : Option Nat)
    (body : Term) (asR : List Res) (sc : SState)
    (hIP : InPlaceAgree φ (runCallRef K ρ φ fvR cs (.fix self hs ds c dec body) rd asR sc) (callOf K.dm.read fvR asR sc))
    (hok : (refCall K fvR asR sc).isSome) :
    (runT K ρ φ true ((fbC K ρ φ cs rd ds c).2.1 (asR.map (·.1))) body
      (inStartC K ρ φ fvR cs rd dec ds c asR (callPre c asR sc))).isSome := by
  have hco := callOf_isSome_of_refCall hok
  apply body_isSome_of_runCallRefC
  cases hx : runCallRef K ρ φ fvR cs (.fix self hs ds c dec body) rd asR sc with
  | some _ => rfl
  | none =>
    rw [hx] at hIP
    cases hy : callOf K.dm.read fvR asR sc with
    | none => rw [hy] at hco; cases hco
    | some p => rw [hy] at hIP; exact (hIP : False).elim

end Ochr.Meaning.Steps.Form.Master
