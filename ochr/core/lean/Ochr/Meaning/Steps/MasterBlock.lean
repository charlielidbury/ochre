import Ochr.Meaning.Steps.MasterCall

/-!
# The step for a non-tail match that is its block's call (lead105, 2026-12-16)

A match NOT in tail position, on a type with several constructors (or on a number), is on both sides THE CALL OF ITS
BLOCK (D183, D187, D188): the checker's `blockCall`/`closeBlock` (the captures `blockCaptures`, the arguments evaluated as
`evalCall` evaluates them, the local function `anon` whose body is `Ochr.blockBody` of the match, `callFn` with
`blockRun` set) and the reference's `SM.blockCall` (`Run.lean`). This file relates the two for the step's first class:
a known constructor (the checker reads a constructor value, or a numeral, at the scrutinee), a run that is NOT
type-checking, a DIRECT scrutinee place (`Place.Direct`: no positional projection, where the checker's captures' order
differs from the reference's table today, lead98's `P81`).

* The reference's unfolding, PROVED: `runT_matchInd_block`, `runT_matchNat_block` (as `runT_callConst` is for a call):
  at `tl = false`, flags `(false, false)`, a non-proof known tag, `runT` of the match is the tag's read followed by
  `refBlock` (the entry's check and access, then `SM.blockCall`); `SM.blockCall_of_args` splits the arguments off.
* The step, DERIVED from two named facts (`BlockCallPtG`, `BlockCallFnG`, both MIXED, both unproved): `stepBlockMatchInd`,
  `stepBlockMatchNat`, a `CoreSimK` at the match under the class's premises (the composition of `stepCallG_unerased`).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-! ## The reference unfolded -/

/-- **The reference's block run of the non-tail match `mt`**, from the state `s` its tag's read leaves (`runT`'s
`.matchInd`/`.matchNat` clause at `tl = false`, a known non-proof tag): [Entry]'s strict check (`EntryAccessOk`), then the
block's call (`SM.blockCall`) from the entry's access (`entryAccess`): the arguments (`blockArg` of each capture, in the
table's order, `blockCapsOf`), the frame, the body (`blockBodyOf`, in tail position, at the match's hint), the pop, [Lend]. -/
noncomputable def refBlock (K : RunCtx) (ρ : Assignment) (φ : Future) (hint : TyS) (mt : Term) : SM Res := fun s => do
  let _ ← optCheck (EntryAccessOk K φ (blockCapsOf K φ s mt) s)
  SM.blockCall K φ (isRefDecl (K.D.declOf (scopeOf s) mt))
    (blockDecls (K.D.placeDecl (scopeOf s)) (blockCapsOf K φ s mt).2)
    (SM.blockArgs (fun qk => runT K ρ φ false (.plain TyM.err) (blockArg qk)) (blockCapsOf K φ s mt).2)
    (runT K ρ φ true hint (blockBodyOf K φ s mt)) (entryAccess K φ (blockCapsOf K φ s mt) s)

/-- **The reference's run of a non-tail match on several constructors at a known constructor** (PROVED): the tag's read,
then `refBlock` from the state it leaves. -/
theorem runT_matchInd_block (K : RunCtx) (ρ : Assignment) (φ : Future) (hint : TyS) (p : Place) (ty : String)
    (arms : List (Hint × Term)) (s s₁ : SState) (tg : Sem) (c : Nat)
    (hfl : K.D.flags (scopeOf s) (.matchInd p ty arms) = (false, false)) (hone : oneCtor K.Γ ty = false)
    (htag : SM.guarded (TagOk K φ p) (tagOf K φ p indTag) s = some (tg, s₁))
    (hpf : tg.isProof = false) (hc : tg.asNat = some c) :
    runT K ρ φ false hint (.matchInd p ty arms) s = refBlock K ρ φ hint (.matchInd p ty arms) s₁ := by
  rw [runT]
  simp only [hfl, SM.erasedIf, SM.stmtIf, Bool.false_eq_true, if_false, htag, hone, hpf, hc, and_self, if_true,
    Option.bind_eq_bind, Option.bind_some]
  rfl

/-- **The reference's run of a non-tail match on a number at a known numeral** (PROVED): the tag's read, then `refBlock`
from the state it leaves. -/
theorem runT_matchNat_block (K : RunCtx) (ρ : Assignment) (φ : Future) (hint : TyS) (p : Place) (z u : Term)
    (s s₁ : SState) (tg : Sem) (c : Nat)
    (hfl : K.D.flags (scopeOf s) (.matchNat p z u) = (false, false))
    (htag : SM.guarded (TagOk K φ p) (tagOf K φ p natTag) s = some (tg, s₁)) (hc : tg.asNat = some c) :
    runT K ρ φ false hint (.matchNat p z u) s = refBlock K ρ φ hint (.matchNat p z u) s₁ := by
  rw [runT]
  simp only [hfl, SM.erasedIf, SM.stmtIf, Bool.false_eq_true, if_false, htag, hc, if_true,
    Option.bind_eq_bind, Option.bind_some]
  rfl

/-- `SM.blockCall` after its arguments' run (PROVED): the call with the arguments' results handed in (`pure`), from the
state their run leaves. -/
theorem SM.blockCall_of_args (K : RunCtx) (φ : Future) (isRef : Bool) (ds : List DeclInfo) (argsRun : SM (List Res))
    (bodyRun : SM Res) (s s' : SState) (as : List Res) (h : argsRun s = some (as, s')) :
    SM.blockCall K φ isRef ds argsRun bodyRun s = SM.blockCall K φ isRef ds (pure as) bodyRun s' := by
  simp only [SM.blockCall, h]
  rfl

/-! ## The class -/

/-- **The step's terms**: a match on several constructors (`oneCtor` false: D93's one-constructor match has no block) or on
a number, at the place `p`, with the reader of its tag (`indTag`, `natTag`). -/
inductive BlockMatch (Γ : List IndDecl) : Term → Place → (Sem → TyS → Sem) → Prop where
  | ind (p : Place) (ty : String) (arms : List (Hint × Term)) : oneCtor Γ ty = false →
      BlockMatch Γ (.matchInd p ty arms) p indTag
  | nat (p : Place) (z u : Term) : BlockMatch Γ (.matchNat p z u) p natTag

/-- **The checker's known path** (CHECKER, the class's premise on the entry state): at every state with the entry's kernel
the scrutinee's content (`matchContent`) is a constructor value (`.ind`), the match not by type (`byTypeMatch` false: a
match on a proof is `evalMatchByType`'s, no block), or a numeral (`.zero`, `.succ`). On an unknown scrutinee the untyped
checker closes the block off (a constructor) or is stuck (a number): another class. -/
def BlockKnown (st : MState) : Term → Prop
  | .matchInd p ty arms =>
      (∀ st₀, Kern st st₀ → ∀ b st₁ r, Runs (Ochr.byTypeMatch ty arms) st₀ b r st₁ → r = false) ∧
      ∀ st₀, Kern st st₀ → ∀ b w st₁, Runs (Ochr.matchContent p) st₀ b w st₁ → ∃ t c x y z, w = Value.ind t c x y z
  | .matchNat p _ _ =>
      ∀ st₀, Kern st st₀ → ∀ b w st₁, Runs (Ochr.matchContent p) st₀ b w st₁ → w = .zero ∨ ∃ x, w = .succ x
  | _ => False

/-- **The class of entry states** (`CoreSimK`'s `P`): a frame, not in tail position (in tail position a match runs its arm
in place: no block), the checker's known path, and the table not reading the match as a proof (an erased match is `⋆`,
another step's). -/
def BlockClass (K : RunCtx) (mt : Term) (st : MState) : Prop :=
  0 < st.env.size ∧ st.curTail = false ∧ BlockKnown st mt ∧
    (K.D.declOf (DecideScope.topReadings st) mt).isProof = false

/-- **The reference's run of a block match at a known non-proof tag** (PROVED, from the two unfoldings). -/
theorem runT_block_of {K : RunCtx} {ρ : Assignment} {φ : Future} {hint : TyS} {mt : Term} {p : Place}
    {tag : Sem → TyS → Sem} {s s₁ : SState} {tg : Sem} {c : Nat} (hbm : BlockMatch K.Γ mt p tag)
    (hfl : K.D.flags (scopeOf s) mt = (false, false))
    (htag : SM.guarded (TagOk K φ p) (tagOf K φ p tag) s = some (tg, s₁)) (hpf : tg.isProof = false)
    (hc : tg.asNat = some c) : runT K ρ φ false hint mt s = refBlock K ρ φ hint mt s₁ := by
  cases hbm with
  | ind p ty arms hone => exact runT_matchInd_block K ρ φ hint p ty arms s s₁ tg c hfl hone htag hpf hc
  | nat p z u => exact runT_matchNat_block K ρ φ hint p z u s s₁ tg c hfl htag hc

/-! ## The call point -/

/-- **Related block call points** (as `CallPt`, D115): the checker's top frame ends with the block's function `f` and its
arguments `ws` as its last temporaries (`closeBlock`'s `evalCall` of `.val anon`, before `callFn`), `f` the closure of no
captures whose body is the reference's `blockBodyOf` at the state `s₁` the tag's read left, and whose recorded readings
are the reference's parameters' (`blockDecls`); the reference has the arguments' results `as` (`SM.blockArgs` from
`entryAccess`), in its state `sc`. The two states meet `Pre`/`Rel`, the reference's is good, and each argument's value
means the reference's result, carries its label (renamed), and its type agrees. -/
structure BlockCallPt (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (stc : MState) (sc : SState)
    (s₁ : SState) (mt : Term) (f : Value) (ws : Array Value) (tys : Array (Option Value)) (as : List Res) : Prop where
  temps : ∃ fr base, stc.env.back? = some fr ∧ fr.temps = base ++ #[f] ++ ws
  head : ∃ hs ds cod rd, f = .clo [] (.fix ⟨"_"⟩ hs ds cod none (blockBodyOf K φ s₁ mt)) rd ∧
    rd.map (·.1) = blockDecls (K.D.placeDecl (scopeOf s₁)) (blockCapsOf K φ s₁ mt).2
  pre : Pre K ρ stc
  rel : Rel K ρ φ π stc sc
  good : Strict.SGood K.dm K.Γ φ sc
  len : as.length = ws.size ∧ tys.size = ws.size
  mean : ∀ (i : Nat) (w : Value) (r : Res), ws[i]? = some w → as[i]? = some r → meanV K ρ (fun l => φ (π l)) r.2 w = r.1
  label : ∀ (i : Nat) (w : Value) (r : Res), ws[i]? = some w → as[i]? = some r → r.2.label = (Value.heldLabel w).map π
  ty : ∀ (i : Nat) (r : Res) (T : Value), as[i]? = some r → tys[i]? = some (some T) → StrAgree K ρ T r.2

/-! ## The block's function: its body from the captures (part of `BlockCallPt.head`) -/

/-- (lead105; the handoff's seventh) **The checker's split selects the arms the reference's does** (CHECKER; unproved).
`closeBlock`'s body is `Ochr.blockBody split capsL mt` with `split` from `blockCaptures` and `capsL` its captures in
`blockCapOrder`; the reference's is `blockBodyOf`, at the split `blockSplitOf` derives from the captures. The two
bodies are one text exactly when, besides the captures, the two splits select the same arms (`blockSel`, which reads a
split only at the scrutinees of the block's matches).

ATTACK (lead105). It is false if `blockCaptures` splits a capture that `blockSplitOf` does not, or the reverse. At
`KnownBlocks.TrK` (`let t = TB(5); let r = match t { TA => &a, TB(m) => &a, TC => &a }`) the arm `TB(m)` binds a field of
`t`, a value of the THREE-constructor `Tri`; were that field recorded as moved (`jdMoves`) the checker would split `t` by
its constructor and select `TB`'s arm, while `blockSplitOf` splits only by a one-constructor declaration (`some 0`) and
keeps the match whole: the bodies would differ and the reference would run the whole match on the block's parameter. It
does not: the field is read, not moved (`Nat` is a copy and `m` is unused), the block captures `t` whole (K1(g'): the
block's own scrutinee is never split), and a split is recorded only for a place part of which an arm moves out, which
`blockCaptures` restricts to one-constructor types, the same grain as `blockSplitOf` (`BlockCaps.lean`). -/
def BlockSplitSelectsG : Prop :=
  ∀ (fuel : Nat) (mt : Term) (moved : List Place) (st st' : MState) (b : Nat) (caps : Array (Place × Nat))
    (spl : List (Place × Option Nat)) (mv : List Place),
    Runs (Ochr.blockCaptures fuel mt moved) st b (caps, spl, mv) st' →
    Ochr.blockSel spl mt = Ochr.blockSel (blockSplitOf (Ochr.blockCapOrder caps).toList) mt

/-- **The checker's block body is the reference's** (PROVED from `BlockSplitSelectsG` at the run): where the checker's
ordered captures are the reference's table's at the state `s₁` (`BlockCallPtG`'s first obligation, the captures' order:
FALSE at a positional projection, `P81`, true for a direct place on the whole suite, lead98), `closeBlock`'s body is
`blockBodyOf`, the text `BlockCallPt.head` names. -/
theorem blockBody_eq_blockBodyOf (hS : BlockSplitSelectsG) {K : RunCtx} {φ : Future} {s₁ : SState} {fuel : Nat}
    {mt : Term} {moved : List Place} {st st' : MState} {b : Nat} {caps : Array (Place × Nat)}
    {spl : List (Place × Option Nat)} {mv : List Place}
    (hr : Runs (Ochr.blockCaptures fuel mt moved) st b (caps, spl, mv) st')
    (hcaps : (Ochr.blockCapOrder caps).toList = (blockCapsOf K φ s₁ mt).2) :
    Ochr.blockBody spl (Ochr.blockCapOrder caps).toList mt = blockBodyOf K φ s₁ mt := by
  simp only [Ochr.blockBody, blockBodyOf, hS fuel mt moved st st' b caps spl mv hr, hcaps]

/-! ## The two phases (the step's named facts) -/

/-- **Up to the block's call point** (MIXED; lead105; unproved). From an `evalCore` state of the step's class (`BlockClass`)
at a block match on a direct place, in a run that is NOT type-checking, a successful run of the match reaches the block's
call point `stc` (`evalMatchInd`/`evalMatch` → `blockCall` → `closeBlock fuel' mt [] none (unchecked := some (w, hint))`:
`staticJoin`, `blockCaptures`, `blockCapOrder`, [Entry] `entryAccess`, the body `Ochr.blockBody split capsL mt`, the
function `anon`, then `evalCall`'s head and arguments held as temporaries) and then runs `callFn` of `anon` at a smaller
fuel, untyped, with `blockRun := some (w, hint)` (the match's own hint, D188) and no `blockHint`, ending in a state with
`st'`'s kernel and mode; and the reference, from any related good state, reads a known non-proof tag (`tagOf`), passes
[Entry]'s strict check (`EntryAccessOk`) and runs the block's arguments from `entryAccess` (`SM.blockArgs`), reaching a
call point related to `stc` (`BlockCallPt`) under an extension, with the goal's meaning kept and the waiting temporaries'
clause to the call point (`TempsMean`, as `CallHeadArgsG`'s). From a clean start the call point is clean (`CallPtClean`).

What its proof consumes (the handoff's obligations): the inversion of `blockCall`/`closeBlock`/`evalCall` up to `callFn`
(checker alone); the tag's read against `matchContent` (the relation at `p`); THE CAPTURES' ORDER AND THE BODY
(`BlockCapsOrderG` and `BlockSplitSelectsG` below, through `blockCallPt_head_of`); THE ENTRY (the checker's
`entryAccess` and `blockCaptures`' re-rooting against `EntryAccessOk`/`entryAccess`); the arguments' runs (the induction
hypothesis at each `&q`/`q`, whose run reads no hint, against `runT false (.plain TyM.err) (blockArg qk)`).

ATTACK (lead105). It is false if the checker reaches a call point the reference does not, or a different one. (a) The
arguments' ORDER: at `KnownBlocks.TrK` (`let a = 0; let t = TB(5); let r = match t { TA => &a, TB(m) => &a, TC => &a }`)
the block takes `a` by `&` and `t`; were the checker's order (`blockCapOrder`: frame position, then length, then path)
`a, t` and the table's `t, a`, `mean` would compare `&a`'s value with `t`'s meaning and fail. It does not: for a direct
scrutinee both order by the same key (measured on the whole suite, lead98; the one difference is a positional projection
`q.i`, `P81`, outside the class by `p.Direct`). (b) THE ENTRY: at `KnownBlocks.BrK` (`let r = match k { Z => &a, S _ => &b
}`) [Entry] takes `&a`, `&b` and `k`; were `EntryAccessOk` stricter than the checker's `entryAccess` (a place the checker
accesses but the reference refuses: moved, or lent incompatibly), the reference would fail where the checker succeeds
(`BrK` is accepted, and `BrURun` computes `BrU(0) = 1` through the block). It does not: both are [Access] at each capture's
mode on corresponding places (D90), the reference's check its strict end (ruling (A)); `EkK`, where an arm writes `*x`
while another clones `c`, is REJECTED by the checker (`no such place *x`), so never reaches the step. (c) THE TAG: a
checker `.ind` content at `p` with a reference proof tag would send the reference down `evalMatchByType`'s branch; the
class's `byTypeMatch` false is the checker's reading of the same declaration (`Rel` at `p`). -/
def BlockCallPtG (K : RunCtx) (φ : Future) : Prop :=
  ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (mt : Term) (p : Place) (tag : Sem → TyS → Sem)
    (st st' : MState) (hint given : Option Value) (v : Value) (T? : Option Value) (s : SState) (π : Nat → Nat) (bh : Nat),
    BlockMatch K.Γ mt p tag → p.Direct → BlockClass K mt st →
    UcEntry { K with Δ := Δ } false st → ModeR st → st.tailNext = false → st.tailDecl = none →
    (st.curDecl = some (K.D.declOf (DecideScope.topReadings st) mt) ∧ ReadsAt st mt) →
    Pre { K with Δ := Δ } ρ st → RecTie { K with Δ := Δ } ρ st → Rel { K with Δ := Δ } ρ φ π st s →
    Strict.SGood K.dm K.Γ φ s → mt.valsOk (Strict.ValsE { K with Δ := Δ } ρ φ) → mt.absBelow st.absTy.size →
    mt.EmbTyped { K with Δ := Δ } ρ st → mt.CurHeadOnly { K with Δ := Δ } → HintBelow hint st.absTy.size → EvalClean K.Γ st mt hint →
    mt.hasHolePrim = false → K.D.flags (scopeOf s) mt = (false, false) → DecTab K.D st' →
    OptTyClean st.absTy.size given →
    Runs (Ochr.evalCore n false mt hint given) st bh (v, T?) st' →
    ∃ (m : Nat) (stc st₁ : MState) (fT : Option Value) (f : Value) (ws : Array Value) (tys : Array (Option Value))
      (cls rec : Option Nat) (res : DeclInfo) (fills : Array Bool) (want defer w : Bool) (resTy : Option Value)
      (bh' : Nat),
      m + 1 < n ∧ Kept st stc ∧ stc.tailNext = false ∧
      Runs (Ochr.callFn m false fT ws.size tys false cls rec res fills want defer resTy (some (w, hint)) none)
        stc bh' (v, T?) st₁ ∧
      Kern st₁ st' ∧ ModeEq st₁ st' ∧ CallPtClean stc tys ∧
      ∃ (ρc : Assignment) (Δc : Nat → TyS) (πc : Nat → Nat) (tg : Sem) (s₁ : SState) (c : Nat) (asR : List Res)
        (sc : SState),
        Ext { K with Δ := Δ } ρ π st stc ρc Δc πc ∧
        hintM { K with Δ := Δc } ρc stc.goal = hintM { K with Δ := Δ } ρ st.goal ∧
        SM.guarded (TagOk { K with Δ := Δ } φ p) (tagOf { K with Δ := Δ } φ p tag) s = some (tg, s₁) ∧
        tg.isProof = false ∧ tg.asNat = some c ∧
        EntryAccessOk { K with Δ := Δ } φ (blockCapsOf { K with Δ := Δ } φ s₁ mt) s₁ ∧
        SM.blockArgs (fun qk => runT { K with Δ := Δ } ρ φ false (.plain TyM.err) (blockArg qk))
          (blockCapsOf { K with Δ := Δ } φ s₁ mt).2
          (entryAccess { K with Δ := Δ } φ (blockCapsOf { K with Δ := Δ } φ s₁ mt) s₁) = some (asR, sc) ∧
        BlockCallPt { K with Δ := Δc } ρc φ πc stc sc s₁ mt f ws tys asR ∧
        TempsMean { K with Δ := Δ } ρ φ π st stc ρc Δc πc

/-- **The reference's block call after its arguments** (`SM.blockCall` with the arguments' results handed in): the frame,
the body (`blockBodyOf` at the state `s₁` the tag's read left, in tail position, at `hint`), the pop, [Lend]. -/
noncomputable def refBlockCall (K : RunCtx) (ρ : Assignment) (φ : Future) (hint : TyS) (mt : Term) (s₁ : SState)
    (as : List Res) : SM Res :=
  SM.blockCall K φ (isRefDecl (K.D.declOf (scopeOf s₁) mt)) (blockDecls (K.D.placeDecl (scopeOf s₁)) (blockCapsOf K φ s₁ mt).2)
    (pure as) (runT K ρ φ true hint (blockBodyOf K φ s₁ mt))

/-- `refBlock` past [Entry]'s check and the arguments (PROVED). -/
theorem refBlock_eq_call {K : RunCtx} {ρ : Assignment} {φ : Future} {hint : TyS} {mt : Term} {s₁ sc : SState}
    {as : List Res} (he : EntryAccessOk K φ (blockCapsOf K φ s₁ mt) s₁)
    (ha : SM.blockArgs (fun qk => runT K ρ φ false (.plain TyM.err) (blockArg qk)) (blockCapsOf K φ s₁ mt).2
      (entryAccess K φ (blockCapsOf K φ s₁ mt) s₁) = some (as, sc)) :
    refBlock K ρ φ hint mt s₁ = refBlockCall K ρ φ hint mt s₁ as sc := by
  simp only [refBlock, optCheck, he, if_true, Option.bind_eq_bind, Option.bind_some]
  exact SM.blockCall_of_args _ _ _ _ _ _ _ _ _ ha

/-- **The block's call itself** (MIXED; lead105; unproved). From related block call points (`BlockCallPt`), the
checker's untyped `callFn` of the block's function (`blockRun := some (w, hint)`: `runBodyCore` pushes the frame,
`takeCallTemps` binds the arguments, the body `eval`s at `hint` in tail position, `popBody` pops) is simulated by the
reference's block call after its arguments (`refBlockCall`), whose body runs at the MATCH's context `Δ₀`, `ρ₀` (the
reference runs the block inside the match's own run), which the call point's extends (`Ext` from the match's entry
`st₀`): `OutG`'s content at the call point, with the goal's meaning kept and the waiting temporaries below the exit's
profile (as `CallFnG`'s), and `Kept`. Its induction hypothesis is at the fuel `callFn` runs at plus one (the body runs
two levels down). For an untyped run the reference's call succeeds (`hok`).

What its proof consumes (the handoff's obligations): the induction hypothesis at the body (`EvalAt` with `uc` set, at the
frame's start state), the body's run under the call point's assignment against the match's (`AssignCongr`'s
`runT_congrA`, the unknowns of `hint` and of the body below `st₀`'s, `HintBelow` and `absBelow`), THE CALL POINT'S
TEMPORARIES (`takeCallTemps` removes the arguments as the frame binds them; the reference has no temporaries for them),
THE FRAME (`pushBlockFrame` against `pushSelf`/`pushBind`: the own-name slot `()`, each parameter at its reading),
THE POP (`popBody`: the result held, `dropTopBind` per binding, `popFrameRaw`, against `popBlockFrame`: the drops, the
labels ended `≥ start` or held in the frame but `keep`; the block frame's temporaries are EMPTY at the pop, measured at
every one of 238 accepted rows and a consequence of the machine lane's proved `keepsTemps_eval`: the frame is pushed
with none and an evaluation keeps each frame's count), [LEND] (`callFn`'s reserved label and `lent` marks against
`lendSites` read before the push, applied after the pop). Hint independence (the handoff's eighth) does NOT arise in
this class: with `blockRun` set, `runBodyCore` hands the body the match's hint itself, as the reference does.

ATTACK (lead105). It is false if the checker's call and the reference's differ in what is live after the pop. (a) THE
RESULT'S LABEL: at `KnownBlocks.BrK` (`let r = match k { Z => &a, S _ => &b }; *r := 1; a`, accepted; `BrURun` computes
`1`) the block returns a borrow made in its frame of the place its `&`-parameter points to; were the result's label ended
at the pop (an end `≥ start` not spared as `keep`), the reference's `*r := 1` would read an ended label while the checker
writes through `r`. It does not: the match's declared reading is `&Nat`, so `isRefDecl` holds and `blockKeep` spares the
live result label, as `callFn`'s [Lend] renames and keeps it. (b) [LEND]'s sites: at `KnownBlocks.ArLiveK` (`let r =
Keep(match k { Z => &a, S _ => &b }); let c = clone(a); clone(*r)`) the checker REJECTS (`no such place *r`): the read of
`a` ends `r`'s loan because [Lend] made `r`'s label a fill of `a`'s and `b`'s sites; a reference that lent nothing would
still accept, but the fact is only about runs the checker accepts. The accepted twin `ArK` (`Pass(match …)`) nests the
block's call inside a call's argument: the caller's temporaries hold `Pass`'s head below the block's arguments, and
`TempsMeanBelow (profM st₁)` speaks only of positions below the exit's profile, which `takeCallTemps` leaves. (c) A
RESULT BORROWING A BY-MOVE PARAMETER (the reference would end its label at the pop and return it unlabelled) is the
checker's D87 refusal at `closeBlock`'s [Join] check (`… is dropped at the end of this one, while the arm's result
borrows it`) in the typed run of the same definition: no accepted program reaches it untyped. (d) The recursion inside
the block: `KnownBlocks.RecGoodK` calls `RecGoodK` in an arm of the block; the call's [Rec] check runs inside the block's body,
at the [Rec] stack's tie the call point carries (`RecTie`), and `RecGoodKRun` computes `0`; `RecBadK` is rejected. -/
def BlockCallFnG (K : RunCtx) (φ : Future) : Prop :=
  ∀ n, IH K φ (n + 1) → ∀ (Δ₀ : Nat → TyS) (ρ₀ : Assignment) (π₀ : Nat → Nat) (st₀ : MState)
    (Δ : Nat → TyS) (ρ : Assignment) (π : Nat → Nat) (mt : Term) (s₁ : SState) (hint : Option Value)
    (fT : Option Value) (f : Value) (ws : Array Value) (tys : Array (Option Value)) (cls rec : Option Nat) (res : DeclInfo)
    (fills : Array Bool) (want defer w : Bool) (resTy : Option Value) (stc st₁ : MState) (sc : SState) (asR : List Res)
    (v : Value) (T? : Option Value) (bh : Nat),
    UcEntry { K with Δ := Δ } false stc → RecTie { K with Δ := Δ } ρ stc → CallPtClean stc tys → ModeR stc →
    stc.tailNext = false → 0 < stc.env.size →
    BlockCallPt { K with Δ := Δ } ρ φ π stc sc s₁ mt f ws tys asR →
    Ext { K with Δ := Δ₀ } ρ₀ π₀ st₀ stc ρ Δ π → HintBelow hint st₀.absTy.size → mt.absBelow st₀.absTy.size →
    (refBlockCall { K with Δ := Δ₀ } ρ₀ φ (hintM { K with Δ := Δ₀ } ρ₀ hint) mt s₁ asR sc).isSome →
    DecTab K.D st₁ →
    Runs (Ochr.callFn n false fT ws.size tys false cls rec res fills want defer resTy (some (w, hint)) none)
      stc bh (v, T?) st₁ →
    (∃ (ρ' : Assignment) (Δ' : Nat → TyS) (π' : Nat → Nat) (r : Res) (s' : SState),
      Ext { K with Δ := Δ } ρ π stc st₁ ρ' Δ' π' ∧
      refBlockCall { K with Δ := Δ₀ } ρ₀ φ (hintM { K with Δ := Δ₀ } ρ₀ hint) mt s₁ asR sc = some (r, s') ∧
      meanV { K with Δ := Δ' } ρ' (fun l => φ (π' l)) r.2 v = r.1 ∧
      (∀ T, T? = some T → AgreeOwed K v → StrAgree { K with Δ := Δ' } ρ' T r.2) ∧
      r.2.label = (Value.heldLabel v).map π' ∧
      Pre { K with Δ := Δ' } ρ' (st₁.withTempT v T?) ∧ Rel { K with Δ := Δ' } ρ' φ π' (st₁.withTempT v T?) s' ∧
      hintM { K with Δ := Δ' } ρ' st₁.goal = hintM { K with Δ := Δ } ρ stc.goal ∧
      TempsMeanBelow (profM st₁) { K with Δ := Δ } ρ φ π stc st₁ ρ' Δ' π') ∧
    Kept stc st₁ ∧ v.KindOf T?

/-! ## The step, DERIVED from the two phases -/

/-- **The step for a non-tail block match** (lead105): `CoreSimK` at a match on several constructors or on a number, on a
direct place, at the class `BlockClass` (a frame, not in tail position, the checker's known path, not a proof), in a run
that is not type-checking. DERIVED (no `sorry`) from `BlockCallPtG` and `BlockCallFnG` (both MIXED, unproved): the
reference unfolded (`runT_block_of`, `refBlock_eq_call`), the call point, the call, `Kern` and `Kept` chained, the
waiting temporaries' clause through the call point (`TempsMean.trans_below`, as `stepCallG_unerased`). -/
theorem stepBlockMatch {K : RunCtx} {φ : Future} (hH : BlockCallPtG K φ) (hF : BlockCallFnG K φ) :
    ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (mt : Term) (p : Place) (tag : Sem → TyS → Sem),
      BlockMatch K.Γ mt p tag → p.Direct →
      CoreSimK { K with Δ := Δ } ρ φ n mt (BlockClass K mt) (fun typed => typed = false) := by
  intro n ih Δ ρ mt p tag hbm hdir st st' typed hint v T? s π hue hP hTY hm _ htn htd hcd hp hrt hr hS hv hab het hcho hhb hec
    hnh hfl hok hD given hgc bh h
  subst hTY
  obtain ⟨m, stc, st₁, fT, f, ws, tys, cls, rec, res, fills, want, defer, w, resTy, bh', hlt, hkc, htnc, hrun, hk₁, hm₁,
      hcpc, ρc, Δc, πc, tg, s₁, c, asR, sc, hext, hgc', htag, htp, htc, hentry, hargs, hpt, htmH⟩ :=
    hH n ih Δ ρ mt p tag st st' hint given v T? s π bh hbm hdir hP hue hm htn htd hcd hp hrt hr hS hv hab het hcho hhb hec hnh
      hfl hD hgc h
  have hrunT : runT { K with Δ := Δ } ρ φ st.curTail (hintM { K with Δ := Δ } ρ hint) mt s =
      refBlockCall { K with Δ := Δ } ρ φ (hintM { K with Δ := Δ } ρ hint) mt s₁ asR sc := by
    rw [hP.2.1, runT_block_of (K := { K with Δ := Δ }) hbm hfl htag htp htc]
    exact refBlock_eq_call hentry hargs
  have hD₁ : DecTab K.D st₁ := DecTab.of_kern hk₁.symm hD
  have hsz : 0 < stc.env.size := by rw [hkc.size]; exact hP.1
  have hue' : UcEntry { K with Δ := Δc } false stc := by
    revert hue; simp only [UcEntry]; split
    · exact id
    · exact fun ⟨h₁, h₂⟩ => ⟨h₁, by rw [hkc.size]; exact h₂⟩
  obtain ⟨⟨ρ', Δ', π', r, s', hext', hx, hm', ha, hl, hp', hr', hg', htmF⟩, hkept, hkind⟩ :=
    hF m (ih.mono (by omega)) Δ ρ π st Δc ρc πc mt s₁ hint fT f ws tys cls rec res fills want defer w resTy stc st₁ sc
      asR v T? bh' hue' (hrt.move hkc.stack hext.abs fun σ hσ => (hext.agree σ hσ).1) hcpc (hm.of_modeEq hkc.mode) htnc
      hsz hpt hext hhb hab (by rw [← hrunT]; exact hok rfl) hD₁ hrun
  have hO : OutG { K with Δ := Δ } ρ φ π st st₁ s
      (runT { K with Δ := Δ } ρ φ st.curTail (hintM { K with Δ := Δ } ρ hint) mt) v T? :=
    ⟨ρ', Δ', π', r, s', hext.trans hext', by rw [hrunT]; exact hx, hm', ha, hl, hp', hr', hg'.trans hgc',
      TempsMean.trans_below (fun f => by
          rw [profM_of_eraseEq hk₁.env]
          exact profM_le_of_evalCore (refsLF_of_clean hec.clean) h f)
        htmH htmF⟩
  exact ⟨OutG.of_kern (Kern.rfl' st) hk₁ hO, (hkc.trans hkept).trans (Kept.of_kern hk₁ hm₁), hkind⟩

/-- **The step at a non-tail match on several constructors** (DERIVED from `BlockCallPtG`, `BlockCallFnG`): the handoff's
shape, the class `BlockClass` (a frame, not in tail position, `byTypeMatch` false, a constructor value at `p`, not a
proof), a run that is not type-checking. -/
theorem stepBlockMatchInd {K : RunCtx} {φ : Future} (hH : BlockCallPtG K φ) (hF : BlockCallFnG K φ) :
    ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (p : Place) (ty : String) (arms : List (Hint × Term)),
      p.Direct → oneCtor K.Γ ty = false →
      CoreSimK { K with Δ := Δ } ρ φ n (.matchInd p ty arms) (BlockClass K (.matchInd p ty arms))
        (fun typed => typed = false) :=
  fun n ih Δ ρ p ty arms hdir hone => stepBlockMatch hH hF n ih Δ ρ _ p _ (.ind p ty arms hone) hdir

/-- **The step at a non-tail match on a number** (DERIVED from `BlockCallPtG`, `BlockCallFnG`): the class `BlockClass`
(a frame, not in tail position, a numeral at `p`, not a proof), a run that is not type-checking. -/
theorem stepBlockMatchNat {K : RunCtx} {φ : Future} (hH : BlockCallPtG K φ) (hF : BlockCallFnG K φ) :
    ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (p : Place) (z u : Term), p.Direct →
      CoreSimK { K with Δ := Δ } ρ φ n (.matchNat p z u) (BlockClass K (.matchNat p z u)) (fun typed => typed = false) :=
  fun n ih Δ ρ p z u hdir => stepBlockMatch hH hF n ih Δ ρ _ p _ (.nat p z u) hdir

/-! ## What the step does not cover: `BlockCallMeansMatchG`'s other classes (lead105)

`BlockCallMeansMatchG` (merge1, `MergeFacts.lean`) is DELETED: the step above covers its first class, and what it
asked beyond that is the three facts below, each the same `CoreSimK` at a block match on a direct place at its own class.
The match's reading not a proof and not by type throughout (`NotByType`). -/

/-- The match is not by type (`byTypeMatch` false at a match on constructors; every match on a number). -/
def NotByType (st : MState) : Term → Prop
  | .matchInd _ ty arms => ∀ st₀, Kern st st₀ → ∀ b st₁ r, Runs (Ochr.byTypeMatch ty arms) st₀ b r st₁ → r = false
  | .matchNat _ _ _ => True
  | _ => False

/-- (lead105) **The type-checking run of a non-tail block match** (MIXED; unproved). `stepBlockMatch`'s statement at a
run that IS type-checking, known or unknown scrutinee: every arm checked in its own world as the block's body in its
frame (`splitArmsThenClose`, D187), then the same call. What would prove it: the two phases' typed twins, with the
arms' checks shown to leave no effect behind their worlds (`inWorld`/`exitWorld`) and the block's goal the arms' (D188). -/
def BlockMatchTypedG (K : RunCtx) (φ : Future) : Prop :=
  ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (mt : Term) (p : Place) (tag : Sem → TyS → Sem),
    BlockMatch K.Γ mt p tag → p.Direct →
    CoreSimK { K with Δ := Δ } ρ φ n mt
      (fun st => 0 < st.env.size ∧ st.curTail = false ∧ NotByType st mt ∧
        (K.D.declOf (DecideScope.topReadings st) mt).isProof = false)
      (fun typed => typed = true)

/-- (lead105) **An untyped non-tail block match at an unknown scrutinee** (MIXED; unproved). The checker closes the block
off (a constructor: `splitThenClose`, then `closeBlock`'s sealed call) or is stuck (a number: `stuckOn`), where the
reference, whose assignment knows the unknown, runs the block. What would prove it: the closing-off step's meaning of a
sealed value (the sealed text's run under the assignment is the reference's block run: `SealedTypeReadG`'s family). -/
def BlockMatchUnknownG (K : RunCtx) (φ : Future) : Prop :=
  ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (mt : Term) (p : Place) (tag : Sem → TyS → Sem),
    BlockMatch K.Γ mt p tag → p.Direct →
    CoreSimK { K with Δ := Δ } ρ φ n mt
      (fun st => 0 < st.env.size ∧ st.curTail = false ∧ NotByType st mt ∧ ¬ BlockKnown st mt ∧
        (K.D.declOf (DecideScope.topReadings st) mt).isProof = false)
      (fun typed => typed = false)

/-- (lead108) **A type-checking run of a non-tail block match whose declared reading is a PROOF** (an erased block on DATA;
MIXED; unproved; NO CONSUMER YET): the class no step or fact covered (sweep report K01x: `EtaClass.EtaA`, `EtaAU`). Not
`CoreSimK`'s form (that form asks the match's flags `(false, false)`): the erased term's, `EvalAtIf`'s, at a typed run
not in tail position, on data (`NotByType`), with the reference's erased flag. The checker returns the proof token, at
the block's computed type when none is given, the state kept as an erased term's is (`evalAt`'s erased path); the
reference's erased clause at the match (`SM.erasedIf`) runs the block's CALL at the known constructor on the state and,
the result being `•`, returns `•` at `prop True` at the state it started from.
ATTACK, and the gap to read first. The two do NOT run the same thing. The reference runs the call (`SM.blockCall` after
[Entry]'s STRICT check of the captures, `EntryAccessOk` at `blockCapsOf`, the captured arguments, the selected arm as the
block's body) and discards its state. The checker since D188's amendment (`Machine.lean`, `closeBlock`'s `proofBlock`)
never runs the call (class 2): it checks every arm in its world as a lemma's body (`withErasedIf`: erased reads), and its
static join records no move. So the fact holds only if the checker's acceptance (every arm checked with erased reads)
implies the reference's strict entry checks pass at the known constructor. The suspect: a capture whose use in an arm
is an erased read of a place the strict check refuses (lent, or moved out). If the reference's erased clause is meant to
read an erased term without running it (as it does not run a match on a proof of a non-subsingleton, D229), the clause
changes and this fact becomes the arms' checks (`BlockMatchTypedG`'s route with erased reads). -/
def BlockMatchErasedG (K : RunCtx) (φ : Future) : Prop :=
  ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (mt : Term) (p : Place) (tag : Sem → TyS → Sem),
    BlockMatch K.Γ mt p tag → p.Direct →
    ∀ (st st' : MState) (hint : Option Value) (v : Value) (T? : Option Value) (s : SState) (π : Nat → Nat),
      UcEntry { K with Δ := Δ } true st → ModeR st → st.tailNext = false → 0 < st.env.size → NotByType st mt →
      (K.D.flags (scopeOf s) mt).2 = true →
      (st.tailDecl = none ∨ (st.tailDecl = some (K.D.declOf (DecideScope.topReadings st) mt) ∧ ReadsAt st mt)) →
      EntryC { K with Δ := Δ } ρ φ π st s mt (HintBelow hint st.absTy.size → EvalClean K.Γ st mt hint →
      mt.hasHolePrim = false → DecTab K.D st' →
      ∀ (given : Option Value), OptTyClean st.absTy.size given →
      ∀ bh, Runs (Ochr.eval n true mt hint given) st bh (v, T?) st' →
      v = .proof ∧
        OutL { K with Δ := Δ } ρ φ π st st' s (runT { K with Δ := Δ } ρ φ false (hintM { K with Δ := Δ } ρ hint) mt) v T? mt ∧
        Kept st st' ∧ v.KindOf T?)

-- (lead105) `MatchTailSevG`, a match in tail position (no block on either side): DELETED in two halves: the match on
-- several constructors DERIVED by `stepMatchTailSev_val` (lead107), the match on a number by `stepMatchTailNat_val`
-- (lead108; it was `MatchTailNatG` between), both in `Steps/MasterMatchTail.lean` and stronger (no premise on the
-- declared reading).

end Ochr.Meaning.Steps.Form.Master
