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

end Ochr.Meaning.Steps.Form.Master
