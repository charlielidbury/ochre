import Ochr.Meaning.Steps.MasterCall
import Ochr.Meaning.Strict.Call

/-!
# The call point of an UNCHECKED call, read off the reference's success (lead65, RULING-65-T4; docs/31 D359)

At an unchecked call (a call inside a body run in place; the comparison's generic call) neither run checks that the
arguments are members of the callee's domains: the checker's untyped `callFn` compares nothing, and the reference's
data call does not test membership as such. But the reference's data call DECODES each argument at its parameter's code
(`callOfL` → `applyFnL` → `applyTelL`, the same walk as `telCodL`), and a decoded argument is the encoding of its
decoding, which is a member of the type the code was made for (`Lvl.Fits.enc_mem`, unconditional). So where the
reference's call succeeds, its arguments ARE members of the domains: membership is read off the success, not assumed.
The strict test before it (`refCall`: `BorrowArgsTyped`) is the other clause, read off the same success.

* `domMembersFrom_of_telCodL` (PROVED): a telescope walk along `telL` that reaches a codomain decoded every argument,
  so each is a member of its domain at the earlier ones.
* `domMembers_of_callOf` (PROVED): a data call (sort `1` to `3`) of a function whose type is `piTyAt` succeeds only at
  member arguments.
* `bat_of_refCall` (PROVED): `refCall` succeeds only where its strict test `BorrowArgsTyped` passes.
-/

namespace Ochr.Meaning

open Ochr.Meaning.Steps

universe u

section
variable (L : Lvl.{u})

/-- **A walk along `telL` that reaches a codomain decoded every argument at its domain's code**, so each argument is a
member of its domain at the earlier ones (`enc_mem`: an encoding at `codeOf T` is a member of `T`, no fit needed). -/
theorem domMembersFrom_of_telCodL (hL : L.Lawful) {Fit : TyM → Prop} (hF : L.Fits Fit) (out : PiCod) :
    ∀ (ds : List PiDom) (acc : List Sem) (Fin : Type u) (args : List Sem) (bB : Bool × TyM),
      telCodL L (telL L ds acc Fin out).2 args = some bB → DomMembersFrom L ds acc args
  | [], acc, Fin, args, bB, h => by
    rcases out with ⟨isRef, cod⟩
    cases args with
    | nil => exact ⟨rfl, fun i a d ha _ => by simp at ha⟩
    | cons a as => cases isRef <;> simp [telL, telCodL] at h
  | p :: ps, acc, Fin, [], bB, h => by simp [telL, telCodL] at h
  | p :: ps, acc, Fin, a :: as, bB, h => by
    rw [show (telL L (p :: ps) acc Fin out).2 = .param Fin p.isRef _ (L.codeOf (p.dom acc)).2 _ fun a =>
        (telL L ps (acc ++ [L.enc (L.codeOf (p.dom acc)).2 a]) (extFin p.isRef Fin (L.codeOf (p.dom acc)).1) out).2
        from rfl] at h
    erw [telCodL.eq_3] at h
    cases hx : L.dec (L.codeOf (p.dom acc)).2 a with
    | none => rw [hx] at h; cases h
    | some x =>
      rw [hx] at h
      dsimp only at h
      have hex : L.enc (L.codeOf (p.dom acc)).2 x = a := hL.enc_of_dec _ hx
      rw [hex] at h
      have ih := domMembersFrom_of_telCodL hL hF out ps (acc ++ [a]) _ as bB h
      have ha : a ∈ₛ[L.read] p.dom acc := hex ▸ hF.enc_mem (p.dom acc) x
      refine ⟨by simp [ih.1], fun i b d hb hd => ?_⟩
      cases i with
      | zero =>
        simp only [List.getElem?_cons_zero, Option.some.injEq] at hb hd
        subst hb; subst hd
        simpa using ha
      | succ i =>
        simp only [List.getElem?_cons_succ] at hb hd
        have := ih.2 i b d hb hd
        simpa [List.append_assoc] using this

/-- `DomMembersFrom` from the empty prefix is `DomMembers` at the level's reading. -/
theorem domMembers_of_telCodL (R : DataRead) (hR : L.read = R) (hL : L.Lawful) {Fit : TyM → Prop} (hF : L.Fits Fit)
    (ds : List PiDom) (out : PiCod) (args : List Sem) (bB : Bool × TyM)
    (hc : telCodL L (telL L ds [] PUnit out).2 args = some bB) : DomMembers R ds args := by
  have hm := domMembersFrom_of_telCodL L hL hF out ds [] PUnit _ bB hc
  subst hR
  exact ⟨hm.1, fun i a d ha hd => by simpa using hm.2 i a d ha hd⟩

end

/-- **A data call succeeds only at member arguments** (PROVED): the callee's type is the telescope code `piTyAt` at a
data sort `1 ≤ l ≤ 3` (at a higher sort it is the error type, at which no call succeeds), and `callOf` walks it,
decoding each argument (`callOfL_some`, then `domMembersFrom_of_telCodL`). At sort `0` (a proof-valued function) the
call reads no argument, so nothing is concluded there. -/
theorem domMembers_of_callOf (R : DataRead) (l : Nat) (ds : List PiDom) (out : PiCod) (fv : Res) (args : List Res)
    (s s' : SState) (r : Res) (hl : l ≠ 0) (hT : fv.2.m = piTyAt R l ds out)
    (h : callOf R fv args s = some (r, s')) : DomMembers R ds (args.map (·.1)) := by
  rcases fv with ⟨fv, ⟨T, lab⟩⟩
  simp only at hT
  subst hT
  match l, hl with
  | 1, _ =>
    obtain ⟨-, b, B, hc⟩ := Strict.callOfL_some (lvl0 R) h
    exact domMembers_of_telCodL (lvl0 R) R rfl (lvl0_lawful R) (lvl0_fits R) ds out _ (b, B) hc
  | 2, _ =>
    obtain ⟨-, b, B, hc⟩ := Strict.callOfL_some (lvl1 R) h
    exact domMembers_of_telCodL (lvl1 R) R rfl (lvl1_lawful R) (lvl1_fits R) ds out _ (b, B) hc
  | 3, _ =>
    obtain ⟨-, b, B, hc⟩ := Strict.callOfL_some (lvl2 R) h
    exact domMembers_of_telCodL (lvl2 R) R rfl (lvl2_lawful R) (lvl2_fits R) ds out _ (b, B) hc
  | n + 4, _ => simp [callOf, piTyAt, TyM.err] at h

end Ochr.Meaning

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form
open Classical

/-- **`refCall` succeeds only where its strict test passes** (PROVED, by its definition). -/
theorem bat_of_refCall {K : RunCtx} {fv : Res} {as : List Res} {s : SState} (h : (refCall K fv as s).isSome) :
    BorrowArgsTyped K.dm.read fv as s := by
  unfold refCall at h
  by_cases hb : BorrowArgsTyped K.dm.read fv as s
  · exact hb
  · rw [if_neg hb] at h; cases h

/-- `refCall` is `callOf` once its strict test passes. -/
theorem refCall_eq_callOf {K : RunCtx} {fv : Res} {as : List Res} {s : SState}
    (h : BorrowArgsTyped K.dm.read fv as s) : refCall K fv as s = callOf K.dm.read fv as s := by
  unfold refCall; exact if_pos h

end Ochr.Meaning.Steps.Form.Master
