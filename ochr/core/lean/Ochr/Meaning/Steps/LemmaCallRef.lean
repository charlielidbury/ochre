import Ochr.Meaning.Steps.TopLHlinks

/-!
# The reference's run of a CALL OF A LEMMA fails (lead61, 2026-11-30; docs/31 D349; the brief's task 3, item 3)

Before stating the step for a call of a lemma (`ErasedCallG`'s instance), its hypotheses were instantiated at the
acceptance program `def U (n : Nat) : Eq(Nat, n, n) := L(n)` with `def L (n : Nat) : Eq(Nat, n, n) := refl` (the top's
acceptance test, `hlinks_L`). **FINDING (MODEL; PROVED below):** the reference's run of a call whose head is a global
whose recorded type means a PROPOSITION is `none`, at every state. `runT`'s `.call` clause runs the head, the arguments,
and then `callOf R fv as`, which dispatches on the head's type: a function code `.t0 _ (.pi _ t)` (or `.t1`, `.t2`);
a Π-type at sort `Prop` means `TyM.prop (piProp …)` (`piTyAt` at `0`), i.e. `.t0 _ (.prop _)`, which `callOf` does not
match. The erased wrapper (`SM.erasedIf`, the table reads a lemma call as a proof) runs that inner computation and keeps
`•` only where it succeeds, so it fails too. At `L` (`GlobalsOk.ty` and `meanV_tPi_L`: `L`'s type means `prop True` at
every context meeting `DecL`), the reference's run of `L(ā)` is `none` (`runT_callL_none`).

Consequence: `EvalAt` at a typed run of a lemma call (its conclusion asks the reference's run to SUCCEED) cannot hold
at any state related by `Pre`; `ErasedCallG` is unsatisfiable at every call of a lemma, and so is the tail form at a
body ending in one (`U`'s). No accepted program that calls a lemma has a simulation as the model stands. The repair is
the model's (not done: the orchestrator's ruling first): at a head whose type is a proposition, the erased call should
give `•` (the arguments run on copies, as now), as `cong`/`symm`/`trans` do (`SM.onCopy … pure (•, prop True)`); the
truth of the checker's type then comes from the global's membership (`GlobalsOk.mem`: `•` a member of `prop (piProp …)`,
i.e. `piProp` holds) applied to member arguments. (lead62, D351, D352: `piProp` ranged each domain over its LEVEL-1
carrier, empty at `Type₁`, which made the model read the accepted `U1 (f : Π(A : Type₁). False) : False` as false;
RULING-62-PIPROP redefined it as "at every member of each domain", so the elimination is its definition:
`Closure.piProp_elim`, `LemmaCallElim.piTyAt0_elim`.)
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-- `callOf` at a head whose type is a proposition: no function code to apply, so `none`. -/
theorem callOf_prop (R : DataRead) (v : Sem) (T : TyS) (P : Prop) (hT : T.m = TyM.prop P) (args : List Res)
    (s : SState) : callOf R (v, T) args s = none := by
  unfold callOf; rw [hT]; rfl

/-- **The reference's run of a call of a global whose type means a proposition, where the table erases the call as a
proof, is `none`** (MODEL; PROVED), whatever the arguments do. -/
theorem runT_lemmaCall_none (K : RunCtx) (ρ : Assignment) (φ : Future) (tl : Bool) (hint : TyS) (g : String)
    (as : List Term) (hd : Bool) (s : SState) (hfl : (K.D.flags (scopeOf s) (.call (.const g) as hd)).2 = true)
    (P : Prop) (hP : (K.C.global g).2.m = TyM.prop P) :
    runT K ρ φ tl hint (.call (.const g) as hd) s = none := by
  rw [runT]
  simp only [SM.erasedIf, hfl, if_true, SM.headOf]
  have hc : runT K ρ φ false (.plain TyM.err) (.const g) = pure (K.C.global g) := by rw [runT]
  rw [hc]
  simp only [bind, pure]
  generalize runArgs K ρ φ (K.D.flags (scopeOf s) (.call (.const g) as hd)).1 (K.C.global g).2.m [] as s = r
  have hco : ∀ asR s', callOf K.dm.read (K.C.global g) asR s' = none := fun asR s' =>
    callOf_prop _ _ _ P hP asR s'
  rcases r with _ | ⟨asR, s'⟩ <;> simp [hco]

/-- **At `L`**: at every context whose state has `L` among its accepted globals (`GlobalsOk.ty`, which `Pre` carries in
`CtxS.globals`) and whose table meets `DecL`, the reference's run of a call `L(ā)` the table erases is `none`. -/
theorem runT_callL_none {K : RunCtx} {st : MState} (hgl : GlobalsOk K st) (hdec : Top.LT.DecL K.D)
    (hfind : st.globals.find? (·.name == "L") = some Top.LT.gL) (hcur : K.cur.map (·.1) ≠ some "L")
    (ρ : Assignment) (φ : Future) (tl : Bool) (hint : TyS) (as : List Term) (hd : Bool) (s : SState)
    (hfl : (K.D.flags (scopeOf s) (.call (.const "L") as hd)).2 = true) :
    runT K ρ φ tl hint (.call (.const "L") as hd) s = none := by
  have hty : (K.C.global "L").2.m = TyM.prop True := by
    rw [hgl.ty "L" Top.LT.gL hfind hcur ρ]
    exact Top.LT.meanV_tPi_L K ρ hdec
  exact runT_lemmaCall_none K ρ φ tl hint "L" as hd s hfl True hty

end Ochr.Meaning.Steps.Form.Master
