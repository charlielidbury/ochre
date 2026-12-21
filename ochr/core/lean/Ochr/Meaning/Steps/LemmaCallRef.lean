import Ochr.Meaning.Steps.TopLHlinks

/-!
# The reference's run of a CALL OF A LEMMA: it failed (lead61, D349); REPAIRED (lead62, RULING-61-MODEL, D353)

**Now (D353):** `callOf` has a case for a head whose type means a proposition: the token at `prop True`, the state
unchanged. The reference's run of a lemma call the table erases is the token at `prop True` at the state it started
from, exactly when its arguments' runs succeed (`runT_lemmaCall`; at `L`, `runT_callL`; at `L(Z)`, `runT_callL_Z`).
What follows is the finding as it was made.

Before stating the step for a call of a lemma (`ErasedCallG`'s instance), its hypotheses were instantiated at the
acceptance program `def U (n : Nat) : Eq(Nat, n, n) := L(n)` with `def L (n : Nat) : Eq(Nat, n, n) := refl` (the top's
acceptance test, `hlinks_L`). **FINDING (MODEL; PROVED below):** the reference's run of a call whose head is a global
whose recorded type means a PROPOSITION is `none`, at every state. `runT`'s `.call` clause runs the head, the arguments,
and then `callOf R fv as`, which dispatches on the head's type: a function code `.t0 _ (.pi _ t)` (or `.t1`, `.t2`);
a Π-type at sort `Prop` means `TyM.prop (piProp …)` (`piTyAt` at `0`), i.e. `.t0 _ (.prop _)`, which `callOf` does not
match. The erased wrapper (`SM.erasedIf`, the table reads a lemma call as a proof) runs that inner computation and keeps
`•` only where it succeeds, so it fails too. At `L` (`GlobalsOk.ty` and `meanV_tPi_L`: `L`'s type means `prop True` at
every context meeting `DecL`), the reference's run of `L(ā)` is `none` (`runT_callL_none`, replaced since by its positive form `runT_callL`).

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

/-- **`callOf` at a head whose type is a proposition** (RULING-61-MODEL, D353): the token at the true proposition, the
state unchanged, whatever the arguments. (Before the repair: `none`.) -/
theorem callOf_prop (R : DataRead) (v : Sem) (T : TyS) (P : Prop) (hT : T.m = TyM.prop P) (args : List Res)
    (s : SState) : callOf R (v, T) args s = some ((.proof, .plain (TyM.prop True)), s) := by
  unfold callOf; rw [hT]; rfl

/-- At a head whose type is a proposition the strict borrow test is vacuous: a proposition has no borrow parameter
the model reads (`refsOf` is empty). -/
theorem borrowArgsTyped_prop (R : DataRead) (v : Sem) (T : TyS) (P : Prop) (hT : T.m = TyM.prop P) (args : List Res)
    (s : SState) : BorrowArgsTyped R (v, T) args s := by
  intro i l h
  have hr : refsOf R T.m (args.map (·.1)) = [] := by rw [hT]; rfl
  simp [refLabelsOf, hr] at h

/-- **The reference's run of a call of a global whose type means a proposition, where the table erases the call as a
proof** (MODEL; PROVED; the positive form of what was `runT_lemmaCall_none`): the token at `prop True`, at the state
it started from, exactly when its arguments' runs (on copies at a statement call) succeed. -/
theorem runT_lemmaCall (K : RunCtx) (ρ : Assignment) (φ : Future) (tl : Bool) (hint : TyS) (g : String)
    (as : List Term) (hd : Bool) (s : SState) (hfl : (K.D.flags (scopeOf s) (.call (.const g) as hd)).2 = true)
    (P : Prop) (hP : (K.C.global g).2.m = TyM.prop P)
    -- lead156: `g` is not the function under check (the reference tests a constant head at the bound, lead155)
    (hcur : K.cur.map (·.1) ≠ some g) :
    runT K ρ φ tl hint (.call (.const g) as hd) s =
      (runArgs K ρ φ (K.D.flags (scopeOf s) (.call (.const g) as hd)).1 (K.C.global g).2.m [] as s).map
        fun _ => ((.proof, .plain (TyM.prop True)), s) := by
  have hng : K.isCur g = false := by
    cases h : K.isCur g
    · rfl
    · obtain ⟨b, hb⟩ := RunCtx.isCur_iff.1 h; exact absurd (by rw [hb]; rfl) hcur
  rw [runT]
  simp only [SM.erasedIf, hfl, if_true, SM.headOf, blockHead?]
  rw [RunCtx.headRun_const_run]
  simp only [bind, pure]
  generalize runArgs K ρ φ (K.D.flags (scopeOf s) (.call (.const g) as hd)).1 (K.C.global g).2.m [] as s = r
  have hco : ∀ asR s', callOf K.dm.read (K.C.global g) asR s' = some ((.proof, .plain (TyM.prop True)), s') :=
    fun asR s' => callOf_prop _ (K.C.global g).1 (K.C.global g).2 P hP asR s'
  have hbt : ∀ asR s', BorrowArgsTyped K.dm.read (K.C.global g) asR s' := fun asR s' =>
    borrowArgsTyped_prop _ (K.C.global g).1 (K.C.global g).2 P hP asR s'
  -- lead147: the reference's test at the bound is vacuous at a constant head
  have hcc : ∀ l, CurCallOk K (Term.const g) l := fun _ n b hc' hn => by
    have e : g = n := by simpa [Term.callsGfn] using hn
    subst e; rw [RunCtx.isCur_iff.2 ⟨b, hc'⟩] at hng; cases hng
  rcases r with _ | ⟨asR, s'⟩
  · rfl
  · simp [hco, hbt, hcc]

/-- **At `L`**: at every context whose state has `L` among its accepted globals (`GlobalsOk.ty`, which `Pre` carries in
`CtxS.globals`) and whose table meets `DecL`, the reference's run of a call `L(ā)` the table erases is the token at
`prop True`, the state unchanged, exactly when its arguments' runs succeed (what `U := L(n)` runs). -/
theorem runT_callL {K : RunCtx} {st : MState} (hgl : GlobalsOk K st) (hdec : Top.LT.DecL K.D)
    (hfind : st.globals.find? (·.name == "L") = some Top.LT.gL) (hcur : K.cur.map (·.1) ≠ some "L")
    (ρ : Assignment) (φ : Future) (tl : Bool) (hint : TyS) (as : List Term) (hd : Bool) (s : SState)
    (hfl : (K.D.flags (scopeOf s) (.call (.const "L") as hd)).2 = true) :
    runT K ρ φ tl hint (.call (.const "L") as hd) s =
      (runArgs K ρ φ (K.D.flags (scopeOf s) (.call (.const "L") as hd)).1 (K.C.global "L").2.m [] as s).map
        fun _ => ((.proof, .plain (TyM.prop True)), s) := by
  have hty : (K.C.global "L").2.m = TyM.prop True := by
    rw [hgl.ty "L" Top.LT.gL hfind hcur ρ]
    exact Top.LT.meanV_tPi_L K ρ hdec
  exact runT_lemmaCall K ρ φ tl hint "L" as hd s hfl True hty hcur

/-- The smallest instance, `L(Z)`: its argument's run succeeds, so the call's run is the token at `prop True`, the
state unchanged (the right-hand side of `runT_callL` is not vacuous). -/
theorem runT_callL_Z {K : RunCtx} {st : MState} (hgl : GlobalsOk K st) (hdec : Top.LT.DecL K.D)
    (hfind : st.globals.find? (·.name == "L") = some Top.LT.gL) (hcur : K.cur.map (·.1) ≠ some "L")
    (ρ : Assignment) (φ : Future) (tl : Bool) (hint : TyS) (hd : Bool) (s : SState)
    (hfl : (K.D.flags (scopeOf s) (.call (.const "L") [.zero] hd)).2 = true) :
    runT K ρ φ tl hint (.call (.const "L") [.zero] hd) s = some ((.proof, .plain (TyM.prop True)), s) := by
  rw [runT_callL hgl hdec hfind hcur ρ φ tl hint [.zero] hd s hfl]
  simp only [runArgs, bind]
  generalize (_ && _ : Bool) = b
  generalize (if Term.zero.argHinted = true then _ else _ : TyS) = T
  cases b <;> simp [SM.stmtIf, runT, pure]

end Ochr.Meaning.Steps.Form.Master
