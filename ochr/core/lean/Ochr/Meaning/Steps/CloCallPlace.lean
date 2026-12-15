import Ochr.Meaning.Steps.MasterCallPlace
import Ochr.Meaning.Steps.CloSmallRefB
import Ochr.Test

/-!
# The call through a place, instantiated at the two closed programs (lead68, 2026-12-01; docs/31 D373)

`MasterCallPlace`'s three statements at `A` (`let f = λ(x : Nat) : Nat => x; f(n)`, no capture) and `B2`
(`let k = S(n); let f = λ(x : Nat) : Nat => clone(k); f(Z)`, one capture), before anything is derived from them.

**The checker's side, pinned** (`Scratch/CloCall68b.lean`'s probe, guarded below by the trace and the rejection message):
at `A`'s call point the head is `clo [] lamA []` at the stored type `tPi [] (Π(x : Nat). Nat) []`, the argument `σ0`
(`n`, moved: `n ↦ ⊥` after); at `B2`'s, `clo [S(σ0)] lamB [(other, Nat)]` at `tPi [S(σ0)] (Π(x : Nat). Nat)
[(other, Nat)]` (the Π-type keeps the capture too), the argument `0`. In place, the body's frame is
`[κ ↦ S(σ0) (cap), _ ↦ (), x ↦ 0]` at `B2` and `[_ ↦ (), x ↦ σ0]` at `A`: `inStartC`'s layout, captures first.

**The reference's side, PROVED** (every table aligned with the checker): the head read in place (a copy), the arguments,
and `CallPtV`'s three NEW clauses (`head`: the checker's closure value means the reference's head; `headTy`: the
checker's head type means the reference's; `headMem`: the reference's head is a member of its type, as the read
checks, `headMem_of_read`). `CallPtV`'s other clauses are `CallPt`'s, verbatim.
-/

namespace Ochr.Meaning.Steps.Form.CloSmall

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Strict.Witness
open Ochr.Meaning.Steps.Form.ColumnI (psI outI)
open Ochr.Meaning.Steps.Form.Master Ochr.Meaning.Steps.Form.CallInPlace

/-! ## Two general lemmas: a closure's meaning ignores the hint; the head read gives membership -/

theorem meanV_clo_hint (K : RunCtx) (ρ : Assignment) (ψ : Future) (h h' : TyS) (cs : List Value) (t : Term)
    (rd : List (DeclInfo × Value)) : meanV K ρ ψ h (.clo cs t rd) = meanV K ρ ψ h' (.clo cs t rd) := by
  simp only [meanV]

open Classical in
/-- **The reference's head read in place checks what it returns** (`readPlace`'s strict test): the value is whole and
`ReadGood` at the type the read gives it. -/
theorem readGood_of_headRead {K : RunCtx} {φ : Future} {p : Place} {s sh : SState} {fvR : Res}
    (h : SM.guarded (ContentOk K φ p) (readPlace K φ p true) s = some (fvR, sh)) :
    ReadGood K.dm.read fvR.2.m fvR.1 ∧ fvR.1.whole := by
  unfold SM.guarded at h
  split at h
  · unfold readPlace at h
    cases hc : contentOf K φ p s with
    | none => rw [hc] at h; cases h
    | some x =>
      obtain ⟨⟨v, T, pos, steps⟩, s'⟩ := x
      rw [hc] at h
      simp only [Option.bind_eq_bind, Option.bind_some] at h
      by_cases hw : v.whole
      · by_cases hg : ReadGood K.dm.read T.m v
        · simp only [hw, hg, not_true_eq_false, if_false, if_true, Option.some.injEq, Prod.mk.injEq] at h
          obtain ⟨rfl, -⟩ := h
          exact ⟨hg, hw⟩
        · simp [hw, hg] at h
      · simp [hw] at h
  · cases h

/-- **The membership a call through a place needs, from the reference's own head read** (PROVED): a head read in place
whose type is not `err` returns a member of it. (At `err` the read passes a type value or `⋆` only.) This is where a
LOCAL closure's membership comes from: no `GlobalsOk`. -/
theorem headMem_of_read {K : RunCtx} {φ : Future} {p : Place} {s sh : SState} {fvR : Res}
    (h : SM.guarded (ContentOk K φ p) (readPlace K φ p true) s = some (fvR, sh)) (hne : fvR.2.m ≠ TyM.err) :
    fvR.1 ∈ₛ[K.dm.read] fvR.2.m :=
  ((readGood_of_headRead h).1).resolve_right fun h' => hne h'.1

/-! ## Program `A` -/

/-- The checker's head value at `A`'s call (pinned by the trace below). -/
def fvA : Value := .clo [] lamA []
/-- The checker's stored type of `f` at `A` (pinned by `At`'s rejection below). -/
def fTA : Value := .tPi [] (.pi [⟨"x"⟩] [.nat] .nat) []

/-- **`headTy` at `A`**: the checker's head type means the reference's head type. -/
theorem strAgree_fTA (K : RunCtx) (hd0 : DecA0 K.D) (ρ : Assignment) :
    StrAgree K ρ fTA (.plain (piTyAt K.dm.read 1 psI outI)) := by
  classical
  show (meanV K ρ noFuture (.plain .err) fTA).asTy = piTyAt K.dm.read 1 psI outI
  have h1 : meanV K ρ noFuture (.plain .err) fTA =
      (match run K ρ noFuture (.plain .err) (.pi [⟨"x"⟩] [.nat] .nat) (stateOf 0 []) with
        | some ((v, _), _) => Sem.ty v.asTy
        | none => .ty TyM.err) := by
    rw [fTA, meanV]  -- REFOUND (lead99): meanV at the Π-type value by its equation
    show (if CapsOk K.dm.read (capsVals K ρ noFuture []) (capsTys K ρ noFuture []) then
        match run K ρ noFuture (.plain .err) (.pi [⟨"x"⟩] [.nat] .nat)
          (stateOf 0 (capsState (capsVals K ρ noFuture []) (capsTys K ρ noFuture []))) with
        | some ((v, _), _) => Sem.ty v.asTy
        | none => .ty TyM.err
      else .ty TyM.err) = _
    rw [capsVals, capsTys, if_pos (show CapsOk K.dm.read [] [] from trivial)]
    rfl
  have hps := ColumnI.runDoms_nat K ρ noFuture (stateOf 0 []) hd0.pd
  have hok : PiOk K.dm.read (runDoms K ρ noFuture (stateOf 0 []) [.nat]) []
      (codOf K ρ noFuture (stateOf 0 []) (bindsOf K ρ noFuture (stateOf 0 []) [.nat]) ([Term.nat].map Term.isRefTy) .nat) := by
    rw [hps, ColumnI.codOf_nat]; exact ⟨rfl, fun _ _ => rfl⟩
  rw [h1, run, run_pi_def, if_pos hok, hps, ColumnI.codOf_nat]
  show piTyAt K.dm.read (K.D.piSort [] (.pi [⟨"x"⟩] [.nat] .nat)) psI outI = _
  rw [hd0.srt]

/-- The reference's head at `A`'s call (its read of `f`: the closure the `.fix` clause bound, at its type). -/
noncomputable def fvRA (K : RunCtx) (ρ : Assignment) (φ : Future) (a : Nat) : Res :=
  (closureAt K.dm.read 1 φ psI outI (gLam K ρ φ a), .plain (piTyAt K.dm.read 1 psI outI))

/-- The reference's state at `A`'s call (`f` bound). -/
noncomputable def sCallA (K : RunCtx) (ρ : Assignment) (φ : Future) (a : Nat) : SState :=
  sAf K.dm.read φ a (closureAt K.dm.read 1 φ psI outI (gLam K ρ φ a)) dFA

/-- **`CallHeadArgsPlaceG`'s reference conjuncts at `A`** (PROVED): the head read in place is a copy of the closure, the
state kept; the argument `n` is moved. -/
theorem headArgsA (K : RunCtx) {st : MState} (hdt : DecTab K.D st) (ρ : Assignment) (φ : Future) (a : Nat) :
    SM.guarded (ContentOk K φ (.var 0)) (readPlace K φ (.var 0) true) (sCallA K ρ φ a) =
      some (fvRA K ρ φ a, sCallA K ρ φ a) ∧
    runArgs K ρ φ false (fvRA K ρ φ a).2.m [] [.place (.var 1)] (sCallA K ρ φ a) =
      some ([(.el0 Nat a, .plain TyM.nat)], (sCallA K ρ φ a).setAt (.bind 1 1) fun _ => .moved) := by
  have hd := decs_of hdt
  generalize hs : sCallA K ρ φ a = s
  have hsc : scopeOf s = dFA :: RA := by rw [← hs]; rfl
  have hsh : s.shape = fun _ => none := by rw [← hs]; exact funext (shape_sAf K.dm.read φ a _ dFA)
  have hll : s.liveLabels = [] := by rw [← hs]; exact live_sAf K.dm.read φ a _ dFA
  refine ⟨readCopy_clo K φ s 0 (.bind 1 2) (gLam K ρ φ a) (gLam_mem K hd.1 ρ φ a) hsh (by rw [← hs]; rfl) hll
    (fun ψ => by rw [← hs]; simp [sCallA, SState.valAt, env_sAf]) (by rw [← hs]; simp [sCallA, SState.tyAt, env_sAf]), ?_⟩
  have harg : runT K ρ φ false (.plain TyM.err) (.place (.var 1)) s =
      some ((.el0 Nat a, .plain TyM.nat), s.setAt (.bind 1 1) fun _ => .moved) := by
    rw [runT_varMove K ρ φ false _ s 1 (.bind 1 1) a (by rw [hsc]; exact hd.2.2.1.flN) (by rw [hsc]; exact hd.2.2.1.cpN)
      hsh (by rw [← hs]; rfl) hll (fun ψ => by rw [← hs]; simp [sCallA, SState.valAt, env_sAf, FrameJ2.nBind])
      (by rw [← hs]; simp [sCallA, SState.tyAt, env_sAf, FrameJ2.nBind]; rfl)]
    have hty1 : s.tyAt (.bind 1 1) = .plain TyM.nat := by rw [← hs]; simp [sCallA, SState.tyAt, env_sAf, FrameJ2.nBind]
    rw [hty1]; rfl
  rw [runArgs]
  have hh : (Term.place (Place.var 1)).argHinted = false := rfl
  simp only [hh, Bool.false_eq_true, if_false, Bool.false_and]
  simp only [bind, SM.stmtIf, if_false, Bool.false_eq_true, harg, runArgs, pure]

/-- **`CallPtV`'s new clauses at `A`** (PROVED, every aligned table, every future the relation reads at): the checker's
head `clo [] lamA []` means the reference's head; its stored type means the reference's head type; the reference's head
is a member of its type, as its read checks (`headMem_of_read` on `headArgsA` gives it, as `gLam_mem` does); the
argument `σ0` means `a` (`ρ σ0 = a`) at `Nat`. -/
theorem callPtV_newA (K : RunCtx) {st : MState} (hdt : DecTab K.D st) (ρ : Assignment) (φ ψ : Future) (a : Nat)
    (hρ : ρ 0 = .el0 Nat a) :
    meanV K ρ ψ (fvRA K ρ φ a).2 fvA = (fvRA K ρ φ a).1 ∧
    StrAgree K ρ fTA (fvRA K ρ φ a).2 ∧
    (fvRA K ρ φ a).1 ∈ₛ[K.dm.read] (fvRA K ρ φ a).2.m ∧
    meanV K ρ ψ (.plain TyM.nat) (.abs 0) = .el0 Nat a ∧ StrAgree K ρ .tNat (.plain TyM.nat) := by
  have hd := decs_of hdt
  refine ⟨?_, strAgree_fTA K hd.2.1 ρ, ?_, by simp only [meanV, hρ], rfl⟩
  · rw [fvA, meanV_clo_hint K ρ ψ _ (.plain .err)]; exact meanV_lamA_tab K hdt ρ φ ψ a
  · refine headMem_of_read (headArgsA K hdt ρ φ a).1 ?_
    intro h
    have hm := gLam_mem K hd.1 ρ φ a
    rw [show piTyAt K.dm.read 1 psI outI = (fvRA K ρ φ a).2.m from rfl, h] at hm
    obtain ⟨x, _⟩ := hm; exact x.elim

/-! ## Program `B2` (one capture) -/

/-- The checker's head value at `B2`'s call, and the stored type of `f` (pinned below: the Π-type keeps the capture). -/
def fvB : Value := .clo [.succ (.abs 0)] lamB [(.other, .tNat)]
def fTB : Value := .tPi [.succ (.abs 0)] (.pi [⟨"x"⟩] [.nat] .nat) [(.other, .tNat)]

/-- **`headTy` at `B2`**: the checker's head type, a Π-type closure over the capture, means the reference's head type. -/
theorem strAgree_fTB (K : RunCtx) (hd0 : DecB0 K.D) (ρ : Assignment) (a : Nat) (hρ : ρ 0 = .el0 Nat a) :
    StrAgree K ρ fTB (.plain (piTyAt K.dm.read 1 psI outI)) := by
  classical
  show (meanV K ρ noFuture (.plain .err) fTB).asTy = piTyAt K.dm.read 1 psI outI
  have hcv : capsVals K ρ noFuture [.succ (.abs 0)] = [.el0 Nat (a + 1)] := by
    simp only [capsVals, meanV, hρ, Sem.succ_el0]
  have hct : capsTys K ρ noFuture [(.other, .tNat)] = [(.other, .plain TyM.nat)] := by
    simp only [capsTys, meanV]; rfl
  have h1 : meanV K ρ noFuture (.plain .err) fTB =
      (match run K ρ noFuture (.plain .err) (.pi [⟨"x"⟩] [.nat] .nat) (sK a) with
        | some ((v, _), _) => Sem.ty v.asTy
        | none => .ty TyM.err) := by
    rw [fTB, meanV]  -- REFOUND (lead99): meanV at the Π-type value by its equation
    show (if CapsOk K.dm.read (capsVals K ρ noFuture [.succ (.abs 0)]) (capsTys K ρ noFuture [(.other, .tNat)]) then
        match run K ρ noFuture (.plain .err) (.pi [⟨"x"⟩] [.nat] .nat)
          (stateOf 0 (capsState (capsVals K ρ noFuture [.succ (.abs 0)]) (capsTys K ρ noFuture [(.other, .tNat)]))) with
        | some ((v, _), _) => Sem.ty v.asTy
        | none => .ty TyM.err
      else .ty TyM.err) = _
    rw [hcv, hct, if_pos (show CapsOk K.dm.read [.el0 Nat (a + 1)] [(.other, .plain TyM.nat)] from ⟨⟨a + 1, rfl⟩, trivial⟩)]
    rfl
  have hps := ColumnI.runDoms_nat K ρ noFuture (sK a) (pd_K K hd0)
  have hok : PiOk K.dm.read (runDoms K ρ noFuture (sK a) [.nat]) []
      (codOf K ρ noFuture (sK a) (bindsOf K ρ noFuture (sK a) [.nat]) ([Term.nat].map Term.isRefTy) .nat) := by
    rw [hps, ColumnI.codOf_nat]; exact ⟨rfl, fun _ _ => rfl⟩
  rw [h1, run, run_pi_def, if_pos hok, hps, ColumnI.codOf_nat]
  show piTyAt K.dm.read (K.D.piSort [.other] (.pi [⟨"x"⟩] [.nat] .nat)) psI outI = _
  rw [hd0.srt]

noncomputable def fvRB (K : RunCtx) (ρ : Assignment) (φ : Future) (a : Nat) : Res :=
  (closureAt K.dm.read 1 φ psI outI (gB K ρ φ a), .plain (piTyAt K.dm.read 1 psI outI))
noncomputable def sCallB (K : RunCtx) (ρ : Assignment) (φ : Future) (a : Nat) : SState :=
  sB2 K.dm.read φ a (closureAt K.dm.read 1 φ psI outI (gB K ρ φ a))

theorem env_sCallB (K : RunCtx) (ρ : Assignment) (φ : Future) (a : Nat) : (sCallB K ρ φ a).env =
    [{}, { binds := [unitSlot, { FrameJ2.nBind a with val := fun _ => .moved }, { kB a with val := fun _ => .moved },
      { ty := .plain (piTyAt K.dm.read 1 psI outI), val := fun _ => closureAt K.dm.read 1 φ psI outI (gB K ρ φ a),
        decl := dFA }] }] := by
  simp [sCallB, sB2, SState.pushBind, SState.setAt, env_sB1, SState.topIdx]

/-- **`CallHeadArgsPlaceG`'s reference conjuncts at `B2`** (PROVED): the head read in place, a copy; the argument `Z`. -/
theorem headArgsB (K : RunCtx) {st : MState} (hdt : DecTab K.D st) (ρ : Assignment) (φ : Future) (a : Nat) :
    SM.guarded (ContentOk K φ (.var 0)) (readPlace K φ (.var 0) true) (sCallB K ρ φ a) =
      some (fvRB K ρ φ a, sCallB K ρ φ a) ∧
    runArgs K ρ φ false (fvRB K ρ φ a).2.m [] [.zero] (sCallB K ρ φ a) =
      some ([(.el0 Nat 0, .plain TyM.nat)], sCallB K ρ φ a) := by
  have hd := (decsB_of hdt).1
  have hsh : ∀ p, (sCallB K ρ φ a).shape p = none := fun p => shape_sB2 _ _ _ _ p
  refine ⟨readCopy_clo K φ _ 0 (.bind 1 3) (gB K ρ φ a) (gB_mem K hd ρ φ a) (funext hsh)
    (by unfold resolve; simp [SState.varPos, env_sCallB, SState.topIdx, Place.steps]) (live_nb _ hsh)
    (fun ψ => by simp [SState.valAt, env_sCallB]) (by simp [SState.tyAt, env_sCallB]), ?_⟩
  rw [runArgs]
  have hh : Term.zero.argHinted = false := rfl
  simp only [hh, Bool.false_eq_true, if_false, Bool.false_and]
  simp only [bind, SM.stmtIf, if_false, Bool.false_eq_true, runT_zero, runArgs, pure]

/-- **`CallPtV`'s new clauses at `B2`** (PROVED): the checker's head `clo [S(σ0)] lamB [(other, Nat)]` means the
reference's head (at `ρ σ0 = a`); its stored type (a Π-type closure over the same capture) means the reference's head
type; the reference's head is a member of its type, from its read; the argument `0` means `0`. -/
theorem callPtV_newB (K : RunCtx) {st : MState} (hdt : DecTab K.D st) (ρ : Assignment) (φ ψ : Future) (a : Nat)
    (hρ : ρ 0 = .el0 Nat a) :
    meanV K ρ ψ (fvRB K ρ φ a).2 fvB = (fvRB K ρ φ a).1 ∧
    StrAgree K ρ fTB (fvRB K ρ φ a).2 ∧
    (fvRB K ρ φ a).1 ∈ₛ[K.dm.read] (fvRB K ρ φ a).2.m ∧
    meanV K ρ ψ (.plain TyM.nat) .zero = .el0 Nat 0 ∧ StrAgree K ρ .tNat (.plain TyM.nat) := by
  have hd := decsB_of hdt
  refine ⟨?_, strAgree_fTB K hd.2 ρ a hρ, ?_, by rw [meanV] <;> rfl, rfl⟩  -- REFOUND (lead99): meanV at 0 by its equation
  · rw [fvB, meanV_clo_hint K ρ ψ _ (.plain .err)]; exact meanV_lamB_tab K hdt ρ φ ψ a hρ
  · refine headMem_of_read (headArgsB K hdt ρ φ a).1 ?_
    intro h
    have hm := gB_mem K hd.1 ρ φ a
    rw [show piTyAt K.dm.read 1 psI outI = (fvRB K ρ φ a).2.m from rfl, h] at hm
    obtain ⟨x, _⟩ := hm; exact x.elim

/-! ## (iii) tested: the reference's call succeeds, and so does the body's run in place, at `A` and `B2` -/

open Classical in
/-- **The reference's call at `A` succeeds** (PROVED; `runT_callA` through `runT_callPlace`): `refCall` at the head read
and the moved argument gives `a`. -/
theorem refCallA (K : RunCtx) {st : MState} (hdt : DecTab K.D st) (ρ : Assignment) (φ : Future) (a : Nat) :
    refCall K (fvRA K ρ φ a) [(.el0 Nat a, .plain TyM.nat)] ((sCallA K ρ φ a).setAt (.bind 1 1) fun _ => .moved) =
      some ((.el0 Nat a, .plain TyM.nat), (sCallA K ρ φ a).setAt (.bind 1 1) fun _ => .moved) := by
  have hd := decs_of hdt
  have h : runT K ρ φ false (.plain .err) callA (sCallA K ρ φ a) = _ := runT_callA K hd.1 dFA hd.2.2.1 ρ φ false (.plain .err) a
  rw [show callA = .call (.place (.var 0)) [.place (.var 1)] false from rfl,
    runT_callPlace K ρ φ false _ (.var 0) _ false (sCallA K ρ φ a) hd.2.2.1.flCall] at h
  obtain ⟨h1, h2⟩ := headArgsA K hdt ρ φ a
  simp only [bind] at h
  rw [h1] at h
  simp only at h
  rw [h2] at h
  exact h

open Classical in
/-- **The reference's call at `B2` succeeds** (PROVED): `a + 1`. -/
theorem refCallB (K : RunCtx) {st : MState} (hdt : DecTab K.D st) (ρ : Assignment) (φ : Future) (a : Nat) :
    refCall K (fvRB K ρ φ a) [(.el0 Nat 0, .plain TyM.nat)] (sCallB K ρ φ a) =
      some ((.el0 Nat (a + 1), .plain TyM.nat), sCallB K ρ φ a) := by
  have hd := (decsB_of hdt).1
  have h : runT K ρ φ false (.plain .err) callB (sCallB K ρ φ a) = _ := runT_callB K hd ρ φ false (.plain .err) a
  rw [show callB = .call (.place (.var 0)) [.zero] false from rfl,
    runT_callPlace K ρ φ false _ (.var 0) _ false (sCallB K ρ φ a)
      (by rw [show scopeOf (sCallB K ρ φ a) = RB2 by unfold scopeOf; rw [env_sCallB]; rfl]; exact hd.flCall)] at h
  obtain ⟨h1, h2⟩ := headArgsB K hdt ρ φ a
  simp only [bind] at h
  rw [h1] at h
  simp only at h
  rw [h2] at h
  exact h

/-- **C1's type hypothesis at `A`**: the reference's head type is the closure's own Π-type read at its `capFrame`. -/
theorem hty_A (K : RunCtx) {st : MState} (hdt : DecTab K.D st) (ρ : Assignment) (φ : Future) (a : Nat) :
    (fvRA K ρ φ a).2.m = piTC K ρ φ [] [] [⟨"x"⟩] [.nat] .nat := by
  have hd0 := (decs_of hdt).2.1
  show piTyAt K.dm.read 1 psI outI = piTyAt K.dm.read (K.D.piSort (scopeOf (capFrame K ρ φ [] [])) (.pi [⟨"x"⟩] [.nat] .nat))
    (runDoms K ρ φ (capFrame K ρ φ [] []) [.nat]) (outC K ρ φ [] [] [.nat] .nat)
  rw [capFrame_nil, show formG = stateOf 0 [] from rfl, ColumnI.runDoms_nat K ρ φ (stateOf 0 []) hd0.pd, outC,
    capFrame_nil, show formG = stateOf 0 [] from rfl, ColumnI.codOf_nat]
  show _ = piTyAt K.dm.read (K.D.piSort [] (.pi [⟨"x"⟩] [.nat] .nat)) psI outI
  rw [hd0.srt]

/-- **C1's type hypothesis at `B2`** (at `ρ σ0 = a`): the closure's own Π-type at its `capFrame` (the capture). -/
theorem hty_B (K : RunCtx) {st : MState} (hdt : DecTab K.D st) (ρ : Assignment) (φ : Future) (a : Nat)
    (hρ : ρ 0 = .el0 Nat a) :
    (fvRB K ρ φ a).2.m = piTC K ρ φ [.succ (.abs 0)] [(.other, .tNat)] [⟨"x"⟩] [.nat] .nat := by
  have hd0 := (decsB_of hdt).2
  have hcf : capFrame K ρ φ [.succ (.abs 0)] [(.other, .tNat)] = sK a := by
    have hcv : capsVals K ρ φ [.succ (.abs 0)] = [.el0 Nat (a + 1)] := by simp only [capsVals, meanV, hρ, Sem.succ_el0]
    have hct : capsTys K ρ φ [(.other, .tNat)] = [(.other, .plain TyM.nat)] := by simp only [capsTys, meanV]; rfl
    rw [capFrame, hcv, hct]; rfl
  show piTyAt K.dm.read 1 psI outI = piTyAt K.dm.read (K.D.piSort (scopeOf (capFrame K ρ φ _ _)) (.pi [⟨"x"⟩] [.nat] .nat))
    (runDoms K ρ φ (capFrame K ρ φ _ _) [.nat]) (outC K ρ φ _ _ [.nat] .nat)
  rw [outC, hcf, ColumnI.runDoms_nat K ρ φ (sK a) (pd_K K hd0), ColumnI.codOf_nat]
  show _ = piTyAt K.dm.read (K.D.piSort [.other] (.pi [⟨"x"⟩] [.nat] .nat)) psI outI
  rw [hd0.srt]

/-- **(iv) at `B2`: the capture's meaning at its binding's stored type is `capsVals`'s** (at the hint `err`): the two
readings of a captured value agree (D370's caveat; here the value is `S(σ0)`, self-describing). So the captures' frame
pushed in place (`callFrame`: `capsVals` at `capsTys`) is related to the checker's (`pushCaps`: `S(σ0)` at `Nat`). -/
theorem capHint_B (K : RunCtx) (ρ : Assignment) (ψ : Future) (h : TyS) :
    meanV K ρ ψ h (.succ (.abs 0)) = meanV K ρ ψ (.plain .err) (.succ (.abs 0)) := by
  simp only [meanV]

open Classical in
/-- **(iii)'s conclusion at `A`, PROVED: the body's run in place SUCCEEDS** from the pushed frame `[_ ↦ (), x ↦ a]` on
the call point's state (`inStartC` at no capture), at every hint: `x` read and moved. This is the unchecked entry
condition of the induction hypothesis at the body, which `bodyOk_of_refCall` derives from `refCallA` and C1. -/
theorem bodyRunA (K : RunCtx) {st : MState} (hdt : DecTab K.D st) (ρ : Assignment) (φ : Future) (a : Nat) (h : TyS) :
    (runT K ρ φ true h (.place (.var 0))
      (inStartC K ρ φ (fvRA K ρ φ a) [] [] none [.nat] .nat [(.el0 Nat a, .plain TyM.nat)]
        (callPre .nat [(.el0 Nat a, .plain TyM.nat)] ((sCallA K ρ φ a).setAt (.bind 1 1) fun _ => .moved)))).isSome := by
  have hd0 := (decs_of hdt).2.1
  have hfb : (fbC K ρ φ [] [] [.nat] .nat).1 = [(fun _ => .plain TyM.nat, .other)] := by
    rw [fbC_nil]; exact ColumnI.bindsOf_nat K ρ φ (stateOf 0 []) hd0.pd
  generalize hsc : (sCallA K ρ φ a).setAt (.bind 1 1) (fun _ => Sem.moved) = sc
  have hscE : sc.env = [{}, { binds := [unitSlot, { FrameJ2.nBind a with val := fun _ => .moved },
      { ty := .plain (piTyAt K.dm.read 1 psI outI), val := fun _ => closureAt K.dm.read 1 φ psI outI (gLam K ρ φ a),
        decl := dFA }] }] := by
    rw [← hsc]; simp [sCallA, SState.setAt, env_sAf]
  have hshc : ∀ p, sc.shape p = none := fun p => by
    rw [← hsc, sCallA, SState.shape_setAt']; exact shape_sAf _ _ _ _ _ p
  have hst : inStartC K ρ φ (fvRA K ρ φ a) [] [] none [.nat] .nat [(.el0 Nat a, .plain TyM.nat)] (callPre .nat
      [(.el0 Nat a, .plain TyM.nat)] sc) = (sc.pushFrame.pushBind unitSlot).pushBind (FrameJ2.nBind a) := by
    simp only [inStartC, callFrame, hfb, capsVals, capsTys, capsState, List.zip_nil_left, List.map_nil, List.foldl_nil,
      List.foldl_cons, List.length_nil, List.getElem?_cons_zero, selfSlot, callPre]
    rfl
  rw [hst]
  generalize hs : (sc.pushFrame.pushBind unitSlot).pushBind (FrameJ2.nBind a) = s
  have henv : s.env = sc.env ++ [{ binds := [unitSlot, FrameJ2.nBind a] }] := by
    rw [← hs]; simp [SState.pushBind, SState.pushFrame, SState.topIdx, hscE]
  have hsh : ∀ p, s.shape p = none := fun p => by rw [← hs]; exact hshc p
  have hsco : scopeOf s = RA := by unfold scopeOf; rw [henv, hscE]; rfl
  rw [runT_varMove K ρ φ true h s 0 (.bind 2 1) a (by rw [hsco]; exact hd0.flX)
    (by rw [hsco]; exact (congrArg K.D.copy hd0.pdX).trans hd0.cp) (funext hsh)
    (by unfold resolve; simp [SState.varPos, henv, hscE, SState.topIdx, Place.steps]) (live_nb s hsh)
    (fun ψ => by simp [SState.valAt, henv, hscE, FrameJ2.nBind])
    (by simp [SState.tyAt, henv, hscE, FrameJ2.nBind]; rfl)]
  rfl

open Classical in
/-- **(iii)'s conclusion at `B2`, PROVED: the body's run in place SUCCEEDS** from the pushed frame
`[κ ↦ a + 1, _ ↦ (), x ↦ 0]` (the capture first, as the checker's `pushCaps`) on the call point's state, at every hint:
`clone(κ1)` reads the capture, `a + 1`. -/
theorem bodyRunB (K : RunCtx) {st : MState} (hdt : DecTab K.D st) (ρ : Assignment) (φ : Future) (a : Nat)
    (hρ : ρ 0 = .el0 Nat a) (h : TyS) :
    (runT K ρ φ true h (.prim "clone" [.place (.var 2)])
      (inStartC K ρ φ (fvRB K ρ φ a) [.succ (.abs 0)] [(.other, .tNat)] none [.nat] .nat [(.el0 Nat 0, .plain TyM.nat)]
        (callPre .nat [(.el0 Nat 0, .plain TyM.nat)] (sCallB K ρ φ a)))).isSome := by
  have hd0 := (decsB_of hdt).2
  have hcv : capsVals K ρ φ [.succ (.abs 0)] = [.el0 Nat (a + 1)] := by simp only [capsVals, meanV, hρ, Sem.succ_el0]
  have hct : capsTys K ρ φ [(.other, .tNat)] = [(.other, .plain TyM.nat)] := by simp only [capsTys, meanV]; rfl
  have hcf : capFrame K ρ φ [.succ (.abs 0)] [(.other, .tNat)] = sK a := by rw [capFrame, hcv, hct]; rfl
  have hfb : (fbC K ρ φ [.succ (.abs 0)] [(.other, .tNat)] [.nat] .nat).1 = [(fun _ => .plain TyM.nat, .other)] := by
    show bindsOf K ρ φ (capFrame K ρ φ _ _) [.nat] = _
    rw [hcf]; exact ColumnI.bindsOf_nat K ρ φ (sK a) (pd_K K hd0)
  generalize hsc : sCallB K ρ φ a = sc
  have hscE : sc.env = [{}, { binds := [unitSlot, { FrameJ2.nBind a with val := fun _ => .moved },
      { kB a with val := fun _ => .moved },
      { ty := .plain (piTyAt K.dm.read 1 psI outI), val := fun _ => closureAt K.dm.read 1 φ psI outI (gB K ρ φ a),
        decl := dFA }] }] := by rw [← hsc]; exact env_sCallB K ρ φ a
  have hshc : ∀ p, sc.shape p = none := fun p => by rw [← hsc]; exact shape_sB2 _ _ _ _ p
  have hst : inStartC K ρ φ (fvRB K ρ φ a) [.succ (.abs 0)] [(.other, .tNat)] none [.nat] .nat
      [(.el0 Nat 0, .plain TyM.nat)] (callPre .nat [(.el0 Nat 0, .plain TyM.nat)] sc) =
      ((sc.pushFrame.pushBind (kB a)).pushBind unitSlot).pushBind (FrameJ2.nBind 0) := by
    simp only [inStartC, callFrame, hfb, hcv, hct, capsState, List.zip_cons_cons, List.zip_nil_left, List.map_cons,
      List.map_nil, List.foldl_nil, List.foldl_cons, List.length_nil, List.getElem?_cons_zero, selfSlot, callPre]
    rfl
  rw [hst]
  generalize hs : ((sc.pushFrame.pushBind (kB a)).pushBind unitSlot).pushBind (FrameJ2.nBind 0) = s
  have henv : s.env = sc.env ++ [{ binds := [kB a, unitSlot, FrameJ2.nBind 0] }] := by
    rw [← hs]; simp [SState.pushBind, SState.pushFrame, SState.topIdx, hscE]
  have hsh : ∀ p, s.shape p = none := fun p => by rw [← hs]; exact hshc p
  have hsco : scopeOf s = RLB0 := by unfold scopeOf; rw [henv, hscE]; rfl
  rw [runT_clone K ρ φ true h _ s (by rw [hsco]; exact hd0.flClone)]
  simp only [SM.headOf]
  rw [readCopy_nat K φ s 2 (.bind 2 0) (a + 1) (funext hsh)
    (by unfold resolve; simp [SState.varPos, henv, hscE, SState.topIdx, Place.steps]) (live_nb s hsh)
    (fun ψ => by simp [SState.valAt, henv, hscE, kB]) (by simp [SState.tyAt, henv, hscE, kB]; rfl)]
  rfl

end Ochr.Meaning.Steps.Form.CloSmall

/-! ## The checker's side, pinned on the real checker -/

namespace Ochr.Meaning.Steps.Form.CloCallGuard
open Ochr Ochr.Test Ochr.Meaning.Steps.Form.CloSmall

#guard_msgs (drop warning) in
ochr CloQ68 {
  def A (n : Nat) : Nat := (let f = (λ(x : Nat) : Nat => x); f(n))
  def B2 (n : Nat) : Nat := (let k = S(n); let f = (λ(x : Nat) : Nat => clone(k)); f(Z))
  reject def At (n : Nat) : Nat := (let f = (λ(x : Nat) : Nat => x); let u : Nat = f; f(n))
  reject def Bt (n : Nat) : Nat := (let k = S(n); let f = (λ(x : Nat) : Nat => clone(k)); let u : Nat = f; f(Z))
}

/-- The entry states of the evaluations at call depth above 0 (`recordDeep`), in order: the first is the body's own
start (`runBodyCore`'s `eval … body`); later ones are its sub-evaluations (at `B2`, `clone`'s argument). -/
def deepEntries (name : String) : List MState :=
  match (Ochr.Test.run "CloQ68" CloQ68 { recordDeep := true }).rows.find? (·.name == name) with
  | some row => row.trace.toList.filterMap fun | .deep false _ st => some st | _ => none
  | none => []

/-- At the body's start in place: `f`'s binding in the caller's frame (its stored type and value), and the callee's
frame (each binding's value and capture mark). -/
def entryShape (st : MState) : Option (Option Value × Value) × List (Value × Bool) :=
  ((st.env[1]?.bind fun fr => fr.binds.toList.find? (·.hint.name == "f")).map fun b => (b.ty, b.val),
    ((st.env[2]?.map fun fr => fr.binds.toList.map fun b => (b.val, b.cap)).getD []))

-- `A`: `f : tPi [] (Π(x : Nat). Nat) [] = clo [] lamA []`; in place `[_ ↦ (), x ↦ σ0]` (no capture)
#guard (deepEntries "A").head?.map entryShape == some (some (some fTA, fvA), [(.unit, false), (.abs 0, false)])
-- `B2`: the Π-type and the closure keep the capture `S(σ0)`; in place `[κ ↦ S(σ0) (cap), _ ↦ (), x ↦ 0]`
#guard (deepEntries "B2").head?.map entryShape ==
  some (some (some fTB, fvB), [(.succ (.abs 0), true), (.unit, false), (.zero, false)])
-- the head type as printed (the Π-type of `B2` carries `where κ1 = S(σ0)`)
#guard (Ochr.Test.run "CloQ68" CloQ68).rejectedWith
    [("At", "the ascribed term has type Π(x : Nat). Nat, expected Nat"),
     ("Bt", "the ascribed term has type Π(x : Nat). Nat where κ1 = S(σ0), expected Nat")]

/-! ### The head's stored type at a binding NOT made by an unannotated `let` (RULING-68-T1, item 1; docs/31 D374)

At an ANNOTATED `let f : T = λ…` the binding stores the annotation's VALUE (a defined type unfolded: `N2`), not the
λ's own Π-type: another codomain (`N3`: `TF(m)` stored, the code's `TG(m)`), other binder names (`N4`), a defined
proposition for a proof parameter (`N10`), another codomain reading (`N11`). The same at a closure RETURNED by a global
(`UseMk`: `g` stores `MkC2`'s declared codomain `tPi [] … []`, the closure's own type keeps its capture `σ0`). The body
runs at the λ's own code (`N10`: `h ↦ ⋆` read `prop`). Attacks through the difference (a codomain or a parameter the
call reads from the annotation, the body at the λ's own: `M5`–`M7`), REJECTED by conversion. -/
#guard_msgs (drop warning) in
ochr CloAnn68 {
  def FnT : Type := (Π(x : Nat). Nat)
  def TF (n : Nat) : Type := Nat
  def TG (n : Nat) : Type := Nat
  def U1 (n : Nat) : Type := Unit
  def PT : Prop := Eq(Nat, Z, Z)
  def F0 (n : Nat) : Prop := match n { Z => False, S(k) => True, }
  def N1 (n : Nat) : Nat := (let f : (Π(x : Nat). Nat) = (λ(x : Nat) : Nat => x); f(n))
  def N2 (n : Nat) : Nat := (let f : FnT = (λ(x : Nat) : Nat => x); f(n))
  def N3 (n : Nat) : TF(n) := (let f : (Π(m : Nat). TF(m)) = (λ(m : Nat) : TG(m) => m); f(n))
  def N4 (n : Nat) : Nat := (let f : (Π(y : Nat). Nat) = (λ(x : Nat) : Nat => x); f(n))
  def N5 (n : Nat) : Nat := (let m = n; let w : (Π(x : &Nat). Unit) = (λ(x : &Nat) : Unit => *x := S(Z)); w(&m); m)
  def N7 (n : Nat) : Nat := (let f : (Π(x : Unit). Nat) = (λ(x : U1(Z)) : Nat => Z); f(()))
  def N10 (n : Nat) : Nat := (let f : (Π(h : PT). Nat) = (λ(h : Eq(Nat, Z, Z)) : Nat => Z); f(refl))
  def N11 (n : Nat) : Nat := (let f : (Π(x : Nat). U1(x)) = (λ(x : Nat) : Unit => ()); let u = f(n); Z)
  def M3 (n : Nat) : Nat := (let m = (); let w : (Π(x : &U1(Z)). Unit) = (λ(x : &Unit) : Unit => *x := ()); w(&m); Z)
  reject def M5 : False := (let f : (Π(h : PT). False) = (λ(h : Eq(Nat, Z, Z)) : False => match h {}); f(refl))
  reject def M6 : False := (let f : (Π(x : Nat). F0(x)) = (λ(x : Nat) : True => I); f(Z))
  reject def M7 : False := (let f : (Π(x : Unit). F0(Z)) = (λ(x : U1(Z)) : F0(S(Z)) => I); f(()))
  def MkC2 (k : Nat) : (Π(x : Nat). Nat) := (λ(x : Nat) : Nat => clone(k))
  def UseMk (n : Nat) : Nat := (let g = MkC2(n); g(Z))
}

/-- At the first in-place body's entry where the caller binds `x`: its stored type and value, printed. -/
def storedAt (name x : String) : Option (String × String) :=
  match (Ochr.Test.run "CloAnn68" CloAnn68 { recordDeep := true }).rows.find? (·.name == name) with
  | some row => ((row.trace.toList.filterMap fun | .deep false _ st => some st | _ => none).filterMap fun st =>
      (st.env[1]?.bind fun fr => fr.binds.toList.find? (·.hint.name == x)).map fun b =>
        ((b.ty.map toString).getD "-", toString b.val)).head?
  | none => none

#guard storedAt "N3" "f" == some ("Π(m : Nat). TF(m)", "fix _ (m : Nat) : TG(m) := m")
#guard storedAt "N4" "f" == some ("Π(y : Nat). Nat", "fix _ (x : Nat) : Nat := x")
#guard storedAt "N10" "f" == some ("Π(h : PT). Nat", "fix _ (h : Eq(Nat, 0, 0)) : Nat := 0")
#guard storedAt "N2" "f" == some ("Π(x : Nat). Nat", "fix _ (x : Nat) : Nat := x")
#guard storedAt "UseMk" "g" == some ("Π(x : Nat). Nat", "fix _ (x : Nat) : Nat := clone(κ1) where κ1 = σ0")

end Ochr.Meaning.Steps.Form.CloCallGuard
