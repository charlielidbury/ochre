import Ochr.Meaning.Steps.TopIHlinks
import Ochr.Meaning.Steps.ColumnQMean
import Ochr.Meaning.Steps.CallJ2Fn
import Ochr.Meaning.Steps.MasterPlace
import Ochr.Meaning.Steps.TopI

/-!
# A function formed in a body, at its smallest instances, through the model (lead67, 2026-12-01; docs/31 D369)

Program (a), accepted by the real checker (`Steps/CloAttack.lean` pins every verdict):
`def A (n : Nat) : Nat := (let f = (λ(x : Nat) : Nat => x); f(n))` (the λ parenthesised: the surface's syntax).

* **(i) The reference's run** of `A`'s body from the state related to the checker's start (`[{}, {_ ↦ (), n ↦ a}]`,
  `FrameJ2.closureJ2`) SUCCEEDS with the checker's value, `a` at `Nat` (`runT_bodyA_tab`, PROVED at every table aligned
  with the checker; `fixBodyU_A`: `A`'s function at every number is the identity). The `.fix` clause forms the closure
  from the WHOLE forming state (its body runs in `[{}, {}, {_, n, _, x}]`), strict test passed (`runT_lamA`, `gLam_mem`).
* **(ii) The relation at the binding**: the checker binds `clo [] lamA []` (no capture), whose meaning at EVERY future is
  its code run from the captures' frame `stateOf 0 []` (body in `[{}, {_, x}]`); the reference binds the closure formed
  from the forming state. They are EQUAL (`meanV_lamA_tab`, PROVED): two different frames, one function. So the
  relation's meaning clause at `f` holds at (a); in general it is the statement (M2) owes (below).
* **(iii) The call through the local** `f(n)`: the reference reads the head in place (a copy), moves the argument and
  applies the closure (`runT_callA`, PROVED). No step statement covers a call whose head is a PLACE: every decomposed call
  statement (`CallHeadArgsG`, `CallPt`, `CallFnG`, `refCall` at `K.C.global g`) is for `.call (.const g)`.
-/

namespace Ochr.Meaning.Steps.Form.CloSmall

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Strict.Witness
open Ochr.Meaning.Steps.Form.ColumnI (psI outI)

/-- (a)'s λ, `λ(x : Nat) : Nat => x`, as the surface resolves it. -/
def lamA : Term := .fix ⟨"_"⟩ [⟨"x"⟩] [.nat] .nat none (.place (.var 0))
/-- (a)'s call, `f(n)`. -/
def callA : Term := .call (.place (.var 0)) [.place (.var 1)] false
/-- (a)'s body, `let f = λ(x : Nat) : Nat => x; f(n)`. -/
def bodyA : Term := .letIn ⟨"f"⟩ lamA callA

/-- The scope of a body of `(n : Nat)` (innermost first: `n`, the own-name slot). -/
def RA : List DeclInfo := [.other, .unit]
/-- The scope of the λ's body formed there: `x`, its slot, then the forming frame. -/
def RL : List DeclInfo := [.other, .unit, .other, .unit]

/-- The λ's body state at `x` (the `.fix` clause's frame: the forming state under a fresh bottom frame, the slot, `x`). -/
noncomputable def lamSt (R : DataRead) (φ : Future) (a x : Nat) : SState :=
  ((FrameJ2.closureJ2 R φ a).under.pushBind unitSlot).pushBind (FrameJ2.nBind x)

theorem scope_sA (R : DataRead) (φ : Future) (a : Nat) : scopeOf (FrameJ2.closureJ2 R φ a) = RA := rfl
theorem scope_lamSt (R : DataRead) (φ : Future) (a x : Nat) : scopeOf (lamSt R φ a x) = RL := rfl
theorem resolve_lamSt (R : DataRead) (φ : Future) (a x : Nat) :
    resolve (lamSt R φ a x) (.var 0) = some (.bind 2 3, []) := rfl
theorem shape_lamSt (R : DataRead) (φ : Future) (a x : Nat) (p : Pos) : (lamSt R φ a x).shape p = none := by
  show (p.down?.bind (FrameJ2.closureJ2 R φ a).shape) = none
  cases p.down? with
  | none => rfl
  | some q => exact FrameJ2.closureJ2_shape R φ a q
theorem live_lamSt (R : DataRead) (φ : Future) (a x : Nat) : (lamSt R φ a x).liveLabels = [] := by
  unfold SState.liveLabels
  rw [List.filterMap_eq_nil_iff.mpr (fun p _ => shape_lamSt R φ a x p), List.mergeSort_nil]
theorem env_lamSt (R : DataRead) (φ : Future) (a x : Nat) : (lamSt R φ a x).env =
    [{}, {}, { binds := [unitSlot, FrameJ2.nBind a, unitSlot, FrameJ2.nBind x] }] := by
  simp [lamSt, SState.pushBind, SState.under, FrameJ2.closureJ2_env, SState.topIdx]

/-- The decisions (a)'s λ's body reads (at its scope `RL`). -/
structure DecLam (D : Decisions) : Prop where
  flX : D.flags RL (.place (.var 0)) = (false, false)
  pdX : D.placeDecl RL (.var 0) = .other
  cp : D.copy .other = false

open Classical in
/-- **(a)'s λ's function at a number** (PROVED at every table meeting `DecLam`): formed at `n ↦ a` (the body of
`A`), its body run reads `x` (a move) and returns it; no label, no final. -/
theorem gLam_run (K : RunCtx) (hd : DecLam K.D) (ρ : Assignment) (φ : Future) (fb : List PBind × PBind)
    (hfb : fb.1 = [(fun _ => .plain TyM.nat, .other)]) (hcd : fb.2.2 = .other) (a x : Nat) :
    fixBodyU K ρ φ fb (FrameJ2.closureJ2 K.dm.read φ a) psI outI 0 (.place (.var 0)) [.el0 Nat x] =
      some ⟨.el0 Nat x, [], none⟩ := by
  have hst : ([Sem.el0 Nat x].zip psI).foldl (fixStep fb)
      ((FrameJ2.closureJ2 K.dm.read φ a).under.pushBind unitSlot, [], []) = (lamSt K.dm.read φ a x, [.el0 Nat x], []) := by
    simp only [psI, List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil, fixStep, hfb,
      Bool.false_eq_true, if_false, List.length_nil, List.getElem?_cons_zero, List.nil_append]
    rfl
  unfold fixBodyU fixBodyWith
  dsimp only
  rw [hst]
  dsimp only
  rw [hcd, fnErasedD_other, SM.bodyRun_false]
  generalize hs₂ : lamSt K.dm.read φ a x = s₂
  have hsc : scopeOf s₂ = RL := by rw [← hs₂]; rfl
  rw [Master.runT_place K ρ φ true _ (.var 0) _ (by rw [hsc]; exact hd.flX), hsc, hd.pdX, hd.cp]
  have hsh : s₂.shape = fun _ => none := by rw [← hs₂]; exact funext (shape_lamSt K.dm.read φ a x)
  have hres : resolve s₂ (.var 0) = some (.bind 2 3, []) := by rw [← hs₂]; rfl
  have hll : s₂.liveLabels = [] := by rw [← hs₂]; exact live_lamSt K.dm.read φ a x
  have hval : ∀ ψ, s₂.valAt (.bind 2 3) ψ = .el0 Nat x := fun ψ => by
    rw [← hs₂]; simp [SState.valAt, env_lamSt, FrameJ2.nBind]
  have hty : (s₂.tyAt (.bind 2 3)).m = TyM.nat := by rw [← hs₂]; simp [SState.tyAt, env_lamSt, FrameJ2.nBind]; rfl
  have hok : ContentOk K φ (.var 0) s₂ := by
    unfold ContentOk; rw [hres]; intro k hk; rw [hll] at hk; exact absurd hk (Nat.not_lt_zero _)
  rw [SM.guarded_of hok]
  have hco : contentOf K φ (.var 0) s₂ = some ((.el0 Nat x, s₂.tyAt (.bind 2 3), .bind 2 3, []), s₂) := by
    unfold contentOf; rw [hres]; dsimp only; rw [Attack.access_noShape s₂ hsh, hval]; rfl
  have hset : setContent K φ (.bind 2 3) [] .moved s₂ = some (⟨⟩, s₂.setAt (.bind 2 3) fun _ => .moved) := by
    unfold setContent; dsimp only
    rw [if_pos (fun ψ _ => by rw [Attack.updAt_nil]; rfl)]
    simp only [Attack.updAt_nil, Option.getD_some]
  have hg : ReadGood K.dm.read (s₂.tyAt (.bind 2 3)).m (.el0 Nat x) := by rw [hty]; exact Or.inl ⟨x, rfl⟩
  have hrp : readPlace K φ (.var 0) false s₂ =
      some ((.el0 Nat x, { s₂.tyAt (.bind 2 3) with label := none }), s₂.setAt (.bind 2 3) fun _ => .moved) := by
    have hsh1 : s₂.shape (.bind 2 3) = none := by rw [hsh]
    simp [readPlace, hco, hset, hsh1, Sem.whole, hg, bind, Option.bind]
  rw [hrp]
  have hl3 : (s₂.setAt (.bind 2 3) fun _ => .moved).liveLabels = [] := by rw [Strict.liveLabels_setAt]; exact hll
  dsimp only
  rw [hl3, List.filter_nil, if_pos (by unfold EndsOk; exact trivial)]
  rfl

/-- The decisions the `.fix` clause reads at (a)'s λ formed in `A`'s body (scope `RA`), with its body's (`DecLam`). -/
structure DecA (D : Decisions) extends DecLam D where
  flLam : D.flags RA lamA = (false, false)
  srt : D.piSort RA (.pi [⟨"x"⟩] [.nat] .nat) = 1
  pd : D.paramDecls RA [.nat] = [.other]
  tdCod : D.typeDecl (D.teleDecls RA [.nat]) .nat = .other

/-- The binders and codomain the `.fix` clause reads (a)'s λ's signature at, in `A`'s body at `n ↦ a`. -/
noncomputable def fbLam (K : RunCtx) (ρ : Assignment) (φ : Future) (a : Nat) : List PBind × PBind :=
  (bindsOf K ρ φ (FrameJ2.closureJ2 K.dm.read φ a) [.nat],
    fixCod K ρ φ (FrameJ2.closureJ2 K.dm.read φ a) (bindsOf K ρ φ (FrameJ2.closureJ2 K.dm.read φ a) [.nat])
      ([Term.nat].map Term.isRefTy) .nat,
    K.D.typeDecl (K.D.teleDecls (scopeOf (FrameJ2.closureJ2 K.dm.read φ a)) [.nat]) .nat)

/-- **(a)'s λ's function** (the reference's, formed from the WHOLE forming state). -/
noncomputable def gLam (K : RunCtx) (ρ : Assignment) (φ : Future) (a : Nat) : List Sem → Option BodyOut :=
  fixBodyU K ρ φ (fbLam K ρ φ a) (FrameJ2.closureJ2 K.dm.read φ a) psI outI 0 (.place (.var 0))

theorem gLam_at (K : RunCtx) (hd : DecA K.D) (ρ : Assignment) (φ : Future) (a x : Nat) :
    gLam K ρ φ a [.el0 Nat x] = some ⟨.el0 Nat x, [], none⟩ :=
  gLam_run K hd.toDecLam ρ φ _ (ColumnI.bindsOf_nat K ρ φ (FrameJ2.closureJ2 K.dm.read φ a) hd.pd) hd.tdCod a x

theorem gLam_tot (K : RunCtx) (hd : DecA K.D) (ρ : Assignment) (φ : Future) (a : Nat) :
    ∀ args, DomMembers K.dm.read psI args →
      ∃ o, gLam K ρ φ a args = some o ∧ OutGood K.dm.read psI outI args o ∧
        o.finals.length = (psI.filter (·.isRef)).length := by
  intro args ha
  obtain ⟨m, rfl⟩ := ColumnR.domMembers_one ha
  refine ⟨_, gLam_at K hd ρ φ a m, ⟨⟨m, rfl⟩, fun i d hi hd' => ?_⟩, rfl⟩
  rcases i with _ | i
  · simp [psI] at hi; subst hi; cases hd'
  · simp [psI] at hi

/-- **(a)'s λ is a member of `Π(x : Nat). Nat`** (the `.fix` clause's strict test passes). -/
theorem gLam_mem (K : RunCtx) (hd : DecA K.D) (ρ : Assignment) (φ : Future) (a : Nat) :
    closureAt K.dm.read 1 φ psI outI (gLam K ρ φ a) ∈ₛ[K.dm.read] piTyAt K.dm.read 1 psI outI :=
  closure_mem_of_total' K.dm.read 1 φ psI outI _ ⟨Nat.le_refl 1, by omega⟩ rfl (fun _ _ => Nat.le_refl 1)
    (gLam_tot K hd ρ φ a)

theorem fixClo_lamA (K : RunCtx) (hd : DecA K.D) (ρ : Assignment) (φ : Future) (a : Nat) :
    fixClo K ρ φ (FrameJ2.closureJ2 K.dm.read φ a) [⟨"x"⟩] [.nat] .nat none (.place (.var 0)) =
      closureAt K.dm.read 1 φ psI outI (gLam K ρ φ a) := by
  unfold fixClo gLam fbLam
  rw [show fixSort K (FrameJ2.closureJ2 K.dm.read φ a) [⟨"x"⟩] [.nat] .nat = 1 from hd.srt,
    ColumnI.runDoms_nat K ρ φ (FrameJ2.closureJ2 K.dm.read φ a) hd.pd, ColumnI.codOf_nat, fixG_none,
    show (FrameJ2.closureJ2 K.dm.read φ a).nextLoan = 0 from rfl]

theorem fixTy_lamA (K : RunCtx) (hd : DecA K.D) (ρ : Assignment) (φ : Future) (a : Nat) :
    fixTy K ρ φ (FrameJ2.closureJ2 K.dm.read φ a) [⟨"x"⟩] [.nat] .nat = piTyAt K.dm.read 1 psI outI := by
  unfold fixTy
  rw [show fixSort K (FrameJ2.closureJ2 K.dm.read φ a) [⟨"x"⟩] [.nat] .nat = 1 from hd.srt,
    ColumnI.runDoms_nat K ρ φ (FrameJ2.closureJ2 K.dm.read φ a) hd.pd, ColumnI.codOf_nat]

/-- **(i) at `let f = λ(x : Nat) : Nat => x` in `A`'s body**: the reference's `.fix` run SUCCEEDS, binding the closure
of `gLam` at `Π(x : Nat). Nat`; the state is unchanged (no capture). -/
theorem runT_lamA (K : RunCtx) (hd : DecA K.D) (ρ : Assignment) (φ : Future) (tl : Bool) (hint : TyS) (a : Nat) :
    runT K ρ φ tl hint lamA (FrameJ2.closureJ2 K.dm.read φ a) =
      some ((closureAt K.dm.read 1 φ psI outI (gLam K ρ φ a), .plain (piTyAt K.dm.read 1 psI outI)),
        FrameJ2.closureJ2 K.dm.read φ a) := by
  have hrun := run_fix_of_mem (K := K) (ρ := ρ) (φ := φ) tl hint ⟨"_"⟩ [⟨"x"⟩] [.nat] .nat none (.place (.var 0))
    (FrameJ2.closureJ2 K.dm.read φ a) hd.flLam
    (by rw [show capOrder (.fix ⟨"_"⟩ [⟨"x"⟩] [.nat] .nat none (.place (.var 0))) = [] from rfl]; trivial)
    (by rw [fixTy_lamA K hd, fixClo_lamA K hd]; exact gLam_mem K hd ρ φ a)
  show runT K ρ φ tl hint (.fix ⟨"_"⟩ [⟨"x"⟩] [.nat] .nat none (.place (.var 0))) _ = _
  rw [hrun, fixClo_lamA K hd, fixTy_lamA K hd]
  rfl

/-- **A read of a number variable that moves it** (a state with no borrow and no live label). -/
theorem runT_varMove (K : RunCtx) (ρ : Assignment) (φ : Future) (tl : Bool) (hint : TyS) (s₂ : SState) (i : Nat)
    (pos : Pos) (x : Nat) (hfl : K.D.flags (scopeOf s₂) (.place (.var i)) = (false, false))
    (hcp : K.D.copy (K.D.placeDecl (scopeOf s₂) (.var i)) = false)
    (hsh : s₂.shape = fun _ => none) (hres : resolve s₂ (.var i) = some (pos, [])) (hll : s₂.liveLabels = [])
    (hval : ∀ ψ, s₂.valAt pos ψ = .el0 Nat x) (hty : (s₂.tyAt pos).m = TyM.nat) :
    runT K ρ φ tl hint (.place (.var i)) s₂ =
      some ((.el0 Nat x, { s₂.tyAt pos with label := none }), s₂.setAt pos fun _ => .moved) := by
  rw [Master.runT_place K ρ φ tl hint (.var i) s₂ hfl, hcp]
  have hok : ContentOk K φ (.var i) s₂ := by
    unfold ContentOk; rw [hres]; intro k hk; rw [hll] at hk; exact absurd hk (Nat.not_lt_zero _)
  rw [SM.guarded_of hok]
  have hco : contentOf K φ (.var i) s₂ = some ((.el0 Nat x, s₂.tyAt pos, pos, []), s₂) := by
    unfold contentOf; rw [hres]; dsimp only; rw [Attack.access_noShape s₂ hsh, hval]; rfl
  have hset : setContent K φ pos [] .moved s₂ = some (⟨⟩, s₂.setAt pos fun _ => .moved) := by
    unfold setContent; dsimp only
    rw [if_pos (fun ψ _ => by rw [Attack.updAt_nil]; rfl)]
    simp only [Attack.updAt_nil, Option.getD_some]
  have hg : ReadGood K.dm.read (s₂.tyAt pos).m (.el0 Nat x) := by rw [hty]; exact Or.inl ⟨x, rfl⟩
  have hsh1 : s₂.shape pos = none := by rw [hsh]
  simp [readPlace, hco, hset, hsh1, Sem.whole, hg, bind, Option.bind]

/-- The decisions the CHECKER's closure value's meaning reads: its code `lamA` run from the captures' frame (none:
`stateOf 0 []`, scope `[]`), its body at scope `RA`. -/
structure DecA0 (D : Decisions) : Prop where
  flLam : D.flags [] lamA = (false, false)
  srt : D.piSort [] (.pi [⟨"x"⟩] [.nat] .nat) = 1
  pd : D.paramDecls [] [.nat] = [.other]
  tdCod : D.typeDecl (D.teleDecls [] [.nat]) .nat = .other
  flX : D.flags RA (.place (.var 0)) = (false, false)
  pdX : D.placeDecl RA (.var 0) = .other
  cp : D.copy .other = false

/-- The binders and codomain the `.fix` clause reads at the checker's closure value's frame (`stateOf 0 []`). -/
noncomputable def fb0 (K : RunCtx) (ρ : Assignment) (φ : Future) : List PBind × PBind :=
  (bindsOf K ρ φ (stateOf 0 []) [.nat],
    fixCod K ρ φ (stateOf 0 []) (bindsOf K ρ φ (stateOf 0 []) [.nat]) ([Term.nat].map Term.isRefTy) .nat,
    K.D.typeDecl (K.D.teleDecls (scopeOf (stateOf 0 [])) [.nat]) .nat)

/-- The CHECKER's closure's function (its meaning `meanV (.clo [] lamA [])`: the code run from the captures' frame). -/
noncomputable def g0 (K : RunCtx) (ρ : Assignment) (φ : Future) : List Sem → Option BodyOut :=
  fixBodyU K ρ φ (fb0 K ρ φ) (stateOf 0 []) psI outI 0 (.place (.var 0))

theorem g0_at (K : RunCtx) (hd : DecA0 K.D) (ρ : Assignment) (φ : Future) (x : Nat) :
    g0 K ρ φ [.el0 Nat x] = some ⟨.el0 Nat x, [], none⟩ := by
  have hfb : (fb0 K ρ φ).1 = [(fun _ => .plain TyM.nat, .other)] := ColumnI.bindsOf_nat K ρ φ (stateOf 0 []) hd.pd
  have hst : ([Sem.el0 Nat x].zip psI).foldl (fixStep (fb0 K ρ φ))
      ((stateOf 0 []).under.pushBind unitSlot, [], []) = (FrameJ2.closureJ2 K.dm.read φ x, [.el0 Nat x], []) := by
    simp only [psI, List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil, fixStep, hfb,
      Bool.false_eq_true, if_false, List.length_nil, List.getElem?_cons_zero, List.nil_append]
    rfl
  unfold g0 fixBodyU fixBodyWith
  dsimp only
  rw [hst]
  dsimp only
  rw [show (fb0 K ρ φ).2.2 = .other from hd.tdCod, fnErasedD_other, SM.bodyRun_false]
  have hP := CallJ2.refP_closureJ2 K.dm.read φ x
  rw [runT_varMove K ρ φ true _ _ 0 (.bind 1 1) x (by rw [hP.scope]; exact hd.flX) (by rw [hP.scope]; exact (congrArg K.D.copy hd.pdX).trans hd.cp)
    (funext hP.shape) hP.resolve0 hP.live (fun ψ => by simp [SState.valAt, FrameJ2.closureJ2_env, FrameJ2.nBind])
    hP.tyN]
  dsimp only
  rw [Strict.liveLabels_setAt, hP.live, List.filter_nil, if_pos (by unfold EndsOk; exact trivial)]
  rfl

/-- **(ii) at (a): the relation's meaning clause at the binding `f` HOLDS.** The checker binds the closure value
`clo [] lamA []` (no capture; `capture`'s renumbering is the identity on a closed code), whose meaning at EVERY future
`ψ` is its code run from the captures' frame (`stateOf 0 []`); the reference binds the closure formed from the WHOLE
forming state (`A`'s body state, `n ↦ a`). They are equal: the two functions agree at every number (`g0_at`,
`gLam_at`). -/
theorem meanV_lamA_eq (K : RunCtx) (hd : DecA K.D) (hd0 : DecA0 K.D) (ρ : Assignment) (φ ψ : Future) (a : Nat) :
    meanV K ρ ψ (.plain .err) (.clo [] lamA []) = closureAt K.dm.read 1 φ psI outI (gLam K ρ φ a) := by
  rw [Top.RT.meanV_clo_nil]
  have hfx : fixClo K ρ ψ (stateOf 0 []) [⟨"x"⟩] [.nat] .nat none (.place (.var 0)) =
      closureAt K.dm.read 1 ψ psI outI (g0 K ρ ψ) := by
    unfold fixClo g0 fb0
    rw [show fixSort K (stateOf 0 []) [⟨"x"⟩] [.nat] .nat = 1 from hd0.srt,
      ColumnI.runDoms_nat K ρ ψ (stateOf 0 []) hd0.pd, ColumnI.codOf_nat, fixG_none]
    rfl
  have hty : fixTy K ρ ψ (stateOf 0 []) [⟨"x"⟩] [.nat] .nat = piTyAt K.dm.read 1 psI outI := by
    unfold fixTy
    rw [show fixSort K (stateOf 0 []) [⟨"x"⟩] [.nat] .nat = 1 from hd0.srt,
      ColumnI.runDoms_nat K ρ ψ (stateOf 0 []) hd0.pd, ColumnI.codOf_nat]
  have hmem : closureAt K.dm.read 1 ψ psI outI (g0 K ρ ψ) ∈ₛ[K.dm.read] piTyAt K.dm.read 1 psI outI := by
    refine closure_mem_of_total' K.dm.read 1 ψ psI outI _ ⟨Nat.le_refl 1, by omega⟩ rfl (fun _ _ => Nat.le_refl 1) ?_
    intro args ha
    obtain ⟨m, rfl⟩ := ColumnR.domMembers_one ha
    refine ⟨_, g0_at K hd0 ρ ψ m, ⟨⟨m, rfl⟩, fun i d hi hd' => ?_⟩, rfl⟩
    rcases i with _ | i
    · simp [psI] at hi; subst hi; cases hd'
    · simp [psI] at hi
  have hrun := run_fix_of_mem (K := K) (ρ := ρ) (φ := ψ) false (.plain TyM.err) ⟨"_"⟩ [⟨"x"⟩] [.nat] .nat none
    (.place (.var 0)) (stateOf 0 []) hd0.flLam
    (by rw [show capOrder (.fix ⟨"_"⟩ [⟨"x"⟩] [.nat] .nat none (.place (.var 0))) = [] from rfl]; trivial)
    (by rw [hty, hfx]; exact hmem)
  rw [show lamA = .fix ⟨"_"⟩ [⟨"x"⟩] [.nat] .nat none (.place (.var 0)) from rfl, hrun, hfx]
  dsimp only
  exact Top.RT.closureAt_nat_congr _ ψ φ _ _ (fun m => by rw [g0_at K hd0, gLam_at K hd])
    (fun m o h => by rw [g0_at K hd0] at h; cases h; rfl)

/-- `A`'s body after `let f = λ…` (the closure bound at `Π(x : Nat). Nat`, read `dF`). -/
noncomputable def sAf (R : DataRead) (φ : Future) (a : Nat) (c : Sem) (dF : DeclInfo) : SState :=
  (FrameJ2.closureJ2 R φ a).pushBind { ty := .plain (piTyAt R 1 psI outI), val := fun _ => c, decl := dF }

theorem env_sAf (R : DataRead) (φ : Future) (a : Nat) (c : Sem) (dF : DeclInfo) : (sAf R φ a c dF).env =
    [{}, { binds := [unitSlot, FrameJ2.nBind a, { ty := .plain (piTyAt R 1 psI outI), val := fun _ => c, decl := dF }] }] := by
  simp [sAf, SState.pushBind, FrameJ2.closureJ2_env, SState.topIdx]
theorem shape_sAf (R : DataRead) (φ : Future) (a : Nat) (c : Sem) (dF : DeclInfo) (p : Pos) :
    (sAf R φ a c dF).shape p = none := FrameJ2.closureJ2_shape R φ a p
theorem live_sAf (R : DataRead) (φ : Future) (a : Nat) (c : Sem) (dF : DeclInfo) : (sAf R φ a c dF).liveLabels = [] := by
  unfold SState.liveLabels
  rw [List.filterMap_eq_nil_iff.mpr (fun p _ => shape_sAf R φ a c dF p), List.mergeSort_nil]

/-- The decisions at (a)'s call `f(n)` (scope `dF :: RA`: `f` read `dF`, then `n`, the slot). -/
structure DecCallA (D : Decisions) (dF : DeclInfo) : Prop where
  flCall : D.flags (dF :: RA) callA = (false, false)
  flN : D.flags (dF :: RA) (.place (.var 1)) = (false, false)
  cpN : D.copy (D.placeDecl (dF :: RA) (.var 1)) = false

theorem closureAt1_whole (R : DataRead) (φ : Future) (ps : List PiDom) (out : PiCod) (g : List Sem → Option BodyOut)
    (h : closureAt R 1 φ ps out g ∈ₛ[R] piTyAt R 1 ps out) : (closureAt R 1 φ ps out g).whole := by
  show (closureL (lvl0 R) φ (telL (lvl0 R) ps [] PUnit out).2 g).whole
  have h' : closureL (lvl0 R) φ (telL (lvl0 R) ps [] PUnit out).2 g ∈ₛ[R] piTyAt R 1 ps out := h
  unfold closureL at h' ⊢
  split at h'
  · simp [Sem.whole, lvl0]
  · exact absurd h' (ClosureCE.err_not_mem_pi R _ _)

open Classical in
/-- **(iii) at (a): the call `f(n)` through the local**: the head read in place (a copy of the closure), the argument
moved, the closure applied at `a`: `a` at `Nat`; the state is the call point's (no label anywhere). -/
theorem runT_callA (K : RunCtx) (hd : DecA K.D) (dF : DeclInfo) (hc : DecCallA K.D dF) (ρ : Assignment) (φ : Future)
    (tl : Bool) (hint : TyS) (a : Nat) :
    runT K ρ φ tl hint callA (sAf K.dm.read φ a (closureAt K.dm.read 1 φ psI outI (gLam K ρ φ a)) dF) =
      some ((.el0 Nat a, .plain TyM.nat),
        (sAf K.dm.read φ a (closureAt K.dm.read 1 φ psI outI (gLam K ρ φ a)) dF).setAt (.bind 1 1) fun _ => .moved) := by
  generalize hc0 : closureAt K.dm.read 1 φ psI outI (gLam K ρ φ a) = c
  have hmem : c ∈ₛ[K.dm.read] piTyAt K.dm.read 1 psI outI := hc0 ▸ gLam_mem K hd ρ φ a
  generalize hs : sAf K.dm.read φ a c dF = s
  have hsc : scopeOf s = dF :: RA := by rw [← hs]; rfl
  have hsh : s.shape = fun _ => none := by rw [← hs]; exact funext (shape_sAf K.dm.read φ a c dF)
  have hll : s.liveLabels = [] := by rw [← hs]; exact live_sAf K.dm.read φ a c dF
  -- the head: a copy of the closure, the state kept
  have hhead : SM.guarded (ContentOk K φ (.var 0)) (readPlace K φ (.var 0) true) s =
      some ((c, .plain (piTyAt K.dm.read 1 psI outI)), s) := by
    have hres : resolve s (.var 0) = some (.bind 1 2, []) := by rw [← hs]; rfl
    have hok : ContentOk K φ (.var 0) s := by
      unfold ContentOk; rw [hres]; intro k hk; rw [hll] at hk; exact absurd hk (Nat.not_lt_zero _)
    rw [SM.guarded_of hok]
    have hval : ∀ ψ, s.valAt (.bind 1 2) ψ = c := fun ψ => by rw [← hs]; simp [SState.valAt, env_sAf]
    have hty : s.tyAt (.bind 1 2) = .plain (piTyAt K.dm.read 1 psI outI) := by
      rw [← hs]; simp [SState.tyAt, env_sAf]
    have hco : contentOf K φ (.var 0) s = some ((c, s.tyAt (.bind 1 2), .bind 1 2, []), s) := by
      unfold contentOf; rw [hres]; dsimp only; rw [Attack.access_noShape s hsh, hval]; rfl
    have hwh : c.whole := hc0 ▸ closureAt1_whole _ _ _ _ _ (hc0 ▸ hmem)
    simp only [readPlace, hco, bind, Option.bind, if_neg (Classical.not_not.2 hwh), hty, ReadGood]
    have hm' : c ∈ₛ[K.dm.read] (TyS.plain (piTyAt K.dm.read 1 psI outI)).m := hmem
    simp only [hm', true_or, not_true_eq_false, if_false, if_true]
    rfl
  -- the argument `n`: moved
  have hres1 : resolve s (.var 1) = some (.bind 1 1, []) := by rw [← hs]; rfl
  have harg : runT K ρ φ false (.plain TyM.err) (.place (.var 1)) s =
      some ((.el0 Nat a, .plain TyM.nat), s.setAt (.bind 1 1) fun _ => .moved) := by
    rw [runT_varMove K ρ φ false _ s 1 (.bind 1 1) a (by rw [hsc]; exact hc.flN) (by rw [hsc]; exact hc.cpN) hsh hres1 hll
      (fun ψ => by rw [← hs]; simp [SState.valAt, env_sAf, FrameJ2.nBind])
      (by rw [← hs]; simp [SState.tyAt, env_sAf, FrameJ2.nBind]; rfl)]
    have hty1 : s.tyAt (.bind 1 1) = .plain TyM.nat := by rw [← hs]; simp [SState.tyAt, env_sAf, FrameJ2.nBind]
    rw [hty1]; rfl
  show runT K ρ φ tl hint (.call (.place (.var 0)) [.place (.var 1)] false) s = _
  rw [runT]
  show SM.erasedIf (K.D.flags (scopeOf s) callA) _ s = _
  rw [hsc, hc.flCall]
  simp only [SM.erasedIf, SM.stmtIf, Bool.false_eq_true, if_false, SM.headOf, blockHead?]
  have hfl1 : (K.D.flags (dF :: RA) callA).1 = false := by rw [hc.flCall]
  have hb1 : ∀ (f : Res → SM Res), (SM.guarded (ContentOk K φ (.var 0)) (readPlace K φ (.var 0) true) >>= f) s =
      f (c, .plain (piTyAt K.dm.read 1 psI outI)) s := fun f => by
    simp only [bind, hhead]
  rw [hb1, show (Term.place (Place.var 0)).call [Term.place (Place.var 1)] false = callA from rfl, hfl1]
  have hh : (Term.place (Place.var 1)).argHinted = false := rfl
  have hra : runArgs K ρ φ false (piTyAt K.dm.read 1 psI outI) [] [Term.place (Place.var 1)] s =
      some ([(.el0 Nat a, .plain TyM.nat)], s.setAt (.bind 1 1) fun _ => .moved) := by
    rw [runArgs]
    simp only [hh, Bool.false_eq_true, if_false, Bool.false_and]
    simp only [bind, SM.stmtIf, if_false, Bool.false_eq_true, harg, runArgs, pure]
  have hb2 : ∀ (f : List Res → SM Res),
      (runArgs K ρ φ false (piTyAt K.dm.read 1 psI outI) [] [Term.place (Place.var 1)] >>= f) s =
        f [(.el0 Nat a, .plain TyM.nat)] (s.setAt (.bind 1 1) fun _ => .moved) := fun f => by
    simp only [bind, hra]
  rw [show (TyS.plain (piTyAt K.dm.read 1 psI outI)).m = piTyAt K.dm.read 1 psI outI from rfl, hb2]
  rw [if_pos ⟨ColumnJ.borrowArgsTyped_unlabelled _ _ _ _ (fun x hx => by simp at hx; subst hx; rfl),
    curCallOk_of_not_gfn (fun _ => rfl)⟩]
  obtain ⟨s', hs'⟩ := closure_apply' K.dm.read 1 φ psI outI (gLam K ρ φ a) ⟨Nat.le_refl 1, by omega⟩ rfl
    (fun _ _ => Nat.le_refl 1) (gLam_tot K hd ρ φ a) [(.el0 Nat a, .plain TyM.nat)] (s.setAt (.bind 1 1) fun _ => .moved)
    ⟨.el0 Nat a, [], none⟩ (ColumnR.domMembers_nat K.dm.read a)
    (fun i d hd' => by rcases i with _ | i <;> simp [psI] at hd'; subst hd'; exact Nat.le_refl 1)
    trivial (gLam_at K hd ρ φ a a)
  rw [hc0] at hs'
  have hss := ColumnJ.callOf_unlabelled_state _ _ _ _ _ _ hs' (fun x hx => by simp at hx; subst hx; rfl) rfl
  subst hss
  exact hs'

open Classical in
/-- **(i) at (a): the reference's run of `A`'s body SUCCEEDS with the value the checker computes** (`n`'s, at `n ↦ a`):
`let f = λ(x : Nat) : Nat => x; f(n)` from `A`'s body state is `a` at `Nat`; `n` moved, `f` dropped. PROVED at every
table meeting the decisions named. -/
theorem runT_bodyA (K : RunCtx) (hd : DecA K.D) (dF : DeclInfo) (hdF : K.D.declOf RA lamA = dF) (hc : DecCallA K.D dF)
    (hfl : K.D.flags RA bodyA = (false, false)) (ρ : Assignment) (φ : Future) (tl : Bool) (hint : TyS) (a : Nat) :
    runT K ρ φ tl hint bodyA (FrameJ2.closureJ2 K.dm.read φ a) =
      some ((.el0 Nat a, .plain TyM.nat),
        ((sAf K.dm.read φ a (closureAt K.dm.read 1 φ psI outI (gLam K ρ φ a)) dF).setAt (.bind 1 1)
          fun _ => .moved).dropLast) := by
  show runT K ρ φ tl hint (.letIn ⟨"f"⟩ lamA callA) _ = _
  rw [runT]
  show SM.erasedIf (K.D.flags (scopeOf (FrameJ2.closureJ2 K.dm.read φ a)) bodyA) _ _ = _
  rw [scope_sA, hfl]
  simp only [SM.erasedIf, SM.stmtIf, Bool.false_eq_true, if_false]
  rw [scope_sA, hdF]
  simp only [bind, runT_lamA K hd ρ φ false _ a]
  have hpush : pushBindShaped (FrameJ2.closureJ2 K.dm.read φ a)
      { ty := .plain (piTyAt K.dm.read 1 psI outI), val := fun _ => closureAt K.dm.read 1 φ psI outI (gLam K ρ φ a),
        decl := dF } = sAf K.dm.read φ a (closureAt K.dm.read 1 φ psI outI (gLam K ρ φ a)) dF := rfl
  simp only [Option.bind_some]
  rw [hpush, runT_callA K hd dF hc ρ φ tl (tailHint tl hint) a]
  simp only [Option.bind_some]
  generalize hs3 : (sAf K.dm.read φ a (closureAt K.dm.read 1 φ psI outI (gLam K ρ φ a)) dF).setAt (.bind 1 1)
    (fun _ => Sem.moved) = s3
  have hsh3 : s3.shape = fun _ => none := by
    rw [← hs3, SState.shape_setAt']; exact funext (shape_sAf _ _ _ _ _)
  have hll3 : s3.liveLabels = [] := by rw [← hs3, Strict.liveLabels_setAt]; exact live_sAf _ _ _ _ _
  have hlast : ∃ fr, s3.env.getLast? = some fr := by
    rw [← hs3]; exact ⟨_, by simp [SState.setAt, env_sAf]; rfl⟩
  obtain ⟨fr, hfr⟩ := hlast
  simp only [hfr, hsh3]
  have hlo : LetLendersOk K φ s3 := by
    unfold LetLendersOk; split
    · intro k hk; rw [hll3] at hk; exact absurd hk (Nat.not_lt_zero _)
    · trivial
  rw [if_pos hlo]
  have hlet : letLenders s3 = s3 := by
    unfold letLenders; split
    · exact Attack.access_noShape s3 hsh3 _ _
    · rfl
  rw [hlet]

/-- **`A`'s function at a number** (the global's closure's body run from its forming state, the reference's run of `A`'s
body from the state related to the checker's start): `a`, no label, no final. -/
theorem fixBodyU_A (K : RunCtx) (hd : DecA K.D) (hd0 : DecA0 K.D) (dF : DeclInfo) (hdF : K.D.declOf RA lamA = dF)
    (hc : DecCallA K.D dF) (hfl : K.D.flags RA bodyA = (false, false)) (ρ : Assignment) (φ : Future) (a : Nat) :
    fixBodyU K ρ φ (fb0 K ρ φ) (stateOf 0 []) psI outI 0 bodyA [.el0 Nat a] = some ⟨.el0 Nat a, [], none⟩ := by
  have hfb : (fb0 K ρ φ).1 = [(fun _ => .plain TyM.nat, .other)] := ColumnI.bindsOf_nat K ρ φ (stateOf 0 []) hd0.pd
  have hst : ([Sem.el0 Nat a].zip psI).foldl (fixStep (fb0 K ρ φ))
      ((stateOf 0 []).under.pushBind unitSlot, [], []) = (FrameJ2.closureJ2 K.dm.read φ a, [.el0 Nat a], []) := by
    simp only [psI, List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil, fixStep, hfb,
      Bool.false_eq_true, if_false, List.length_nil, List.getElem?_cons_zero, List.nil_append]
    rfl
  unfold fixBodyU fixBodyWith
  dsimp only
  rw [hst]
  dsimp only
  rw [show (fb0 K ρ φ).2.2 = .other from hd0.tdCod, fnErasedD_other, SM.bodyRun_false,
    runT_bodyA K hd dF hdF hc hfl ρ φ true _ a]
  dsimp only
  have hll : (((sAf K.dm.read φ a (closureAt K.dm.read 1 φ psI outI (gLam K ρ φ a)) dF).setAt (.bind 1 1)
      fun _ => .moved).dropLast).liveLabels = [] := by
    unfold SState.liveLabels
    refine List.filterMap_eq_nil_iff.mpr (fun p _ => ?_) ▸ List.mergeSort_nil
    simp only [SState.dropLast, SState.shape_setAt']
    split <;> simp [shape_sAf]
  rw [hll, List.filter_nil, if_pos (by unfold EndsOk; exact trivial)]
  rfl

/-! ## The decisions, at every table aligned with the checker (kernel evaluation, the state free) -/

/-- The reading `let f = λ…` gives `f` (the checker's `declOf` of the λ: a function returning data). -/
def dFA : DeclInfo := .pi .other

namespace Aux
open Ochr.Meaning.Regress.GenNeutralContent (isOk outVal)
open Ochr.Meaning.Steps.Form.ColumnC.Aux (flagsRun isOther)
open Ochr.Meaning.Steps.Form.ColumnI.Aux (typeDeclRun piSortRun)
open Ochr.Meaning.Steps.Form.ColumnR.Aux (pdRun cpRun)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

abbrev dOfRun (t : Term) : M DeclInfo := withLive true (Ochr.declOf 100 false [] [] t)

theorem ok1 (st : MState) : isOk (flagsRun bodyA) (scopeState st RA) 1000 = true := by rfl
theorem val1 (st : MState) : outVal (flagsRun bodyA) (scopeState st RA) 1000 = (false, false) := by rfl
theorem ok2 (st : MState) : isOk (flagsRun lamA) (scopeState st RA) 1000 = true := by rfl
theorem val2 (st : MState) : outVal (flagsRun lamA) (scopeState st RA) 1000 = (false, false) := by rfl
theorem ok3 (st : MState) : isOk (flagsRun lamA) (scopeState st []) 1000 = true := by rfl
theorem val3 (st : MState) : outVal (flagsRun lamA) (scopeState st []) 1000 = (false, false) := by rfl
theorem ok4 (st : MState) : isOk (dOfRun lamA) (scopeState st RA) 1000 = true := by rfl
theorem val4 (st : MState) : outVal (dOfRun lamA) (scopeState st RA) 1000 = dFA := by rfl
theorem ok5 (st : MState) (sc : List DeclInfo) (h : sc = RA ∨ sc = []) :
    isOk (piSortRun (.pi [⟨"x"⟩] [.nat] .nat)) (scopeState st sc) 1000 = true := by rcases h with rfl | rfl <;> rfl
theorem val5 (st : MState) (sc : List DeclInfo) (h : sc = RA ∨ sc = []) :
    outVal (piSortRun (.pi [⟨"x"⟩] [.nat] .nat)) (scopeState st sc) 1000 = 1 := by rcases h with rfl | rfl <;> rfl
theorem ok6 (st : MState) (sc : List DeclInfo) (h : sc = RA ∨ sc = .other :: RA) :
    isOk (typeDeclRun .nat) (scopeState st sc) 1000 = true := by rcases h with rfl | rfl <;> rfl
theorem val6 (st : MState) (sc : List DeclInfo) (h : sc = RA ∨ sc = .other :: RA) :
    isOther (outVal (typeDeclRun .nat) (scopeState st sc) 1000) = true := by rcases h with rfl | rfl <;> rfl
theorem ok7 (st : MState) (sc : List DeclInfo) (h : sc = RL ∨ sc = RA) :
    isOk (flagsRun (.place (.var 0))) (scopeState st sc) 1000 = true := by rcases h with rfl | rfl <;> rfl
theorem val7 (st : MState) (sc : List DeclInfo) (h : sc = RL ∨ sc = RA) :
    outVal (flagsRun (.place (.var 0))) (scopeState st sc) 1000 = (false, false) := by rcases h with rfl | rfl <;> rfl
theorem ok8 (st : MState) (sc : List DeclInfo) (h : sc = RL ∨ sc = RA) :
    isOk (pdRun (.var 0)) (scopeState st sc) 1000 = true := by rcases h with rfl | rfl <;> rfl
theorem val8 (st : MState) (sc : List DeclInfo) (h : sc = RL ∨ sc = RA) :
    isOther (outVal (pdRun (.var 0)) (scopeState st sc) 1000) = true := by rcases h with rfl | rfl <;> rfl
theorem ok9 (st : MState) : isOk (flagsRun callA) (scopeState st (dFA :: RA)) 1000 = true := by rfl
theorem val9 (st : MState) : outVal (flagsRun callA) (scopeState st (dFA :: RA)) 1000 = (false, false) := by rfl
theorem ok10 (st : MState) : isOk (flagsRun (.place (.var 1))) (scopeState st (dFA :: RA)) 1000 = true := by rfl
theorem val10 (st : MState) : outVal (flagsRun (.place (.var 1))) (scopeState st (dFA :: RA)) 1000 = (false, false) := by rfl
theorem ok11 (st : MState) : isOk (pdRun (.var 1)) (scopeState st (dFA :: RA)) 1000 = true := by rfl
theorem val11 (st : MState) : isOther (outVal (pdRun (.var 1)) (scopeState st (dFA :: RA)) 1000) = true := by rfl
end Aux

/-- **Every decision (a)'s runs read, at every table aligned with the checker at any state** (PROVED). -/
theorem decs_of {D : Decisions} {st : MState} (hd : DecTab D st) :
    DecA D ∧ DecA0 D ∧ DecCallA D dFA ∧ D.declOf RA lamA = dFA ∧ D.flags RA bodyA = (false, false) := by
  open Ochr.Meaning.Regress.GenNeutralContent in
  open Ochr.Meaning.Steps.Form.ColumnC.Aux in
  have hfl : ∀ sc t (fl : Bool × Bool), isOk (flagsRun t) (scopeState st sc) 1000 = true →
      outVal (flagsRun t) (scopeState st sc) 1000 = fl → D.flags sc t = fl := fun sc t fl ho hv => by
    rw [hd.flags 100 sc t _ 1000 _ (runs_out (flagsRun t) _ 1000 ho), hv]
  have hpd : ∀ sc p, isOk (ColumnR.Aux.pdRun p) (scopeState st sc) 1000 = true →
      isOther (outVal (ColumnR.Aux.pdRun p) (scopeState st sc) 1000) = true → D.placeDecl sc p = .other :=
    fun sc p ho hv => (hd.placeDecl 100 sc p _ 1000 _ (runs_out (ColumnR.Aux.pdRun p) _ 1000 ho)).trans (isOther_eq hv)
  have htd : ∀ sc, (sc = RA ∨ sc = .other :: RA) → D.typeDecl sc .nat = .other := fun sc h =>
    (hd.typeDecl 100 sc .nat _ 1000 _ (runs_out (ColumnI.Aux.typeDeclRun .nat) _ 1000 (Aux.ok6 st sc h))).trans
      (isOther_eq (Aux.val6 st sc h))
  have hsrt : ∀ sc, (sc = RA ∨ sc = []) → D.piSort sc (.pi [⟨"x"⟩] [.nat] .nat) = 1 := fun sc h => by
    rw [hd.piSort 100 sc _ _ 1000 _ (runs_out (ColumnI.Aux.piSortRun _) _ 1000 (Aux.ok5 st sc h)), Aux.val5 st sc h]
  have hcp : D.copy .other = false := by
    rw [hd.copy 100 .other _ 1000 _ (runs_out ColumnR.Aux.cpRun _ 1000 (Top.IT.Aux.ok_cp st)), Top.IT.Aux.val_cp]
  have hdi := Top.IT.decI_of hd
  have hlam : DecLam D := ⟨hfl _ _ _ (Aux.ok7 st RL (.inl rfl)) (Aux.val7 st RL (.inl rfl)),
    hpd _ _ (Aux.ok8 st RL (.inl rfl)) (Aux.val8 st RL (.inl rfl)), hcp⟩
  refine ⟨⟨hlam, hfl _ _ _ (Aux.ok2 st) (Aux.val2 st), hsrt RA (.inl rfl), ?_, ?_⟩,
    ⟨hfl _ _ _ (Aux.ok3 st) (Aux.val3 st), hsrt [] (.inr rfl), ?_, ?_,
      hfl _ _ _ (Aux.ok7 st RA (.inr rfl)) (Aux.val7 st RA (.inr rfl)),
      hpd _ _ (Aux.ok8 st RA (.inr rfl)) (Aux.val8 st RA (.inr rfl)), hcp⟩,
    ⟨hfl _ _ _ (Aux.ok9 st) (Aux.val9 st), hfl _ _ _ (Aux.ok10 st) (Aux.val10 st), ?_⟩, ?_,
    hfl _ _ _ (Aux.ok1 st) (Aux.val1 st)⟩
  · simp [Decisions.paramDecls, Decisions.teleDecls, htd RA (.inl rfl)]
  · simp [Decisions.teleDecls, htd RA (.inl rfl), htd (.other :: RA) (.inr rfl)]
  · simp [Decisions.paramDecls, Decisions.teleDecls, hdi.1]
  · simp [Decisions.teleDecls, hdi.1, hdi.2.1]
  · rw [hpd _ _ (Aux.ok11 st) (Aux.val11 st), hcp]
  · exact hd.declOf 100 RA lamA _ 1000 _ (runs_out (Aux.dOfRun lamA) _ 1000 (Aux.ok4 st)) |>.trans (Aux.val4 st)

/-- **(a), the reference's run of `A`'s body, at every table aligned with the checker** (PROVED; no named fact): `a`
at `Nat`, the value the checker's run computes at `n ↦ a`. -/
theorem runT_bodyA_tab (K : RunCtx) {st : MState} (hdt : DecTab K.D st) (ρ : Assignment) (φ : Future) (tl : Bool)
    (hint : TyS) (a : Nat) :
    runT K ρ φ tl hint bodyA (FrameJ2.closureJ2 K.dm.read φ a) =
      some ((.el0 Nat a, .plain TyM.nat),
        ((sAf K.dm.read φ a (closureAt K.dm.read 1 φ psI outI (gLam K ρ φ a)) dFA).setAt (.bind 1 1)
          fun _ => .moved).dropLast) :=
  have h := decs_of hdt
  runT_bodyA K h.1 dFA h.2.2.2.1 h.2.2.1 h.2.2.2.2 ρ φ tl hint a

/-- **(ii) at (a), at every table aligned with the checker** (PROVED): the checker's closure value means, at every
future, the closure the reference binds. -/
theorem meanV_lamA_tab (K : RunCtx) {st : MState} (hdt : DecTab K.D st) (ρ : Assignment) (φ ψ : Future) (a : Nat) :
    meanV K ρ ψ (.plain .err) (.clo [] lamA []) = closureAt K.dm.read 1 φ psI outI (gLam K ρ φ a) :=
  have h := decs_of hdt
  meanV_lamA_eq K h.1 h.2.1 ρ φ ψ a

end Ochr.Meaning.Steps.Form.CloSmall
