import Ochr.Meaning.Steps.CloSmallRef
import Ochr.Meaning.BotWrite

/-!
# A function formed in a body WITH A CAPTURE, through the model (lead67, 2026-12-01; docs/31 D369)

Program (b), accepted by the real checker (`Steps/CloAttack.lean`):
`def B2 (n : Nat) : Nat := (let k = S(n); let f = (λ(x : Nat) : Nat => clone(k)); f(Z))`
(`B` as briefed, returning `k` itself, is rejected: [D53], a closure's body moves a captured value out).

* **(i)** The reference's run of `B2`'s body from `[{}, {_ ↦ (), n ↦ a}]` SUCCEEDS with the checker's value, `a + 1`
  (`runT_bodyB_tab`). The `.fix` clause accesses and MOVES the capture `k` (`capStep`: a number is not a copy) AFTER
  forming the closure from the state before the moves, whose body reads `k` there (`gB_at`).
* **(ii)** The checker binds `clo [S(σ0)] lamB [(other, Nat)]` (`capture`'s renumbering maps the body's `#2` to the
  capture's `#2`: the same code), whose meaning is its code run from the captures' frame `stateOf 0 [k ↦ S(ρ σ0)]`; at
  `ρ σ0 = a` it is the reference's closure (`meanV_lamB_tab`).
-/

namespace Ochr.Meaning.Steps.Form.CloSmall

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Strict.Witness
open Ochr.Meaning.Steps.Form.ColumnI (psI outI)

/-! ## Two generic steps: a `let` whose state ends with no borrow, a copy read of a number -/

open Classical in
/-- **A `let` at a state where nothing is borrowed at its end**: the bound term's run, the push, the tail's run, and the
binding's drop (no held borrow; its lenders' access is no step). -/
theorem runT_letIn_nb (K : RunCtx) (ρ : Assignment) (φ : Future) (tl : Bool) (hint : TyS) (x : Hint) (u w : Term)
    (s : SState) (d : DeclInfo) (v : Sem) (T : TyS) (s₁ : SState) (r : Res) (s₂ : SState)
    (hfl : K.D.flags (scopeOf s) (.letIn x u w) = (false, false)) (hd : K.D.declOf (scopeOf s) u = d)
    (hu : runT K ρ φ false (.plain .err) u s = some ((v, T), s₁)) (hT : T.label = none)
    (hw : runT K ρ φ tl (tailHint tl hint) w (s₁.pushBind { ty := T, val := fun _ => v, decl := d }) = some (r, s₂))
    (hsh : s₂.shape = fun _ => none) (hll : s₂.liveLabels = []) :
    runT K ρ φ tl hint (.letIn x u w) s = some (r, s₂.dropLast) := by
  rw [runT]
  show SM.erasedIf (K.D.flags (scopeOf s) (.letIn x u w)) _ s = _
  rw [hfl]
  simp only [SM.erasedIf, SM.stmtIf, Bool.false_eq_true, if_false]
  rw [hd]
  simp only [bind, hu, Option.bind_some]
  have hpush : pushBindShaped s₁ { ty := T, val := fun _ => v, decl := d } = s₁.pushBind { ty := T, val := fun _ => v, decl := d } := by
    unfold pushBindShaped; rw [hT]
  rw [hpush, hw]
  simp only [Option.bind_some]
  rcases hlast : s₂.env.getLast? with _ | fr
  · have hlo : LetLendersOk K φ s₂ := by unfold LetLendersOk; rw [hlast]; trivial
    rw [if_pos hlo]
    have hlet : letLenders s₂ = s₂ := by unfold letLenders; rw [hlast]
    rw [hlet]
  · simp only [hsh]
    have hlo : LetLendersOk K φ s₂ := by
      unfold LetLendersOk; rw [hlast]; intro k hk; rw [hll] at hk; exact absurd hk (Nat.not_lt_zero _)
    rw [if_pos hlo]
    have hlet : letLenders s₂ = s₂ := by unfold letLenders; rw [hlast]; exact Attack.access_noShape s₂ hsh _ _
    rw [hlet]

/-- **A copy read of a number** (a state with no borrow and no live label): the state kept. -/
theorem readCopy_nat (K : RunCtx) (φ : Future) (s : SState) (i : Nat) (pos : Pos) (x : Nat)
    (hsh : s.shape = fun _ => none) (hres : resolve s (.var i) = some (pos, [])) (hll : s.liveLabels = [])
    (hval : ∀ ψ, s.valAt pos ψ = .el0 Nat x) (hty : (s.tyAt pos).m = TyM.nat) :
    SM.guarded (ContentOk K φ (.var i)) (readPlace K φ (.var i) true) s =
      some ((.el0 Nat x, { s.tyAt pos with label := none }), s) := by
  have hok : ContentOk K φ (.var i) s := by
    unfold ContentOk; rw [hres]; intro k hk; rw [hll] at hk; exact absurd hk (Nat.not_lt_zero _)
  rw [SM.guarded_of hok]
  have hco : contentOf K φ (.var i) s = some ((.el0 Nat x, s.tyAt pos, pos, []), s) := by
    unfold contentOf; rw [hres]; dsimp only; rw [Attack.access_noShape s hsh, hval]; rfl
  have hg : ReadGood K.dm.read (s.tyAt pos).m (.el0 Nat x) := by rw [hty]; exact Or.inl ⟨x, rfl⟩
  simp [readPlace, hco, Sem.whole, hg, bind, Option.bind]

theorem live_nb (s : SState) (h : ∀ p, s.shape p = none) : s.liveLabels = [] := by
  unfold SState.liveLabels
  rw [List.filterMap_eq_nil_iff.mpr (fun p _ => h p), List.mergeSort_nil]

theorem runT_clone (K : RunCtx) (ρ : Assignment) (φ : Future) (tl : Bool) (hint : TyS) (u : Term) (s : SState)
    (hfl : K.D.flags (scopeOf s) (.prim "clone" [u]) = (false, false)) :
    runT K ρ φ tl hint (.prim "clone" [u]) s =
      SM.headOf u (fun p => SM.guarded (ContentOk K φ p) (readPlace K φ p true)) (runT K ρ φ false hint u) s := by
  rw [runT]; show SM.erasedIf (K.D.flags (scopeOf s) (.prim "clone" [u])) _ s = _; rw [hfl]; rfl

/-! ## Program (b) -/

def succN : Term := .succ (.place (.var 0))
/-- (b)'s λ, `λ(x : Nat) : Nat => clone(k)` (`k` the forming frame's last binding: `#2` under `x` and the slot). -/
def lamB : Term := .fix ⟨"_"⟩ [⟨"x"⟩] [.nat] .nat none (.prim "clone" [.place (.var 2)])
def callB : Term := .call (.place (.var 0)) [.zero] false
def innerB : Term := .letIn ⟨"f"⟩ lamB callB
def bodyB : Term := .letIn ⟨"k"⟩ succN innerB

/-- Scopes: after `k`; the λ's body formed there; the checker's closure's body (captures' frame `[k]`); after `f`. -/
def RB1 : List DeclInfo := [.other, .other, .unit]
def RLB : List DeclInfo := [.other, .unit, .other, .other, .unit]
def RLB0 : List DeclInfo := [.other, .unit, .other]
def RB2 : List DeclInfo := [dFA, .other, .other, .unit]

/-- `k ↦ a + 1` as the `let` binds it. -/
noncomputable def kB (a : Nat) : SBinding := { ty := .plain TyM.nat, val := fun _ => .el0 Nat (a + 1), decl := .other }
/-- The forming state of (b)'s λ: `n` moved, `k ↦ a + 1`. -/
noncomputable def sB1 (R : DataRead) (φ : Future) (a : Nat) : SState :=
  ((FrameJ2.closureJ2 R φ a).setAt (.bind 1 1) fun _ => .moved).pushBind (kB a)

theorem env_sB1 (R : DataRead) (φ : Future) (a : Nat) : (sB1 R φ a).env =
    [{}, { binds := [unitSlot, { FrameJ2.nBind a with val := fun _ => .moved }, kB a] }] := by
  simp [sB1, SState.pushBind, SState.setAt, FrameJ2.closureJ2_env, SState.topIdx]
theorem shape_sB1 (R : DataRead) (φ : Future) (a : Nat) (p : Pos) : (sB1 R φ a).shape p = none := by
  show ((FrameJ2.closureJ2 R φ a).setAt (.bind 1 1) fun _ => .moved).shape p = none
  rw [SState.shape_setAt']; exact FrameJ2.closureJ2_shape R φ a p

/-- The decisions (b)'s runs read. -/
structure DecB (D : Decisions) : Prop where
  flBody : D.flags RA bodyB = (false, false)
  flSucc : D.flags RA succN = (false, false)
  dK : D.declOf RA succN = .other
  flN : D.flags RA (.place (.var 0)) = (false, false)
  pdN : D.placeDecl RA (.var 0) = .other
  cp : D.copy .other = false
  flInner : D.flags RB1 innerB = (false, false)
  dF : D.declOf RB1 lamB = dFA
  flLam : D.flags RB1 lamB = (false, false)
  srt : D.piSort RB1 (.pi [⟨"x"⟩] [.nat] .nat) = 1
  td1 : D.typeDecl RB1 .nat = .other
  td2 : D.typeDecl (.other :: RB1) .nat = .other
  pdK : D.placeDecl RB1 (.var 0) = .other
  flClone : D.flags RLB (.prim "clone" [.place (.var 2)]) = (false, false)
  flCall : D.flags RB2 callB = (false, false)

/-- The binders and codomain the `.fix` clause reads (b)'s λ's signature at, in `B2`'s body. -/
noncomputable def fbB (K : RunCtx) (ρ : Assignment) (φ : Future) (a : Nat) : List PBind × PBind :=
  (bindsOf K ρ φ (sB1 K.dm.read φ a) [.nat],
    fixCod K ρ φ (sB1 K.dm.read φ a) (bindsOf K ρ φ (sB1 K.dm.read φ a) [.nat]) ([Term.nat].map Term.isRefTy) .nat,
    K.D.typeDecl (K.D.teleDecls (scopeOf (sB1 K.dm.read φ a)) [.nat]) .nat)

/-- **(b)'s λ's function** (the reference's, formed from the forming state BEFORE the capture's move). -/
noncomputable def gB (K : RunCtx) (ρ : Assignment) (φ : Future) (a : Nat) : List Sem → Option BodyOut :=
  fixBodyU K ρ φ (fbB K ρ φ a) (sB1 K.dm.read φ a) psI outI 0 (.prim "clone" [.place (.var 2)])

open Classical in
/-- **(b)'s λ's function at every number**: its body reads `k` (a copy, `clone`) where the closure was formed: `a + 1`. -/
theorem gB_at (K : RunCtx) (hd : DecB K.D) (ρ : Assignment) (φ : Future) (a x : Nat) :
    gB K ρ φ a [.el0 Nat x] = some ⟨.el0 Nat (a + 1), [], none⟩ := by
  have hpd : K.D.paramDecls RB1 [.nat] = [.other] := by simp [Decisions.paramDecls, Decisions.teleDecls, hd.td1]
  have hfb : (fbB K ρ φ a).1 = [(fun _ => .plain TyM.nat, .other)] := ColumnI.bindsOf_nat K ρ φ (sB1 K.dm.read φ a) hpd
  have hcd : (fbB K ρ φ a).2.2 = .other := by
    show K.D.typeDecl (K.D.teleDecls RB1 [.nat]) .nat = .other
    simp [Decisions.teleDecls, hd.td1, hd.td2]
  generalize hs₂ : ((sB1 K.dm.read φ a).under.pushBind unitSlot).pushBind (FrameJ2.nBind x) = s₂
  have hst : ([Sem.el0 Nat x].zip psI).foldl (fixStep (fbB K ρ φ a))
      ((sB1 K.dm.read φ a).under.pushBind unitSlot, [], []) = (s₂, [.el0 Nat x], []) := by
    rw [← hs₂]
    simp only [psI, List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil, fixStep, hfb,
      Bool.false_eq_true, if_false, List.length_nil, List.getElem?_cons_zero, List.nil_append]
    rfl
  have henv : s₂.env = [{}, {}, { binds := [unitSlot, { FrameJ2.nBind a with val := fun _ => .moved }, kB a, unitSlot,
      FrameJ2.nBind x] }] := by
    rw [← hs₂]; simp [SState.pushBind, SState.under, env_sB1, SState.topIdx]
  have hsh : ∀ p, s₂.shape p = none := fun p => by
    rw [← hs₂]; show (p.down?.bind (sB1 K.dm.read φ a).shape) = none
    cases p.down? with
    | none => rfl
    | some q => exact shape_sB1 K.dm.read φ a q
  unfold gB fixBodyU fixBodyWith
  dsimp only
  rw [hst]
  dsimp only
  rw [hcd, fnErasedD_other, SM.bodyRun_false]
  have hsc : scopeOf s₂ = RLB := by unfold scopeOf; rw [henv]; rfl
  rw [runT_clone K ρ φ true _ _ s₂ (by rw [hsc]; exact hd.flClone)]
  simp only [SM.headOf, blockHead?]
  have hres : resolve s₂ (.var 2) = some (.bind 2 2, []) := by
    unfold resolve; simp [SState.varPos, henv, SState.topIdx, Place.steps]
  rw [readCopy_nat K φ s₂ 2 (.bind 2 2) (a + 1) (funext hsh) hres (live_nb s₂ hsh)
    (fun ψ => by simp [SState.valAt, henv, kB]) (by simp [SState.tyAt, henv, kB]; rfl)]
  dsimp only
  rw [live_nb s₂ hsh, List.filter_nil, if_pos (by unfold EndsOk; exact trivial)]
  rfl

theorem gB_tot (K : RunCtx) (hd : DecB K.D) (ρ : Assignment) (φ : Future) (a : Nat) :
    ∀ args, DomMembers K.dm.read psI args →
      ∃ o, gB K ρ φ a args = some o ∧ OutGood K.dm.read psI outI args o ∧
        o.finals.length = (psI.filter (·.isRef)).length := by
  intro args ha
  obtain ⟨m, rfl⟩ := ColumnR.domMembers_one ha
  refine ⟨_, gB_at K hd ρ φ a m, ⟨⟨a + 1, rfl⟩, fun i d hi hd' => ?_⟩, rfl⟩
  rcases i with _ | i
  · simp [psI] at hi; subst hi; cases hd'
  · simp [psI] at hi

theorem gB_mem (K : RunCtx) (hd : DecB K.D) (ρ : Assignment) (φ : Future) (a : Nat) :
    closureAt K.dm.read 1 φ psI outI (gB K ρ φ a) ∈ₛ[K.dm.read] piTyAt K.dm.read 1 psI outI :=
  closure_mem_of_total' K.dm.read 1 φ psI outI _ ⟨Nat.le_refl 1, by omega⟩ rfl (fun _ _ => Nat.le_refl 1)
    (gB_tot K hd ρ φ a)

theorem pd_RB1 (K : RunCtx) (hd : DecB K.D) : K.D.paramDecls RB1 [.nat] = [.other] := by
  simp [Decisions.paramDecls, Decisions.teleDecls, hd.td1]

/-- **The capture**: forming (b)'s λ accesses `k` (no borrow: no step) and MOVES it (a number is not a copy). -/
theorem fixMoves_lamB (K : RunCtx) (hd : DecB K.D) (φ : Future) (a : Nat) :
    fixMoves K lamB (sB1 K.dm.read φ a) = (sB1 K.dm.read φ a).setAt (.bind 1 2) fun _ => .moved := by
  unfold fixMoves
  rw [show capOrder lamB = [0] from rfl]
  simp only [List.foldl_cons, List.foldl_nil, capStep]
  rw [show (sB1 K.dm.read φ a).varPos 0 = some (.bind 1 2) by simp [SState.varPos, env_sB1, SState.topIdx]]
  dsimp only
  rw [Attack.access_noShape _ (funext (shape_sB1 K.dm.read φ a))]
  rw [show scopeOf (sB1 K.dm.read φ a) = RB1 from rfl, hd.pdK, hd.cp]
  rfl

/-- **(i) at `let f = λ(x : Nat) : Nat => clone(k)`**: the `.fix` run SUCCEEDS: the closure of `gB` at
`Π(x : Nat). Nat`, `k` moved. -/
theorem runT_lamB (K : RunCtx) (hd : DecB K.D) (ρ : Assignment) (φ : Future) (tl : Bool) (hint : TyS) (a : Nat) :
    runT K ρ φ tl hint lamB (sB1 K.dm.read φ a) =
      some ((closureAt K.dm.read 1 φ psI outI (gB K ρ φ a), .plain (piTyAt K.dm.read 1 psI outI)),
        (sB1 K.dm.read φ a).setAt (.bind 1 2) fun _ => .moved) := by
  have hsrt : fixSort K (sB1 K.dm.read φ a) [⟨"x"⟩] [.nat] .nat = 1 := hd.srt
  have hty : fixTy K ρ φ (sB1 K.dm.read φ a) [⟨"x"⟩] [.nat] .nat = piTyAt K.dm.read 1 psI outI := by
    unfold fixTy; rw [hsrt, ColumnI.runDoms_nat K ρ φ (sB1 K.dm.read φ a) (pd_RB1 K hd), ColumnI.codOf_nat]
  have hclo : fixClo K ρ φ (sB1 K.dm.read φ a) [⟨"x"⟩] [.nat] .nat none (.prim "clone" [.place (.var 2)]) =
      closureAt K.dm.read 1 φ psI outI (gB K ρ φ a) := by
    unfold fixClo gB fbB
    rw [hsrt, ColumnI.runDoms_nat K ρ φ (sB1 K.dm.read φ a) (pd_RB1 K hd), ColumnI.codOf_nat, fixG_none]
    rfl
  have hcap : FoldOk (capStep K) (CapOk K φ) (capOrder lamB) (sB1 K.dm.read φ a) := by
    rw [show capOrder lamB = [0] from rfl]
    refine ⟨?_, trivial⟩
    unfold CapOk
    rw [show (sB1 K.dm.read φ a).varPos 0 = some (.bind 1 2) by simp [SState.varPos, env_sB1, SState.topIdx]]
    intro k hk; rw [live_nb _ (shape_sB1 K.dm.read φ a)] at hk; exact absurd hk (Nat.not_lt_zero _)
  have hrun := run_fix_of_mem (K := K) (ρ := ρ) (φ := φ) tl hint ⟨"_"⟩ [⟨"x"⟩] [.nat] .nat none
    (.prim "clone" [.place (.var 2)]) (sB1 K.dm.read φ a) hd.flLam hcap
    (by rw [hty, hclo]; exact gB_mem K hd ρ φ a)
  show runT K ρ φ tl hint (.fix ⟨"_"⟩ [⟨"x"⟩] [.nat] .nat none (.prim "clone" [.place (.var 2)])) _ = _
  rw [hrun, hclo, hty, show (Term.fix ⟨"_"⟩ [⟨"x"⟩] [.nat] .nat none (.prim "clone" [.place (.var 2)])) = lamB from rfl,
    fixMoves_lamB K hd φ a]

/-- **A copy read of a closure at `Π(x : Nat). Nat`** (a state with no borrow and no live label): the state kept. -/
theorem readCopy_clo (K : RunCtx) (φ : Future) (s : SState) (i : Nat) (pos : Pos) (g : List Sem → Option BodyOut)
    (hmem : closureAt K.dm.read 1 φ psI outI g ∈ₛ[K.dm.read] piTyAt K.dm.read 1 psI outI)
    (hsh : s.shape = fun _ => none) (hres : resolve s (.var i) = some (pos, [])) (hll : s.liveLabels = [])
    (hval : ∀ ψ, s.valAt pos ψ = closureAt K.dm.read 1 φ psI outI g)
    (hty : s.tyAt pos = .plain (piTyAt K.dm.read 1 psI outI)) :
    SM.guarded (ContentOk K φ (.var i)) (readPlace K φ (.var i) true) s =
      some ((closureAt K.dm.read 1 φ psI outI g, .plain (piTyAt K.dm.read 1 psI outI)), s) := by
  have hok : ContentOk K φ (.var i) s := by
    unfold ContentOk; rw [hres]; intro k hk; rw [hll] at hk; exact absurd hk (Nat.not_lt_zero _)
  rw [SM.guarded_of hok]
  have hco : contentOf K φ (.var i) s = some ((closureAt K.dm.read 1 φ psI outI g, s.tyAt pos, pos, []), s) := by
    unfold contentOf; rw [hres]; dsimp only; rw [Attack.access_noShape s hsh, hval]; rfl
  have hwh := closureAt1_whole _ _ _ _ _ hmem
  simp only [readPlace, hco, bind, Option.bind, if_neg (Classical.not_not.2 hwh), hty, ReadGood]
  have hm' : closureAt K.dm.read 1 φ psI outI g ∈ₛ[K.dm.read] (TyS.plain (piTyAt K.dm.read 1 psI outI)).m := hmem
  simp only [hm', true_or, not_true_eq_false, if_false, if_true]
  rfl

/-- `B2`'s body after `let f = λ…` (`n`, `k` moved). -/
noncomputable def sB2 (R : DataRead) (φ : Future) (a : Nat) (c : Sem) : SState :=
  ((sB1 R φ a).setAt (.bind 1 2) fun _ => .moved).pushBind
    { ty := .plain (piTyAt R 1 psI outI), val := fun _ => c, decl := dFA }

theorem shape_sB2 (R : DataRead) (φ : Future) (a : Nat) (c : Sem) (p : Pos) : (sB2 R φ a c).shape p = none := by
  show ((sB1 R φ a).setAt (.bind 1 2) fun _ => .moved).shape p = none
  rw [SState.shape_setAt']; exact shape_sB1 R φ a p

open Classical in
/-- **(iii) at (b): the call `f(Z)` through the local**: `a + 1` at `Nat`, the state the call point's. -/
theorem runT_callB (K : RunCtx) (hd : DecB K.D) (ρ : Assignment) (φ : Future) (tl : Bool) (hint : TyS) (a : Nat) :
    runT K ρ φ tl hint callB (sB2 K.dm.read φ a (closureAt K.dm.read 1 φ psI outI (gB K ρ φ a))) =
      some ((.el0 Nat (a + 1), .plain TyM.nat), sB2 K.dm.read φ a (closureAt K.dm.read 1 φ psI outI (gB K ρ φ a))) := by
  generalize hs : sB2 K.dm.read φ a (closureAt K.dm.read 1 φ psI outI (gB K ρ φ a)) = s
  have henv : s.env = [{}, { binds := [unitSlot, { FrameJ2.nBind a with val := fun _ => .moved },
      { kB a with val := fun _ => .moved },
      { ty := .plain (piTyAt K.dm.read 1 psI outI), val := fun _ => closureAt K.dm.read 1 φ psI outI (gB K ρ φ a),
        decl := dFA }] }] := by
    rw [← hs]; simp [sB2, SState.pushBind, SState.setAt, env_sB1, SState.topIdx]
  have hsh : ∀ p, s.shape p = none := fun p => by rw [← hs]; exact shape_sB2 _ _ _ _ p
  have hsc : scopeOf s = RB2 := by unfold scopeOf; rw [henv]; rfl
  have hhead := readCopy_clo K φ s 0 (.bind 1 3) (gB K ρ φ a) (gB_mem K hd ρ φ a) (funext hsh)
    (by unfold resolve; simp [SState.varPos, henv, SState.topIdx, Place.steps]) (live_nb s hsh)
    (fun ψ => by simp [SState.valAt, henv]) (by simp [SState.tyAt, henv])
  show runT K ρ φ tl hint (.call (.place (.var 0)) [.zero] false) s = _
  rw [runT]
  show SM.erasedIf (K.D.flags (scopeOf s) callB) _ s = _
  rw [hsc, hd.flCall]
  simp only [SM.erasedIf, SM.stmtIf, Bool.false_eq_true, if_false, SM.headOf, blockHead?]
  have hb1 : ∀ (f : Res → SM Res), (SM.guarded (ContentOk K φ (.var 0)) (readPlace K φ (.var 0) true) >>= f) s =
      f (closureAt K.dm.read 1 φ psI outI (gB K ρ φ a), .plain (piTyAt K.dm.read 1 psI outI)) s := fun f => by
    simp only [bind, hhead]
  have hfl1 : (K.D.flags RB2 callB).1 = false := by rw [hd.flCall]
  rw [hb1, show (Term.place (Place.var 0)).call [Term.zero] false = callB from rfl, hfl1]
  have hra : runArgs K ρ φ false (piTyAt K.dm.read 1 psI outI) [] [Term.zero] s =
      some ([(.el0 Nat 0, .plain TyM.nat)], s) := by
    rw [runArgs]
    have hh : Term.zero.argHinted = false := rfl
    simp only [hh, Bool.false_eq_true, if_false, Bool.false_and]
    simp only [bind, SM.stmtIf, if_false, Bool.false_eq_true, runT_zero, runArgs, pure]
  have hb2 : ∀ (f : List Res → SM Res),
      (runArgs K ρ φ false (piTyAt K.dm.read 1 psI outI) [] [Term.zero] >>= f) s = f [(.el0 Nat 0, .plain TyM.nat)] s :=
    fun f => by simp only [bind, hra]
  rw [show (TyS.plain (piTyAt K.dm.read 1 psI outI)).m = piTyAt K.dm.read 1 psI outI from rfl, hb2]
  rw [if_pos ⟨ColumnJ.borrowArgsTyped_unlabelled _ _ _ _ (fun x hx => by simp at hx; subst hx; rfl),
    curCallOk_of_not_gfn (fun _ => rfl)⟩]
  obtain ⟨s', hs'⟩ := closure_apply' K.dm.read 1 φ psI outI (gB K ρ φ a) ⟨Nat.le_refl 1, by omega⟩ rfl
    (fun _ _ => Nat.le_refl 1) (gB_tot K hd ρ φ a) [(.el0 Nat 0, .plain TyM.nat)] s
    ⟨.el0 Nat (a + 1), [], none⟩ (ColumnR.domMembers_nat K.dm.read 0)
    (fun i d hd' => by rcases i with _ | i <;> simp [psI] at hd'; subst hd'; exact Nat.le_refl 1)
    trivial (gB_at K hd ρ φ a 0)
  have hss := ColumnJ.callOf_unlabelled_state _ _ _ _ _ _ hs' (fun x hx => by simp at hx; subst hx; rfl) rfl
  subst hss
  exact hs'

theorem shape_dropLast_nb (s : SState) (h : ∀ p, s.shape p = none) (p : Pos) : s.dropLast.shape p = none := by
  simp only [SState.dropLast]; split <;> simp [h]

/-- `let k = S(n)`'s bound term: `a + 1`, `n` moved. -/
theorem runT_succN (K : RunCtx) (hd : DecB K.D) (ρ : Assignment) (φ : Future) (a : Nat) :
    runT K ρ φ false (.plain .err) succN (FrameJ2.closureJ2 K.dm.read φ a) =
      some ((.el0 Nat (a + 1), .plain TyM.nat), (FrameJ2.closureJ2 K.dm.read φ a).setAt (.bind 1 1) fun _ => .moved) := by
  have hP := CallJ2.refP_closureJ2 K.dm.read φ a
  rw [show succN = .succ (.place (.var 0)) from rfl, runT_succ false _ _ _ (by rw [hP.scope]; exact hd.flSucc)]
  have hu : (Term.place (Place.var 0)).succHint = .plain TyM.err := rfl
  have hrv := runT_varMove K ρ φ false (.plain TyM.err) _ 0 (.bind 1 1) a (by rw [hP.scope]; exact hd.flN)
    (by rw [hP.scope]; exact (congrArg K.D.copy hd.pdN).trans hd.cp) (funext hP.shape) hP.resolve0 hP.live
    (fun ψ => by simp [SState.valAt, FrameJ2.closureJ2_env, FrameJ2.nBind]) hP.tyN
  rw [hu]
  have hm : Sem.el0 Nat (a + 1) ∈ₛ[K.dm.read] (TyS.plain TyM.nat).m := ⟨a + 1, rfl⟩
  simp only [SM.strictS, bind, hrv, Sem.succ_el0, pure]
  simp [hm]

/-- **(i) at (b): the reference's run of `B2`'s body SUCCEEDS with the checker's value** (`S(n)`'s, at `n ↦ a`): `a + 1`
at `Nat`. -/
theorem runT_bodyB (K : RunCtx) (hd : DecB K.D) (ρ : Assignment) (φ : Future) (tl : Bool) (hint : TyS) (a : Nat) :
    runT K ρ φ tl hint bodyB (FrameJ2.closureJ2 K.dm.read φ a) =
      some ((.el0 Nat (a + 1), .plain TyM.nat),
        (sB2 K.dm.read φ a (closureAt K.dm.read 1 φ psI outI (gB K ρ φ a))).dropLast.dropLast) := by
  have hsh2 := shape_sB2 K.dm.read φ a (closureAt K.dm.read 1 φ psI outI (gB K ρ φ a))
  have hinner : runT K ρ φ tl (tailHint tl hint) innerB (sB1 K.dm.read φ a) =
      some ((.el0 Nat (a + 1), .plain TyM.nat), (sB2 K.dm.read φ a (closureAt K.dm.read 1 φ psI outI (gB K ρ φ a))).dropLast) :=
    runT_letIn_nb K ρ φ tl _ ⟨"f"⟩ lamB callB (sB1 K.dm.read φ a) dFA _ _ _ _ _ hd.flInner hd.dF
      (runT_lamB K hd ρ φ false _ a) rfl (runT_callB K hd ρ φ tl _ a) (funext hsh2) (live_nb _ hsh2)
  exact runT_letIn_nb K ρ φ tl hint ⟨"k"⟩ succN innerB _ .other _ _ _ _ _ hd.flBody hd.dK (runT_succN K hd ρ φ a) rfl
    hinner (funext (shape_dropLast_nb _ hsh2)) (live_nb _ (shape_dropLast_nb _ hsh2))

/-! ## (ii) at (b): the checker's closure value, with its capture -/

/-- The decisions the checker's closure value's meaning reads (its code from the captures' frame `[k]`, scope `[other]`). -/
structure DecB0 (D : Decisions) : Prop where
  flLam : D.flags [.other] lamB = (false, false)
  srt : D.piSort [.other] (.pi [⟨"x"⟩] [.nat] .nat) = 1
  td1 : D.typeDecl [.other] .nat = .other
  td2 : D.typeDecl [.other, .other] .nat = .other
  pdK : D.placeDecl [.other] (.var 0) = .other
  cp : D.copy .other = false
  flClone : D.flags RLB0 (.prim "clone" [.place (.var 2)]) = (false, false)

/-- The checker's closure's frame: the capture `k ↦ a + 1` at its recorded type. -/
noncomputable def sK (a : Nat) : SState := stateOf 0 [kB a]

noncomputable def fbK (K : RunCtx) (ρ : Assignment) (φ : Future) (a : Nat) : List PBind × PBind :=
  (bindsOf K ρ φ (sK a) [.nat],
    fixCod K ρ φ (sK a) (bindsOf K ρ φ (sK a) [.nat]) ([Term.nat].map Term.isRefTy) .nat,
    K.D.typeDecl (K.D.teleDecls (scopeOf (sK a)) [.nat]) .nat)

/-- The CHECKER's closure's function (`meanV (.clo [S(σ0)] lamB [(other, Nat)])`'s: the code run from the captures). -/
noncomputable def gK (K : RunCtx) (ρ : Assignment) (φ : Future) (a : Nat) : List Sem → Option BodyOut :=
  fixBodyU K ρ φ (fbK K ρ φ a) (sK a) psI outI 0 (.prim "clone" [.place (.var 2)])

theorem pd_K (K : RunCtx) (hd : DecB0 K.D) : K.D.paramDecls [.other] [.nat] = [.other] := by
  simp [Decisions.paramDecls, Decisions.teleDecls, hd.td1]

open Classical in
theorem gK_at (K : RunCtx) (hd : DecB0 K.D) (ρ : Assignment) (φ : Future) (a x : Nat) :
    gK K ρ φ a [.el0 Nat x] = some ⟨.el0 Nat (a + 1), [], none⟩ := by
  have hfb : (fbK K ρ φ a).1 = [(fun _ => .plain TyM.nat, .other)] := ColumnI.bindsOf_nat K ρ φ (sK a) (pd_K K hd)
  have hcd : (fbK K ρ φ a).2.2 = .other := by
    show K.D.typeDecl (K.D.teleDecls [.other] [.nat]) .nat = .other
    simp [Decisions.teleDecls, hd.td1, hd.td2]
  generalize hs₂ : ((sK a).under.pushBind unitSlot).pushBind (FrameJ2.nBind x) = s₂
  have hst : ([Sem.el0 Nat x].zip psI).foldl (fixStep (fbK K ρ φ a))
      ((sK a).under.pushBind unitSlot, [], []) = (s₂, [.el0 Nat x], []) := by
    rw [← hs₂]
    simp only [psI, List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil, fixStep, hfb,
      Bool.false_eq_true, if_false, List.length_nil, List.getElem?_cons_zero, List.nil_append]
    rfl
  have henv : s₂.env = [{}, { binds := [kB a, unitSlot, FrameJ2.nBind x] }] := by
    rw [← hs₂]; simp [sK, stateOf, SState.pushBind, SState.under, SState.topIdx]
  have hsh : ∀ p, s₂.shape p = none := fun p => by
    rw [← hs₂]; show (p.down?.bind (sK a).shape) = none
    cases p.down? <;> rfl
  unfold gK fixBodyU fixBodyWith
  dsimp only
  rw [hst]
  dsimp only
  rw [hcd, fnErasedD_other, SM.bodyRun_false]
  have hsc : scopeOf s₂ = RLB0 := by unfold scopeOf; rw [henv]; rfl
  rw [runT_clone K ρ φ true _ _ s₂ (by rw [hsc]; exact hd.flClone)]
  simp only [SM.headOf, blockHead?]
  have hres : resolve s₂ (.var 2) = some (.bind 1 0, []) := by
    unfold resolve; simp [SState.varPos, henv, SState.topIdx, Place.steps]
  rw [readCopy_nat K φ s₂ 2 (.bind 1 0) (a + 1) (funext hsh) hres (live_nb s₂ hsh)
    (fun ψ => by simp [SState.valAt, henv, kB]) (by simp [SState.tyAt, henv, kB]; rfl)]
  dsimp only
  rw [live_nb s₂ hsh, List.filter_nil, if_pos (by unfold EndsOk; exact trivial)]
  rfl

open Classical in
/-- **(ii) at (b): the relation's meaning clause at the binding `f` HOLDS, with a capture.** The checker binds
`clo [S(σ0)] lamB [(other, Nat)]` (the code: `capture` renumbers the body's `#2` to the capture's `#2`); at `ρ σ0 = a` and
EVERY future its meaning is its code run from the captures' frame `stateOf 0 [k ↦ a + 1]`: the reference's closure,
formed from `B2`'s state before `k`'s move. -/
theorem meanV_lamB_eq (K : RunCtx) (hd : DecB K.D) (hd0 : DecB0 K.D) (ρ : Assignment) (φ ψ : Future) (a : Nat)
    (hρ : ρ 0 = .el0 Nat a) :
    meanV K ρ ψ (.plain .err) (.clo [.succ (.abs 0)] lamB [(.other, .tNat)]) =
      closureAt K.dm.read 1 φ psI outI (gB K ρ φ a) := by
  have hcv : capsVals K ρ ψ [.succ (.abs 0)] = [.el0 Nat (a + 1)] := by
    simp only [capsVals, meanV, hρ, Sem.succ_el0]
  have hct : capsTys K ρ ψ [(.other, .tNat)] = [(.other, .plain TyM.nat)] := by
    simp only [capsTys, meanV]; rfl
  have hsK : stateOf 0 (capsState [.el0 Nat (a + 1)] [(.other, .plain TyM.nat)]) = sK a := rfl
  have hok : CapsOk K.dm.read [.el0 Nat (a + 1)] [(.other, .plain TyM.nat)] := ⟨⟨a + 1, rfl⟩, trivial⟩
  rw [meanV]  -- REFOUND (lead99): meanV at the closure by its equation
  show (if CapsOk K.dm.read (capsVals K ρ ψ [.succ (.abs 0)]) (capsTys K ρ ψ [(.other, .tNat)]) then
      (match runT K ρ ψ false (.plain TyM.err) lamB
          (stateOf 0 (capsState (capsVals K ρ ψ [.succ (.abs 0)]) (capsTys K ρ ψ [(.other, .tNat)]))) with
        | some ((v, _), _) => v
        | none => .err)
    else .err) = _
  rw [hcv, hct, if_pos hok, hsK]
  have hsrt : fixSort K (sK a) [⟨"x"⟩] [.nat] .nat = 1 := hd0.srt
  have hty : fixTy K ρ ψ (sK a) [⟨"x"⟩] [.nat] .nat = piTyAt K.dm.read 1 psI outI := by
    unfold fixTy; rw [hsrt, ColumnI.runDoms_nat K ρ ψ (sK a) (pd_K K hd0), ColumnI.codOf_nat]
  have hclo : fixClo K ρ ψ (sK a) [⟨"x"⟩] [.nat] .nat none (.prim "clone" [.place (.var 2)]) =
      closureAt K.dm.read 1 ψ psI outI (gK K ρ ψ a) := by
    unfold fixClo gK fbK
    rw [hsrt, ColumnI.runDoms_nat K ρ ψ (sK a) (pd_K K hd0), ColumnI.codOf_nat, fixG_none]
    rfl
  have hmem : closureAt K.dm.read 1 ψ psI outI (gK K ρ ψ a) ∈ₛ[K.dm.read] piTyAt K.dm.read 1 psI outI := by
    refine closure_mem_of_total' K.dm.read 1 ψ psI outI _ ⟨Nat.le_refl 1, by omega⟩ rfl (fun _ _ => Nat.le_refl 1) ?_
    intro args ha
    obtain ⟨m, rfl⟩ := ColumnR.domMembers_one ha
    refine ⟨_, gK_at K hd0 ρ ψ a m, ⟨⟨a + 1, rfl⟩, fun i d hi hd' => ?_⟩, rfl⟩
    rcases i with _ | i
    · simp [psI] at hi; subst hi; cases hd'
    · simp [psI] at hi
  have hcap : FoldOk (capStep K) (CapOk K ψ) (capOrder lamB) (sK a) := by
    rw [show capOrder lamB = [0] from rfl]
    refine ⟨?_, trivial⟩
    unfold CapOk
    rw [show (sK a).varPos 0 = some (.bind 0 0) by simp [sK, stateOf, SState.varPos, SState.topIdx]]
    intro k hk
    rw [live_nb (sK a) (fun p => rfl)] at hk; exact absurd hk (Nat.not_lt_zero _)
  have hrun := run_fix_of_mem (K := K) (ρ := ρ) (φ := ψ) false (.plain TyM.err) ⟨"_"⟩ [⟨"x"⟩] [.nat] .nat none
    (.prim "clone" [.place (.var 2)]) (sK a) hd0.flLam hcap (by rw [hty, hclo]; exact hmem)
  rw [show lamB = .fix ⟨"_"⟩ [⟨"x"⟩] [.nat] .nat none (.prim "clone" [.place (.var 2)]) from rfl, hrun, hclo]
  dsimp only
  exact Top.RT.closureAt_nat_congr _ ψ φ _ _ (fun m => by rw [gK_at K hd0, gB_at K hd])
    (fun m o h => by rw [gK_at K hd0] at h; cases h; rfl)

/-! ## The decisions, at every table aligned with the checker (kernel evaluation, the state free) -/

section
open Ochr.Meaning.Regress.GenNeutralContent (isOk outVal runs_out)
open Ochr.Meaning.Steps.Form.ColumnC.Aux (flagsRun isOther isOther_eq)
set_option maxRecDepth 100000
set_option maxHeartbeats 4000000

theorem fl_of {D : Decisions} {st : MState} (hd : DecTab D st) (sc : List DeclInfo) (t : Term) (fl : Bool × Bool)
    (ho : isOk (flagsRun t) (scopeState st sc) 1000 = true) (hv : outVal (flagsRun t) (scopeState st sc) 1000 = fl) :
    D.flags sc t = fl := by
  rw [hd.flags 100 sc t _ 1000 _ (runs_out (flagsRun t) _ 1000 ho), hv]
theorem pd_of {D : Decisions} {st : MState} (hd : DecTab D st) (sc : List DeclInfo) (p : Place)
    (ho : isOk (ColumnR.Aux.pdRun p) (scopeState st sc) 1000 = true)
    (hv : isOther (outVal (ColumnR.Aux.pdRun p) (scopeState st sc) 1000) = true) : D.placeDecl sc p = .other :=
  (hd.placeDecl 100 sc p _ 1000 _ (runs_out (ColumnR.Aux.pdRun p) _ 1000 ho)).trans (isOther_eq hv)
theorem td_of {D : Decisions} {st : MState} (hd : DecTab D st) (sc : List DeclInfo)
    (ho : isOk (ColumnI.Aux.typeDeclRun .nat) (scopeState st sc) 1000 = true)
    (hv : isOther (outVal (ColumnI.Aux.typeDeclRun .nat) (scopeState st sc) 1000) = true) : D.typeDecl sc .nat = .other :=
  (hd.typeDecl 100 sc .nat _ 1000 _ (runs_out (ColumnI.Aux.typeDeclRun .nat) _ 1000 ho)).trans (isOther_eq hv)
theorem srt_of {D : Decisions} {st : MState} (hd : DecTab D st) (sc : List DeclInfo)
    (ho : isOk (ColumnI.Aux.piSortRun (.pi [⟨"x"⟩] [.nat] .nat)) (scopeState st sc) 1000 = true)
    (hv : outVal (ColumnI.Aux.piSortRun (.pi [⟨"x"⟩] [.nat] .nat)) (scopeState st sc) 1000 = 1) :
    D.piSort sc (.pi [⟨"x"⟩] [.nat] .nat) = 1 := by
  rw [hd.piSort 100 sc _ _ 1000 _ (runs_out (ColumnI.Aux.piSortRun _) _ 1000 ho), hv]
theorem dOf_of {D : Decisions} {st : MState} (hd : DecTab D st) (sc : List DeclInfo) (t : Term) (d : DeclInfo)
    (ho : isOk (Aux.dOfRun t) (scopeState st sc) 1000 = true) (hv : outVal (Aux.dOfRun t) (scopeState st sc) 1000 = d) :
    D.declOf sc t = d :=
  (hd.declOf 100 sc t _ 1000 _ (runs_out (Aux.dOfRun t) _ 1000 ho)).trans hv

/-- **Every decision (b)'s runs read, at every aligned table** (PROVED). -/
theorem decsB_of {D : Decisions} {st : MState} (hd : DecTab D st) : DecB D ∧ DecB0 D := by
  have hcp := (decs_of hd).1.toDecLam.cp
  refine ⟨⟨fl_of hd _ _ _ (by rfl) (by rfl), fl_of hd _ _ _ (by rfl) (by rfl),
    (hd.declOf 100 RA succN _ 1000 _ (runs_out (Aux.dOfRun succN) _ 1000 (by rfl))).trans (isOther_eq (by rfl)),
    fl_of hd _ _ _ (by rfl) (by rfl), pd_of hd _ _ (by rfl) (by rfl), hcp,
    fl_of hd _ _ _ (by rfl) (by rfl), dOf_of hd _ _ _ (by rfl) (by rfl), fl_of hd _ _ _ (by rfl) (by rfl),
    srt_of hd _ (by rfl) (by rfl), td_of hd _ (by rfl) (by rfl), td_of hd _ (by rfl) (by rfl),
    pd_of hd _ _ (by rfl) (by rfl), fl_of hd _ _ _ (by rfl) (by rfl), fl_of hd _ _ _ (by rfl) (by rfl)⟩,
    ⟨fl_of hd _ _ _ (by rfl) (by rfl), srt_of hd _ (by rfl) (by rfl), td_of hd _ (by rfl) (by rfl),
    td_of hd _ (by rfl) (by rfl), pd_of hd _ _ (by rfl) (by rfl), hcp, fl_of hd _ _ _ (by rfl) (by rfl)⟩⟩
end

/-- **(b), the reference's run of `B2`'s body, at every table aligned with the checker** (PROVED; no named fact). -/
theorem runT_bodyB_tab (K : RunCtx) {st : MState} (hdt : DecTab K.D st) (ρ : Assignment) (φ : Future) (tl : Bool)
    (hint : TyS) (a : Nat) :
    runT K ρ φ tl hint bodyB (FrameJ2.closureJ2 K.dm.read φ a) =
      some ((.el0 Nat (a + 1), .plain TyM.nat),
        (sB2 K.dm.read φ a (closureAt K.dm.read 1 φ psI outI (gB K ρ φ a))).dropLast.dropLast) :=
  runT_bodyB K (decsB_of hdt).1 ρ φ tl hint a

/-- **(ii) at (b), at every aligned table** (PROVED). -/
theorem meanV_lamB_tab (K : RunCtx) {st : MState} (hdt : DecTab K.D st) (ρ : Assignment) (φ ψ : Future) (a : Nat)
    (hρ : ρ 0 = .el0 Nat a) :
    meanV K ρ ψ (.plain .err) (.clo [.succ (.abs 0)] lamB [(.other, .tNat)]) =
      closureAt K.dm.read 1 φ psI outI (gB K ρ φ a) :=
  meanV_lamB_eq K (decsB_of hdt).1 (decsB_of hdt).2 ρ φ ψ a hρ

end Ochr.Meaning.Steps.Form.CloSmall
