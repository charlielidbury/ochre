import Ochr.Test
import Ochr.Meaning.Steps.Master
import Ochr.Meaning.Steps.MasterPlace
import Ochr.Meaning.Strict.Witness
import Ochr.Meaning.Regress.GenNeutralContent
import Ochr.Meaning.Attack.RunEqs
import Ochr.Meaning.Steps.CallStep

/-!
# The relation's sites clause after a borrow-typed match's join (lead74, RULING-74-SITES; lead75; docs/31 D386)

`W1 : Nat := (let y = 1; let ry = &y; let k = Z; let r = match k { Z => ry, S _ => ry }; clone(*r))`, accepted (the
Nat-only twin of `Regress/DanglingMark.lean`'s `V1`, whose match has the same shape). The match's declared type is a
borrow, and both arms move `ry`, so the checker's static ends (`joinEnds`, rule 2) reserve a label (`1`) and mark `ry`'s
lent place `y` for it before the arm (`y = lent_1 loan_0`), and after the join hand the marks to the result's label, the
arm's own `0` (`y = lent_0 loan_0`). The checker counts one site of `0` there, the FILL (`Value.sitesOf`: a loan of `l`
inside a fill over `l` is not a site). Before the model's tenth named change (docs/31 D386) the reference kept `0`'s
loan site at `y` (made by `borrowPlace`) and its join APPENDED the snapshot's fill (`entryLend`): two sites, so the
relation's `sites` clause failed after the join at every reference state the run reached from a related, good start,
and the step for a match was FALSE at `W1` (`not_evalAt`, `not_allSteps`, every hypothesis proved: built at
`spine-lead74` 7fb257374 and deleted with the old model). Since the change, the join absorbs the result label's own
loans beneath the fills it adds (`absorbedBy`), as the checker does.

The checker's side here is evaluated by the kernel from hand-written states, each tied by a `#guard` to the state the
real checker recorded on the real program. Everything below is PROVED (standard axioms):
* THE ACCEPTANCE INSTANCE: the reference's run of the match from its start state `sR0` (`run_sR0`) ends in `sR4`, label
  `0` lent at `y` as a fill only, and `sR4` is related to the checker's state after the join (`rel_E`, `out_rel_W1`);
* THE RECORD: the old lend as a local definition (`entryLendOld`) leaves `sR4old` (a loan AND a fill at `y`), and the
  checker's real state after the match (a fill only, `fills0_E`) is related to it under no renaming the step may hand on
  (`not_rel_E`);
* the step's hypotheses at the match's start: `Pre` (`pre_M`: the invariant every clause, `inv_nJ`), `Rel` (`rel_M`),
  `SGood` (`sgood_sR0`), the checker's run (`runsM`), cleanliness (`stClean_M`), the table's readings from `DecTab`
  (`decJ_of`);
* INSIDE the reserved-label region (task 1's question): at the arm's entry (`y = lent₁ loan₀`, label `1` reserved) and
  at its exit (the borrow in flight), `Pre` (`pre_A`, `pre_X`), `Rel` (`rel_A`, `rel_X`) and `SGood` (`sgood_sR0`,
  `sgood_sR2`) all hold: no clause reads the reserved label (`sites`, `inj`: live labels; `fresh`: `Occurs` has no
  marks; meanings: a mark is transparent), and the reference needs no reservation of its own.
-/

namespace Ochr.Meaning.Regress.JoinSites

open Ochr Ochr.Test Ochr.Surface Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Regress.GenNeutralContent

ochr JS {
  def W1 : Nat := (let y = 1; let ry = &y; let k = Z; let r = match k { Z => ry, S m => ry }; clone(*r))
}

#guard (Ochr.Test.runWith (some Prelude) "JS" JS {} (located := false)).allAsExpected

/-- The resolved body of a definition of the block. -/
def bodyOf (name : String) : Term :=
  match JS.decls.find? (·.name == name) with
  | some d => match Ochr.Surface.runResolve JS.decls d 100000 with
    | (.ok (.ok (.defn df)), _) => df.body
    | _ => .zero
  | none => .zero

/-- `W1`'s match: on `k` (`#0`), both arms `ry` (`#1`; the `S` arm's variable is `k.1`, no binder). -/
def tM : Term := .matchNat (.var 0) (.place (.var 1)) (.place (.var 1))

#guard match bodyOf "W1" with
  | .letIn _ _ (.letIn _ _ (.letIn _ _ (.letIn _ m _))) => m.pp [] == tM.pp []
  | _ => false

/-! ## The checker's states -/

def bY (v : Value) : Binding := { hint := ⟨"y"⟩, ty := some .tNat, val := v, decl := .other }
def bRY (v : Value) : Binding := { hint := ⟨"ry"⟩, ty := some (.tRef .tNat), val := v, decl := .ref .other }
def bK : Binding := { hint := ⟨"k"⟩, ty := some .tNat, val := .zero, decl := .other }

/-- The borrow `ry` holds, `borrow₀ 1`. -/
def vR : Value := .borrow 0 (.succ .zero)

/-- **The match's start**: `y = loan₀`, `ry = borrow₀ 1`, `k = 0`; label `0` issued. -/
def sJM : MState := { env := #[{ binds := #[bY (.loan 0), bRY vR, bK] }], nextLoan := 1, curDecl := some .other }
/-- **The arm's entry**: `y` marked for the reserved label `1` (`y = lent₁ loan₀`). -/
def sJA : MState := { sJM with env := #[{ binds := #[bY (.gloan 1 (.loan 0)), bRY vR, bK] }], nextLoan := 2 }
/-- **The arm's exit**: `ry` moved out (the borrow is in flight). -/
def sJX : MState := { sJM with env := #[{ binds := #[bY (.gloan 1 (.loan 0)), bRY .bot, bK] }], nextLoan := 2 }
/-- **After the join**: the marks handed to the result's label `0` (`y = lent₀ loan₀`). -/
def sJE : MState := { sJM with env := #[{ binds := #[bY (.gloan 0 (.loan 0)), bRY .bot, bK] }], nextLoan := 2 }

/-- The states the real checker recorded at `W1`. -/
def recorded : List (MState × Option (Value × Option Value)) := Id.run do
  let r := Ochr.Test.runWith (some Prelude) "JS" JS { recordStates := true } (located := true)
  let mut out := []
  for row in r.rows do
    if row.name == "W1" then
      for e in row.trace do
        if let .state _ _ v st := e then out := out ++ [(st, v)]
  return out

/-- Two environments of one frame agree on the bindings' names, values, types and readings. -/
def sameEnv (a b : Env) : Bool :=
  a.size == 1 && b.size == 1 && a[0]!.binds.size == b[0]!.binds.size && a[0]!.temps.size == b[0]!.temps.size &&
    (a[0]!.binds.toList.zip b[0]!.binds.toList).all fun (x, y) =>
      x.hint.name == y.hint.name && x.val == y.val && x.ty == y.ty && x.decl == y.decl && x.recUid == y.recUid

-- the recorded states: the match's start (8), the arm's entry (9) and exit (10), after the join (11)
#guard (recorded[8]?.map fun (st, _) => sameEnv st.env sJM.env && st.nextLoan == 1 && st.absTy.size == 0) == some true
#guard (recorded[9]?.map fun (st, _) => sameEnv st.env sJA.env && st.nextLoan == 2) == some true
#guard (recorded[10]?.map fun (st, v) => sameEnv st.env sJX.env && st.nextLoan == 2 &&
  v == some (vR, some (.tRef .tNat))) == some true
#guard (recorded[11]?.map fun (st, v) => sameEnv st.env sJE.env && st.nextLoan == 2 &&
  v == some (vR, some (.tRef .tNat))) == some true

/-- The checker's run of the match from its start. -/
abbrev evM : M (Value × Option Value) := Ochr.eval 100 true tM none none

/-- What the run returns: `borrow₀ 1` at `&Nat`. -/
def isOut : Value × Option Value → Bool
  | (.borrow 0 (.succ .zero), some (.tRef .tNat)) => true
  | _ => false

theorem isOut_eq {p : Value × Option Value} (h : isOut p = true) : p = (vR, some (.tRef .tNat)) := by
  unfold isOut at h; split at h
  · rfl
  · cases h

theorem okM : isOk evM sJM 100000 = true := by decide +kernel
theorem outM : outVal evM sJM 100000 = (vR, some (.tRef .tNat)) := isOut_eq (by decide +kernel)
theorem endM : sameEnv (outSt evM sJM 100000).env sJE.env = true := by decide +kernel

/-- **The checker's run of the match** (kernel-evaluated). -/
theorem runsM : Runs evM sJM 100000 (vR, some (.tRef .tNat)) (outSt evM sJM 100000) := by
  rw [← outM]; exact runs_out evM sJM 100000 okM

/-! ## The checker's state after the join: label `0` lent at `y` as a fill only -/

/-- A list of sites holds only fills. -/
def allFills (L : List Site) : Bool := L.all (·.fill)

/-- **After the join, with the result in flight**: label `0` is live, and every site of it is a fill (the loan at `y`
is inside the fill over `0`, not a site). Kernel-evaluated. -/
theorem live0_E : liveLoan ((outSt evM sJM 100000).withTempT vR (some (.tRef .tNat))).env 0 = true := by decide +kernel
theorem fills0_E : allFills (Env.sitesOf ((outSt evM sJM 100000).withTempT vR (some (.tRef .tNat))).env 0) = true := by
  decide +kernel
theorem nextLoan_E : (outSt evM sJM 100000).nextLoan = 2 := by decide +kernel

theorem not_loanSite_E : (⟨.bind 0 0, [], false⟩ : Site) ∉
    Env.sitesOf ((outSt evM sJM 100000).withTempT vR (some (.tRef .tNat))).env 0 := fun h => by
  have := List.all_eq_true.mp fills0_E _ h
  cases this

/-! ## The reference's state at the match's start -/

/-- `y`: label `0`'s final content (its loan). -/
def yS : SBinding := { ty := .plain TyM.nat, val := fun ψ => ψ 0, decl := .other }
/-- `ry`: the number `1`, holder of label `0`. -/
def ryS : SBinding := { ty := { (TyS.plain TyM.nat) with label := some 0 }, val := fun _ => .el0 Nat 1, decl := .ref .other }
/-- `k`: the number `0`. -/
def kS : SBinding := { ty := .plain TyM.nat, val := fun _ => .el0 Nat 0, decl := .other }

/-- The lent table: label `0` lent at `y`, a loan (`borrowPlace`'s one site). -/
def lent0 : Nat → List Site := fun m => if m = 0 then [⟨.bind 0 0, [], false⟩] else []

/-- **The reference's state at the match's start**: what `borrowPlace` and the `let`s leave (label `0` held by `ry`,
lent at `y`, recorded `1` at `Nat`). -/
noncomputable def sR0 : SState :=
  { env := [{ binds := [yS, ryS, kS] }], shape := fun p => if p = .bind 0 1 then some 0 else none, nextLoan := 1,
    lent := lent0, heldTy := fun m => if m = 0 then TyM.nat else TyM.err,
    heldMem := fun m => if m = 0 then .el0 Nat 1 else .err }

/-- The scope (innermost first: `k`, `ry`, `y`). -/
def RJ : List DeclInfo := [.other, .ref .other, .other]

theorem scope_sR0 : scopeOf sR0 = RJ := rfl
theorem positions_sR0 : sR0.positions = [.bind 0 0, .bind 0 1, .bind 0 2] := by
  simp [sR0, SState.positions, List.range']
theorem liveLabels_sR0 : sR0.liveLabels = [0] := by
  unfold SState.liveLabels; rw [positions_sR0]; simp [sR0]

/-- No access away from `y` reaches a label, at any state with `sR0`'s lent table. -/
theorem reached_off {s : SState} (hs : s.lent = lent0) {p : Pos} (hp : p ≠ .bind 0 0) (hit : List Step → Bool) (l : Nat) :
    s.reached p hit l = false := by
  unfold SState.reached; rw [hs]; unfold lent0
  split
  · simp only [List.any_cons, List.any_nil, Bool.or_false, Bool.and_eq_false_iff, decide_eq_false_iff_not]
    exact .inl (Ne.symm hp)
  · rfl

/-- The decisions the match reads at its scope (each the checker's, by `DecAligned`: `decJ_of_aligned`). -/
structure DecJ (D : Decisions) : Prop where
  flM : D.flags RJ tM = (false, false)
  caps : D.blockCaps RJ [] tM = ([.var 1], [(.var 1, 2), (.var 0, 0)])
  flR : D.flags RJ (.place (.var 1)) = (false, false)
  pdR : D.placeDecl RJ (.var 1) = .ref .other
  cpR : D.copy (.ref .other) = false
  jm : D.joinMoves RJ [] tM = [.var 1]
  dc : D.declOf RJ tM = .ref .other

section
variable {K : RunCtx} {φ : Future}

theorem movedPlaces_sR0 : movedPlaces φ sR0 = [] := by
  have hl : (0 : Nat) ∈ sR0.liveLabels := by rw [liveLabels_sR0]; simp
  have h0 : sR0.valAt (.bind 0 0) (sR0.lentFuture φ) = .err := by
    show sR0.lentFuture φ 0 = .err
    unfold SState.lentFuture; rw [if_pos hl]
  unfold movedPlaces
  rw [show sR0.env.getLast? = some { binds := [yS, ryS, kS] } from rfl]
  simp only
  rw [show (List.range [yS, ryS, kS].length) = [0, 1, 2] from rfl]
  simp only [List.flatMap_cons, List.flatMap_nil]
  rw [show sR0.varPos 0 = some (.bind 0 2) from rfl, show sR0.varPos 1 = some (.bind 0 1) from rfl,
    show sR0.varPos 2 = some (.bind 0 0) from rfl]
  simp only [h0]
  rfl

/-- [Entry] reaches nothing: the state is unchanged (its re-rooting of `ry` has no lent prefix; the captures `ry`, `k`
are accessed away from `y`). -/
theorem entryAccess_sR0 : entryAccess K φ ([.var 1], [(.var 1, 2), (.var 0, 0)]) sR0 = sR0 := by
  unfold entryAccess
  simp only [List.foldl_cons, List.foldl_nil]
  have h1 : entryReroot sR0 (.var 1) = sR0 := by
    unfold entryReroot; rw [show resolve sR0 (.var 1) = some (.bind 0 1, []) from rfl]; rfl
  have h2 : entryCap K φ sR0 (.var 1, 2) = sR0 := by
    unfold entryCap; rw [show resolve sR0 (.var 1) = some (.bind 0 1, []) from rfl]
    simp only
    rw [Strict.Witness.access_unreached (reached_off rfl (by simp) _)]; rfl
  have h3 : entryCap K φ sR0 (.var 0, 0) = sR0 := by
    unfold entryCap; rw [show resolve sR0 (.var 0) = some (.bind 0 2, []) from rfl]
    simp only
    rw [Strict.Witness.access_unreached (reached_off rfl (by simp) _)]; rfl
  rw [h1, h2, h3]

end

/-! ## The reference's run of the match -/

/-- `ry` moved out. -/
def ryM : SBinding := { ryS with val := fun _ => .moved }

/-- **The reference's state at the arm's exit**: `ry` moved, the borrow parked in a temporary that holds label `0`. -/
noncomputable def sR2 : SState :=
  { env := [{ binds := [yS, ryM, kS], temps := [fun _ => .el0 Nat 1] }],
    shape := fun p => if p = .temp 0 0 then some 0 else none, nextLoan := 1,
    lent := lent0, heldTy := sR0.heldTy, heldMem := sR0.heldMem }

/-- The result the arm returns: the number `1`, its label `0`. -/
def rJ : Res := (.el0 Nat 1, ryS.ty)

section
variable {K : RunCtx} {φ : Future}

theorem tagOf_sR0 : tagOf K φ (.var 0) natTag sR0 = some (.el0 Nat 0, sR0) := by
  unfold tagOf
  rw [show resolve sR0 (.var 0) = some (.bind 0 2, []) from rfl]
  dsimp only
  rw [Strict.Witness.access_unreached (reached_off rfl (by simp) _)]
  have hv : sR0.valAt (.bind 0 2) (sR0.typedFuture φ) = .el0 Nat 0 := rfl
  simp [obsAt, Sem.follow, natTag, hv, Sem.asNat_el0]

theorem tagOk_sR0 : TagOk K φ (.var 0) sR0 := by
  unfold TagOk; rw [show resolve sR0 (.var 0) = some (.bind 0 2, []) from rfl]
  exact Attack.accessOk_unreached K φ (reached_off rfl (by simp) _)

theorem entryOk_sR0 (hd : DecJ K.D) : MatchEntryOk K φ true tM sR0 := by
  intro _
  rw [scope_sR0, movedPlaces_sR0, hd.caps]
  refine ⟨⟨?_, trivial⟩, ?_⟩
  · unfold EntryRerootOk; rw [show resolve sR0 (.var 1) = some (.bind 0 1, []) from rfl]
    unfold LentPrefixOk lentPrefix; trivial
  · simp only [List.foldl_cons, List.foldl_nil]
    have h1 : entryReroot sR0 (.var 1) = sR0 := by
      unfold entryReroot; rw [show resolve sR0 (.var 1) = some (.bind 0 1, []) from rfl]; rfl
    rw [h1]
    have h2 : entryCap K φ sR0 (.var 1, 2) = sR0 := by
      unfold entryCap; rw [show resolve sR0 (.var 1) = some (.bind 0 1, []) from rfl]
      simp only
      rw [Strict.Witness.access_unreached (reached_off rfl (by simp) _)]; rfl
    refine ⟨⟨?_, fun h => by cases h⟩, ?_, trivial⟩
    · rw [show resolve sR0 (.var 1) = some (.bind 0 1, []) from rfl]
      exact Attack.accessOk_unreached K φ (reached_off rfl (by simp) _)
    · rw [h2]
      refine ⟨?_, fun h => by cases h⟩
      rw [show resolve sR0 (.var 0) = some (.bind 0 2, []) from rfl]
      exact Attack.accessOk_unreached K φ (reached_off rfl (by simp) _)

/-- **The arm**: the read of `ry` (a move) parks the borrow in a temporary. -/
theorem runArm_sR0 (hd : DecJ K.D) (ρ : Assignment) (hint : TyS) :
    runT K ρ φ false hint (.place (.var 1)) sR0 = some (rJ, sR2) := by
  rw [Form.Master.runT_place K ρ φ false hint (.var 1) sR0 (by rw [scope_sR0]; exact hd.flR), scope_sR0, hd.pdR, hd.cpR]
  rw [SM.guarded_of (by
    unfold ContentOk; rw [show resolve sR0 (.var 1) = some (.bind 0 1, []) from rfl]
    exact Attack.accessOk_unreached K φ (reached_off rfl (by simp) _))]
  have hco : contentOf K φ (.var 1) sR0 = some ((.el0 Nat 1, ryS.ty, .bind 0 1, []), sR0) := by
    unfold contentOf; rw [show resolve sR0 (.var 1) = some (.bind 0 1, []) from rfl]; dsimp only
    rw [Strict.Witness.access_unreached (reached_off rfl (by simp) _)]; rfl
  have hset : setContent K φ (.bind 0 1) [] .moved sR0 = some (⟨⟩, sR0.setAt (.bind 0 1) fun _ => .moved) :=
    Strict.Witness.setContent_const (c := .el0 Nat 1) rfl rfl
  have hg : ReadGood K.dm.read ryS.ty.m (.el0 Nat 1) := Or.inl ⟨1, rfl⟩
  have hw : (Sem.el0 Nat 1).whole := by simp [Sem.whole]
  have hh : (sR0.setAt (.bind 0 1) fun _ => .moved).holderOf 0 = some (.bind 0 1) := by
    unfold SState.holderOf; rw [SState.positions_setAt, positions_sR0]; simp [sR0, SState.setAt]
  simp only [readPlace, hco, hset, Option.bind_eq_bind, Option.bind_some, hw, hg, not_true_eq_false, if_false,
    Bool.false_eq_true, List.isEmpty_nil, if_true]
  rw [show sR0.shape (.bind 0 1) = some 0 from rfl]
  dsimp only
  unfold SState.takeLabel; rw [hh]
  simp only [Option.some.injEq, Prod.mk.injEq]
  refine ⟨rfl, ?_⟩
  simp only [SState.pushTempShaped, SState.pushTemp, SState.setAt, SState.topIdx, sR0, sR2, ryM, ryS, yS, kS]
  simp
  funext p
  by_cases h1 : p = .temp 0 0
  · subst h1; simp
  · simp [h1]

end

/-- **The reference's state after the join** (since the model's tenth named change, docs/31 D386): label `0` lent at
`y` as the snapshot's FILL only; its own loan there (from `borrowPlace`) is absorbed (`absorbedBy`), as the checker's
`Value.sitesOf` absorbs a loan of `0` inside the fill over `0`. -/
noncomputable def sR4 : SState := sR2.setLent 0 [⟨.bind 0 0, [], true⟩]

/-- **The state the OLD lend left** (before D386): label `0` lent at `y` TWICE, its loan and the snapshot's fill. -/
noncomputable def sR4old : SState := sR2.setLent 0 [⟨.bind 0 0, [], false⟩, ⟨.bind 0 0, [], true⟩]

/-- The join's lending as first written (before D386): the snapshot APPENDED to the result label's sites. -/
noncomputable def entryLendOld (bc : List Place × List (Place × Nat)) (snap : List Site) (lab : Option Nat)
    (s : SState) : SState :=
  match lab with
  | some k => if k ∈ s.liveLabels then s.setLent k (s.lent k ++ (bc.2.filterMap fun qk => if qk.2 == 1 then
      (resolve s qk.1).map fun ps => ({ pos := ps.1, path := ps.2, fill := true } : Site) else none) ++ snap) else s
  | none => s


theorem scope_sR2 : scopeOf sR2 = RJ := rfl
theorem positions_sR2 : sR2.positions = [.bind 0 0, .bind 0 1, .bind 0 2, .temp 0 0] := by
  simp [sR2, SState.positions, List.range']
theorem liveLabels_sR2 : sR2.liveLabels = [0] := by
  unfold SState.liveLabels; rw [positions_sR2]; simp [sR2]

theorem entryLendOld_sR2 :
    entryLendOld ([.var 1], [(.var 1, 2), (.var 0, 0)]) [⟨.bind 0 0, [], true⟩] (some 0) sR2 = sR4old := by
  unfold entryLendOld
  dsimp only
  rw [if_pos (by rw [liveLabels_sR2]; simp)]
  rfl

section
variable {K : RunCtx} {φ : Future}

theorem joinDrop_sR2 (hd : DecJ K.D) : joinDrop K φ [] tM sR2 = sR2 := by
  unfold joinDrop
  rw [scope_sR2, hd.jm]
  show (match resolve sR2 (.var 1) with
    | some (pos, steps) => dropAt K φ (.var 1) pos steps (accessLentPrefix pos steps sR2)
    | none => sR2) = sR2
  rw [show resolve sR2 (.var 1) = some (.bind 0 1, []) from rfl]
  dsimp only
  rw [show accessLentPrefix (.bind 0 1) [] sR2 = sR2 from rfl]
  unfold dropAt
  rw [show sR2.shape (.bind 0 1) = none from rfl]
  dsimp only
  rw [Strict.Witness.access_unreached (reached_off rfl (by simp) _), scope_sR2, hd.pdR, hd.cpR]
  rw [if_neg (by simp), if_pos (fun ψ _ => by rw [Attack.updAt_nil]; rfl)]
  simp only [Attack.updAt_nil, Option.getD_some]
  simp only [SState.setAt, sR2, ryM]
  simp

theorem joinDropOk_sR2 (hd : DecJ K.D) : JoinDropOk K φ [] tM sR2 := by
  unfold JoinDropOk
  rw [scope_sR2, hd.jm]
  refine ⟨?_, trivial⟩
  unfold JoinStepOk
  rw [show resolve sR2 (.var 1) = some (.bind 0 1, []) from rfl]
  refine ⟨by unfold LentPrefixOk lentPrefix; trivial, ?_⟩
  rw [show accessLentPrefix (.bind 0 1) [] sR2 = sR2 from rfl]
  unfold DropOk
  rw [show sR2.shape (.bind 0 1) = none from rfl]
  exact fun _ _ => Attack.accessOk_unreached K φ (reached_off rfl (by simp) _)

theorem entrySnapshot_sR0 :
    entrySnapshot ([.var 1], [(.var 1, 2), (.var 0, 0)]) sR0 = [⟨.bind 0 0, [], true⟩] := rfl

theorem entryLend_sR2 :
    entryLend ([.var 1], [(.var 1, 2), (.var 0, 0)]) [⟨.bind 0 0, [], true⟩] (some 0) sR2 = sR4 := by
  unfold entryLend
  dsimp only
  rw [if_pos (by rw [liveLabels_sR2]; simp)]
  rfl

/-- **The reference's run of `W1`'s match** from its start state: the tag `0`, [Entry] (nothing ended), the arm `ry`
(a move), the join's drop of `ry` (already moved), and the lending of the result's label `0` (`entryLend`): the
result `1` at label `0`, the state `sR4`. PROVED at every context whose table reads the match as the checker does
(`DecJ`). -/
theorem run_sR0 (hd : DecJ K.D) (ρ : Assignment) (hint : TyS) :
    runT K ρ φ false hint tM sR0 = some (rJ, sR4) := by
  unfold tM
  rw [runT]
  show SM.erasedIf (K.D.flags (scopeOf sR0) tM) _ sR0 = _
  rw [scope_sR0, hd.flM]
  simp only [SM.erasedIf, SM.stmtIf, Bool.false_eq_true, if_false]
  rw [SM.guarded_of tagOk_sR0]
  simp only [tagOf_sR0, Option.bind_eq_bind, Option.bind_some]
  rw [optCheck_of (show MatchEntryOk K φ (!false) (.matchNat (.var 0) (.place (.var 1)) (.place (.var 1))) sR0 from
    entryOk_sR0 hd)]
  simp only [Option.bind_some]
  have hme : matchEntry K φ (!false) tM sR0 = (sR0, fun lab s₂ =>
      if isRefDecl (K.D.declOf (scopeOf sR0) tM) then
        entryLend ([.var 1], [(.var 1, 2), (.var 0, 0)]) [⟨.bind 0 0, [], true⟩] lab s₂ else s₂) := by
    unfold matchEntry
    rw [if_pos (by rfl)]
    simp only [scope_sR0, movedPlaces_sR0, hd.caps, entryAccess_sR0, entrySnapshot_sR0]
    rfl
  rw [show tM = .matchNat (.var 0) (.place (.var 1)) (.place (.var 1)) from rfl] at hme
  rw [hme]
  dsimp only
  rw [Sem.asNat_el0]
  dsimp only
  rw [runArm_sR0 hd]
  simp only [Option.bind_some]
  rw [movedPlaces_sR0]
  rw [optCheck_of (show JoinDropOk K φ [] (.matchNat (.var 0) (.place (.var 1)) (.place (.var 1))) sR2 from
    joinDropOk_sR2 hd)]
  simp only [Option.bind_some]
  rw [show joinDrop K φ [] (.matchNat (.var 0) (.place (.var 1)) (.place (.var 1))) sR2 = sR2 from joinDrop_sR2 hd,
    scope_sR0, show K.D.declOf RJ (.matchNat (.var 0) (.place (.var 1)) (.place (.var 1))) = .ref .other from hd.dc]
  simp only [isRefDecl, if_true]
  rw [show rJ.2.label = some 0 from rfl, entryLend_sR2]

end

/-! ## The mismatch: no reference state the run reaches is related after the join -/

/-- **THE RECORD (the finding, RULING-74-SITES): under the OLD lend the relation's sites clause FAILS after the join**:
at the checker's state after the match with the result in flight, label `0` (live) is lent at `y` as a fill only; the
state the old lend left (`sR4old`, `entryLendOld_sR2`) lends `0` at `y` as a loan too. Under any renaming fixing `0`
(every renaming the step may hand on). Before D386 the reference's run reached exactly `sR4old`, and `EvalAt` at
`W1`'s match was FALSE with every hypothesis proved (`not_evalAt`, `not_allSteps`, built at `spine-lead74` 7fb257374,
deleted with the repair: their run is the old model's). PROVED. -/
theorem not_rel_E {K : RunCtx} {ρ : Assignment} {φ : Future} (π' : Nat → Nat) (h0 : π' 0 = 0) :
    ¬ Rel K ρ φ π' ((outSt evM sJM 100000).withTempT vR (some (.tRef .tNat))) sR4old := fun hr => by
  have h := (hr.sites 0 live0_E ⟨.bind 0 0, [], false⟩).mp (by rw [h0]; simp [sR4old, SState.setLent])
  exact not_loanSite_E h

/-! ## The relation at the match's start and inside the arm -/

/-- The checker's one-frame environments here: `y`, `ry`, `k`, and the temporaries `ts` (typed `tts`). -/
def envJ (wy wr : Value) (ts : Array Value) (tts : Array (Option Value)) : Env :=
  #[{ binds := #[bY wy, bRY wr, bK], temps := ts, tempTys := tts }]

theorem sJM_env : sJM.env = envJ (.loan 0) vR #[] #[] := rfl
theorem sJA_env : sJA.env = envJ (.gloan 1 (.loan 0)) vR #[] #[] := rfl
theorem sJX_env (T? : Option Value) : (sJX.withTempT vR T?).env = envJ (.gloan 1 (.loan 0)) .bot #[vR] #[T?] := rfl

theorem allPos_envJ0 (wy wr : Value) : allPos (envJ wy wr #[] #[]) = [.bind 0 0, .bind 0 1, .bind 0 2] := by
  rw [allPos_eq]; simp [envJ, frameAllPos, List.range_succ]
theorem allPos_envJ1 (wy wr t : Value) (tts : Array (Option Value)) :
    allPos (envJ wy wr #[t] tts) = [.bind 0 0, .bind 0 1, .bind 0 2, .temp 0 0] := by
  rw [allPos_eq]; simp [envJ, frameAllPos, List.range_succ]

/-- `y`'s value at the match: its loan, possibly under the reserved label's mark. -/
def YOk (wy : Value) : Prop := wy = .loan 0 ∨ wy = .gloan 1 (.loan 0)

theorem shape_envJ0 {wy : Value} (hy : YOk wy) (p : Pos) :
    Env.shape (envJ wy vR #[] #[]) p = if p = .bind 0 1 then some 0 else none := by
  unfold Env.shape
  rcases p with ⟨f, i⟩ | ⟨f, i⟩
  · rcases f with _ | f
    · rcases i with _ | _ | _ | i
      · rcases hy with rfl | rfl <;> rfl
      · rfl
      · rfl
      · rfl
    · rfl
  · rcases f with _ | f <;> rfl

theorem liveLoan_envJ0 {wy : Value} (hy : YOk wy) {l : Nat} (h : liveLoan (envJ wy vR #[] #[]) l = true) : l = 0 := by
  rw [liveLoan, findBorrow, allPos_envJ0] at h
  by_cases hl : l = 0
  · exact hl
  · have hb : (0 == l) = false := by simp; omega
    rcases hy with rfl | rfl <;> simp [List.find?, valAt, envJ, bY, bRY, bK, vR, Value.holdsBorrow, hb] at h

theorem live0_envJ0 {wy : Value} (hy : YOk wy) : liveLoan (envJ wy vR #[] #[]) 0 = true := by
  rw [liveLoan, findBorrow, allPos_envJ0]; rcases hy with rfl | rfl <;> rfl

theorem sitesOf_envJ0 {wy : Value} (hy : YOk wy) :
    Env.sitesOf (envJ wy vR #[] #[]) 0 = [⟨.bind 0 0, [], false⟩] := by
  unfold Env.sitesOf; rw [allPos_envJ0]
  rcases hy with rfl | rfl <;> rfl

theorem occurs_envJ0 {st : MState} {wy : Value} (hy : YOk wy) (hst : st.env = envJ wy vR #[] #[]) {l : Nat}
    (h : st.Occurs l) : l = 0 := by
  obtain ⟨v, hv, h⟩ := h
  rw [Env.values, hst, allPos_envJ0] at hv
  rcases l with _ | l
  · rfl
  exfalso
  have e1 : (Value.loan 0 == Value.loan (l + 1)) = false := by show Value.beq _ _ = false; simp [Value.beq]
  have e2 : (Value.gloan 1 (.loan 0) == Value.loan (l + 1)) = false := rfl
  have e3 : (Value.borrow 0 (.succ .zero) == Value.loan (l + 1)) = false := rfl
  have e4 : (Value.succ .zero == Value.loan (l + 1)) = false := rfl
  have e5 : (Value.zero == Value.loan (l + 1)) = false := rfl
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl
  · rcases hy with rfl | rfl <;> simp [Value.anyAtom, e1, e2] at h
  · simp [valAt, envJ, bRY, vR, Value.anyAtom, e3, e4, e5] at h
  · simp [valAt, envJ, bK, Value.anyAtom, e5] at h

theorem holderTy_sR0 : holderTy sR0 0 = TyM.nat := by
  have hh : sR0.holderOf 0 = some (.bind 0 1) := by
    unfold SState.holderOf; rw [positions_sR0]; simp [sR0]
  unfold holderTy; rw [hh]; rfl

/-- **The relation at the match's start and at the arm's entry** (`y` a loan, or a loan under the reserved label's
mark), with no renaming, every clause: the reserved label `1` is read by none (`sites`, `inj`: live labels only;
`fresh`: `Occurs` counts no mark; meanings: a mark is transparent). PROVED. -/
theorem rel_J0 (K : RunCtx) (ρ : Assignment) (φ : Future) {st : MState} {wy : Value} (hy : YOk wy)
    (hst : st.env = envJ wy vR #[] #[]) : Rel K ρ φ id st sR0 := by
  have hmean : ∀ ψ p, Env.mean K.dm K.M K.Γ ρ ψ (envJ wy vR #[] #[]) p = sR0.valAt p ψ := by
    intro ψ p
    rcases p with ⟨f, i⟩ | ⟨f, i⟩
    · rcases f with _ | f
      · rcases i with _ | _ | _ | i
        · rcases hy with rfl | rfl <;> rfl
        · show (Value.mean _ _ _ _ _ _ (.zero)).succ = _
          exact Sem.succ_el0 0
        · rfl
        · rfl
      · rfl
    · rcases f with _ | f <;> rfl
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  -- skel
  · unfold SM' MState.sstate
    rw [hst]
    rcases hy with rfl | rfl <;> rfl
  -- fresh
  · intro l _ ho; rw [occurs_envJ0 hy hst ho]; exact Nat.zero_lt_one
  -- sim
  · intro ψ _ p _
    show Env.mean _ _ _ _ _ st.env p = _
    rw [hst]; exact hmean ψ p
  · intro p l _ h
    change Env.shape st.env p = some l at h
    rw [hst, shape_envJ0 hy] at h
    show (if p = .bind 0 1 then some 0 else none) = some l
    exact h
  · intro p l _ h
    refine ⟨l, ?_, rfl⟩
    show Env.shape st.env p = some l
    rw [hst, shape_envJ0 hy]; exact h
  · intro f i l h
    change Env.shape st.env (.temp f i) = some l at h
    rw [hst, shape_envJ0 hy] at h; simp at h
  · intro f j l h
    simp [sR0] at h
  -- inj
  · intro l l' _ _ h; exact h
  -- sites
  · intro l hl x
    rw [hst] at hl ⊢
    obtain rfl := liveLoan_envJ0 hy hl
    rw [sitesOf_envJ0 hy]
    rfl
  -- holders
  · intro p l h
    rw [positions_sR0]
    simp only [sR0] at h
    split at h
    · rename_i hp; subst hp; simp
    · cases h
  -- records
  · intro l hl
    have : l = 0 := by
      have h := hl; unfold SState.Live at h; rw [liveLabels_sR0] at h; simpa using h
    subst this
    refine ⟨by simp [sR0, Sem.whole], ?_⟩
    rw [holderTy_sR0]
    exact ⟨1, rfl⟩

theorem rel_M (K : RunCtx) (ρ : Assignment) (φ : Future) : Rel K ρ φ id sJM sR0 :=
  rel_J0 K ρ φ (.inl rfl) sJM_env
theorem rel_A (K : RunCtx) (ρ : Assignment) (φ : Future) : Rel K ρ φ id sJA sR0 :=
  rel_J0 K ρ φ (.inr rfl) sJA_env

/-- **The reference's start state is good** (`SGood`), at every data model and future. PROVED. -/
theorem sgood_sR0 (dm : DataModel) (φ : Future) : Strict.SGood dm [] φ sR0 where
  bind := fun ψ hψ f i hp => by
    rw [positions_sR0] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, Pos.bind.injEq] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h0 := hψ.2 0 (by rw [liveLabels_sR0]; simp)
      exact Strict.goodVal_of_mem dm.read_wholeFields [] (show ψ 0 ∈ₛ[dm.read] TyM.nat from h0)
    · exact Strict.goodVal_of_mem dm.read_wholeFields [] (show Sem.el0 Nat 1 ∈ₛ[dm.read] TyM.nat from ⟨1, rfl⟩)
    · exact Strict.goodVal_of_mem dm.read_wholeFields [] (show Sem.el0 Nat 0 ∈ₛ[dm.read] TyM.nat from ⟨0, rfl⟩)
  holder := fun ψ _ p l hl => by
    change (if p = .bind 0 1 then some 0 else none) = some l at hl
    split at hl
    · rename_i hp; subst hp; cases hl
      exact dm.pmem_of_mem (s := .el0 Nat 1) (T := TyM.nat) [] (by simp [Sem.whole]) ⟨1, rfl⟩
    · cases hl
  held := fun l hl => by
    rw [liveLabels_sR0] at hl; simp at hl; subst hl; exact ⟨1, rfl⟩
  holderTy := fun f i l hl => by
    change (if Pos.bind f i = .bind 0 1 then some 0 else none) = some l at hl
    split at hl
    · rename_i hp; cases hp; cases hl; rfl
    · cases hl
  acyc := by
    refine ⟨fun p ψ ψ' h => ?_, fun r x _ hr => ?_, fun p x hp => ?_⟩
    · have : ψ = ψ' := funext fun y => h y (.inl trivial)
      rw [this]
    · change (if r = .bind 0 1 then some 0 else none) = some x at hr
      split at hr
      · rename_i hp; subst hp; intro ψ ψ' _; rfl
      · cases hr
    · change (if p = .bind 0 1 then some 0 else none) = some x at hp
      split at hp
      · rename_i hp'; subst hp'; cases hp; exact ⟨by rw [positions_sR0]; simp, by show 0 < 1; omega⟩
      · cases hp
  fresh := fun p l h => by
    obtain ⟨ψ, x, hne⟩ := h
    show l < 1
    by_cases hl : l = 0
    · omega
    · exfalso; apply hne
      change SState.valAt _ p ψ = SState.valAt _ p (ψ.upd l x)
      rcases p with ⟨f, i⟩ | ⟨f, i⟩
      · rcases f with _ | f
        · rcases i with _ | _ | _ | i
          · show ψ 0 = (ψ.upd l x) 0
            simp [Future.upd, Ne.symm hl]
          · rfl
          · rfl
          · rfl
        · rfl
      · rcases f with _ | f <;> rfl
  uniq := fun p q l hp hq => by
    change (if p = .bind 0 1 then some 0 else none) = some l at hp
    change (if q = .bind 0 1 then some 0 else none) = some l at hq
    split at hp <;> split at hq <;> simp_all

/-! ## The checker's invariant at the match's start and the arm's entry -/

/-- The checker's state with `y`'s value `wy` and the label counter `n`. -/
def stJ (wy : Value) (n : Nat) : MState := { sJM with env := envJ wy vR #[] #[], nextLoan := n }

theorem sJM_stJ : sJM = stJ (.loan 0) 1 := rfl
theorem sJA_stJ : sJA = stJ (.gloan 1 (.loan 0)) 2 := rfl

/-- Its kernel (`MState.norm`): the frames and the counter. -/
def nJ (wy : Value) (n : Nat) : MState := { env := envJ wy vR #[] #[], nextLoan := n }

theorem norm_stJ (wy : Value) (n : Nat) : (stJ wy n).norm = nJ wy n := by
  simp [stJ, sJM, nJ, envJ, MState.norm, Env.erase, Frame.erase]

theorem values_stJ (wy : Value) (n : Nat) : Env.values (nJ wy n).env = [wy, vR, .zero] := by
  rw [Env.values, show (nJ wy n).env = envJ wy vR #[] #[] from rfl, allPos_envJ0]; rfl

theorem mem_values_stJ {wy : Value} {n : Nat} {v : Value} (hv : v ∈ Env.values (nJ wy n).env) :
    v = wy ∨ v = vR ∨ v = .zero := by
  rw [values_stJ] at hv; simpa using hv

theorem mem_allPos_stJ {wy : Value} {n : Nat} {p : Pos} (hp : p ∈ allPos (nJ wy n).env) :
    p = .bind 0 0 ∨ p = .bind 0 1 ∨ p = .bind 0 2 := by
  rw [show (nJ wy n).env = envJ wy vR #[] #[] from rfl, allPos_envJ0] at hp; simpa using hp

theorem bind_stJ {wy : Value} {n f i : Nat} {b : Binding} (h : (nJ wy n).env[f]?.bind (fun fr => fr.binds[i]?) = some b) :
    (f = 0 ∧ i = 0 ∧ b = bY wy) ∨ (f = 0 ∧ i = 1 ∧ b = bRY vR) ∨ (f = 0 ∧ i = 2 ∧ b = bK) := by
  rcases f with _ | f
  · rcases i with _ | _ | _ | i
    · simp [nJ, envJ] at h; exact .inl ⟨rfl, rfl, h.symm⟩
    · simp [nJ, envJ] at h; exact .inr (.inl ⟨rfl, rfl, h.symm⟩)
    · simp [nJ, envJ] at h; exact .inr (.inr ⟨rfl, rfl, h.symm⟩)
    · simp [nJ, envJ] at h
  · simp [nJ, envJ] at h

/-- No value here holds `⋆` anywhere. -/
theorem noProof_stJ {wy : Value} (hy : YOk wy) {n : Nat} {v : Value} (hv : v ∈ Env.values (nJ wy n).env) :
    v.anyAtom (· == .proof) = false := by
  rcases mem_values_stJ hv with rfl | rfl | rfl
  · rcases hy with rfl | rfl <;> rfl
  · rfl
  · rfl

theorem ckContent_noProof {wy : Value} (hy : YOk wy) {n : Nat} {p : Place}
    (h : ckContent (nJ wy n).env p = some .proof) : False := by
  unfold ckContent at h
  cases hp : ckVarPos (nJ wy n).env p.steps.1 with
  | none => rw [hp] at h; cases h
  | some pos =>
    rw [hp] at h
    simp only [Option.bind_some] at h
    have hpos : pos ∈ allPos (nJ wy n).env := by
      unfold ckVarPos at hp
      split at hp
      · cases hp; rename_i hi
        rw [show (nJ wy n).env = envJ wy vR #[] #[] from rfl, allPos_envJ0]
        simp only [show (envJ wy vR #[] #[]).size = 1 from rfl, show (envJ wy vR #[] #[])[0]!.binds.size = 3 from rfl] at hi ⊢
        simp only [List.mem_cons, List.not_mem_nil, or_false, Pos.bind.injEq, true_and]
        omega
      · cases hp
    have hv : valAt (nJ wy n).env pos ∈ Env.values (nJ wy n).env := List.mem_map.mpr ⟨pos, hpos, rfl⟩
    have := Form.Master.anyAtom_follow_false (P := (· == .proof)) h (noProof_stJ hy hv)
    simp only [Value.anyAtom] at this
    exact absurd this (by decide)

theorem shape_nJ {wy : Value} (hy : YOk wy) {n : Nat} (p : Pos) :
    Env.shape (nJ wy n).env p = if p = .bind 0 1 then some 0 else none := shape_envJ0 hy p
theorem live_nJ {wy : Value} (hy : YOk wy) {n l : Nat} (h : liveLoan (nJ wy n).env l = true) : l = 0 :=
  liveLoan_envJ0 hy h
theorem live0_nJ {wy : Value} (hy : YOk wy) {n : Nat} : liveLoan (nJ wy n).env 0 = true := live0_envJ0 hy
theorem sites_nJ {wy : Value} (hy : YOk wy) {n l : Nat} (hl : l = 0) :
    Env.sitesOf (nJ wy n).env l = [⟨.bind 0 0, [], false⟩] := by subst hl; exact sitesOf_envJ0 hy

/-- **The checker's invariant** at the match's start (`y = loan₀`, counter `1`) and at the arm's entry (`y = lent₁ loan₀`,
counter `2`: the mark's label below the counter, (WF6); asked nothing else, (L′)). PROVED. -/
theorem inv_nJ (D : Decisions) {wy : Value} (hy : YOk wy) {n : Nat} (hn : 1 ≤ n) (hm : wy = .gloan 1 (.loan 0) → 2 ≤ n) :
    Form.Inv D [] (nJ wy n) := by
  have h0 := live0_nJ (n := n) hy
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  -- (WF1)
  · intro p hp; rcases mem_allPos_stJ hp with rfl | rfl | rfl
    · rcases hy with rfl | rfl <;> exact Bool.false_ne_true
    · exact Bool.false_ne_true
    · exact Bool.false_ne_true
  · intro p _ q _ l h1 h2; rw [shape_nJ hy] at h1 h2
    split at h1 <;> split at h2 <;> simp_all
  -- (WF2)
  · intro v hv l hl
    rcases mem_values_stJ hv with rfl | rfl | rfl
    · rcases hy with rfl | rfl <;> simp [Value.outerLoans] at hl <;> subst hl <;> exact h0
    · simp [vR, Value.outerLoans] at hl
    · simp [Value.outerLoans] at hl
  · intro l; rw [values_stJ]; simp only [List.flatMap_cons, List.flatMap_nil]
    rcases hy with rfl | rfl <;> simp [vR, Value.outerLoans] <;> exact List.count_le_length
  -- (WF3)
  · exact ⟨fun a => ⟨a, fun b ⟨p, hp, w, hw, hl⟩ => by
      rcases mem_allPos_stJ hp with rfl | rfl | rfl
      · simp only [valAt, nJ, envJ, bY] at hw; rcases hy with rfl | rfl <;> cases hw
      · simp [valAt, nJ, envJ, bRY, vR] at hw
        obtain ⟨rfl, rfl⟩ := hw; simp [Value.loans] at hl
      · simp [valAt, nJ, envJ, bK] at hw⟩⟩
  -- (WF4)
  · intro v hv; rcases mem_values_stJ hv with rfl | rfl | rfl
    · rcases hy with rfl | rfl <;> exact Bool.false_ne_true
    · exact Bool.false_ne_true
    · exact Bool.false_ne_true
  -- (WF6)
  · intro σ h
    refine absurd (MState.refd_lt (nJ wy n) 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ σ h) (Nat.not_lt_zero _)
    · intro v hv σ hσ
      rcases mem_values_stJ hv with rfl | rfl | rfl
      · rcases hy with rfl | rfl <;> simp [Value.hasAbs, Value.anyAtom, BEq.beq, Value.beq] at hσ
      · simp [vR, Value.hasAbs, Value.anyAtom, BEq.beq, Value.beq] at hσ
      · simp [Value.hasAbs, Value.anyAtom, BEq.beq, Value.beq] at hσ
    · intro f i b T hb hT σ hσ
      rcases bind_stJ hb with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp [bY, bRY, bK] at hT <;> subst hT <;>
        simp [Value.hasAbs, Value.anyAtom, BEq.beq, Value.beq] at hσ
    · intro f i b P ws j hb hT
      rcases bind_stJ hb with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp [bY, bRY, bK] at hT
    · intro G hG; simp [nJ] at hG
    · intro m σ' h; simp [nJ] at h
    · intro σ' v h; simp [nJ] at h
    · intro σ' T h; simp [nJ] at h
  · intro T hT σ hσ; simp [nJ] at hT
  · intro σ r h; simp [nJ] at h
  · rfl
  · intro v hv l hl; rcases mem_values_stJ hv with rfl | rfl | rfl
    · rcases hy with rfl | rfl <;> simp [Value.loans] at hl
      · subst hl; show 0 < n; omega
      · rcases hl with rfl | rfl
        · show 1 < n; have := hm rfl; omega
        · show 0 < n; omega
    · simp [vR, Value.loans] at hl
    · simp [Value.loans] at hl
  -- (WF8)
  · intro v hv; rcases mem_values_stJ hv with rfl | rfl | rfl
    · rcases hy with rfl | rfl <;> rfl
    · rfl
    · rfl
  · intro f i b hb T hT; rcases bind_stJ hb with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
      simp [bY, bRY, bK] at hT <;> subst hT <;> rfl
  · intro T hT; simp [nJ] at hT
  · intro G hG; simp [nJ] at hG
  -- (WF10)
  · intro v hv; rcases mem_values_stJ hv with rfl | rfl | rfl
    · rcases hy with rfl | rfl <;> rfl
    · rfl
    · rfl
  -- (WF11)
  · intro f i b hb; rcases bind_stJ hb with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact ⟨fun T hT l => by simp [bY] at hT; subst hT; rfl, fun P ws j h => by simp [bY] at h⟩
    · exact ⟨fun T hT l => by simp [bRY] at hT; subst hT; rfl, fun P ws j h => by simp [bRY] at h⟩
    · exact ⟨fun T hT l => by simp [bK] at hT; subst hT; rfl, fun P ws j h => by simp [bK] at h⟩
  · intro T hT l; simp [nJ] at hT
  · intro G hG l; simp [nJ] at hG
  · intro m σ h; simp [nJ] at h
  · intro σ v h; simp [nJ] at h
  -- (WF12): label `0`'s one site is a loan, not a fill
  · intro k l hk _ x hx hf
    rw [sites_nJ hy (live_nJ hy hk)] at hx
    simp at hx; subst hx; cases hf
  -- (WF14): nothing in Ω is `⊥`
  · intro pos path h l hl x hx hxp
    rw [sites_nJ hy (live_nJ hy hl)] at hx
    simp only [List.mem_singleton] at hx; subst hx
    simp only at hxp; subst hxp
    have hb : wy.anyAtom (· == .bot) = false := by rcases hy with rfl | rfl <;> rfl
    have := Form.Master.anyAtom_follow_false (P := (· == .bot)) h hb
    simp only [Value.anyAtom] at this
    exact absurd this (by decide)
  -- (WF15), (WF16)
  · intro v hv l; rcases mem_values_stJ hv with rfl | rfl | rfl
    · rcases hy with rfl | rfl <;> rfl
    · rfl
    · rfl
  · intro v hv; rcases mem_values_stJ hv with rfl | rfl | rfl
    · rcases hy with rfl | rfl <;> rfl
    · rfl
    · rfl
  -- `ShapeFacts`
  · intro p v n args _ _ h; simp at h
  · intro v hv l hl
    rcases mem_values_stJ hv with rfl | rfl | rfl
    · rcases hl with hl | hl
      · have hl0 : (0 == l) = true := by
          rcases hy with rfl | rfl
          · simp only [Value.hasLoanM, Value.anyAtom, Bool.or_false] at hl; exact hl
          · simp only [Value.hasLoanM, Value.anyAtom, Bool.or_false] at hl
            rcases Bool.or_eq_true_iff.mp hl with h | h
            · cases h
            · exact h
        rw [beq_iff_eq] at hl0; subst hl0; exact h0
      · rcases hy with rfl | rfl <;> simp [Value.anyAtom, Value.isSealed] at hl
    · rcases hl with hl | hl
      · simp only [vR, Value.hasLoanM, Value.anyAtom, Bool.or_false, Bool.or_eq_true] at hl
        rcases hl with hl | hl | hl <;> cases hl
      · simp [vR, Value.anyAtom, Value.isSealed] at hl
    · rcases hl with hl | hl
      · cases hl
      · simp [Value.anyAtom, Value.isSealed] at hl
  · intro v hv; rcases mem_values_stJ hv with rfl | rfl | rfl
    · rcases hy with rfl | rfl <;> rfl
    · rfl
    · rfl
  · intro p _ h; exact (ckContent_noProof hy h).elim
  · intro σ r h; simp [nJ] at h
  · intro σ r h; simp [nJ] at h
  · refine ⟨?_, fun σ l h => ?_⟩
    · first | rfl | simp [nJ] | decide
    · simp [nJ] at h
  -- the label counter
  · intro l h; rw [occurs_envJ0 hy rfl h]; exact Nat.lt_of_lt_of_le Nat.zero_lt_one hn
  -- (K)
  · refine (fun f i b hb => ?_)
    rcases bind_stJ hb with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · rcases hy with rfl | rfl <;> exact ⟨fun l c e => (nomatch e), fun l c e => (nomatch e)⟩
    · exact ⟨fun l c e T hT => ⟨.tNat, by cases hT; rfl⟩, fun l c e hn => (by cases hn)⟩
    · exact ⟨fun l c e => (nomatch e), fun l c e => (nomatch e)⟩

/-- **The context's part of `Pre`** at the kernel: no declarations, no globals; at every context declaring nothing whose
globals carry no label. PROVED. -/
theorem ctxS_nJ (K : RunCtx) (hΓ : K.Γ = []) (hnl : ∀ n, (K.C.global n).2.label = none) (wy : Value) (n : Nat) :
    Form.CtxS K (nJ wy n) where
  inds := List.nil_prefix
  covers := fun d h => by rw [hΓ] at h; exact absurd h List.not_mem_nil
  faithful := fun _ h => absurd h List.not_mem_nil
  noLabel := hnl
  globals := {
    ty := fun n g hf => by simp [nJ] at hf
    const := fun n g hf => by simp [nJ] at hf
    fn := fun n g t hf => by simp [nJ] at hf
    mem := fun n g hf => by simp [nJ] at hf
    fixEq := fun n _ _ _ _ _ _ _ hf => by simp [nJ] at hf
    accepted := fun n _ _ _ _ _ _ _ hf => by simp [nJ] at hf
    retKind := fun n _ _ _ _ _ _ _ hf => by simp [nJ] at hf
    codeValFree := fun n g t hf => by simp [nJ] at hf
    memBelow := fun n g b hf => by simp [nJ] at hf }

/-- **The assignment's part of `Pre`**: no unknowns, no goal. PROVED. -/
theorem asg_nJ (K : RunCtx) (ρ : Assignment) (wy : Value) (n : Nat) : Form.Asg K ρ (nJ wy n) := by
  refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
  · intro σ _ h; simp [nJ] at h
  · intro m σ h; simp [nJ] at h
  · intro σ v h; simp [nJ] at h
  · intro σ r h; simp [nJ] at h
  · intro σ _ h; simp [nJ] at h
  · intro G h; simp [MState.goalM, nJ] at h
  · intro σ _ h; simp [nJ] at h

/-- **`Pre` at the match's start and at the arm's entry**, at every context declaring nothing whose globals carry no
label. PROVED. -/
theorem pre_M (K : RunCtx) (ρ : Assignment) (hΓ : K.Γ = []) (hnl : ∀ n, (K.C.global n).2.label = none) :
    Form.Pre K ρ sJM := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [sJM_stJ, norm_stJ]
  · exact ctxS_nJ K hΓ hnl _ _
  · rw [hΓ]; exact inv_nJ K.D (.inl rfl) (Nat.le_refl 1) (fun h => by cases h)
  · exact asg_nJ K ρ _ _

theorem pre_A (K : RunCtx) (ρ : Assignment) (hΓ : K.Γ = []) (hnl : ∀ n, (K.C.global n).2.label = none) :
    Form.Pre K ρ sJA := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [sJA_stJ, norm_stJ]
  · exact ctxS_nJ K hΓ hnl _ _
  · rw [hΓ]; exact inv_nJ K.D (.inr rfl) (by decide) (fun _ => Nat.le_refl 2)
  · exact asg_nJ K ρ _ _

/-! ## The arm's exit: the borrow in flight -/

/-- The arm's exit with the result in flight (`ry` moved, `borrow₀ 1` a temporary). -/
abbrev envX (tts : Array (Option Value)) : Env := envJ (.gloan 1 (.loan 0)) .bot #[vR] tts

theorem shape_envX (tts : Array (Option Value)) (p : Pos) :
    Env.shape (envX tts) p = if p = .temp 0 0 then some 0 else none := by
  unfold Env.shape
  rcases p with ⟨f, i⟩ | ⟨f, i⟩
  · rcases f with _ | f
    · rcases i with _ | _ | _ | i <;> rfl
    · rfl
  · rcases f with _ | f
    · rcases i with _ | i <;> rfl
    · rfl

theorem liveLoan_envX {tts : Array (Option Value)} {l : Nat} (h : liveLoan (envX tts) l = true) : l = 0 := by
  rw [liveLoan, findBorrow, allPos_envJ1] at h
  by_cases hl : l = 0
  · exact hl
  · have hb : (0 == l) = false := by simp; omega
    simp [List.find?, valAt, envJ, bY, bRY, bK, vR, Value.holdsBorrow, hb] at h

theorem sitesOf_envX (tts : Array (Option Value)) : Env.sitesOf (envX tts) 0 = [⟨.bind 0 0, [], false⟩] := by
  unfold Env.sitesOf; rw [allPos_envJ1]; rfl

theorem occurs_envX {st : MState} {tts : Array (Option Value)} (hst : st.env = envX tts) {l : Nat} (h : st.Occurs l) : l = 0 := by
  obtain ⟨v, hv, h⟩ := h
  rw [Env.values, hst, allPos_envJ1] at hv
  rcases l with _ | l
  · rfl
  exfalso
  have e1 : (Value.loan 0 == Value.loan (l + 1)) = false := by show Value.beq _ _ = false; simp [Value.beq]
  have e2 : (Value.gloan 1 (.loan 0) == Value.loan (l + 1)) = false := rfl
  have e3 : (Value.borrow 0 (.succ .zero) == Value.loan (l + 1)) = false := rfl
  have e4 : (Value.succ .zero == Value.loan (l + 1)) = false := rfl
  have e5 : (Value.zero == Value.loan (l + 1)) = false := rfl
  have e6 : (Value.bot == Value.loan (l + 1)) = false := rfl
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · simp [valAt, envJ, bY, Value.anyAtom, e1, e2] at h
  · simp [valAt, envJ, bRY, Value.anyAtom, e6] at h
  · simp [valAt, envJ, bK, Value.anyAtom, e5] at h
  · simp [valAt, envJ, vR, Value.anyAtom, e3, e4, e5] at h

theorem positions_sR2' : sR2.positions = [.bind 0 0, .bind 0 1, .bind 0 2, .temp 0 0] := positions_sR2

theorem holderTy_sR2 : holderTy sR2 0 = TyM.nat := by
  have hh : sR2.holderOf 0 = some (.temp 0 0) := by
    unfold SState.holderOf; rw [positions_sR2]; simp [sR2]
  unfold holderTy; rw [hh]; rfl

/-- **The relation at the arm's exit**, the borrow in flight, every clause, no renaming: the reserved label's mark at
`y` is read by no clause; label `0`'s one site is the loan at `y` on both sides; its holder the temporary on both sides.
PROVED. -/
theorem rel_X (K : RunCtx) (ρ : Assignment) (φ : Future) (T? : Option Value) :
    Rel K ρ φ id (sJX.withTempT vR T?) sR2 := by
  have hst : (sJX.withTempT vR T?).env = envX #[T?] := sJX_env T?
  have hmean : ∀ ψ p, Env.mean K.dm K.M K.Γ ρ ψ (envX #[T?]) p = sR2.valAt p ψ := by
    intro ψ p
    rcases p with ⟨f, i⟩ | ⟨f, i⟩
    · rcases f with _ | f
      · rcases i with _ | _ | _ | i <;> rfl
      · rfl
    · rcases f with _ | f
      · rcases i with _ | i
        · show (Value.mean _ _ _ _ _ _ (.zero)).succ = _
          exact Sem.succ_el0 0
        · rfl
      · rfl
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · unfold SM' MState.sstate; rw [hst]; rfl
  · intro l _ ho; rw [occurs_envX hst ho]; exact Nat.zero_lt_one
  · intro ψ _ p _
    show Env.mean _ _ _ _ _ (sJX.withTempT vR T?).env p = _
    rw [hst]; exact hmean ψ p
  · intro p l hp h
    change Env.shape (sJX.withTempT vR T?).env p = some l at h
    rw [hst, shape_envX] at h
    split at h
    · rename_i h'; subst h'; exact absurd trivial hp
    · cases h
  · intro p l' hp h
    simp only [sR2] at h
    split at h
    · rename_i h'; subst h'; exact absurd trivial hp
    · cases h
  · intro f i l h
    change Env.shape (sJX.withTempT vR T?).env (.temp f i) = some l at h
    rw [hst, shape_envX] at h
    split at h
    · rename_i h'; cases h'; cases h
      refine ⟨0, rfl, fun ψ _ => ?_⟩
      change Env.mean K.dm K.M K.Γ ρ (fun l => ψ (id l)) (sJX.withTempT vR T?).env (.temp 0 0) = _
      rw [hst]; exact hmean ψ _
    · cases h
  · intro f j l' h
    simp only [sR2] at h
    split at h
    · rename_i h'; cases h'; cases h
      refine ⟨0, 0, ?_, rfl⟩
      change Env.shape (sJX.withTempT vR T?).env (.temp 0 0) = some 0
      rw [hst, shape_envX]; rfl
    · cases h
  · intro l l' _ _ h; exact h
  · intro l hl x
    rw [hst] at hl ⊢
    obtain rfl := liveLoan_envX hl
    rw [sitesOf_envX]
    rfl
  · intro p l h
    rw [positions_sR2]
    simp only [sR2] at h
    split at h
    · rename_i hp; subst hp; simp
    · cases h
  · intro l hl
    have : l = 0 := by
      have h := hl; unfold SState.Live at h; rw [liveLabels_sR2] at h; simpa using h
    subst this
    refine ⟨by simp [sR2, sR0, Sem.whole], ?_⟩
    rw [holderTy_sR2]
    exact ⟨1, rfl⟩

/-- The arm's exit's kernel. -/
def nX : MState := { env := envJ (.gloan 1 (.loan 0)) .bot #[vR] #[], nextLoan := 2 }

theorem norm_X (T? : Option Value) : (sJX.withTempT vR T?).norm = nX := by
  simp [sJX, sJM, nX, envJ, MState.norm, MState.withTempT, Env.erase, Frame.erase]

theorem values_nX : Env.values nX.env = [.gloan 1 (.loan 0), .bot, .zero, vR] := by
  rw [Env.values, show nX.env = envX #[] from rfl, allPos_envJ1]; rfl

theorem allPos_nX : allPos nX.env = [.bind 0 0, .bind 0 1, .bind 0 2, .temp 0 0] := by
  rw [allPos_eq]; simp [nX, envJ, frameAllPos, List.range_succ]

theorem mem_values_nX {v : Value} (hv : v ∈ Env.values nX.env) :
    v = .gloan 1 (.loan 0) ∨ v = .bot ∨ v = .zero ∨ v = vR := by
  rw [values_nX] at hv; simpa using hv

theorem mem_allPos_nX {p : Pos} (hp : p ∈ allPos nX.env) :
    p = .bind 0 0 ∨ p = .bind 0 1 ∨ p = .bind 0 2 ∨ p = .temp 0 0 := by
  rw [allPos_nX] at hp; simpa using hp

theorem bind_nX {f i : Nat} {b : Binding} (h : nX.env[f]?.bind (fun fr => fr.binds[i]?) = some b) :
    (f = 0 ∧ i = 0 ∧ b = bY (.gloan 1 (.loan 0))) ∨ (f = 0 ∧ i = 1 ∧ b = bRY .bot) ∨ (f = 0 ∧ i = 2 ∧ b = bK) := by
  rcases f with _ | f
  · rcases i with _ | _ | _ | i
    · simp [nX, envJ] at h; exact .inl ⟨rfl, rfl, h.symm⟩
    · simp [nX, envJ] at h; exact .inr (.inl ⟨rfl, rfl, h.symm⟩)
    · simp [nX, envJ] at h; exact .inr (.inr ⟨rfl, rfl, h.symm⟩)
    · simp [nX, envJ] at h
  · simp [nX, envJ] at h

theorem shape_nX (p : Pos) : Env.shape nX.env p = if p = .temp 0 0 then some 0 else none := shape_envX #[] p
theorem live_nX {l : Nat} (h : liveLoan nX.env l = true) : l = 0 := liveLoan_envX (tts := #[]) h
theorem live0_nX : liveLoan nX.env 0 = true := by rw [liveLoan, findBorrow, allPos_nX]; rfl
theorem sites_nX {l : Nat} (hl : l = 0) : Env.sitesOf nX.env l = [⟨.bind 0 0, [], false⟩] := by
  subst hl; exact sitesOf_envX #[]

theorem ckContent_noProof_X {p : Place} (h : ckContent nX.env p = some .proof) : False := by
  unfold ckContent at h
  cases hp : ckVarPos nX.env p.steps.1 with
  | none => rw [hp] at h; cases h
  | some pos =>
    rw [hp] at h
    simp only [Option.bind_some] at h
    have hpos : pos ∈ allPos nX.env := by
      unfold ckVarPos at hp
      split at hp
      · cases hp; rename_i hi
        rw [allPos_nX]
        simp only [show nX.env.size = 1 from rfl, show nX.env[0]!.binds.size = 3 from rfl] at hi ⊢
        simp only [List.mem_cons, List.not_mem_nil, or_false, Pos.bind.injEq, true_and, reduceCtorEq]
        omega
      · cases hp
    have hv : valAt nX.env pos ∈ Env.values nX.env := List.mem_map.mpr ⟨pos, hpos, rfl⟩
    have hb : (valAt nX.env pos).anyAtom (· == .proof) = false := by
      rcases mem_values_nX hv with h' | h' | h' | h' <;> rw [h'] <;> rfl
    have := Form.Master.anyAtom_follow_false (P := (· == .proof)) h hb
    simp only [Value.anyAtom] at this
    exact absurd this (by decide)

/-- **The checker's invariant at the arm's exit**, the borrow in flight (a temporary), `ry` moved, `y` still marked for
the reserved label. PROVED. -/
theorem inv_nX (D : Decisions) : Form.Inv D [] nX := by
  have h0 := live0_nX
  refine ⟨⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ⟨?_, ?_, ?_, ?_⟩, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_,
    ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_⟩, ?_, ?_⟩
  -- (WF1)
  · intro p hp; rcases mem_allPos_nX hp with rfl | rfl | rfl | rfl <;> exact Bool.false_ne_true
  · intro p _ q _ l h1 h2; rw [shape_nX] at h1 h2
    split at h1 <;> split at h2 <;> simp_all
  -- (WF2)
  · intro v hv l hl
    rcases mem_values_nX hv with rfl | rfl | rfl | rfl <;> simp [vR, Value.outerLoans] at hl
    subst hl; exact h0
  · intro l; rw [values_nX]; simp only [List.flatMap_cons, List.flatMap_nil]
    simp [vR, Value.outerLoans]
    exact List.count_le_length
  -- (WF3)
  · exact ⟨fun a => ⟨a, fun b ⟨p, hp, w, hw, hl⟩ => by
      rcases mem_allPos_nX hp with rfl | rfl | rfl | rfl <;> simp [valAt, nX, envJ, bY, bRY, bK, vR] at hw
      obtain ⟨rfl, rfl⟩ := hw; simp [Value.loans] at hl⟩⟩
  -- (WF4)
  · intro v hv; rcases mem_values_nX hv with rfl | rfl | rfl | rfl <;> exact Bool.false_ne_true
  -- (WF6)
  · intro σ h
    refine absurd (MState.refd_lt nX 0 ?_ ?_ ?_ ?_ ?_ ?_ ?_ σ h) (Nat.not_lt_zero _)
    · intro v hv σ hσ
      rcases mem_values_nX hv with rfl | rfl | rfl | rfl <;> simp [vR, Value.hasAbs, Value.anyAtom, BEq.beq, Value.beq] at hσ
    · intro f i b T hb hT σ hσ
      rcases bind_nX hb with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp [bY, bRY, bK] at hT <;> subst hT <;>
        simp [Value.hasAbs, Value.anyAtom, BEq.beq, Value.beq] at hσ
    · intro f i b P ws j hb hT
      rcases bind_nX hb with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;> simp [bY, bRY, bK] at hT
    · intro G hG; simp [nX] at hG
    · intro m σ' h; simp [nX] at h
    · intro σ' v h; simp [nX] at h
    · intro σ' T h; simp [nX] at h
  · intro T hT σ hσ; simp [nX] at hT
  · intro σ r h; simp [nX] at h
  · rfl
  · intro v hv l hl; rcases mem_values_nX hv with rfl | rfl | rfl | rfl <;> simp [vR, Value.loans] at hl
    rcases hl with rfl | rfl <;> decide
  -- (WF8)
  · intro v hv; rcases mem_values_nX hv with rfl | rfl | rfl | rfl <;> rfl
  · intro f i b hb T hT; rcases bind_nX hb with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ <;>
      simp [bY, bRY, bK] at hT <;> subst hT <;> rfl
  · intro T hT; simp [nX] at hT
  · intro G hG; simp [nX] at hG
  -- (WF10)
  · intro v hv; rcases mem_values_nX hv with rfl | rfl | rfl | rfl <;> rfl
  -- (WF11)
  · intro f i b hb; rcases bind_nX hb with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact ⟨fun T hT l => by simp [bY] at hT; subst hT; rfl, fun P ws j h => by simp [bY] at h⟩
    · exact ⟨fun T hT l => by simp [bRY] at hT; subst hT; rfl, fun P ws j h => by simp [bRY] at h⟩
    · exact ⟨fun T hT l => by simp [bK] at hT; subst hT; rfl, fun P ws j h => by simp [bK] at h⟩
  · intro T hT l; simp [nX] at hT
  · intro G hG l; simp [nX] at hG
  · intro m σ h; simp [nX] at h
  · intro σ v h; simp [nX] at h
  -- (WF12)
  · intro k l hk _ x hx hf
    rw [sites_nX (live_nX hk)] at hx
    simp at hx; subst hx; cases hf
  -- (WF14)
  · intro pos path h l hl x hx hxp
    rw [sites_nX (live_nX hl)] at hx
    simp only [List.mem_singleton] at hx; subst hx
    simp only at hxp; subst hxp
    have := Form.Master.anyAtom_follow_false (P := (· == .bot)) h (v := .gloan 1 (.loan 0)) rfl
    simp only [Value.anyAtom] at this
    exact absurd this (by decide)
  -- (WF15), (WF16)
  · intro v hv l; rcases mem_values_nX hv with rfl | rfl | rfl | rfl <;> rfl
  · intro v hv; rcases mem_values_nX hv with rfl | rfl | rfl | rfl <;> rfl
  -- `ShapeFacts`
  · intro p v n args _ _ h; simp at h
  · intro v hv l hl
    rcases mem_values_nX hv with rfl | rfl | rfl | rfl
    · rcases hl with hl | hl
      · have hl0 : (0 == l) = true := by
          simp only [Value.hasLoanM, Value.anyAtom, Bool.or_false] at hl
          rcases Bool.or_eq_true_iff.mp hl with h | h
          · cases h
          · exact h
        rw [beq_iff_eq] at hl0; subst hl0; exact h0
      · simp [Value.anyAtom, Value.isSealed] at hl
    · rcases hl with hl | hl
      · cases hl
      · simp [Value.anyAtom, Value.isSealed] at hl
    · rcases hl with hl | hl
      · cases hl
      · simp [Value.anyAtom, Value.isSealed] at hl
    · rcases hl with hl | hl
      · simp only [vR, Value.hasLoanM, Value.anyAtom, Bool.or_false, Bool.or_eq_true] at hl
        rcases hl with hl | hl | hl <;> cases hl
      · simp [vR, Value.anyAtom, Value.isSealed] at hl
  · intro v hv; rcases mem_values_nX hv with rfl | rfl | rfl | rfl <;> rfl
  · intro p _ h; exact (ckContent_noProof_X h).elim
  · intro σ r h; simp [nX] at h
  · intro σ r h; simp [nX] at h
  · refine ⟨?_, fun σ l h => ?_⟩
    · first | rfl | simp [nX] | decide
    · simp [nX] at h
  -- the label counter
  · intro l h; rw [occurs_envX (tts := #[]) rfl h]; decide
  -- (K)
  · refine (fun f i b hb => ?_)
    rcases bind_nX hb with ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩ | ⟨-, -, rfl⟩
    · exact ⟨fun l c e => (nomatch e), fun l c e => (nomatch e)⟩
    · exact ⟨fun l c e => (nomatch e), fun l c e => (nomatch e)⟩
    · exact ⟨fun l c e => (nomatch e), fun l c e => (nomatch e)⟩

/-- **`Pre` at the arm's exit**, the borrow in flight. PROVED. -/
theorem pre_X (K : RunCtx) (ρ : Assignment) (hΓ : K.Γ = []) (hnl : ∀ n, (K.C.global n).2.label = none) (T? : Option Value) :
    Form.Pre K ρ (sJX.withTempT vR T?) := by
  refine ⟨?_, ?_, ?_⟩ <;> rw [norm_X]
  · exact {
      inds := List.nil_prefix
      covers := fun d h => by rw [hΓ] at h; exact absurd h List.not_mem_nil
      faithful := fun _ h => absurd h List.not_mem_nil
      noLabel := hnl
      globals := {
        ty := fun n g hf => by simp [nX] at hf
        const := fun n g hf => by simp [nX] at hf
        fn := fun n g t hf => by simp [nX] at hf
        mem := fun n g hf => by simp [nX] at hf
        fixEq := fun n _ _ _ _ _ _ _ hf => by simp [nX] at hf
        accepted := fun n _ _ _ _ _ _ _ hf => by simp [nX] at hf
        retKind := fun n _ _ _ _ _ _ _ hf => by simp [nX] at hf
        codeValFree := fun n g t hf => by simp [nX] at hf
        memBelow := fun n g b hf => by simp [nX] at hf } }
  · rw [hΓ]; exact inv_nX K.D
  · refine ⟨⟨?_, ?_, ?_, ?_⟩, ?_, ?_, ?_⟩
    · intro σ _ h; simp [nX] at h
    · intro m σ h; simp [nX] at h
    · intro σ v h; simp [nX] at h
    · intro σ r h; simp [nX] at h
    · intro σ _ h; simp [nX] at h
    · intro G h; simp [MState.goalM, nX] at h
    · intro σ _ h; simp [nX] at h

/-- **The reference's state at the arm's exit is good.** PROVED. -/
theorem sgood_sR2 (dm : DataModel) (φ : Future) : Strict.SGood dm [] φ sR2 where
  bind := fun ψ hψ f i hp => by
    rw [positions_sR2] at hp
    simp only [List.mem_cons, List.not_mem_nil, or_false, Pos.bind.injEq, reduceCtorEq] at hp
    rcases hp with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have h0 := hψ.2 0 (by rw [liveLabels_sR2]; simp)
      exact Strict.goodVal_of_mem dm.read_wholeFields [] (show ψ 0 ∈ₛ[dm.read] TyM.nat from h0)
    · exact .inl (.moved _)
    · exact Strict.goodVal_of_mem dm.read_wholeFields [] (show Sem.el0 Nat 0 ∈ₛ[dm.read] TyM.nat from ⟨0, rfl⟩)
  holder := fun ψ _ p l hl => by
    change (if p = .temp 0 0 then some 0 else none) = some l at hl
    split at hl
    · rename_i hp; subst hp; cases hl
      exact dm.pmem_of_mem (s := .el0 Nat 1) (T := TyM.nat) [] (by simp [Sem.whole]) ⟨1, rfl⟩
    · cases hl
  held := fun l hl => by
    rw [liveLabels_sR2] at hl; simp at hl; subst hl; exact ⟨1, rfl⟩
  holderTy := fun f i l hl => by
    change (if Pos.bind f i = .temp 0 0 then some 0 else none) = some l at hl
    simp at hl
  acyc := by
    refine ⟨fun p ψ ψ' h => ?_, fun r x _ hr => ?_, fun p x hp => ?_⟩
    · have : ψ = ψ' := funext fun y => h y (.inl trivial)
      rw [this]
    · change (if r = .temp 0 0 then some 0 else none) = some x at hr
      split at hr
      · rename_i hp; subst hp; intro ψ ψ' _; rfl
      · cases hr
    · change (if p = .temp 0 0 then some 0 else none) = some x at hp
      split at hp
      · rename_i hp'; subst hp'; cases hp; exact ⟨by rw [positions_sR2]; simp, by show 0 < 1; omega⟩
      · cases hp
  fresh := fun p l h => by
    obtain ⟨ψ, x, hne⟩ := h
    show l < 1
    by_cases hl : l = 0
    · omega
    · exfalso; apply hne
      change SState.valAt _ p ψ = SState.valAt _ p (ψ.upd l x)
      rcases p with ⟨f, i⟩ | ⟨f, i⟩
      · rcases f with _ | f
        · rcases i with _ | _ | _ | i
          · show ψ 0 = (ψ.upd l x) 0
            simp [Future.upd, Ne.symm hl]
          · rfl
          · rfl
          · rfl
        · rfl
      · rcases f with _ | f
        · rcases i with _ | i <;> rfl
        · rfl
  uniq := fun p q l hp hq => by
    change (if p = .temp 0 0 then some 0 else none) = some l at hp
    change (if q = .temp 0 0 then some 0 else none) = some l at hq
    split at hp <;> split at hq <;> simp_all

/-! ## The step is FALSE at `W1`'s match -/

/-- The checker's state after the match. -/
abbrev sJE' : MState := outSt evM sJM 100000

/-- The flags decision as `DecTab` runs it. -/
def flagsR (t : Term) : M (Bool × Bool) := do
  let d ← withLive true (Ochr.declOf 100 false [] [] t)
  pure ((← Ochr.preFlags t d).getD (false, false))

/-- The block's captures the checker computes at the match's start (`ckBlockCaps`, what `DecAligned.blockCaps` reads):
re-rooted `ry`; captures `ry` by move, `k` read in place. Kernel-evaluated. -/
def isCaps : List Place × List (Place × Nat) → Bool
  | ([.var 1], [(.var 1, 2), (.var 0, 0)]) => true
  | _ => false
theorem ok_caps : isOk (ckBlockCaps 100 tM) sJM 100000 = true := by decide +kernel
theorem val_caps : isCaps (outVal (ckBlockCaps 100 tM) sJM 100000) = true := by decide +kernel

theorem ok_flM : isOk (flagsR tM) (scopeState sJE' RJ) 100000 = true := by decide +kernel
theorem val_flM : outVal (flagsR tM) (scopeState sJE' RJ) 100000 = (false, false) := by decide +kernel
theorem ok_flR : isOk (flagsR (.place (.var 1))) (scopeState sJE' RJ) 100000 = true := by decide +kernel
theorem val_flR : outVal (flagsR (.place (.var 1))) (scopeState sJE' RJ) 100000 = (false, false) := by decide +kernel
theorem ok_pdR : isOk (withLive true (Ochr.placeDecl 100 [] (.var 1))) (scopeState sJE' RJ) 100000 = true := by
  decide +kernel
def isRefO : DeclInfo → Bool
  | .ref .other => true
  | _ => false
theorem isRefO_eq {d : DeclInfo} (h : isRefO d = true) : d = .ref .other := by
  unfold isRefO at h; split at h
  · rfl
  · cases h
def isV1 : List Place → Bool
  | [.var 1] => true
  | _ => false
theorem isV1_eq {l : List Place} (h : isV1 l = true) : l = [.var 1] := by
  unfold isV1 at h; split at h
  · rfl
  · cases h
theorem isCaps_eq {c : List Place × List (Place × Nat)} (h : isCaps c = true) :
    c = ([.var 1], [(.var 1, 2), (.var 0, 0)]) := by
  unfold isCaps at h; split at h
  · rfl
  · cases h
theorem val_pdR : outVal (withLive true (Ochr.placeDecl 100 [] (.var 1))) (scopeState sJE' RJ) 100000 = .ref .other :=
  isRefO_eq (by decide +kernel)
theorem ok_cpR : isOk (Ochr.declCopy 100 (.ref .other)) sJE' 100000 = true := by decide +kernel
theorem val_cpR : outVal (Ochr.declCopy 100 (.ref .other)) sJE' 100000 = false := by decide +kernel
theorem ok_jm : isOk (withLive true (Ochr.jdMoves 100 [] [] tM [])) (scopeState sJE' RJ) 100000 = true := by decide +kernel
theorem val_jm : outVal (withLive true (Ochr.jdMoves 100 [] [] tM [])) (scopeState sJE' RJ) 100000 = [.var 1] :=
  isV1_eq (by decide +kernel)
theorem ok_dc : isOk (withLive true (Ochr.declOf 100 false [] [] tM)) (scopeState sJE' RJ) 100000 = true := by
  decide +kernel
theorem val_dc : outVal (withLive true (Ochr.declOf 100 false [] [] tM)) (scopeState sJE' RJ) 100000 = .ref .other :=
  isRefO_eq (by decide +kernel)

/-- **The table's reading of the match**, from its alignment with the checker (`DecTab`, at the state after the match;
each decision kernel-evaluated) and the block's captures the checker computes. -/
theorem decJ_of {D : Decisions} (hD : DecTab D sJE') (hc : D.blockCaps RJ [] tM = ([.var 1], [(.var 1, 2), (.var 0, 0)])) :
    DecJ D where
  flM := by rw [hD.flags 100 RJ tM _ 100000 _ (runs_out (flagsR tM) _ 100000 ok_flM), val_flM]
  caps := hc
  flR := by rw [hD.flags 100 RJ _ _ 100000 _ (runs_out (flagsR (.place (.var 1))) _ 100000 ok_flR), val_flR]
  pdR := by rw [hD.placeDecl 100 RJ _ _ 100000 _ (runs_out _ _ 100000 ok_pdR), val_pdR]
  cpR := by rw [hD.copy 100 _ _ 100000 _ (runs_out _ _ 100000 ok_cpR), val_cpR]
  jm := by rw [hD.joinMoves 100 RJ [] tM _ 100000 _ (runs_out _ _ 100000 ok_jm), val_jm]
  dc := by rw [hD.declOf 100 RJ tM _ 100000 _ (runs_out _ _ 100000 ok_dc), val_dc]

theorem tM_valFree : tM.valFree = true := rfl

theorem absBelow_tM (n : Nat) : tM.absBelow n := fun σ h => by
  simp [tM, Term.anyAtom] at h

theorem valClean_vals {v : Value} (hv : v = .loan 0 ∨ v = vR ∨ v = .zero) : Form.Master.ValClean 0 v := by
  refine ⟨fun σ h => ?_, ?_⟩
  · rcases hv with rfl | rfl | rfl <;> simp [vR, Value.hasAbs, Value.anyAtom, BEq.beq, Value.beq] at h
  · rcases hv with rfl | rfl | rfl <;> decide

theorem tyClean_T {T : Value} (hT : T = .tNat ∨ T = .tRef .tNat) : Form.Master.TyClean 0 T := by
  refine ⟨⟨fun σ h => ?_, ?_⟩, fun l => ?_⟩
  · rcases hT with rfl | rfl <;> simp [Value.hasAbs, Value.anyAtom, BEq.beq, Value.beq] at h
  · rcases hT with rfl | rfl <;> decide
  · rcases hT with rfl | rfl <;> rfl

theorem stClean_M : Form.Master.StClean sJM := by
  refine ⟨fun fr hfr => ?_, fun T h => by simp [sJM] at h, fun G h => by simp [sJM] at h,
    fun σ r h => by simp [sJM] at h, fun σ r h => by simp [sJM] at h, fun m σ h => by simp [sJM] at h,
    fun g h => by simp [sJM] at h, rfl⟩
  simp only [sJM, Env.erase, Frame.erase, envJ] at hfr
  simp at hfr
  subst hfr
  refine ⟨fun v hv => by simp at hv, fun b hb => ?_⟩
  simp at hb
  rcases hb with rfl | rfl | rfl
  · refine ⟨valClean_vals (.inl rfl), fun T hT => ?_, fun P ws j h => by simp [bY] at h⟩
    simp [bY] at hT; subst hT; exact tyClean_T (.inl rfl)
  · refine ⟨valClean_vals (.inr (.inl rfl)), fun T hT => ?_, fun P ws j h => by simp [bRY] at h⟩
    simp [bRY] at hT; subst hT; exact tyClean_T (.inr rfl)
  · refine ⟨valClean_vals (.inr (.inr rfl)), fun T hT => ?_, fun P ws j h => by simp [bK] at h⟩
    simp [bK] at hT; subst hT; exact tyClean_T (.inl rfl)

/-! ## After the repair: the relation holds after the join (the acceptance instance) -/

/-- The checker's state after the join, with the result in flight: `y = lent₀ loan₀`. -/
abbrev envE (tts : Array (Option Value)) : Env := envJ (.gloan 0 (.loan 0)) .bot #[vR] tts

theorem sJE_env (T? : Option Value) : (sJE.withTempT vR T?).env = envE #[T?] := rfl

theorem shape_envE (tts : Array (Option Value)) (p : Pos) :
    Env.shape (envE tts) p = if p = .temp 0 0 then some 0 else none := by
  unfold Env.shape
  rcases p with ⟨f, i⟩ | ⟨f, i⟩
  · rcases f with _ | f
    · rcases i with _ | _ | _ | i <;> rfl
    · rfl
  · rcases f with _ | f
    · rcases i with _ | i <;> rfl
    · rfl

theorem liveLoan_envE {tts : Array (Option Value)} {l : Nat} (h : liveLoan (envE tts) l = true) : l = 0 := by
  rw [liveLoan, findBorrow, allPos_envJ1] at h
  by_cases hl : l = 0
  · exact hl
  · have hb : (0 == l) = false := by simp; omega
    simp [List.find?, valAt, envJ, bY, bRY, bK, vR, Value.holdsBorrow, hb] at h

theorem sitesOf_envE (tts : Array (Option Value)) : Env.sitesOf (envE tts) 0 = [⟨.bind 0 0, [], true⟩] := by
  unfold Env.sitesOf; rw [allPos_envJ1]; rfl

theorem occurs_envE {st : MState} {tts : Array (Option Value)} (hst : st.env = envE tts) {l : Nat} (h : st.Occurs l) :
    l = 0 := by
  obtain ⟨v, hv, h⟩ := h
  rw [Env.values, hst, allPos_envJ1] at hv
  rcases l with _ | l
  · rfl
  exfalso
  have e1 : (Value.loan 0 == Value.loan (l + 1)) = false := by show Value.beq _ _ = false; simp [Value.beq]
  have e2 : (Value.gloan 0 (.loan 0) == Value.loan (l + 1)) = false := rfl
  have e3 : (Value.borrow 0 (.succ .zero) == Value.loan (l + 1)) = false := rfl
  have e4 : (Value.succ .zero == Value.loan (l + 1)) = false := rfl
  have e5 : (Value.zero == Value.loan (l + 1)) = false := rfl
  have e6 : (Value.bot == Value.loan (l + 1)) = false := rfl
  simp only [List.map_cons, List.map_nil, List.mem_cons, List.not_mem_nil, or_false] at hv
  rcases hv with rfl | rfl | rfl | rfl
  · simp [valAt, envJ, bY, Value.anyAtom, e1, e2] at h
  · simp [valAt, envJ, bRY, Value.anyAtom, e6] at h
  · simp [valAt, envJ, bK, Value.anyAtom, e5] at h
  · simp [valAt, envJ, vR, Value.anyAtom, e3, e4, e5] at h

/-- **THE ACCEPTANCE INSTANCE (after D386)**: the reference's run of `W1`'s match reaches `sR4` (`run_sR0`), and `sR4`
is related to the checker's state after the join with the result in flight, every clause, no renaming: label `0` is
lent at `y` as a fill on both sides. PROVED. -/
theorem rel_E (K : RunCtx) (ρ : Assignment) (φ : Future) (T? : Option Value) :
    Rel K ρ φ id (sJE.withTempT vR T?) sR4 := by
  have hst : (sJE.withTempT vR T?).env = envE #[T?] := sJE_env T?
  have hmean : ∀ ψ p, Env.mean K.dm K.M K.Γ ρ ψ (envE #[T?]) p = sR4.valAt p ψ := by
    intro ψ p
    rcases p with ⟨f, i⟩ | ⟨f, i⟩
    · rcases f with _ | f
      · rcases i with _ | _ | _ | i <;> rfl
      · rfl
    · rcases f with _ | f
      · rcases i with _ | i
        · show (Value.mean _ _ _ _ _ _ (.zero)).succ = _
          exact Sem.succ_el0 0
        · rfl
      · rfl
  refine ⟨?_, ?_, ⟨?_, ?_, ?_, ?_, ?_⟩, ?_, ?_, ?_, ?_⟩
  · unfold SM' MState.sstate; rw [hst]; rfl
  · intro l _ ho; rw [occurs_envE hst ho]; exact Nat.zero_lt_one
  · intro ψ _ p _
    show Env.mean _ _ _ _ _ (sJE.withTempT vR T?).env p = _
    rw [hst]; exact hmean ψ p
  · intro p l hp h
    change Env.shape (sJE.withTempT vR T?).env p = some l at h
    rw [hst, shape_envE] at h
    split at h
    · rename_i h'; subst h'; exact absurd trivial hp
    · cases h
  · intro p l' hp h
    simp only [sR4, sR2, SState.setLent] at h
    split at h
    · rename_i h'; subst h'; exact absurd trivial hp
    · cases h
  · intro f i l h
    change Env.shape (sJE.withTempT vR T?).env (.temp f i) = some l at h
    rw [hst, shape_envE] at h
    split at h
    · rename_i h'; cases h'; cases h
      refine ⟨0, rfl, fun ψ _ => ?_⟩
      change Env.mean K.dm K.M K.Γ ρ (fun l => ψ (id l)) (sJE.withTempT vR T?).env (.temp 0 0) = _
      rw [hst]; exact hmean ψ _
    · cases h
  · intro f j l' h
    simp only [sR4, sR2, SState.setLent] at h
    split at h
    · rename_i h'; cases h'; cases h
      refine ⟨0, 0, ?_, rfl⟩
      change Env.shape (sJE.withTempT vR T?).env (.temp 0 0) = some 0
      rw [hst, shape_envE]; rfl
    · cases h
  · intro l l' _ _ h; exact h
  · intro l hl x
    rw [hst] at hl ⊢
    obtain rfl := liveLoan_envE hl
    rw [sitesOf_envE]
    simp [sR4, SState.setLent]
  · intro p l h
    rw [show sR4.positions = sR2.positions from rfl, positions_sR2]
    simp only [sR4, sR2, SState.setLent] at h
    split at h
    · rename_i hp; subst hp; simp
    · cases h
  · intro l hl
    have : l = 0 := by
      have h := hl; unfold SState.Live at h; rw [show sR4.liveLabels = sR2.liveLabels from rfl, liveLabels_sR2] at h
      simpa using h
    subst this
    refine ⟨by simp [sR4, sR2, sR0, SState.setLent, Sem.whole], ?_⟩
    rw [show holderTy sR4 0 = holderTy sR2 0 from rfl, holderTy_sR2]
    exact ⟨1, rfl⟩

/-- **The run and the relation together**: the reference's run of `W1`'s match from its start reaches a state related to
the checker's after the join (the conclusion's `Rel` clause of `EvalAt` at the instance where it failed before D386).
PROVED. -/
theorem out_rel_W1 (K : RunCtx) (ρ : Assignment) (φ : Future) (hDJ : DecJ K.D) (hint : TyS) :
    runT K ρ φ false hint tM sR0 = some (rJ, sR4) ∧ Rel K ρ φ id (sJE.withTempT vR (some (.tRef .tNat))) sR4 :=
  ⟨run_sR0 hDJ ρ hint, rel_E K ρ φ _⟩

end Ochr.Meaning.Regress.JoinSites
