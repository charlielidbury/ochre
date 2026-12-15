import Ochr.Meaning.Regress.CE4_flipped
import Ochr.Meaning.Regress.CE5_flipped
import Ochr.Meaning.Steps.Sim
import Ochr.Machine

/-!
# The checker's state is not `Below` the reference state after a borrow was held (built)

docs/31, D20 item 1 (second lead, 2026-11-13). Every step statement concludes
`Below (MState.mean … st') s'.toMean`: the checker's state position by position below the
reference run's. `Below` reads EVERY position, temporaries included, and the two states do not
have the same temporaries:

* the reference run parks a borrow in a temporary of the top frame from its creation until it
  is bound (`borrowPlace`, D14), and when the borrow is bound the temporary stays, reading `⊥`
  (`SState.takeLabel`);
* the checker carries a value in flight in its monad, so its frame has no temporary there, and a
  position outside the environment means `err` (`Env.mean`).

`err ⊑ ⊥` is false (`⊥` is below everything, not above), so after any `let r = &y` the checker's
state is not `Below` the reference's. Checked on the accepted program `let r = &y; ()` from the
state where `y = Z` is bound:

* `checkerNoTemps`: the checker accepts it (typed) and its final frame has no temporary
  (a `#guard`: evaluated at build on `Machine.eval`, not kernel-checked);
* `let_borrow_run`: the reference run ends in `aF`, whose temporary `0` reads `⊥` (`aF_temp`);
* `not_below_stale_temp`: so no state with no temporary there is `Below` it.

Consequence: `letIn_step_stmt`, `eval_step_stmt` and `evalCore_step_stmt` were false as first
stated (their `Below` conjunct), on the simplest program that holds a borrow; they are restated
in the simulation form (`Steps/Statements.lean`, `Rel`). The relation the statements need
compares bindings position by position and borrows in flight by LABEL (`Sim`), which does hold
here (`sim_stale_temp`).
-/

namespace Ochr.Meaning.Regress.StaleTemp
open Ochr Ochr.Meaning Ochr.Meaning.Regress.CE4flip
open Ochr.Meaning.Regress.CE5flip (NoInv invalidate_noInv lentOk_root)

/-- `let r = &y; ()`, in a scope where `y` is variable `0`. -/
def tLet : Term := .letIn ⟨"r"⟩ (.borrow (.var 0)) .tt

/-- The checker's state with `y : Nat ↦ Z` bound and no temporary. -/
def stY : MState := { env := #[{ binds := #[{ hint := ⟨"y"⟩, ty := some .tNat, val := .zero }] }] }

/-- The checker accepts `let r = &y; ()` in typed mode, and leaves one binding and no temporary.
Evaluated at build (`#guard`), not proved: the kernel's `decide` on `Machine.eval` times out. -/
def checkerNoTemps : Bool :=
  match (runMachine (Ochr.eval 100 true tLet none) stY 1000).1 with
  | .ok _ st' => st'.env.size == 1 && (st'.env[0]!).binds.size == 1 && (st'.env[0]!).temps.size == 0
  | _ => false
#guard checkerNoTemps

section
variable (K : RunCtx) (ρ : Assignment) (φ : Future)

/-- `r`'s binding: the borrow's content at `Nat`, labelled `n`. -/
noncomputable def rB (n : Nat) : SBinding :=
  { ty := { TyS.plain TyM.nat with label := some n }, val := fun _ => .el0 Nat 0,
    decl := K.D.declOf (scopeOf (a2 K n)) (.borrow (.var 0)) }

theorem take_a2 (n : Nat) : (a2 K n).takeLabel n =
    { ((a2 K n).setAt (.temp 0 0) fun _ => .moved) with
      shape := fun p => if p = .temp 0 0 then none else (a2 K n).shape p } := by
  unfold SState.takeLabel; rw [holder_a2]

/-- After `r` is bound: the temporary reads `⊥`, and `r` holds the borrow. -/
noncomputable def a3 (n : Nat) : SState := pushBindShaped (a2 K n) (rB K n)

/-- The reference's state after the `let`: `r` dropped, its borrow ended. -/
noncomputable def aF (n : Nat) : SState := ((a3 K n).endAt n (.bind 0 1)).dropLast

theorem positions_a3 (n : Nat) : (a3 K n).positions = [.bind 0 0, .bind 0 1, .temp 0 0] := by
  unfold a3 pushBindShaped
  simp only [rB, take_a2]
  rw [SState.positions_eq]
  rfl

theorem holder_a3 (n : Nat) : (a3 K n).holderOf n = some (.bind 0 1) := by
  unfold SState.holderOf
  rw [positions_a3]
  unfold a3 pushBindShaped
  simp only [rB, take_a2]
  simp [SState.pushBind, SState.setAt, SState.topIdx, a2]

theorem held_a3 (n : Nat) :
    (match (a3 K n).env.getLast? with
      | some fr => (a3 K n).shape (.bind (a3 K n).topIdx (fr.binds.length - 1))
      | none => none) = some n := by
  unfold a3 pushBindShaped
  simp only [rB, take_a2]
  simp [SState.pushBind, SState.setAt, SState.topIdx, a2]

theorem heldTy_takeLabel (s : SState) (l : Nat) : (s.takeLabel l).heldTy = s.heldTy := by
  unfold SState.takeLabel
  cases h : s.holderOf l with
  | none => simp [h]
  | some r => cases r <;> simp [h, SState.setAt]

theorem heldTy_pushBindShaped (s : SState) (b : SBinding) : (pushBindShaped s b).heldTy = s.heldTy := by
  unfold pushBindShaped
  split
  · simp only []
    split
    · simp [SState.pushBind, heldTy_takeLabel]
    · simp [SState.pushBind, heldTy_takeLabel]
  · simp [SState.pushBind]

theorem endOk_a3 (n : Nat) : EndOk K φ (a3 K n) n := by
  intro r hr ψ _
  rw [holder_a3] at hr
  cases hr
  have hv : (a3 K n).valAt (.bind 0 1) ψ = .el0 Nat 0 := by
    unfold a3 pushBindShaped; simp only [rB, take_a2]
    simp [SState.valAt, SState.pushBind, SState.setAt, SState.topIdx, a2]
  have ht : (a3 K n).heldTy n = TyM.nat := by
    unfold a3; rw [heldTy_pushBindShaped]; simp [a2]
  rw [hv]
  show Sem.el0 Nat 0 ∈ₛ[K.dm.read] (a3 K n).heldTy n
  rw [ht]; exact ⟨(0 : Nat), rfl⟩

theorem guard_a3 (n : Nat) :
    (match (match (a3 K n).env.getLast? with
        | some fr => (a3 K n).shape (.bind (a3 K n).topIdx (fr.binds.length - 1))
        | none => none) with
      | some l => EndOk K φ (a3 K n) l | none => LetLendersOk K φ (a3 K n)) := by
  rw [held_a3]
  exact endOk_a3 K φ n

/-- The reference run of `let r = &y; ()` from `y = Z` ends in `aF`. -/
theorem let_borrow_run (hfl : NoStmt K) (hinv : NoInv K) (n : Nat) (hint : TyS) :
    run K ρ φ hint tLet (a1 K n) = some ((.el0 Unit (), .plain TyM.unit), aF K n) := by
  rw [tLet, run_letIn ρ φ K hfl, run_borrow ρ φ K hfl, strictBorrow_a1g]
  have hl1 : lentOk K φ (.var 0) (a2 K n) := lentOk_root K φ (pos := .bind 0 0) rfl
  have hv1 := Ochr.Meaning.Attack.invalidateOk_noInv K φ hinv (.var 0) (a2 K n)
  simp only [invalidate_noInv K φ hinv, hl1, hv1, and_self, if_true, Option.bind_some]
  have htt : run K ρ φ (.plain .err) .tt (pushBindShaped (a2 K n) (rB K n)) = some ((.el0 Unit (), .plain TyM.unit), a3 K n) := by rw [run, runT] <;> rfl
  erw [htt]
  simp only [Option.bind_some]
  erw [if_pos (guard_a3 K φ n)]
  show some ((Sem.el0 Unit (), TyS.plain TyM.unit), (match (match (a3 K n).env.getLast? with
            | some fr => (a3 K n).shape (.bind (a3 K n).topIdx (fr.binds.length - 1))
            | none => none) with
          | some l => (a3 K n).endLabel l | none => letLenders (a3 K n)).dropLast) = _
  rw [held_a3]
  show some ((Sem.el0 Unit (), TyS.plain TyM.unit), ((a3 K n).endLabel n).dropLast) = _
  rw [SState.endLabel_eq (holder_a3 K n)]
  rfl

/-- The reference's final state keeps the temporary the borrow was parked in, reading `⊥`. -/
theorem aF_temp (n : Nat) (ψ : Future) : (aF K n).valAt (.temp 0 0) ψ = .moved := by
  have h1 : (aF K n).valAt (.temp 0 0) = ((a3 K n).endAt n (.bind 0 1)).valAt (.temp 0 0) := by
    unfold aF
    apply SState.valAt_dropLast
    unfold SState.dropped
    cases ((a3 K n).endAt n (.bind 0 1)).env.getLast? <;> simp
  rw [h1, SState.endAt_valAt _ _ _ _ (by rw [positions_a3]; simp)]
  simp only [show (Pos.temp 0 0 = Pos.bind 0 1) = False from by simp, if_false]
  unfold a3 pushBindShaped
  simp only [rB, take_a2]
  rfl

end

/-- No state whose frame `0` has no temporary `0` is `Below` a reference state whose temporary
`0` reads `⊥`: a missing position means `err`, and `err ⊑ ⊥` is false. -/
theorem not_below_stale_temp (dm : DataModel) (C : CodeMeaning) (Γ : List IndDecl) (ρ : Assignment)
    (st : MState) (s : SState) (hst : st.env[0]?.bind (·.temps[0]?) = none)
    (hs : ∀ ψ, s.valAt (.temp 0 0) ψ = .moved) :
    ¬ Below (MState.mean dm C Γ ρ st) s.toMean := by
  intro h
  obtain ⟨ψ, hv, -⟩ := h (fun _ => .err)
  have := hv (.temp 0 0)
  simp only [MState.mean, Env.mean, hst, SState.toMean, hs] at this
  cases this

section
variable (K : RunCtx) (ρ : Assignment)

theorem dropped_aF (n : Nat) : ((a3 K n).endAt n (.bind 0 1)).dropped = some (.bind 0 1) := by
  unfold SState.dropped SState.endAt a3 pushBindShaped
  simp only [rB, take_a2]
  simp [SState.pushBind, SState.setAt, SState.topIdx, SState.mapVals, a2]

theorem a3_y (n : Nat) (ψ : Future) : (a3 K n).valAt (.bind 0 0) ψ = ψ n := by
  unfold a3 pushBindShaped; simp only [rB, take_a2]; rfl

theorem a3_r (n : Nat) (ψ : Future) : (a3 K n).valAt (.bind 0 1) ψ = .el0 Nat 0 := by
  unfold a3 pushBindShaped; simp only [rB, take_a2]; rfl

theorem aF_y (n : Nat) (ψ : Future) : (aF K n).valAt (.bind 0 0) ψ = .el0 Nat 0 := by
  have h1 : (aF K n).valAt (.bind 0 0) = ((a3 K n).endAt n (.bind 0 1)).valAt (.bind 0 0) := by
    unfold aF
    apply SState.valAt_dropLast
    rw [dropped_aF]; simp
  rw [h1, SState.endAt_valAt _ _ _ _ (by rw [positions_a3]; simp)]
  simp only [show (Pos.bind 0 0 = Pos.bind 0 1) = False from by simp, if_false]
  rw [a3_y, a3_r]
  simp [Future.upd]

theorem aF_other (n : Nat) (f i : Nat) (h : (f, i) ≠ (0, 0)) : (aF K n).valAt (.bind f i) = fun _ => .err := by
  apply SState.valAt_of_not_mem
  intro hm
  obtain ⟨hm', hd⟩ := SState.mem_positions_dropLast hm
  rw [SState.endAt_positions, positions_a3] at hm'
  rw [dropped_aF] at hd
  simp only [List.mem_cons, Pos.bind.injEq, reduceCtorEq, List.not_mem_nil, or_false] at hm'
  rcases hm' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
  · exact h rfl
  · exact hd rfl

/-- **The relation the statements need holds where `Below` fails**: the checker's state after
`let r = &y; ()` (one binding `y ↦ Z`, no temporary) is simulated by the reference's final state
`aF`, whose stale temporary `Sim` does not read. -/
theorem sim_stale_temp (C : CodeMeaning) (n : Nat) : Steps.Sim (MState.mean K.dm C K.Γ ρ stY) (aF K n) := by
  intro φ'
  refine ⟨φ', fun p hp => ?_, fun p l _ hl => ?_, fun f i l hl => ?_⟩
  · cases p with
    | temp f i => exact absurd trivial hp
    | bind f i =>
      by_cases h : (f, i) = (0, 0)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
        rw [aF_y]
        exact Sem.le_refl _
      · rw [aF_other K n f i h]
        have : (MState.mean K.dm C K.Γ ρ stY).val φ' (.bind f i) = .err := by
          simp only [MState.mean, Env.mean, stY]
          rcases f with _ | f
          · rcases i with _ | i
            · exact absurd rfl h
            · rfl
          · rfl
        rw [this]
        exact Sem.le_refl _
  · exfalso
    simp only [MState.mean, Env.shape, stY] at hl
    cases p with
    | bind f i => rcases f with _ | f <;> rcases i with _ | i <;> cases hl
    | temp f i => rcases f with _ | f <;> cases hl
  · exfalso
    simp only [MState.mean, Env.shape, stY] at hl
    rcases f with _ | f <;> cases hl

end

end Ochr.Meaning.Regress.StaleTemp
