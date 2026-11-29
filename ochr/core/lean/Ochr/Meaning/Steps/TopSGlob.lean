import Ochr.Meaning.Steps.TopSFix

/-!
# The acceptance test at `Sn`: the growth of the context by `Sn`'s meaning (`GlobGrowG`), and `hlinks_S` (lead51; copied for `Sn` by lead52, docs/31 D304)

`Sn`'s closure computed (the body's run at a number `m` reads the parameter and returns `m + 1`, at every context with
`DecI`, assignment and future), so its stored meaning is every later context's closure; `GlobGrowG` at `Sn`'s program
(the fixpoint equation is a definition without `by`, `FixEqDesc.fixEqG_of`'s `none` case); `ConstG`, `FixG` vacuous;
`hlinks_S`.
-/

namespace Ochr.Meaning.Steps.Form.Top.ST

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master
open Ochr.Consistency Ochr.Meaning.Assembly Ochr.Meaning.Steps.Form.FixEqDesc
open Ochr.Meaning.Steps.Form.ColumnI (psI outI stI ρAt)

open Classical in
/-- **`Sn`'s closure at a number** (PROVED at every context with `DecI`, assignment and future): the body `S(n)` reads
`n` (a move: `copy .other = false`; `S`'s argument at no hint, `n` being no argument form, main's D150) and returns its
successor, no label, no cell. -/
theorem fixBodyU_Sn (K : RunCtx) (hd : DecI K.D) (ρ : Assignment) (φ : Future) (m : Nat) :
    fixBodyU K ρ φ fbI formG psI outI 0 bodySn [.el0 Nat m] = some ⟨.el0 Nat (m + 1), [], none⟩ := by
  unfold fixBodyU fixBodyWith
  dsimp only
  rw [show formG = emptyState 0 from rfl, ColumnI.start_I (dm := K.dm) (D := K.D) (ρ := ρ) (φ := φ) fbI rfl m]
  dsimp only
  rw [show fnErasedD fbI.2.2 = false from rfl, SM.bodyRun_false]
  generalize hs₂ : SM' (ColumnI.KI K.dm K.D φ) (ρAt ρ m) stI = s₂
  have hsc : scopeOf s₂ = RIu := by rw [← hs₂]; rfl
  have hsh : s₂.shape = fun _ => none := by rw [← hs₂]; exact funext fun p => ColumnI.Aux.shape_SM p
  have hres : resolve s₂ (.var 0) = some (.bind 1 1, []) := by rw [← hs₂]; rfl
  have hll : s₂.liveLabels = [] := by rw [← hs₂]; exact ColumnI.Aux.liveLabels_SM
  have hval : ∀ ψ, s₂.valAt (.bind 1 1) ψ = .el0 Nat m := fun ψ => by
    rw [← hs₂, ColumnI.Aux.valAt_SM_eq]; rfl
  have hty : (s₂.tyAt (.bind 1 1)).m = TyM.nat := by rw [← hs₂]; exact ColumnI.Aux.tyAt_SM_n
  have hok : ContentOk K φ (.var 0) s₂ := by
    unfold ContentOk; rw [hres]; intro k hk; rw [hll] at hk; exact absurd hk (Nat.not_lt_zero _)
  have hco : contentOf K φ (.var 0) s₂ = some ((.el0 Nat m, s₂.tyAt (.bind 1 1), .bind 1 1, []), s₂) := by
    unfold contentOf; rw [hres]; dsimp only; rw [Attack.access_noShape s₂ hsh, hval]; rfl
  have hset : setContent K φ (.bind 1 1) [] .moved s₂ = some (⟨⟩, s₂.setAt (.bind 1 1) fun _ => .moved) := by
    unfold setContent; dsimp only
    rw [if_pos (fun ψ _ => by rw [Attack.updAt_nil]; rfl)]
    simp only [Attack.updAt_nil, Option.getD_some]
  have hg : ReadGood K.dm.read (s₂.tyAt (.bind 1 1)).m (.el0 Nat m) := by rw [hty]; exact Or.inl ⟨m, rfl⟩
  have hrp : readPlace K φ (.var 0) false s₂ =
      some ((.el0 Nat m, { s₂.tyAt (.bind 1 1) with label := none }), s₂.setAt (.bind 1 1) fun _ => .moved) := by
    have hsh1 : s₂.shape (.bind 1 1) = none := by rw [hsh]
    simp [readPlace, hco, hset, hsh1, Sem.whole, hg, bind, Option.bind]
  -- `S`'s argument, the read of `n`, at no hint (`n` is no argument form)
  have hx : runT K ρ φ false (Term.place (.var 0)).succHint (.place (.var 0)) s₂ =
      some ((.el0 Nat m, { s₂.tyAt (.bind 1 1) with label := none }), s₂.setAt (.bind 1 1) fun _ => .moved) := by
    rw [show (Term.place (.var 0)).succHint = .plain TyM.err from rfl,
      runT_place K ρ φ false _ (.var 0) s₂ (by rw [hsc]; exact hd.2.2.2.2.2.2.2.2.2.2.1), hsc, hd.2.2.2.2.2.1,
      hd.2.2.2.2.2.2.1, SM.guarded_of hok, hrp]
  have hrun : runT K ρ φ true (fbI.2.1 [.el0 Nat m]) bodySn s₂ =
      some ((.el0 Nat (m + 1), .plain TyM.nat), s₂.setAt (.bind 1 1) fun _ => .moved) := by
    unfold bodySn
    rw [runT_succ_of _ _ _ s₂ (by rw [hsc]; exact hd.2.2.2.2.1) hx rfl]
    unfold SM.strictS
    dsimp only
    rw [Sem.succ_el0, if_pos ⟨m + 1, rfl⟩]
  rw [hrun]
  have hl3 : (s₂.setAt (.bind 1 1) fun _ => .moved).liveLabels = [] := by rw [Strict.liveLabels_setAt]; exact hll
  dsimp only
  rw [hl3, List.filter_nil, if_pos (by unfold EndsOk; exact trivial)]
  rfl

end Ochr.Meaning.Steps.Form.Top.ST
