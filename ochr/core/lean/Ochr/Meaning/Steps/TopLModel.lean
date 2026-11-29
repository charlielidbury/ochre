import Ochr.Meaning.Steps.TopLCheck
import Ochr.Meaning.Steps.TopIHlinks

/-!
# The acceptance test at `L`: the reference's reading of `L`'s type (lead56)

The domain `Nat` (`psI`), the sort `0`, the codomain's reading a proposition (`.prop`: `L`'s calls are erased), and the
codomain at a number `a`: the reference's `Eq` runs to `prop (a = a)` (`codL_at`: `Nat` at level `1`, each side the read
of the parameter, a member, the strict test `EqOk` passing), at every table meeting `DecL`.
-/

namespace Ochr.Meaning.Steps.Form.Top.LT

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master
open Ochr.Consistency Ochr.Meaning.Assembly
open Ochr.Meaning.Steps.Form.ColumnI (psI outI)

section
variable (K : RunCtx) (ρ : Assignment) (φ : Future)

theorem paramDecls_L (h : DecL K.D) : K.D.paramDecls (scopeOf formG) [.nat] = [.other] := by
  show K.D.paramDecls [] [.nat] = [.other]
  simp [Decisions.paramDecls, Decisions.teleDecls, h.1]

theorem bindsOf_L (h : DecL K.D) : bindsOf K ρ φ formG [.nat] = [(fun _ => .plain TyM.nat, .other)] :=
  ColumnI.bindsOf_nat K ρ φ formG (paramDecls_L K h)

theorem psG_L (h : DecL K.D) : psG K ρ φ [.nat] = psI := ColumnI.runDoms_nat K ρ φ formG (paramDecls_L K h)

theorem lG_L (h : DecL K.D) : lG K [⟨"n"⟩] [.nat] codL = 0 := h.2.2.1

theorem codDecl_L (h : DecL K.D) : K.D.typeDecl (K.D.teleDecls (scopeOf formG) [.nat]) codL = .prop := by
  show K.D.typeDecl (K.D.teleDecls [] [.nat]) codL = .prop
  simp [Decisions.teleDecls, h.1, h.2.1]

/-- The state the codomain is read in at the argument `a`: the forming state under a fresh bottom frame, `n ↦ a`. -/
noncomputable def sE (a : Sem) : SState :=
  formG.under.pushBind { ty := .plain TyM.nat, val := fun _ => a, decl := .other }

theorem extendBy_L (h : DecL K.D) (a : Sem) :
    extendBy formG (bindsOf K ρ φ formG [.nat]) [false] [a] = sE a := by
  rw [bindsOf_L K ρ φ h]; rfl

theorem sE_shape (a : Sem) : (sE a).shape = fun _ => none := by
  funext p
  show p.down?.bind (fun _ => none) = none
  cases p.down? <;> rfl

theorem sE_scope (a : Sem) : scopeOf (sE a) = [.other] := rfl

theorem sE_live (a : Sem) : (sE a).liveLabels = [] := LeafE.liveLabels_of_shape (sE_shape a)

open Classical in
/-- **The read of the parameter in the codomain's sides** (a move, `copy .other = false`): the number, at `Nat`. -/
theorem runT_side (h : DecL K.D) (m : Nat) :
    ∃ R s', runT K ρ φ false (.plain .err) (.place (.var 0)) (sE (.el0 Nat m)) = some ((.el0 Nat m, R), s') := by
  have hsc := sE_scope (.el0 Nat m)
  rw [runT_place K ρ φ false _ (.var 0) _ (by rw [hsc]; exact h.2.2.2.2.1), hsc, h.2.2.2.2.2.1, h.2.2.2.2.2.2]
  generalize hs₂ : sE (.el0 Nat m) = s₂
  have hsh : s₂.shape = fun _ => none := by rw [← hs₂]; exact sE_shape _
  have hres : resolve s₂ (.var 0) = some (.bind 1 0, []) := by rw [← hs₂]; rfl
  have hll : s₂.liveLabels = [] := by rw [← hs₂]; exact sE_live _
  have hval : ∀ ψ, s₂.valAt (.bind 1 0) ψ = .el0 Nat m := fun ψ => by rw [← hs₂]; rfl
  have hty : (s₂.tyAt (.bind 1 0)).m = TyM.nat := by rw [← hs₂]; rfl
  have hok : ContentOk K φ (.var 0) s₂ := by
    unfold ContentOk; rw [hres]; intro k hk; rw [hll] at hk; exact absurd hk (Nat.not_lt_zero _)
  rw [SM.guarded_of hok]
  have hco : contentOf K φ (.var 0) s₂ = some ((.el0 Nat m, s₂.tyAt (.bind 1 0), .bind 1 0, []), s₂) := by
    unfold contentOf; rw [hres]; dsimp only; rw [Attack.access_noShape s₂ hsh, hval]; rfl
  have hset : setContent K φ (.bind 1 0) [] .moved s₂ = some (⟨⟩, s₂.setAt (.bind 1 0) fun _ => .moved) := by
    unfold setContent; dsimp only
    rw [if_pos (fun ψ _ => by rw [Attack.updAt_nil]; rfl)]
    simp only [Attack.updAt_nil, Option.getD_some]
  have hg : ReadGood K.dm.read (s₂.tyAt (.bind 1 0)).m (.el0 Nat m) := by rw [hty]; exact Or.inl ⟨m, rfl⟩
  have hsh1 : s₂.shape (.bind 1 0) = none := by rw [hsh]
  refine ⟨{ m := (s₂.tyAt (.bind 1 0)).m }, s₂.setAt (.bind 1 0) (fun _ => .moved), ?_⟩
  simp [readPlace, hco, hset, hsh1, Sem.whole, hg, bind, Option.bind]
  try exact ⟨rfl, rfl⟩

/-- **`Eq(Nat, n, n)` at a number runs to `prop (a = a)`**, the state as it was. -/
theorem runT_codL (h : DecL K.D) (tl : Bool) (hint : TyS) (m : Nat) :
    runT K ρ φ tl hint codL (sE (.el0 Nat m)) =
      some ((.ty (TyM.prop (Sem.el0 Nat m = Sem.el0 Nat m)), .plain (TyM.univ 0)), sE (.el0 Nat m)) := by
  obtain ⟨R, s', hs⟩ := runT_side K ρ φ h m
  have hn := ColumnI.runT_nat K ρ φ false (.plain .err) (sE (.el0 Nat m))
  have hE : EqOk K.dm.read (.ty TyM.nat) (.el0 Nat m) (.el0 Nat m) :=
    ⟨rfl, .inr ⟨m, rfl⟩, .inr ⟨m, rfl⟩⟩
  unfold codL
  rw [runT]
  simp only [SM.onCopy, bind, hn, hs, Option.map_some, if_pos hE]

/-- **The codomain at a number** (at every table meeting `DecL`): `prop (a = a)`, no borrow. -/
theorem codL_at (h : DecL K.D) (m : Nat) :
    (outG K ρ φ [.nat] codL).cod [.el0 Nat m] = TyM.prop (Sem.el0 Nat m = Sem.el0 Nat m) := by
  show (match run K ρ φ (.plain TyM.err) codL
      (extendBy formG (bindsOf K ρ φ formG [.nat]) ([Term.nat].map Term.isRefTy) [.el0 Nat m]) with
    | some ((v, _), _) => v.asTy
    | none => TyM.err) = _
  rw [show ([Term.nat].map Term.isRefTy) = [false] from rfl, extendBy_L K ρ φ h, run, runT_codL K ρ φ h]
  rfl

theorem outL_isRef : (outG K ρ φ [.nat] codL).isRef = false := rfl

end

end Ochr.Meaning.Steps.Form.Top.LT
