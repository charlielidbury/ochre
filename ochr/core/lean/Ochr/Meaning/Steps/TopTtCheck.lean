import Ochr.Meaning.Steps.TopTtLib

/-!
# The acceptance test at a PROOF CONSTANT, `def tt : True := refl`: the checker's runs (lead57, 2026-11-30)

The checker's constant branch at `tt`, inverted with NO named fact: the goal `True` evaluates to `⊤` and the body
`refl` (a constructor of a `Prop` inductive, erased, D42) to `⋆` at `⊤`, each by the kernel at the library's SHAPE
(the four declarations' names, `True`'s sort, parameters, constructors, and its two flags `declaring` and `abstract`,
the rest free), at every fuel and budget (exhausted below the fuel and budget the run needs). The elaborator's `rfl`
cannot see through the body's run (an irreducible definition on the way): `with_unfolding_all rfl` can. `isPropV ⊤`
is `true`, so the checker stores `⋆` as `tt`'s value.
-/

namespace Ochr.Meaning.Steps.Form.Top.Tt

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master
open Ochr.Meaning.Steps.Machine Ochr.Meaning.Steps.Slice
open Ochr.Meaning.Steps.Form.Top.RT (runs_inv_eval runs_false_eval)
open Ochr.Meaning.Steps.Form.Top.LT (indsShape libInds)

/-- The library's shape as `tt`'s runs read it: `L`'s, and `True` neither being declared nor abstract. -/
def shT (l0 l1 l2 l3 : IndDecl) : List IndDecl :=
  indsShape l0 l1 { l2 with declaring := false, «abstract» := false } l3

set_option maxRecDepth 100000 in
theorem libInds_flags : (libInds[2]!).declaring = false ∧ (libInds[2]!).«abstract» = false := by decide +kernel

/-- **The library's declarations have `tt`'s shape** (kernel). -/
theorem libInds_shT : libInds = shT libInds[0]! libInds[1]! libInds[2]! libInds[3]! := by
  have e : { libInds[2]! with declaring := false, «abstract» := false } = libInds[2]! := by
    obtain ⟨h1, h2⟩ := libInds_flags
    generalize libInds[2]! = a at h1 h2 ⊢
    cases a; simp_all
  unfold shT
  rw [e]
  exact LT.libInds_shape

/-- The state `checkDef`'s constant branch evaluates the goal and the body from: one empty frame, Σ empty, the
[Rec] stack empty, the stage's declarations `I` (`One.stB` at the initial counters). -/
abbrev stT (I : List IndDecl) : MState := One.stB I {}

/-- `tt`'s body: `refl`, `True`'s constructor. -/
abbrev bodyTt : Term := .ctor "True" 0 ⟨"I"⟩ [] []

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem goalTt_ok {l0 l1 l2 l3 : IndDecl} {k b : Nat} {g : Value} {s : MState}
    (h : Runs (Ochr.evalType (k + 6) (.tind "True" [])) (stT (shT l0 l1 l2 l3)) (b + 1) g s) :
    g = .tInd "True" [] ∧ s = stT (shT l0 l1 l2 l3) := runs_inv_eval h fun _ => by with_unfolding_all rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
/-- **`True` evaluated as a type at the library's shape** (PROVED, kernel): `⊤`, the state as it was. -/
theorem goalTt_sh {l0 l1 l2 l3 : IndDecl} {k b : Nat} {g : Value} {s : MState}
    (h : Runs (Ochr.evalType k (.tind "True" [])) (stT (shT l0 l1 l2 l3)) b g s) :
    g = .tInd "True" [] ∧ s = stT (shT l0 l1 l2 l3) := by
  rcases k with _ | _ | _ | _ | _ | _ | k <;> rcases b with _ | b
  any_goals exact (runs_false_eval h fun _ => ⟨_, by with_unfolding_all rfl⟩).elim
  exact goalTt_ok h

/-- **`True` evaluated as a type after the library** (PROVED). -/
theorem goalTt {k b : Nat} {g : Value} {s : MState}
    (h : Runs (Ochr.evalType k (.tind "True" [])) (stT libInds) b g s) :
    g = .tInd "True" [] ∧ s = stT libInds := by
  rw [libInds_shT] at h ⊢
  exact goalTt_sh h

/-- The state after `refl`'s evaluation: the reading `.prop` recorded, the term flagged erased and a proof. -/
abbrev stT2 (I : List IndDecl) : MState := { stT I with curDecl := some .prop, lastErased := true, lastProof := true }

set_option maxRecDepth 100000 in
set_option maxHeartbeats 4000000 in
theorem bodyTt_ok {l0 l1 l2 l3 : IndDecl} {k b : Nat} {r : Value × Option Value} {s : MState}
    (h : Runs (Ochr.eval (k + 6) true bodyTt (some (.tInd "True" [])) (some (.tInd "True" []))) (stT (shT l0 l1 l2 l3)) (b + 1) r s) :
    r = (.proof, some (.tInd "True" [])) ∧ s = stT2 (shT l0 l1 l2 l3) :=
  runs_inv_eval h fun _ => by with_unfolding_all rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 8000000 in
theorem bodyTt_sh {l0 l1 l2 l3 : IndDecl} {k b : Nat} {r : Value × Option Value} {s : MState}
    (h : Runs (Ochr.eval k true bodyTt (some (.tInd "True" [])) (some (.tInd "True" []))) (stT (shT l0 l1 l2 l3)) b r s) :
    r = (.proof, some (.tInd "True" [])) ∧ s = stT2 (shT l0 l1 l2 l3) := by
  rcases k with _ | _ | _ | _ | _ | _ | k <;> rcases b with _ | b
  any_goals exact (runs_false_eval h fun _ => ⟨_, by with_unfolding_all rfl⟩).elim
  exact bodyTt_ok h

/-- **`refl` evaluated at the goal `⊤` after the library** (PROVED, kernel): `⋆` at `⊤`. -/
theorem bodyTt_inv {k b : Nat} {r : Value × Option Value} {s : MState}
    (h : Runs (Ochr.eval k true bodyTt (some (.tInd "True" [])) (some (.tInd "True" []))) (stT libInds) b r s) :
    r = (.proof, some (.tInd "True" [])) ∧ s = stT2 libInds := by
  rw [libInds_shT] at h ⊢
  exact bodyTt_sh h

/-- **`isPropV ⊤` is `true` at a state with the library's declarations, the state kept** (PROVED, kernel). -/
theorem runs_isPropV_top {f : Nat} {st st' : MState} {b : Nat} {p : Bool} (hI : st.inds = libInds)
    (h : Runs (isPropV f (.tInd "True" [])) st b p st') : p = true ∧ st' = st := by
  have e : st = { st with inds := shT libInds[0]! libInds[1]! libInds[2]! libInds[3]! } := by
    rw [← libInds_shT, ← hI]
  rw [e] at h ⊢
  rcases f with _ | f
  · exact (runs_false_eval h fun _ => ⟨_, rfl⟩).elim
  · exact runs_inv_eval h fun _ => by with_unfolding_all rfl

theorem goalTt' {I : List IndDecl} (hI : libInds = I) {k b : Nat} {g : Value} {s : MState}
    (h : Runs (Ochr.evalType k (.tind "True" [])) (stT I) b g s) : g = .tInd "True" [] ∧ s = stT I := by
  subst hI; exact goalTt h

theorem bodyTt_inv' {I : List IndDecl} (hI : libInds = I) {k b : Nat} {r : Value × Option Value} {s : MState}
    (h : Runs (Ochr.eval k true bodyTt (some (.tInd "True" [])) (some (.tInd "True" []))) (stT I) b r s) :
    r = (.proof, some (.tInd "True" [])) ∧ s = stT2 I := by
  subst hI; exact bodyTt_inv h

set_option maxHeartbeats 8000000 in
/-- **`tt`'s check, inverted** (PROVED, no named fact): from the library's declarations and the empty Σ, an accepted
`def tt : True := refl` evaluated its goal to `⊤` (state kept), its body `refl` from `stT` to `⋆` at `⊤`, converted `⊤` to
`⊤`, passed [Return] at `⋆`, and stored the global `tt` at `⊤` with the value `⋆` (`isPropV ⊤`). -/
theorem tt_check_inv {fuel : Nat} {st' : MState}
    (hr : (runMachine (checkItem (.defn ttDef)) { globals := [], inds := libInds } fuel).1 = .ok () st') :
    ∃ (s₂ s₀ s₃ s₃' s₄ : MState) (n bh : Nat) (at' : List (Nat × Value)) (ad : List (Nat × DeclInfo)),
      Runs (Ochr.eval n true ttDef.body (some (.tInd "True" [])) (some (.tInd "True" []))) (stT libInds) bh (.proof, some (.tInd "True" [])) s₂ ∧
      s₂.globals = [] ∧ s₂.inds = libInds ∧ Machine.LocsEq s₂ s₀ ∧
      (∃ f b, Runs (Ochr.conv f (.tInd "True" []) (.tInd "True" [])) s₀ b true s₃) ∧ Machine.LocsEq s₃ s₃' ∧
      (∃ f b, Runs (Ochr.bodyReturns f s!"{ttDef.name} is defined as it" .proof (.tInd "True" []) [] "") s₃' b () s₄) ∧
      st'.globals = [{ name := "tt", ty := .tInd "True" [], fn? := none, val := .proof, absTys := at', absDecls := ad }] ∧
      st'.inds = libInds := by
  generalize hI : libInds = I at hr ⊢
  have h := Machine.runs_of_runMachine_fst hr
  unfold checkItem at h
  obtain ⟨_, s₀₀, b₀₀, hsh, h⟩ := Runs.bind_inv h
  have hs0 : s₀₀ = { globals := [], inds := I } := by
    unfold seedHoles at hsh
    rw [Machine.runs_get_bind] at hsh
    exact (runs_pure_inv hsh).2
  subst hs0
  unfold checkDef at h
  obtain ⟨dcl, s₁, b₁, hd, h₁⟩ := Runs.bind_inv h
  clear h
  have := runs_keep (Machine.keep_declared _) hd; subst this
  dsimp only at h₁
  have e1 : ((ttDef.cod :: ttDef.doms).any (Term.mentionsConst ttDef.name)) = false := rfl
  have e2 : (!((ttDef.cod :: ttDef.doms).all Term.refTopOk && ttDef.body.refsOk)) = false := rfl
  by_cases hd1 : dcl = true
  · simp only [hd1, if_true] at h₁
    exact absurd h₁ (fun h => by obtain ⟨_, _, _, he, _⟩ := Runs.bind_inv h; exact runs_err_false he)
  simp only [hd1, e1, e2, Bool.false_eq_true, if_false] at h₁
  obtain ⟨fl, s₂, b₂, hfl, h₂⟩ := Runs.bind_inv h₁
  clear h₁
  have := runs_keep Machine.keep_fuelLeft hfl; subst this
  obtain ⟨_, s₃, b₃, hdo, h₃⟩ := Runs.bind_inv h₂
  clear h₂
  have := runs_keep (keep_discard ((decideKeep _).2.2.2.2.2.2.2.2.1 _ _ _ _)) hdo; subst this
  obtain ⟨_, s₄, b₄, hu, h₄⟩ := Runs.bind_inv h₃
  clear h₃
  have := runs_keep (Machine.keep_undeclaredCheck _ _) hu; subst this
  -- the constant branch by `rw`, not `simp` (mc7, D169's merge: the function branch's new test copies its whole tail
  -- into both arms of the `if`, and `simp` traversing it timed out at whnf)
  rw [if_pos (show ttDef.doms.isEmpty = true from rfl)] at h₄
  peel h₄
  obtain ⟨fl2, s₅, b₅, hfl2, h₅⟩ := Runs.bind_inv h₄
  clear h₄
  have := runs_keep Machine.keep_fuelLeft hfl2; subst this
  obtain ⟨g, s₆, b₆, hg, h₆⟩ := Runs.bind_inv h₅
  clear h₅
  obtain ⟨rfl, rfl⟩ := goalTt' hI hg
  obtain ⟨fl3, s₇, b₇, hfl3, h₇⟩ := Runs.bind_inv h₆
  clear h₆
  have := runs_keep Machine.keep_fuelLeft hfl3; subst this
  obtain ⟨⟨v, T⟩, s₈, b₈, hev, h₈⟩ := Runs.bind_inv h₇
  clear h₇
  obtain ⟨he, rfl⟩ := bodyTt_inv' hI hev
  simp only [Prod.mk.injEq] at he
  obtain ⟨rfl, rfl⟩ := he
  obtain ⟨_, s₉, b₉, hloc, h₉⟩ := Runs.bind_inv h₈
  clear h₈
  obtain ⟨s₀, b₀, s₉', hle₀, hx, hle₁⟩ := Machine.Runs.located_inv hloc
  clear hloc
  simp only at hx
  obtain ⟨fc, s₁₀, b₁₀, hfc, hx⟩ := Runs.bind_inv hx
  have e10 : s₁₀ = s₀ := runs_keep Machine.keep_fuelLeft hfc
  obtain ⟨c, s₁₁, b₁₁, hcv, hx⟩ := Runs.bind_inv hx
  have hg11 : TablesGrow s₁₀ s₁₁ :=
    Runs.grows (Machine.growsM_of_growsIn fun G => (Machine.machineGrows _).conv _ _) hcv
  cases c
  · simp only [Bool.false_eq_true, if_false] at hx; exact absurd hx runs_err_false
  simp only [if_true] at hx
  have e9 : s₉' = s₁₁ := (runs_pure_inv hx).2
  obtain ⟨fb, s₁₂, b₁₂, hfb, h₉⟩ := Runs.bind_inv h₉
  have e12 : s₁₂ = s₉ := runs_keep Machine.keep_fuelLeft hfb
  rw [e12] at h₉
  obtain ⟨_, s₁₃, b₁₃, hbr, h₉⟩ := Runs.bind_inv h₉
  have hg13 : TablesGrow s₉ s₁₃ :=
    Runs.grows (Machine.growsM_of_growsIn fun G => (Machine.machineGrows _).bodyReturns _ _ _ _ _) hbr
  obtain ⟨fp, s₁₄, b₁₄, hfp, h₉⟩ := Runs.bind_inv h₉
  have e14 : s₁₄ = s₁₃ := runs_keep Machine.keep_fuelLeft hfp
  rw [e14] at h₉
  have hle0 : s₁₀.globals = (stT2 I).globals ∧ s₁₀.inds = (stT2 I).inds := by
    rw [e10, ← hle₀]; exact ⟨rfl, rfl⟩
  have hle1 : s₉.globals = s₁₁.globals ∧ s₉.inds = s₁₁.inds := by rw [← hle₁, e9]; exact ⟨rfl, rfl⟩
  have hi13 : s₁₃.inds = libInds := by rw [hg13.inds, hle1.2, hg11.inds, hle0.2]; exact hI.symm
  obtain ⟨p, s₁₅, b₁₅, hp, h₉⟩ := Runs.bind_inv h₉
  obtain ⟨rfl, e15⟩ := runs_isPropV_top hi13 hp
  rw [e15] at h₉
  simp only [if_true] at h₉
  -- D169's two tests (mc7): the type `True` and the value `⋆` hold no loan and no mark
  simp only [Machine.runs_pure_bind', show (Value.tInd "True" []).hasLoanOrMark = false from rfl,
    show Value.proof.hasLoanOrMark = false from rfl, Bool.false_eq_true, if_false] at h₉
  rw [Machine.runs_get_bind] at h₉
  obtain ⟨ad, s₁₆, b₁₆, hmap, h₉⟩ := Runs.bind_inv h₉
  have hg16 : TablesGrow s₁₃ s₁₆ := Runs.grows (Machine.growsM_of_growsIn fun G => by
    have hEv : ∀ (G : Machine.Tab) (f : Nat) (typed : Bool) (t : Term) (hint given : Option Value),
      Machine.GrowsIn G (Ochr.eval f typed t hint given) := fun G f => (Machine.machineGrows f).eval
    grows_goI) hmap
  have hst := Machine.runs_modify_inv h₉
  subst hst
  refine ⟨stT2 I, s₁₀, s₁₁, s₉, s₁₃, fl3, b₇, holeAbs s₁₃.absTy [Value.tInd "True" [], Value.proof], ad, hev,
    rfl, rfl, by rw [e10]; exact hle₀, ⟨fc, b₁₀, hcv⟩, by rw [← e9]; exact hle₁, ⟨fb, b₁₂, hbr⟩, ?_, ?_⟩
  · show s₁₆.globals ++ _ = _
    rw [hg16.globals, hg13.globals, hle1.1, hg11.globals, hle0.1]
    rfl
  · show s₁₆.inds = _
    rw [hg16.inds, hi13]; exact hI

end Ochr.Meaning.Steps.Form.Top.Tt
