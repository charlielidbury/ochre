import Ochr.Meaning.Steps.TopIGlob

/-!
# `RetKindG` as first stated (at every forming state) is FALSE at `Idn`: a forming state whose shape names a position it does not have (lead51)

`Master.RetKindG` (a clause of `GlobalsOk`) asks, of every accepted global's function formed at EVERY state `s`, that
its result carry a label exactly when its codomain is a borrow. The `.fix` clause forms the closure's frame by
`SState.under` (which shifts the shape down, `p.down?.bind s.shape`) and plain pushes; so the parameter's position
reads `s.shape` at a position `s` does not have. At `sJ` (one empty frame, the shape giving label `0` at `.bind 0 1`,
no site, the counter `1`), `Idn`'s body moves `n`, whose position reads label `0`, no site is there so [Access] ends
nothing, the pop's ends keep labels `≥ 1` only, and the closure returns `retLabel = some 0` at the data codomain `Nat`.
-/

namespace Ochr.Meaning.Steps.Form.Top.IT

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master
open Ochr.Meaning.Steps.Form.ColumnI (psI outI)

/-- The junk forming state: one empty frame, label `0` at a position it does not have, no site, the counter `1`. -/
noncomputable def sJ : SState := { env := [{}], shape := fun p => if p = .bind 0 1 then some 0 else none, nextLoan := 1 }

theorem shape_zero_after (s : SState) (hs : ∀ q l, s.shape q = some l → l = 0) (v : SVal) :
    ∀ q l, ((s.takeLabel 0).pushTempShaped v 0).shape q = some l → l = 0 := by
  have h1 : ∀ q l, (s.takeLabel 0).shape q = some l → l = 0 := by
    intro q l h
    unfold SState.takeLabel at h
    split at h
    · rename_i r _
      simp only at h
      split at h
      · cases h
      · exact hs q l h
    · exact hs q l h
  intro q l h
  unfold SState.pushTempShaped at h
  dsimp only at h
  split at h
  · simp only at h
    split at h
    · cases h; rfl
    · exact h1 q l h
  · exact h1 q l h

open Classical in
/-- **`Idn`'s function formed at `sJ` returns label `0` at `[m]`** (kernel-checked at every context with `DecI`). -/
theorem retLabel_sJ (K : RunCtx) (hd : DecI K.D) (ρ : Assignment) (φ : Future) (m : Nat) :
    ∃ o, fixBodyU K ρ φ fbI sJ psI outI sJ.nextLoan bodyId [.el0 Nat m] = some o ∧ o.retLabel = some 0 := by
  unfold fixBodyU fixBodyWith
  dsimp only
  rw [show fnErasedD fbI.2.2 = false from rfl, SM.bodyRun_false]
  simp only [psI, List.zip_cons_cons, List.zip_nil_right, List.foldl_cons, List.foldl_nil]
  have hcells : (fixStep fbI (sJ.under.pushBind unitSlot, [], []) (Sem.el0 Nat m, ⟨false, fun _ => TyM.nat⟩)).2.2 = [] :=
    rfl
  rw [hcells]
  generalize hs₂ : (fixStep fbI (sJ.under.pushBind unitSlot, [], []) (Sem.el0 Nat m, ⟨false, fun _ => TyM.nat⟩)).1 = s₂
  have hsc : scopeOf s₂ = RIu := by rw [← hs₂]; rfl
  have hres : resolve s₂ (.var 0) = some (.bind 1 1, []) := by rw [← hs₂]; rfl
  have hlent : ∀ l, s₂.lent l = [] := fun l => by rw [← hs₂]; rfl
  have hval : ∀ ψ, s₂.valAt (.bind 1 1) ψ = .el0 Nat m := fun ψ => by rw [← hs₂]; rfl
  have hty : (s₂.tyAt (.bind 1 1)).m = TyM.nat := by rw [← hs₂]; rfl
  have hshp : s₂.shape (.bind 1 1) = some 0 := by rw [← hs₂]; rfl
  have hsh0 : ∀ q l, s₂.shape q = some l → l = 0 := by
    intro q l h
    rw [← hs₂] at h
    change (q.down?).bind sJ.shape = some l at h
    cases hq : q.down? with
    | none => rw [hq] at h; cases h
    | some q' =>
      rw [hq] at h
      change (if q' = .bind 0 1 then some 0 else none) = some l at h
      split at h
      · cases h; rfl
      · cases h
  have hstep : ∀ (p : Pos) (hit : List Step → Bool),
      (s₂.liveLabels.filter (s₂.reached p hit)).foldl SState.endLabel s₂ = s₂ := by
    intro p hit
    have : s₂.liveLabels.filter (s₂.reached p hit) = [] := by
      rw [List.filter_eq_nil_iff]; intro l _; simp [SState.reached, hlent]
    rw [this]; rfl
  have hacc : ∀ p hit, s₂.access p hit = s₂ := by
    intro p hit
    unfold SState.access
    dsimp only
    generalize (List.range s₂.liveLabels.length) = xs
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.foldl_cons, hstep]; exact ih
  have hround : ∀ (p : Pos) (hit : List Step → Bool) (k : Nat),
      (List.range k).foldl (fun t _ => accRound p hit t) s₂ = s₂ := by
    intro p hit k
    generalize (List.range k) = xs
    induction xs with
    | nil => rfl
    | cons x xs ih => rw [List.foldl_cons, show accRound p hit s₂ = s₂ from hstep p hit]; exact ih
  have hok : ContentOk K φ (.var 0) s₂ := by
    unfold ContentOk; rw [hres]; intro k _
    rw [hround]
    have : s₂.liveLabels.filter (s₂.reached (.bind 1 1) (dataHit [])) = [] := by
      rw [List.filter_eq_nil_iff]; intro l _; simp [SState.reached, hlent]
    rw [this]; unfold EndsOk; exact trivial
  unfold bodyId
  rw [runT_place K ρ φ true _ (.var 0) _ (by rw [hsc]; exact hd.2.2.2.2.1), hsc, hd.2.2.2.2.2.1, hd.2.2.2.2.2.2.1,
    SM.guarded_of hok]
  have hco : contentOf K φ (.var 0) s₂ = some ((.el0 Nat m, s₂.tyAt (.bind 1 1), .bind 1 1, []), s₂) := by
    unfold contentOf; rw [hres]; dsimp only; rw [hacc, hval]; rfl
  have hset : setContent K φ (.bind 1 1) [] .moved s₂ = some (⟨⟩, s₂.setAt (.bind 1 1) fun _ => .moved) := by
    unfold setContent; dsimp only
    rw [if_pos (fun ψ _ => by rw [Attack.updAt_nil]; rfl)]
    simp only [Attack.updAt_nil, Option.getD_some]
  have hg : ReadGood K.dm.read (s₂.tyAt (.bind 1 1)).m (.el0 Nat m) := by rw [hty]; exact Or.inl ⟨m, rfl⟩
  have hrp : readPlace K φ (.var 0) false s₂ =
      some ((.el0 Nat m, { s₂.tyAt (.bind 1 1) with label := some 0 }),
        ((s₂.setAt (.bind 1 1) fun _ => .moved).takeLabel 0).pushTempShaped (fun _ => .el0 Nat m) 0) := by
    simp [readPlace, hco, hset, hshp, Sem.whole, hg, bind, Option.bind]
  rw [hrp]
  dsimp only
  have hsh3 := shape_zero_after (s₂.setAt (.bind 1 1) fun _ => .moved) (fun q l h => hsh0 q l h) (fun _ => .el0 Nat m)
  have hnil : List.filter (fun l => decide (l ≥ sJ.nextLoan ∧ some l ≠ if outI.isRef = true then some 0 else none))
      (((s₂.setAt (.bind 1 1) fun _ => .moved).takeLabel 0).pushTempShaped (fun _ => .el0 Nat m) 0).liveLabels = [] := by
    rw [List.filter_eq_nil_iff]
    intro l hl
    unfold SState.liveLabels at hl
    rw [List.mem_mergeSort, List.mem_filterMap] at hl
    obtain ⟨q, -, hq⟩ := hl
    have := hsh3 q l hq
    subst this
    simp [sJ]
  rw [hnil, if_pos (by unfold EndsOk; exact trivial)]
  exact ⟨_, rfl, rfl⟩

/-- `RetKindG` as first stated (lead43, docs/31 D253): at EVERY forming state. Restated at `formG` (lead51, docs/31
D298, the orchestrator's ruling (A)); kept here as the regression's target. -/
def RetKindG_old (K : RunCtx) (st : MState) : Prop :=
  ∀ (n : String) (gd : GDef) (self : Hint) (hs : List Hint) (ds : List Term) (c : Term) (dec : Option Nat) (body : Term),
    st.globals.find? (·.name == n) = some gd → K.cur.map (·.1) ≠ some n →
    gd.fn? = some (.fix self hs ds c dec body) →
    ∀ (ρ : Assignment) (φ : Future) (s : SState) (piT : TyM) (args : List Sem) (o : BodyOut),
      DomMembers K.dm.read (runDoms K ρ φ s ds) args →
      fixG K ρ φ (bindsOf K ρ φ s ds, fixCod K ρ φ s (bindsOf K ρ φ s ds) (ds.map Term.isRefTy) c, K.D.typeDecl (K.D.teleDecls (scopeOf s) ds) c)
        (K.D.piSort (scopeOf s) (.pi hs ds c)) s (runDoms K ρ φ s ds) (codOf K ρ φ s (bindsOf K ρ φ s ds) (ds.map Term.isRefTy) c) piT
        s.nextLoan dec body args = some o →
      o.retLabel.isSome = (codOf K ρ φ s (bindsOf K ρ φ s ds) (ds.map Term.isRefTy) c).isRef

/-- **`RetKindG` as first stated is FALSE at every context with `Idn`'s entry in Σ** (the regression against the old
form; the clause is now stated at `formG`, where `Idn` meets it, `retKind_I`) (not under check, its table deciding `Idn`'s code
as the checker does): the clause at `Idn`'s code fails at the forming state `sJ`, the argument `[0]`. -/
theorem not_retKindG_I (K : RunCtx) (hd : DecI K.D) (st : MState) (hf : st.globals.find? (·.name == "Idn") = some gId)
    (hc : K.cur.map (·.1) ≠ some "Idn") : ¬ RetKindG_old K st := by
  intro h
  have hpd : K.D.paramDecls (scopeOf sJ) [.nat] = [.other] := by
    show K.D.paramDecls [] [.nat] = [.other]
    simp [Decisions.paramDecls, Decisions.teleDecls, hd.1]
  have hfb : (bindsOf K (fun _ => .err) noFuture sJ [.nat],
      fixCod K (fun _ => .err) noFuture sJ (bindsOf K (fun _ => .err) noFuture sJ [.nat]) ([Term.nat].map Term.isRefTy) .nat,
      K.D.typeDecl (K.D.teleDecls (scopeOf sJ) [.nat]) .nat) = fbI := by
    unfold fbI
    rw [ColumnI.bindsOf_nat K _ _ sJ hpd]
    have e2 : K.D.typeDecl (K.D.teleDecls (scopeOf sJ) [.nat]) .nat = .other := by
      show K.D.typeDecl (K.D.teleDecls [] [.nat]) .nat = .other
      simp [Decisions.teleDecls, hd.1, hd.2.1]
    rw [e2]
    congr 2
    -- REFOUND (lead99): the closure's codomain by codOf_nat (computed before)
    unfold fixCod; rw [ColumnI.codOf_nat]; rfl
  have hps : runDoms K (fun _ => .err) noFuture sJ [.nat] = psI := ColumnI.runDoms_nat K _ _ sJ hpd
  have hout : codOf K (fun _ => .err) noFuture sJ (bindsOf K (fun _ => .err) noFuture sJ [.nat])
      ([Term.nat].map Term.isRefTy) .nat = outI := ColumnI.codOf_nat K _ _ sJ _ _
  obtain ⟨o, ho, hl⟩ := retLabel_sJ K hd (fun _ => .err) noFuture 0
  have hk := h "Idn" gId ⟨"Idn"⟩ [⟨"n"⟩] [.nat] .nat none bodyId hf hc rfl (fun _ => .err) noFuture sJ TyM.err
    [.el0 Nat 0] o (by rw [hps]; exact ColumnR.domMembers_nat _ 0)
    (by rw [fixG_none, hfb, hps, hout]; exact ho)
  rw [hout, hl] at hk
  cases hk

end Ochr.Meaning.Steps.Form.Top.IT
