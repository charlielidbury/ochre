import Ochr.Meaning.Steps.Machine.Clean.State

/-!
# `mkEqM`'s step (mc4, 2026-12-06)

The equation type's computation keeps the state clean and returns a value clean where a type is read (`SensOk`): from
its own field at the fuel below, `conv`'s field and `fieldTypesOf`'s field with the OVERRIDE it needs (the role table
gives `fieldTypesOf` no postcondition: here, at clean parameters and fields, it returns clean TYPES). The final `Eq` is
clean where a type is read by D163's test at its last line (main 6eba343f5: no borrow type as its type or a side).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Machine

/-- `conv`'s field at fuel `n` (as `MachineClean.conv`). -/
def FConv (n : Nat) : Prop :=
  ∀ (v w : Value) (A : MState), SideClean A.absTy.size v → SideClean A.absTy.size w → CleanInA A (Ochr.conv n v w)

/-- `fieldTypesOf`'s field at fuel `n`, with the OVERRIDE `mkEqM` needs: at clean parameters and clean fields, the field
types it returns are clean TYPES. -/
def FFieldTypesOf (n : Nat) : Prop :=
  ∀ (d : IndDecl) (ps : List Value) (c : Nat) (fs : List Value) (A : MState),
    (∀ p ∈ ps, TyClean A.absTy.size p) → (∀ f ∈ fs, ValClean A.absTy.size f) →
    CleanInA A (Ochr.fieldTypesOf n d ps c fs) (fun Ts s => ∀ x ∈ Ts, TyClean s.absTy.size x.2)

section
variable {n : Nat}

theorem sensOk_tInd_nil (k : String) : SensOk n (.tInd k []) :=
  ⟨valClean_tInd.2 (by simp), rfl, noLoan_tInd.2 (by simp)⟩

theorem sensOk_mkAnd {p q : Value} (hp : SensOk n p) (hq : SensOk n q) : SensOk n (mkAnd p q) := by
  have h2 : ∀ x ∈ [p, q], SensOk n x := by
    intro x hx; simp only [List.mem_cons, List.not_mem_nil, or_false] at hx; rcases hx with rfl | rfl <;> assumption
  unfold mkAnd; split
  · exact hq
  · exact hp
  · exact ⟨valClean_tInd.2 h2, rfl, noLoan_tInd.2 fun x hx => (h2 x hx).2.2⟩

theorem sensOk_andList : ∀ {es : List Value}, (∀ e ∈ es, SensOk n e) → SensOk n (andList es)
  | [], _ => sensOk_tInd_nil _
  | [e], h => h e (by simp)
  | e :: e' :: es, h => by
    simp only [andList]
    exact sensOk_mkAnd (h e (by simp)) (sensOk_andList fun x hx => h x (List.mem_cons_of_mem _ hx))

theorem tyClean_bot' : TyClean n .bot :=
  tyClean_iff.2 ⟨valClean_iff.2 (by simp [Value.anyAtom, refAtom, sensLoanAtom, rdAtom, closAtom, BEq.beq, Value.beq]), by simp [NoLoan, Value.anyAtom,
    loanAtom], by simp [Value.hasBorrow, Value.anyAtom]⟩

theorem tyClean_tNat' : TyClean n .tNat :=
  tyClean_iff.2 ⟨valClean_iff.2 (by simp [Value.anyAtom, refAtom, sensLoanAtom, rdAtom, closAtom, BEq.beq, Value.beq]), by simp [NoLoan, Value.anyAtom,
    loanAtom], by simp [Value.hasBorrow, Value.anyAtom]⟩

/-- A side's predecessor holds no borrow at all (below the root): a clean TYPE (mc13). -/
theorem SideClean.succ_inv {w : Value} (h : SideClean n (.succ w)) : TyClean n w := by
  have hb : w.anyAtom borrowAtom = false := by
    simpa only [Value.borrowBelowRoot, hasBorrow_eq, Value.anyAtom, borrowAtom, Bool.false_or] using h.2.2
  have hl : NoLoan (.succ w) := NoLoan.of_hasLoan h.2.1
  exact tyClean_iff.2 ⟨valClean_succ.1 h.1, by simpa [NoLoan, Value.anyAtom, loanAtom] using hl, hb⟩

/-- A side's fields hold no borrow at all: clean TYPES (mc13). -/
theorem SideClean.ind_fields {ty : String} {c : Nat} {hh : Hint} {ps fs : List Value}
    (h : SideClean n (.ind ty c hh ps fs)) : ∀ f ∈ fs, TyClean n f := fun f hf => by
  have hb := noBorrow_ind.1 (by simpa only [Value.borrowBelowRoot, hasBorrow_eq] using h.2.2)
  exact tyClean_iff.2 ⟨(valClean_ind.1 h.1).2 f hf, (noLoan_ind.1 (NoLoan.of_hasLoan h.2.1)).2 f hf, hb.2 f hf⟩

theorem TyClean.succ_inv {w : Value} (h : TyClean n (.succ w)) : TyClean n w := by
  rw [tyClean_iff] at h ⊢
  exact ⟨valClean_succ.1 h.1, by simpa [NoLoan, Value.anyAtom, loanAtom] using h.2.1,
    by simpa only [hasBorrow_eq, Value.anyAtom, borrowAtom, Bool.false_or] using h.2.2⟩

theorem TyClean.ind_fields {ty : String} {c : Nat} {hh : Hint} {ps fs : List Value} (h : TyClean n (.ind ty c hh ps fs)) :
    ∀ f ∈ fs, TyClean n f := fun f hf =>
  tyClean_iff.2 ⟨(valClean_ind.1 (tyClean_iff.1 h).1).2 f hf, (noLoan_ind.1 (tyClean_iff.1 h).2.1).2 f hf,
    (noBorrow_ind.1 (tyClean_iff.1 h).2.2).2 f hf⟩

theorem TyClean.tInd_params {k : String} {ps : List Value} (h : TyClean n (.tInd k ps)) : ∀ p ∈ ps, TyClean n p :=
  fun p hp => let s := valClean_tInd.1 (tyClean_iff.1 h).1 p hp
    tyClean_iff.2 ⟨s.1, s.2.2, noBorrow_tInd.1 (tyClean_iff.1 h).2.2 p hp⟩

theorem TyClean.getD {fs : List Value} (h : ∀ f ∈ fs, TyClean n f) (j : Nat) : TyClean n (fs.getD j .bot) := by
  rw [List.getD_eq_getElem?_getD]
  cases e : fs[j]? with
  | none => exact tyClean_bot'
  | some f => exact h f (List.mem_of_getElem? e)

/-- An `Eq` of three clean types, none a borrow type, is clean where a type is read. -/
theorem sensOk_tEq {T a b : Value} (hT : TyClean n T) (ha : SideClean n a) (hb : SideClean n b) (rT : T.isRefV = false)
    (ra : a.isRefV = false) (rb : b.isRefV = false) : SensOk n (.tEq T a b) := by
  have sT : SensOk n T := ⟨hT.1, rT, NoLoan.of_tyClean hT⟩
  have sa : SensOk n a := ⟨ha.1, ra, NoLoan.of_hasLoan ha.2.1⟩
  have sb : SensOk n b := ⟨hb.1, rb, NoLoan.of_hasLoan hb.2.1⟩
  refine ⟨valClean_tEq.2 ⟨sT, sa, sb⟩, rfl, ?_⟩
  simp only [NoLoan, Value.anyAtom, loanAtom, Bool.false_or, Bool.or_eq_false_iff]
  exact ⟨⟨sT.2.2, sa.2.2⟩, sb.2.2⟩

end

theorem cleanInA_lookupInd {A : MState} (t : String) : CleanInA A (lookupInd t) := by
  unfold lookupInd
  refine cleanInA_get_bind fun s hs => ?_
  split
  · exact cleanInA_pure _ fun _ _ => trivial
  · exact cleanInA_err _

theorem cleanInA_anyM {γ : Type} {A : MState} {f : γ → M Bool}
    (hf : ∀ a B, A.absTy.size ≤ B.absTy.size → CleanInA B (f a)) :
    ∀ (xs : List γ) (B : MState), A.absTy.size ≤ B.absTy.size → CleanInA B (xs.anyM f)
  | [], B, _ => by simp only [List.anyM]; exact cleanInA_pure _ fun _ _ => trivial
  | a :: as, B, hB => by
    simp only [List.anyM]
    refine cleanInA_bind (hf a B hB) fun r s₁ hs₁ _ => ?_
    split
    · exact cleanInA_pure _ fun _ _ => trivial
    · exact cleanInA_anyM hf as s₁ (Nat.le_trans hB hs₁.le)

/-- **`mkEqM`'s step**: from its own field, `conv`'s and `fieldTypesOf`'s (with the override) at the fuel below. -/
theorem mkEqM_step {n : Nat} (hE : FMkEqM n) (hC : FConv n) (hF : FFieldTypesOf n) : FMkEqM (n + 1) := by
  intro T a b A hT ha hb
  -- mc13: no borrow in what it returns, a run-level fact (D177's walk at the last line, `retK_mkEqM_nb`)
  refine CleanInA.and_retK (R := fun (r : Value) => r.anyAtom borrowAtom = false) ?_ (retK_mkEqM_nb (n + 1) T a b)
  replace hE : ∀ (T a b : Value) (A : MState), TyClean A.absTy.size T → SideClean A.absTy.size a →
      SideClean A.absTy.size b → CleanInA A (Ochr.mkEqM n T a b) (fun r s' => SensOk s'.absTy.size r) :=
    fun T a b A h1 h2 h3 => (hE T a b A h1 h2 h3).post' fun _ _ h => h.1
  unfold Ochr.mkEqM
  -- the last line (a join point), generalised with its door's message and test (as in `retK_mkEqM`)
  generalize (s!"INTERNAL [Eq] the equation Eq({T}, {a}, {b}) has a borrow type as its type or a side (D163: the core tests its own doors; a borrow type stands only at the top of a declared type; please report)" : String) = msg
  generalize hcb : (borrowDisagrees.match_1 (fun _ => Bool) T (fun _ => true) (fun _ => false) ||
    borrowDisagrees.match_1 (fun _ => Bool) a (fun _ => true) (fun _ => false) ||
    borrowDisagrees.match_1 (fun _ => Bool) b (fun _ => true) (fun _ => false)) = cb
  -- D173's door after D163's (its message `msg2`)
  generalize (s!"INTERNAL [Eq] the equation Eq({T}, {a}, {b}) holds a loan or a mark (D173: an equation is a type, and a value that enters a type or a record holds no loan and no mark, D156; please report)" : String) = msg2
  -- D177's (main, mc12's merge): the walk also looks for a borrow; its message `msg3`
  generalize (s!"INTERNAL [Eq] the equation Eq({T}, {a}, {b}) holds a borrow (D177: no borrows inside data, tested where data is built; an equation is a type; please report)" : String) = msg3
  generalize hK : (fun (_ : PUnit) => if distinctCtors a b = true then pure vFalse else
      have jp := fun (_ : PUnit) =>
        have jp2 := fun (_ : PUnit) => (pure (T.tEq a b) : M Value)
        if (T.hasLoanMarkOrBorrow || a.hasLoanMarkOrBorrow || b.hasLoanMarkOrBorrow) = true then
          have jp3 := fun (_ : PUnit) => (do let r ← err msg3; jp2 r)
          if (T.hasLoanOrMark || a.hasLoanOrMark || b.hasLoanOrMark) = true then (do let r ← err msg2; jp3 r)
          else jp3 PUnit.unit
        else jp2 PUnit.unit
      if cb = true then (do let r ← err msg; jp r) else jp PUnit.unit) = K
  have hKr : ∀ u (B : MState), A.absTy.size ≤ B.absTy.size →
      CleanInA B (K u) (fun r s' => SensOk s'.absTy.size r) := by
    subst hK; intro u B hB; dsimp only
    split
    · exact cleanInA_pure _ fun _ _ => sensOk_tInd_nil _
    split
    · exact cleanInA_bind (P := fun _ _ => False) (cleanInA_err _) fun _ _ _ h => h.elim
    split
    · split
      · exact cleanInA_bind (P := fun _ _ => False) (cleanInA_err _) fun _ _ _ h => h.elim
      · exact cleanInA_bind (P := fun _ _ => False) (cleanInA_err _) fun _ _ _ h => h.elim
    rename_i h _
    rw [← hcb] at h
    simp only [Bool.not_eq_true, Bool.or_eq_false_iff] at h
    exact cleanInA_pure _ fun s hs => sensOk_tEq (hT.mono (Nat.le_trans hB hs.le)) (ha.mono (Nat.le_trans hB hs.le))
      (hb.mono (Nat.le_trans hB hs.le)) (isRefV_of_match h.1.1) (isRefV_of_match h.1.2) (isRefV_of_match h.2)
  clear hK
  simp only
  split
  · exact cleanInA_bind (cleanInA_fire _ _) fun _ _ _ _ => cleanInA_pure _ fun _ _ => sensOk_tInd_nil _
  refine cleanInA_bind (hC a b A ha hb) fun cv s₁ hs₁ _ => ?_
  split
  · exact cleanInA_pure _ fun _ _ => sensOk_tInd_nil _
  split
  · -- `S(a') = S(b')`: the equation of the predecessors
    rename_i a' b' _
    exact hE .tNat a' b' s₁ tyClean_tNat' (ha.succ_inv.mono hs₁.le).side (hb.succ_inv.mono hs₁.le).side
  · -- two constructor values
    rename_i t c hh ps fs u d hh' qs gs _
    have hfs := ha.ind_fields
    have hgs := hb.ind_fields
    -- the field types, then the fields' equations (or the last line)
    have hX : ∀ (dd : IndDecl) (args : List Value) (B : MState), A.absTy.size ≤ B.absTy.size →
        (∀ p ∈ args, TyClean A.absTy.size p) →
        CleanInA B (do
          let Ts ← fieldTypesOf n dd args c fs
          if (Ts.length == fs.length) = true then do
              let eqs ← List.mapM (fun x => mkEqM n x.fst x.2.fst x.2.snd)
                ((List.map (fun x => x.snd) Ts).zip (fs.zip gs))
              pure (andList eqs)
            else K ()) (fun r s' => SensOk s'.absTy.size r) := by
      intro dd args B hB hargs
      refine cleanInA_bind (hF dd args c fs B (fun p hp => (hargs p hp).mono hB) (fun f hf => (hfs f hf).1.mono hB))
        fun Ts s₂ hs₂ hTs => ?_
      split
      · refine cleanInA_bind (cleanInA_mapM_mono
          (R := fun (x : Value × Value × Value) (B' : MState) => TyClean B'.absTy.size x.1 ∧ TyClean B'.absTy.size x.2.1 ∧ TyClean B'.absTy.size x.2.2)
          (S := fun (e : Value) (s : MState) => SensOk s.absTy.size e)
          (fun _ _ _ hs h => ⟨h.1.mono hs.le, h.2.1.mono hs.le, h.2.2.mono hs.le⟩) (fun _ _ _ hs h => h.mono hs.le)
          (fun x B' hx => hE x.1 x.2.1 x.2.2 B' hx.1 hx.2.1.side hx.2.2.side) _ s₂ ?_)
          fun eqs s₃ hs₃ heqs => cleanInA_pure _ fun s hs => sensOk_andList fun e he => (heqs e he).mono hs.le
        intro x hx
        obtain ⟨h1, h2⟩ := List.of_mem_zip hx
        obtain ⟨h21, h22⟩ := List.of_mem_zip h2
        obtain ⟨y, hy, hyx⟩ := List.mem_map.1 h1
        exact ⟨hyx ▸ hTs y hy, (hfs _ h21).mono (Nat.le_trans hB hs₂.le), (hgs _ h22).mono (Nat.le_trans hB hs₂.le)⟩
      · exact hKr _ _ (Nat.le_trans hB hs₂.le)
    split
    · rename_i hc
      simp only [Bool.and_eq_true, beq_iff_eq] at hc
      obtain ⟨⟨rfl, rfl⟩, hlen⟩ := hc
      split
      · rename_i args hargs
        have hTa : ∀ p ∈ args, TyClean A.absTy.size p := by
          split at hargs
          · split at hargs
            · cases hargs; exact hT.tInd_params
            · cases hargs
          · cases hargs
        refine cleanInA_bind (cleanInA_lookupInd _) fun dd s₂ hs₂ _ => ?_
        have hB2 : A.absTy.size ≤ s₂.absTy.size := Nat.le_trans hs₁.le hs₂.le
        split
        · refine cleanInA_bind (cleanInA_anyM (A := A) (fun j B hB => cleanInA_bind
            (hC _ _ B ((TyClean.getD hfs j).mono hB).side ((TyClean.getD hgs j).mono hB).side) fun _ _ _ _ =>
              cleanInA_pure _ fun _ _ => trivial) _ s₂ hB2) fun bl s₃ hs₃ _ => ?_
          repeat' first
            | exact hX dd args _ (by clean_facts; omega) hTa
            | exact hKr _ _ (by clean_facts; omega)
            | refine cleanInA_bind (cleanInA_fire _ _) fun _ _ _ _ => ?_
            | split
        · repeat' first
            | exact hX dd args _ (by clean_facts; omega) hTa
            | exact hKr _ _ (by clean_facts; omega)
            | refine cleanInA_bind (cleanInA_fire _ _) fun _ _ _ _ => ?_
            | refine cleanInA_bind (cleanInA_pure _ fun _ _ => trivial) fun _ _ _ _ => ?_
            | split
      · exact hKr _ _ hs₁.le
    · exact hKr _ _ hs₁.le
  · exact hKr _ _ hs₁.le

end Ochr.Meaning.Steps.Form.Master
