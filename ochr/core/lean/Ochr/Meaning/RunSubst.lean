import Ochr.Meaning.RunCongr
import Ochr.Meaning.Subst
import Ochr.Meaning.SubstDefs

/-!
# Filling a loan at a fixed future (step (A) of the substitution lemmas)

At a future `ψ` where `loan ℓ` and the filler `w` mean the same (`ψ ℓ = ⟦w⟧` at every hint) and
the run gives them the same type (`FillShape`), and where the decisions do not see the
substitution (`DecInvariant`), the run of `t[loan ℓ := w]` is the run of `t`, clause by clause:
the substitution changes only embedded values, never a place. A sealed program runs from the counter
0 (PROPOSAL 8), so the substitution does not change its starting state either.
-/

namespace Ochr.Meaning
open Classical

open SState

/-! ## The substitution keeps every place occurrence -/

section Syntax
variable (l : Nat) (w : Value)

mutual
theorem placeOccs_substLoan : ∀ (t : Term) (c : Nat), (Term.substLoan l w t).placeOccs c = t.placeOccs c
  | t, c => by
    cases t with
    | assign p u => simp only [Term.substLoan, Term.placeOccs, placeOccs_substLoan u]
    | letIn h u v => simp only [Term.substLoan, Term.placeOccs, placeOccs_substLoan u, placeOccs_substLoan v]
    | seq u v => simp only [Term.substLoan, Term.placeOccs, placeOccs_substLoan u, placeOccs_substLoan v]
    | matchNat p z s => simp only [Term.substLoan, Term.placeOccs, placeOccs_substLoan z, placeOccs_substLoan s]
    | pi hs ds cod =>
      simp only [Term.substLoan, Term.placeOccs, placeOccsDoms_substLoan ds, placeOccs_substLoan cod,
        length_substLoanList ds]
    | fix f hs ds cod d b =>
      simp only [Term.substLoan, Term.placeOccs, placeOccsDoms_substLoan ds, placeOccs_substLoan cod,
        placeOccs_substLoan b, length_substLoanList ds]
    | call g as h => simp only [Term.substLoan, Term.placeOccs, placeOccs_substLoan g, placeOccsList_substLoan as]
    | succ u => simp only [Term.substLoan, Term.placeOccs, placeOccs_substLoan u]
    | ref u => simp only [Term.substLoan, Term.placeOccs, placeOccs_substLoan u]
    | cong a b => simp only [Term.substLoan, Term.placeOccs, placeOccs_substLoan a, placeOccs_substLoan b]
    | ascribe a b => simp only [Term.substLoan, Term.placeOccs, placeOccs_substLoan a, placeOccs_substLoan b]
    | eq a b d =>
      simp only [Term.substLoan, Term.placeOccs, placeOccs_substLoan a, placeOccs_substLoan b, placeOccs_substLoan d]
    | id a b d =>
      simp only [Term.substLoan, Term.placeOccs, placeOccs_substLoan a, placeOccs_substLoan b, placeOccs_substLoan d]
    | ctor ty k h ps as =>
      simp only [Term.substLoan, Term.placeOccs, placeOccsList_substLoan ps, placeOccsList_substLoan as]
    | prim n as => simp only [Term.substLoan, Term.placeOccs, placeOccsList_substLoan as]
    | tind n as => simp only [Term.substLoan, Term.placeOccs, placeOccsList_substLoan as]
    | matchInd p ty as => simp only [Term.substLoan, Term.placeOccs, placeOccsArms_substLoan as]
    | _ => simp [Term.substLoan, Term.placeOccs]

theorem placeOccsList_substLoan : ∀ (ts : List Term) (c : Nat),
    Term.placeOccsList c (Term.substLoanList l w ts) = Term.placeOccsList c ts
  | [], _ => rfl
  | t :: ts, c => by
    simp only [Term.substLoanList, Term.placeOccsList, placeOccs_substLoan t, placeOccsList_substLoan ts]

theorem placeOccsDoms_substLoan : ∀ (ts : List Term) (c : Nat),
    Term.placeOccsDoms c (Term.substLoanList l w ts) = Term.placeOccsDoms c ts
  | [], _ => rfl
  | t :: ts, c => by
    simp only [Term.substLoanList, Term.placeOccsDoms, placeOccs_substLoan t, placeOccsDoms_substLoan ts]

theorem placeOccsArms_substLoan : ∀ (ts : List (Hint × Term)) (c : Nat),
    Term.placeOccsArms c (Term.substLoanArms l w ts) = Term.placeOccsArms c ts
  | [], _ => rfl
  | (h, t) :: ts, c => by
    simp only [Term.substLoanArms, Term.placeOccsArms, placeOccs_substLoan t, placeOccsArms_substLoan ts]

theorem length_substLoanList : ∀ ts : List Term, (Term.substLoanList l w ts).length = ts.length
  | [] => rfl
  | _ :: ts => by simp only [Term.substLoanList, List.length_cons, length_substLoanList ts]
end

theorem freeVars_substLoan (t : Term) : (Term.substLoan l w t).freeVars = t.freeVars := by
  simp only [Term.freeVars, Term.freeOccs, placeOccs_substLoan]

/-- The typed checker's hint forms (docs/31 D119) are syntactic heads, which a substitution keeps. -/
theorem assignHinted_substLoan (t : Term) : (Term.substLoan l w t).assignHinted = t.assignHinted := by
  cases t <;> rfl
theorem argHinted_substLoan (t : Term) : (Term.substLoan l w t).argHinted = t.argHinted := by
  cases t <;> rfl

end Syntax

/-! ## Support: the pieces that read the term -/

section SubstSame
variable (K : RunCtx) (ρ : Assignment) (ψ : Future) (l : Nat) (w : Value) {fb : List PBind × PBind}

/-- The decisions do not see the fill in a telescope's readings (D19, R3). -/
theorem teleDecls_substLoan (hD : DecInvariant K.D l w) : ∀ (ds : List Term) (sc : List DeclInfo),
    K.D.teleDecls sc (Term.substLoanList l w ds) = K.D.teleDecls sc ds
  | [], _ => rfl
  | d :: ds, sc => by
    simp only [Term.substLoanList, Decisions.teleDecls, hD.2.2.2.2.2.1, teleDecls_substLoan hD ds]

theorem paramDecls_substLoan (hD : DecInvariant K.D l w) (sc : List DeclInfo) (ds : List Term) :
    K.D.paramDecls sc (Term.substLoanList l w ds) = K.D.paramDecls sc ds := by
  simp only [Decisions.paramDecls, teleDecls_substLoan K l w hD, length_substLoanList]

theorem fixDecls_substLoan (hD : DecInvariant K.D l w) (sc : List DeclInfo) (ds : List Term) (c : Term) :
    K.D.fixDecls sc (Term.substLoanList l w ds) (Term.substLoan l w c) = K.D.fixDecls sc ds c := by
  simp only [Decisions.fixDecls, paramDecls_substLoan K l w hD, teleDecls_substLoan K l w hD, hD.2.2.2.2.2.1]

/-- Filling keeps which domain terms are borrows (`extendBy`'s `rs`, docs/31 D210). -/
theorem isRefTy_substLoanList : ∀ (ds : List Term), (Term.substLoanList l w ds).map Term.isRefTy = ds.map Term.isRefTy
  | [] => rfl
  | d :: ds => by
    have hd : (Term.substLoan l w d).isRefTy = d.isRefTy := by cases d <;> rfl
    simp only [Term.substLoanList, List.map_cons, hd, isRefTy_substLoanList ds]

/-- Filling a loan keeps which parameters are borrows: `&A` stays `&A`, and nothing else becomes one. -/
theorem psOf_substLoan : ∀ (bs : List PBind) (ds : List Term), psOf bs (Term.substLoanList l w ds) = psOf bs ds
  | [], [] => rfl
  | [], _ :: _ => rfl
  | _ :: _, [] => rfl
  | b :: bs, d :: ds => by
    have hd : (Term.substLoan l w d).isRefTy = d.isRefTy := by cases d <;> rfl
    simp only [Term.substLoanList, psOf, hd, psOf_substLoan bs ds]

theorem joinDrop_substLoan (hD : DecInvariant K.D l w) (φ : Future) (t : Term) (entry : List Place) (s : SState) :
    joinDrop K φ entry (Term.substLoan l w t) s = joinDrop K φ entry t s := by
  unfold joinDrop; rw [hD.2.2.2.1]

theorem joinDropOk_substLoan (hD : DecInvariant K.D l w) (φ : Future) (t : Term) (entry : List Place) (s : SState) :
    JoinDropOk K φ entry (Term.substLoan l w t) s = JoinDropOk K φ entry t s := by
  unfold JoinDropOk; rw [hD.2.2.2.1]

theorem capOrder_substLoan (t : Term) : capOrder (Term.substLoan l w t) = capOrder t := by
  unfold capOrder; rw [freeVars_substLoan]

theorem fixBodyWith_bodyEq {body body' : Term} (hb : ∀ hint, runT K ρ ψ true hint body' = runT K ρ ψ true hint body)
    (s : SState) (ps : List PiDom) (out : PiCod) (start : Nat) :
    fixBodyWith K ρ ψ fb s ps out start body' = fixBodyWith K ρ ψ fb s ps out start body := by
  funext sb args
  unfold fixBodyWith
  simp only [hb]

theorem fixBodyAt_bodyEq {body body' : Term} (hb : ∀ hint, runT K ρ ψ true hint body' = runT K ρ ψ true hint body)
    (s : SState) (ps : List PiDom) (out : PiCod) (piT : TyM) (start : Nat) :
    fixBodyAt K ρ ψ fb s ps out piT start body' = fixBodyAt K ρ ψ fb s ps out piT start body := by
  funext selfM args
  unfold fixBodyAt
  rw [fixBodyWith_bodyEq K ρ ψ hb]

theorem fixStage_bodyEq {body body' : Term} (hb : ∀ hint, runT K ρ ψ true hint body' = runT K ρ ψ true hint body)
    (lv : Nat) (s : SState) (ps : List PiDom) (out : PiCod) (dec : Option Nat) (start : Nat) :
    ∀ k, fixStage K ρ ψ fb lv s ps out dec start body' k = fixStage K ρ ψ fb lv s ps out dec start body k
  | 0 => rfl
  | k + 1 => by
    show fixBodyAt K ρ ψ fb s ps out _ start body'
        (closureAt K.dm.read lv ψ ps _ (stageFn lv ps (fixRank dec) k (fixStage K ρ ψ fb lv s ps out dec start body' k)))
      = fixBodyAt K ρ ψ fb s ps out _ start body
        (closureAt K.dm.read lv ψ ps _ (stageFn lv ps (fixRank dec) k (fixStage K ρ ψ fb lv s ps out dec start body k)))
    rw [fixStage_bodyEq hb lv s ps out dec start k, fixBodyAt_bodyEq K ρ ψ hb]

theorem fixG_bodyEq {body body' : Term} (hb : ∀ hint, runT K ρ ψ true hint body' = runT K ρ ψ true hint body)
    (lv : Nat) (s : SState) (ps : List PiDom) (out : PiCod) (piT : TyM) (start : Nat) (dec : Option Nat) :
    fixG K ρ ψ fb lv s ps out piT start dec body' = fixG K ρ ψ fb lv s ps out piT start dec body := by
  cases dec with
  | none => exact congrFun (fixBodyWith_bodyEq K ρ ψ hb s ps out start) unitSlot
  | some j =>
    funext args
    exact congrFun (fixStage_bodyEq K ρ ψ hb lv s ps out (some j) start (fixRank (some j) args + 1)) args

theorem fixMoves_substLoan (t : Term) (s : SState) : fixMoves K (Term.substLoan l w t) s = fixMoves K t s := by
  unfold fixMoves capOrder; rw [freeVars_substLoan]

theorem substLoan_isPlace (u : Term) : (∃ p, Term.substLoan l w u = .place p) ↔ ∃ p, u = .place p := by
  cases u <;> simp [Term.substLoan]

end SubstSame

section SubstSame2
variable (K : RunCtx) (ρ : Assignment) (ψ : Future) (l : Nat) (w : Value)

theorem run_pi_def (hint : TyS) (hs : List Hint) (ds : List Term) (c : Term) (s : SState) {tl : Bool} :
    runT K ρ ψ tl hint (.pi hs ds c) s =
      if PiOk K.dm.read (runDoms K ρ ψ s ds) [] (codOf K ρ ψ s (bindsOf K ρ ψ s ds) (ds.map Term.isRefTy) c) then
      some ((.ty (piTyAt K.dm.read (K.D.piSort (scopeOf s) (.pi hs ds c)) (runDoms K ρ ψ s ds) (codOf K ρ ψ s (bindsOf K ρ ψ s ds) (ds.map Term.isRefTy) c)),
        .plain (TyM.univ (K.D.piSort (scopeOf s) (.pi hs ds c)))), s) else none := by
  rw [runT]; rfl

theorem codOf_data {c : Term} (h : ∀ U, c ≠ .ref U) (s : SState) (bs : List PBind) (rs : List Bool) :
    codOf K ρ ψ s bs rs c = ⟨false, fun acc => match run K ρ ψ (.plain .err) c (extendBy s bs rs acc) with
      | some ((v, _), _) => v.asTy
      | none => TyM.err⟩ := by
  unfold codOf; rw [Term.isRefTy_of_ne h, Term.refBody_of_ne h]; rfl

theorem substLoan_not_ref {c : Term} (h : ∀ U, c ≠ .ref U) : ∀ U, Term.substLoan l w c ≠ .ref U := by
  intro U e
  cases c with
  | ref V => exact h V rfl
  | _ => simp [Term.substLoan] at e

theorem codOf_subst_of {c : Term} (hc : ∀ hint, run K ρ ψ hint (Term.substLoan l w c) = run K ρ ψ hint c)
    (hU : ∀ U, c = .ref U → ∀ hint, run K ρ ψ hint (Term.substLoan l w U) = run K ρ ψ hint U) (s : SState)
    (bs : List PBind) (rs : List Bool) :
    codOf K ρ ψ s bs rs (Term.substLoan l w c) = codOf K ρ ψ s bs rs c := by
  by_cases h : ∃ U, c = .ref U
  · obtain ⟨U, rfl⟩ := h
    simp only [Term.substLoan, codOf, Term.refBody, Term.isRefTy, hU U rfl]
  · have h' : ∀ U, c ≠ .ref U := fun U e => h ⟨U, e⟩
    rw [codOf_data K ρ ψ (substLoan_not_ref l w h') s bs rs, codOf_data K ρ ψ h' s bs rs]
    simp only [hc]

theorem fixCod_subst_of {c : Term} (hc : ∀ hint, run K ρ ψ hint (Term.substLoan l w c) = run K ρ ψ hint c)
    (hU : ∀ U, c = .ref U → ∀ hint, run K ρ ψ hint (Term.substLoan l w U) = run K ρ ψ hint U) (s : SState)
    (bs : List PBind) (rs : List Bool) :
    fixCod K ρ ψ s bs rs (Term.substLoan l w c) = fixCod K ρ ψ s bs rs c := by
  unfold fixCod; rw [codOf_subst_of K ρ ψ l w hc hU]

/-- What the substitution at a fixed future needs: the filler means the loan, has its type, and
the decisions do not see it. -/
structure FillOK : Prop where
  mean : ∀ hint, meanV K ρ ψ hint w = ψ l
  shape : FillShape K ρ ψ l w
  dec : DecInvariant K.D l w

end SubstSame2

section SubstPrim
variable (K : RunCtx) (ρ : Assignment) (ψ : Future) (l : Nat) (w : Value)

theorem Term.substLoanList_isEmpty (ts : List Term) : (Term.substLoanList l w ts).isEmpty = ts.isEmpty := by
  cases ts <;> rfl

theorem Value.substLoanList_isEmpty (vs : List Value) : (Value.substLoanList l w vs).isEmpty = vs.isEmpty := by
  cases vs <;> rfl

theorem length_substLoanArms : ∀ ts : List (Hint × Term), (Term.substLoanArms l w ts).length = ts.length
  | [] => rfl
  | (_, _) :: ts => by simp only [Term.substLoanArms, List.length_cons, length_substLoanArms ts]

theorem list_six {α : Type _} (xs : List α) (h : xs.length = 6) : ∃ a b c d e f, xs = [a, b, c, d, e, f] := by
  rcases xs with _ | ⟨a, _ | ⟨b, _ | ⟨c, _ | ⟨d, _ | ⟨e, _ | ⟨f, _ | ⟨g, rest⟩⟩⟩⟩⟩⟩⟩ <;> simp at h
  exact ⟨a, b, c, d, e, f, rfl⟩

theorem list_two {α : Type _} (xs : List α) (h : xs.length = 2) : ∃ a b, xs = [a, b] := by
  match xs, h with
  | [a, b], _ => exact ⟨a, b, rfl⟩

theorem list_one {α : Type _} (xs : List α) (h : xs.length = 1) : ∃ a, xs = [a] := by
  rcases xs with _ | ⟨a, _ | ⟨b, rest⟩⟩ <;> simp at h
  exact ⟨a, rfl⟩

/-- Filling a loan keeps what `SM.headOf` reads: a place is not a value, so it is unchanged, and
any other term keeps its form. -/
theorem headOf_substLoan (u : Term) (rd : Place → SM (Sem × TyS)) (rn : SM (Sem × TyS)) :
    SM.headOf (Term.substLoan l w u) rd rn = SM.headOf u rd rn := by
  cases u <;> rfl

theorem run_prim_substSame (hD : DecInvariant K.D l w) (tl : Bool) (n : String) (args : List Term) (hint : TyS)
    (hfl : ∀ sc, K.D.flags sc (Term.substLoan l w (.prim n args)) = K.D.flags sc (.prim n args))
    (hallT : ∀ t ∈ args, ∀ tl' hint, runT K ρ ψ tl' hint (Term.substLoan l w t) = runT K ρ ψ tl' hint t) :
    runT K ρ ψ tl hint (Term.substLoan l w (.prim n args)) = runT K ρ ψ tl hint (.prim n args) := by
  have hall : ∀ t ∈ args, ∀ hint, run K ρ ψ hint (Term.substLoan l w t) = run K ρ ψ hint t :=
    fun t hm hint => hallT t hm false hint
  show runT K ρ ψ tl hint (.prim n (Term.substLoanList l w args)) = _
  have hfl' : ∀ sc, K.D.flags sc (.prim n (Term.substLoanList l w args)) = K.D.flags sc (.prim n args) := hfl
  funext s
  have hlen := length_substLoanList l w args
  by_cases e1 : ∃ h, n = "symm" ∧ args = [h]
  · obtain ⟨h0, rfl, rfl⟩ := e1
    simp only [Term.substLoanList]
    rw [runT, runT]; simp only [hall h0 (by simp)]
  by_cases e2 : ∃ h k, n = "trans" ∧ args = [h, k]
  · obtain ⟨h0, k0, rfl, rfl⟩ := e2
    simp only [Term.substLoanList]
    rw [runT, runT]; simp only [hall h0 (by simp), hall k0 (by simp)]
  by_cases e3 : ∃ h u, n = "rewrite" ∧ args = [h, u]
  · obtain ⟨h0, u0, rfl, rfl⟩ := e3
    simp only [Term.substLoanList]
    rw [runT, runT]; simp only [hall h0 (by simp), hall u0 (by simp)]
  by_cases e4 : ∃ h u, n = "rewriteR" ∧ args = [h, u]
  · obtain ⟨h0, u0, rfl, rfl⟩ := e4
    simp only [Term.substLoanList]
    rw [runT, runT]; simp only [hall h0 (by simp), hall u0 (by simp)]
  by_cases hJ : ∃ A a b P h t, n = "J" ∧ args = [A, a, b, P, h, t]
  · obtain ⟨A, a, b, P, h', t, rfl, rfl⟩ := hJ
    simp only [Term.substLoanList] at hfl' ⊢
    have hj : ∀ e s, joinDrop K ψ e (.prim "J" [Term.substLoan l w A, Term.substLoan l w a, Term.substLoan l w b,
        Term.substLoan l w P, Term.substLoan l w h', Term.substLoan l w t]) s = joinDrop K ψ e (.prim "J" [A, a, b, P, h', t]) s :=
      joinDrop_substLoan K l w hD ψ (.prim "J" [A, a, b, P, h', t])
    have hjOk : ∀ e s, JoinDropOk K ψ e (.prim "J" [Term.substLoan l w A, Term.substLoan l w a, Term.substLoan l w b,
        Term.substLoan l w P, Term.substLoan l w h', Term.substLoan l w t]) s = JoinDropOk K ψ e (.prim "J" [A, a, b, P, h', t]) s :=
      joinDropOk_substLoan K l w hD ψ (.prim "J" [A, a, b, P, h', t])
    rw [runT, runT]
    simp only [hfl', hall A (by simp), hall a (by simp), hall b (by simp),
      hall P (by simp), hall h' (by simp), hall t (by simp)]
    -- BLOCK(D187): `J`'s block's call (D184) commutes with the substitution, as the match's block (`runT_substSame`)
    sorry
  by_cases hc : ∃ u, (n = "clone" ∨ n = "peek" ∨ n = "inplace") ∧ args = [u]
  · obtain ⟨u, hn, rfl⟩ := hc
    simp only [Term.substLoanList] at hfl' ⊢
    rcases hn with rfl | rfl | rfl <;>
      (rw [runT, runT]; simp only [hfl', hall u (by simp), headOf_substLoan])
  by_cases hsp : ∃ f u, n = "split" ∧ args = [.const f, u]
  · obtain ⟨f, u, rfl, rfl⟩ := hsp
    show runT K ρ ψ tl hint (.prim "split" [.const f, Term.substLoan l w u]) s = _
    have hfl'' : ∀ sc, K.D.flags sc (.prim "split" [.const f, Term.substLoan l w u]) =
        K.D.flags sc (.prim "split" [.const f, u]) := hfl'
    rw [runT, runT]; simp only [hfl'', hallT u (by simp)]
  have hsp1 : ∀ f u, n = "split" → args = [.const f, u] → False := fun f u e1 e2 => hsp ⟨f, u, e1, e2⟩
  have hsp2 : ∀ f u, n = "split" → Term.substLoanList l w args = [.const f, u] → False := by
    intro f u hn hl
    obtain ⟨x, y, hx⟩ := list_two args (by rw [← hlen, hl]; rfl)
    subst hx
    have hx' : Term.substLoan l w x = .const f := by
      simp only [Term.substLoanList, List.cons.injEq] at hl; exact hl.1
    have hxc : x = .const f := by cases x <;> simp only [Term.substLoan, reduceCtorEq] at hx' <;> rw [hx']
    exact hsp ⟨f, y, hn, by rw [hxc]⟩
  have hJ' : ∀ (A a b P h t : Term), n = "J" → args = [A, a, b, P, h, t] → False :=
    fun A a b P h t e1 e2 => hJ ⟨A, a, b, P, h, t, e1, e2⟩
  have hJs : ∀ (A a b P h t : Term), n = "J" → Term.substLoanList l w args = [A, a, b, P, h, t] → False := by
    intro A a b P h t e1 e2
    have : args.length = 6 := by rw [← hlen, e2]; rfl
    obtain ⟨x1, x2, x3, x4, x5, x6, hx⟩ := list_six args this
    exact hJ' x1 x2 x3 x4 x5 x6 e1 hx
  have hcs : ∀ m, (m = "clone" ∨ m = "peek" ∨ m = "inplace") → (∀ u, n = m → args = [u] → False) ∧
      (∀ u, n = m → Term.substLoanList l w args = [u] → False) := by
    intro m hm
    refine ⟨fun u e1 e2 => hc ⟨u, e1 ▸ hm, e2⟩, fun u e1 e2 => ?_⟩
    have : args.length = 1 := by rw [← hlen, e2]; rfl
    obtain ⟨x, hx⟩ := list_one args this
    exact hc ⟨x, e1 ▸ hm, hx⟩
  have f1 : ∀ h, n = "symm" → args = [h] → False := fun h0 a b => e1 ⟨h0, a, b⟩
  have f2 : ∀ h k, n = "trans" → args = [h, k] → False := fun h0 k0 a b => e2 ⟨h0, k0, a, b⟩
  have f3 : ∀ h u, n = "rewrite" → args = [h, u] → False := fun h0 u0 a b => e3 ⟨h0, u0, a, b⟩
  have f4 : ∀ h u, n = "rewriteR" → args = [h, u] → False := fun h0 u0 a b => e4 ⟨h0, u0, a, b⟩
  have g1 : ∀ h, n = "symm" → Term.substLoanList l w args = [h] → False := fun h0 a b => by
    obtain ⟨x, hx⟩ := list_one args (by rw [← hlen, b]; rfl); exact e1 ⟨x, a, hx⟩
  have g2 : ∀ h k, n = "trans" → Term.substLoanList l w args = [h, k] → False := fun h0 k0 a b => by
    obtain ⟨x, y, hx⟩ := list_two args (by rw [← hlen, b]; rfl); exact e2 ⟨x, y, a, hx⟩
  have g3 : ∀ h u, n = "rewrite" → Term.substLoanList l w args = [h, u] → False := fun h0 u0 a b => by
    obtain ⟨x, y, hx⟩ := list_two args (by rw [← hlen, b]; rfl); exact e3 ⟨x, y, a, hx⟩
  have g4 : ∀ h u, n = "rewriteR" → Term.substLoanList l w args = [h, u] → False := fun h0 u0 a b => by
    obtain ⟨x, y, hx⟩ := list_two args (by rw [← hlen, b]; rfl); exact e4 ⟨x, y, a, hx⟩
  rw [runT, runT]
  all_goals (first | rfl | exact f1 | exact f2 | exact f3 | exact f4 | exact hJ' | exact (hcs _ (.inl rfl)).1 | exact (hcs _ (.inr (.inl rfl))).1 | exact (hcs _ (.inr (.inr rfl))).1 | exact g1 | exact g2 | exact g3 | exact g4 | exact hJs | exact (hcs _ (.inl rfl)).2 | exact (hcs _ (.inr (.inl rfl))).2 | exact (hcs _ (.inr (.inr rfl))).2 | exact hsp1 | exact hsp2)

end SubstPrim

section SubstMut
variable (K : RunCtx) (ρ : Assignment) (ψ : Future) (l : Nat) (w : Value)

/-- lead155: a loan's filler is not the function under check: the loan's `.val` always succeeds, and `FillShape`
makes the filler's succeed with it. -/
theorem curVal_fill (hF : FillOK K ρ ψ l w) : K.curVal w = false := by
  have h := hF.shape (.plain .err) (emptyState 0)
  cases hc : K.curVal w
  · rfl
  · rw [run, runT_val_cur K ρ ψ _ w _ hc, run_val_def' K ρ ψ _ (.loan l) _] at h
    exact absurd h (fun e => by cases e)

/-- lead155: filling a loan keeps how a call reads its head (the filler is not the function under check). -/
theorem headRun_substLoan (hw : K.curVal w = false) (u : Term) (rn : SM (Sem × TyS)) :
    K.headRun (Term.substLoan l w u) rn = K.headRun u rn := by
  cases u with
  | val v =>
    cases v with
    | loan l' =>
      show K.headRun (.val (Value.substLoan l w (.loan l'))) rn = _
      simp only [Value.substLoan]
      split
      · cases w <;> simp_all [RunCtx.headRun, RunCtx.curVal]
      · rfl
    | _ => rfl
  | _ => rfl

mutual
/-- **Filling a loan at a fixed future**: where the filler means the loan (`FillOK`), the run of
the filled term is the run of the term. -/
theorem runT_substSame (hF : FillOK K ρ ψ l w) : ∀ (tl : Bool) (t : Term) (hint : TyS),
    runT K ρ ψ tl hint (Term.substLoan l w t) = runT K ρ ψ tl hint t
  | tl, t, hint => by
    cases t with
    | val v =>
      funext s
      show runT K ρ ψ tl hint (.val (Value.substLoan l w v)) s = _
      -- lead155: the filler is not the function under check (`curVal_fill`), so filling keeps `curVal`
      have hwc := curVal_fill K ρ ψ l w hF
      have hsc : K.curVal (Value.substLoan l w v) = K.curVal v := by
        cases v <;> simp only [Value.substLoan] <;> (try split) <;> simp_all
      by_cases hc : K.curVal v = true
      · rw [runT_val_cur _ _ _ _ _ _ hc, runT_val_cur _ _ _ _ _ _ (hsc.trans hc)]
      replace hc : K.curVal v = false := by simpa using hc
      rw [runT_val_def' (hv := hsc.trans hc), runT_val_def' (hv := hc), meanV_substSame hF v hint]
      cases v with
      | loan l' =>
        by_cases e : l' = l
        · subst e
          -- the filler's strict `.val` succeeds where the loan's does (`FillShape` compares the two
          -- runs, success included), at the same type, with the same meaning (`FillOK.mean`)
          have h := hF.shape hint s
          rw [run_val_def' (hv := hwc), run_val_def' K ρ ψ hint (Value.loan l') s] at h
          simp only [Value.substLoan, if_true]
          have hR : strictVal K.dm.read (Value.loan l') (meanV K ρ ψ hint (Value.loan l'),
              { valT K ρ ψ hint (Value.loan l') with label := none }) s =
              some ((meanV K ρ ψ hint (Value.loan l'), { valT K ρ ψ hint (Value.loan l') with label := none }), s) := rfl
          rw [hR]; rw [hR] at h
          have hm : meanV K ρ ψ hint w = meanV K ρ ψ hint (Value.loan l') := by rw [hF.mean hint, meanV]
          rw [hm] at h
          cases hw : strictVal K.dm.read w (meanV K ρ ψ hint (Value.loan l'), { valT K ρ ψ hint w with label := none }) s with
          | none => rw [hw] at h; cases h
          | some x =>
            obtain ⟨r, s'⟩ := x
            rw [hw] at h
            obtain ⟨rfl, rfl⟩ := strictVal_some hw
            simp only [Option.map_some, Option.some.injEq] at h
            rw [h]
        · simp only [Value.substLoan, e, if_false]
      | clo caps t rd =>
        simp only [Value.substLoan, valT, strictVal, capsVals_substSame hF caps, capsTys_substSame hF rd,
          runT_substSame hF false t]
      | sealed t =>
        simp only [Value.substLoan, valT, strictVal, runT_substSame hF false t hint]; rfl
      | ind ty c h ps fs =>
        simp only [Value.substLoan, valT, strictVal, meanParams_substSame hF, Value.substLoanList_isEmpty]
      | tNat | tUnit | tEq | tRef | tPi | sort | tInd =>
        rw [valT_tyUniv _ (by simp [Value.isTyVal, Value.substLoan]), valT_tyUniv _ (by rfl), meanV_substSame hF]
        simp only [Value.substLoan, strictVal]
      | _ => rfl
    | assign p u =>
      have hu := fun tl' => runT_substSame hF tl' u
      funext s
      show runT K ρ ψ tl hint (.assign p (Term.substLoan l w u)) s = _
      have hfl : ∀ sc, K.D.flags sc (.assign p (Term.substLoan l w u)) = K.D.flags sc (.assign p u) :=
        fun sc => hF.dec.1 sc (.assign p u)
      rw [runT, runT]; simp only [hu, hfl, assignHinted_substLoan]
    | letIn h u v =>
      have hu := fun tl' => runT_substSame hF tl' u
      have hv := fun tl' => runT_substSame hF tl' v
      funext s
      show runT K ρ ψ tl hint (.letIn h (Term.substLoan l w u) (Term.substLoan l w v)) s = _
      have hfl : ∀ sc, K.D.flags sc (.letIn h (Term.substLoan l w u) (Term.substLoan l w v)) = K.D.flags sc (.letIn h u v) :=
        fun sc => hF.dec.1 sc (.letIn h u v)
      rw [runT, runT]; simp only [hu, hv, hF.dec.2.1, hfl]
    | seq u v =>
      have hu := fun tl' => runT_substSame hF tl' u
      have hv := fun tl' => runT_substSame hF tl' v
      show runT K ρ ψ tl hint (.seq (Term.substLoan l w u) (Term.substLoan l w v)) = _
      have hfl : ∀ sc, K.D.flags sc (.seq (Term.substLoan l w u) (Term.substLoan l w v)) = K.D.flags sc (.seq u v) :=
        fun sc => hF.dec.1 sc (.seq u v)
      rw [runT, runT]; simp only [hu, hv, hfl]
    | matchNat p z u =>
      have hz := fun tl' => runT_substSame hF tl' z
      have hu := fun tl' => runT_substSame hF tl' u
      have hj : ∀ e s, joinDrop K ψ e (.matchNat p (Term.substLoan l w z) (Term.substLoan l w u)) s
          = joinDrop K ψ e (.matchNat p z u) s := joinDrop_substLoan K l w hF.dec ψ (.matchNat p z u)
      funext s
      show runT K ρ ψ tl hint (.matchNat p (Term.substLoan l w z) (Term.substLoan l w u)) s = _
      have hfl : ∀ sc, K.D.flags sc (.matchNat p (Term.substLoan l w z) (Term.substLoan l w u)) = K.D.flags sc (.matchNat p z u) :=
        fun sc => hF.dec.1 sc (.matchNat p z u)
      have hjOk : ∀ e s, JoinDropOk K ψ e (.matchNat p (Term.substLoan l w z) (Term.substLoan l w u)) s
          = JoinDropOk K ψ e (.matchNat p z u) s := joinDropOk_substLoan K l w hF.dec ψ (.matchNat p z u)
      rw [runT, runT]; simp only [hz, hu, hj, hfl, hjOk]
      -- BLOCK(D187): what the simp leaves is the block's branch: the block's call commutes with the substitution (its
      -- captures and split by `DecInvariant`, its body by the substitution commuting with the checker's renaming and
      -- arm selection, `blockBody`; its arguments and body by the IH at `blockArg` and `blockBodyOf`: the measure)
      sorry
    | matchInd p n arms =>
      have ha := fun tl' => runArm_substSame hF tl' arms
      have hj : ∀ e s, joinDrop K ψ e (.matchInd p n (Term.substLoanArms l w arms)) s
          = joinDrop K ψ e (.matchInd p n arms) s := joinDrop_substLoan K l w hF.dec ψ (.matchInd p n arms)
      funext s
      show runT K ρ ψ tl hint (.matchInd p n (Term.substLoanArms l w arms)) s = _
      have hfl : ∀ sc, K.D.flags sc (.matchInd p n (Term.substLoanArms l w arms)) = K.D.flags sc (.matchInd p n arms) :=
        fun sc => hF.dec.1 sc (.matchInd p n arms)
      have hjOk : ∀ e s, JoinDropOk K ψ e (.matchInd p n (Term.substLoanArms l w arms)) s
          = JoinDropOk K ψ e (.matchInd p n arms) s := joinDropOk_substLoan K l w hF.dec ψ (.matchInd p n arms)
      rw [runT, runT]; simp only [ha, hj, length_substLoanArms, hfl, hjOk]
      -- BLOCK(D187): what the simp leaves is the block's branch: the block's call commutes with the substitution (its
      -- captures and split by `DecInvariant`, its body by the substitution commuting with the checker's renaming and
      -- arm selection, `blockBody`; its arguments and body by the IH at `blockArg` and `blockBodyOf`: the measure)
      sorry
    | succ u =>
      have hu := fun tl' => runT_substSame hF tl' u
      show runT K ρ ψ tl hint (.succ (Term.substLoan l w u)) = _
      have hfl : ∀ sc, K.D.flags sc (.succ (Term.substLoan l w u)) = K.D.flags sc (.succ u) :=
        fun sc => hF.dec.1 sc (.succ u)
      rw [runT, runT]; simp only [hu, hfl, Term.succHint, argHinted_substLoan]
    | ref u =>
      have hu := fun tl' => runT_substSame hF tl' u
      show runT K ρ ψ tl hint (.ref (Term.substLoan l w u)) = _
      have hfl : ∀ sc, K.D.flags sc (.ref (Term.substLoan l w u)) = K.D.flags sc (.ref u) :=
        fun sc => hF.dec.1 sc (.ref u)
      rw [runT, runT]; simp only [hu, hfl]
    | cong a b =>
      have hb := fun tl' => runT_substSame hF tl' b
      show runT K ρ ψ tl hint (.cong (Term.substLoan l w a) (Term.substLoan l w b)) = _
      rw [runT, runT]; simp only [hb]
    | ascribe u A =>
      have hu := fun tl' => runT_substSame hF tl' u
      have hA := fun tl' => runT_substSame hF tl' A
      show runT K ρ ψ tl hint (.ascribe (Term.substLoan l w u) (Term.substLoan l w A)) = _
      have hfl : ∀ sc, K.D.flags sc (.ascribe (Term.substLoan l w u) (Term.substLoan l w A)) = K.D.flags sc (.ascribe u A) :=
        fun sc => hF.dec.1 sc (.ascribe u A)
      rw [runT, runT]; simp only [hu, hA, hfl]
    | eq A a b =>
      have hA := fun tl' => runT_substSame hF tl' A
      have ha := fun tl' => runT_substSame hF tl' a
      have hb := fun tl' => runT_substSame hF tl' b
      show runT K ρ ψ tl hint (.eq (Term.substLoan l w A) (Term.substLoan l w a) (Term.substLoan l w b)) = _
      rw [runT, runT]; simp only [hA, ha, hb]
    | id A a b =>
      have hA := fun tl' => runT_substSame hF tl' A
      have ha := fun tl' => runT_substSame hF tl' a
      have hb := fun tl' => runT_substSame hF tl' b
      funext s
      show runT K ρ ψ tl hint (.id (Term.substLoan l w A) (Term.substLoan l w a) (Term.substLoan l w b)) s = _
      rw [runT, runT]; simp only [hA, ha, hb, hF.dec.2.2.2.2.1]
    | tind n args =>
      have hp := fun d => runParams_substSame hF d args
      show runT K ρ ψ tl hint (.tind n (Term.substLoanList l w args)) = _
      rw [runT, runT]; simp only [hp]
    | ctor ty c h ps args =>
      have hp := fun d => runParams_substSame hF d ps
      have hf := fun st d => runFields_substSame hF st d c args
      show runT K ρ ψ tl hint (.ctor ty c h (Term.substLoanList l w ps) (Term.substLoanList l w args)) = _
      have hfl : ∀ sc, K.D.flags sc (.ctor ty c h (Term.substLoanList l w ps) (Term.substLoanList l w args))
          = K.D.flags sc (.ctor ty c h ps args) := fun sc => hF.dec.1 sc (.ctor ty c h ps args)
      rw [runT, runT]; rw [Term.substLoanList_isEmpty]; simp only [hp, hf, hfl]
    | call f args hd =>
      have hf := fun tl' => runT_substSame hF tl' f
      have ha := fun st sh => runArgs_substSame hF st sh args
      have hfl : ∀ sc, K.D.flags sc (.call (Term.substLoan l w f) (Term.substLoanList l w args) hd)
          = K.D.flags sc (.call f args hd) := fun sc => hF.dec.1 sc (.call f args hd)
      funext s
      show runT K ρ ψ tl hint (.call (Term.substLoan l w f) (Term.substLoanList l w args) hd) s = _
      rw [runT, runT]; simp only [hf, ha, hfl, headOf_substLoan, headRun_substLoan K l w (curVal_fill K ρ ψ l w hF)]
      -- BLOCK(D187): what the simp leaves is the block's branch: a sealed block's call commutes with the substitution (its
      -- captures and split by `DecInvariant`, its body by the substitution commuting with the checker's renaming and
      -- arm selection, `blockBody`; its arguments and body by the IH at `blockArg` and `blockBodyOf`: the measure)
      sorry
    | pi hs ds c =>
      have hc := fun tl' => runT_substSame hF tl' c
      have hbs : ∀ s, bindsOf K ρ ψ s (Term.substLoanList l w ds) = bindsOf K ρ ψ s ds := fun s => by
        unfold bindsOf; rw [paramDecls_substLoan K l w hF.dec, runBinds_substSame hF]
      have hds : ∀ s, runDoms K ρ ψ s (Term.substLoanList l w ds) = runDoms K ρ ψ s ds := fun s => by
        unfold runDoms; rw [hbs, psOf_substLoan]
      have hU : ∀ U, c = .ref U → ∀ hint, run K ρ ψ hint (Term.substLoan l w U) = run K ρ ψ hint U := by
        cases c with
        | ref U => intro U' e hint; rw [show U' = U by injection e with e; exact e.symm]; exact runT_substSame hF false U hint
        | _ => intro U' e; cases e
      have hps : ∀ sc, K.D.piSort sc (.pi hs (Term.substLoanList l w ds) (Term.substLoan l w c))
          = K.D.piSort sc (.pi hs ds c) := fun sc => hF.dec.2.2.1 sc (.pi hs ds c)
      funext s
      show runT K ρ ψ tl hint (.pi hs (Term.substLoanList l w ds) (Term.substLoan l w c)) s = _
      rw [run_pi_def, run_pi_def, hps, hds, hbs, isRefTy_substLoanList, codOf_subst_of K ρ ψ l w (hc false) hU]
    | fix self hs ds c dec body =>
      have hc := fun tl' => runT_substSame hF tl' c
      have hbs : ∀ s, bindsOf K ρ ψ s (Term.substLoanList l w ds) = bindsOf K ρ ψ s ds := fun s => by
        unfold bindsOf; rw [paramDecls_substLoan K l w hF.dec, runBinds_substSame hF]
      have hds : ∀ s, runDoms K ρ ψ s (Term.substLoanList l w ds) = runDoms K ρ ψ s ds := fun s => by
        unfold runDoms; rw [hbs, psOf_substLoan]
      have hb := fun tl' => runT_substSame hF tl' body
      have hU : ∀ U, c = .ref U → ∀ hint, run K ρ ψ hint (Term.substLoan l w U) = run K ρ ψ hint U := by
        cases c with
        | ref U => intro U' e hint; rw [show U' = U by injection e with e; exact e.symm]; exact runT_substSame hF false U hint
        | _ => intro U' e; cases e
      have hps : ∀ sc, K.D.piSort sc (.pi hs (Term.substLoanList l w ds) (Term.substLoan l w c))
          = K.D.piSort sc (.pi hs ds c) := fun sc => hF.dec.2.2.1 sc (.pi hs ds c)
      have hmv : ∀ s, fixMoves K (.fix self hs (Term.substLoanList l w ds) (Term.substLoan l w c) dec
          (Term.substLoan l w body)) s = fixMoves K (.fix self hs ds c dec body) s :=
        fixMoves_substLoan K l w (.fix self hs ds c dec body)
      funext s
      show runT K ρ ψ tl hint (.fix self hs (Term.substLoanList l w ds) (Term.substLoan l w c) dec
        (Term.substLoan l w body)) s = _
      have hfl : ∀ sc, K.D.flags sc (.fix self hs (Term.substLoanList l w ds) (Term.substLoan l w c) dec
          (Term.substLoan l w body)) = K.D.flags sc (.fix self hs ds c dec body) :=
        fun sc => hF.dec.1 sc (.fix self hs ds c dec body)
      have hco : capOrder (.fix self hs (Term.substLoanList l w ds) (Term.substLoan l w c) dec (Term.substLoan l w body))
          = capOrder (.fix self hs ds c dec body) := capOrder_substLoan l w (.fix self hs ds c dec body)
      rw [run_fix_def, run_fix_def, hfl, hps, hds, hbs, isRefTy_substLoanList, codOf_subst_of K ρ ψ l w (hc false) hU, fixCod_subst_of K ρ ψ l w (hc false) hU, hmv,
        teleDecls_substLoan K l w hF.dec, hF.dec.2.2.2.2.2.1, fixG_bodyEq K ρ ψ (hb true), hco]
    | prim n args =>
      have hallT : ∀ t ∈ args, ∀ tl' hint, runT K ρ ψ tl' hint (Term.substLoan l w t) = runT K ρ ψ tl' hint t :=
        fun t hm tl' hint => runAll_substSame hF args t hm tl' hint
      exact run_prim_substSame K ρ ψ l w hF.dec tl n args hint (fun sc => hF.dec.1 sc (.prim n args)) hallT
    | _ => rfl

theorem meanV_substSame (hF : FillOK K ρ ψ l w) : ∀ (v : Value) (hint : TyS),
    meanV K ρ ψ hint (Value.substLoan l w v) = meanV K ρ ψ hint v
  | v, hint => by
    cases v with
    | loan l' =>
      by_cases e : l' = l
      · subst e; simp only [Value.substLoan, if_true]; rw [hF.mean hint, meanV]
      · simp only [Value.substLoan, e, if_false]
    | succ u =>
      rw [Value.substLoan, meanV, meanV]
      show (meanV K ρ ψ _ (Value.substLoan l w u)).succ = (meanV K ρ ψ _ u).succ
      rw [meanV_substSame hF u]
    | borrow m u =>
      rw [Value.substLoan, meanV, meanV]
      show meanV K ρ ψ hint (Value.substLoan l w u) = meanV K ρ ψ hint u
      exact meanV_substSame hF u hint
    | gloan m u =>
      rw [Value.substLoan, meanV, meanV]
      show meanV K ρ ψ hint (Value.substLoan l w u) = meanV K ρ ψ hint u
      exact meanV_substSame hF u hint
    | tRef A =>
      rw [Value.substLoan, meanV, meanV]
      show meanV K ρ ψ _ (Value.substLoan l w A) = meanV K ρ ψ _ A
      exact meanV_substSame hF A _
    | tEq A a b =>
      show meanV K ρ ψ hint (.tEq (Value.substLoan l w A) (Value.substLoan l w a) (Value.substLoan l w b)) = _
      rw [meanV, meanV, meanV_substSame hF A, meanV_substSame hF a, meanV_substSame hF b]
    | clo caps t rd =>
      show meanV K ρ ψ hint (.clo (Value.substLoanList l w caps) (Term.substLoan l w t) (Value.substLoanRd l w rd)) = _
      rw [meanV, meanV, capsVals_substSame hF caps, capsTys_substSame hF rd, runT_substSame hF false t]
    | tPi caps t rd =>
      show meanV K ρ ψ hint (.tPi (Value.substLoanList l w caps) (Term.substLoan l w t) (Value.substLoanRd l w rd)) = _
      rw [meanV, meanV, capsVals_substSame hF caps, capsTys_substSame hF rd, runT_substSame hF false t]
    | sealed t =>
      show meanV K ρ ψ hint (.sealed (Term.substLoan l w t)) = _
      rw [meanV, meanV, runT_substSame hF false t hint]
    | ind ty c h ps fs =>
      show meanV K ρ ψ hint (.ind ty c h (Value.substLoanList l w ps) (Value.substLoanList l w fs)) = _
      rw [meanV, meanV]
      simp only [meanParams_substSame hF, meanFields_substSame hF, Value.substLoanList_isEmpty]
    | tInd n args =>
      show meanV K ρ ψ hint (.tInd n (Value.substLoanList l w args)) = _
      rw [meanV, meanV]
      simp only [meanParams_substSame hF]
    | _ => rfl

theorem runAll_substSame (hF : FillOK K ρ ψ l w) : ∀ (ts : List Term) (t : Term), t ∈ ts → ∀ (tl : Bool) (hint : TyS),
    runT K ρ ψ tl hint (Term.substLoan l w t) = runT K ρ ψ tl hint t
  | [], t, h, _, _ => absurd h List.not_mem_nil
  | a :: as, t, h, tl, hint => by
    rw [List.mem_cons] at h
    rcases h with e | h
    · rw [e]; exact runT_substSame hF tl a hint
    · exact runAll_substSame hF as t h tl hint

theorem runArm_substSame (hF : FillOK K ρ ψ l w) : ∀ (tl : Bool) (arms : List (Hint × Term)) (hint : TyS) (c : Nat),
    runArm K ρ ψ tl hint c (Term.substLoanArms l w arms) = runArm K ρ ψ tl hint c arms
  | _, [], _, _ => by simp only [Term.substLoanArms, runArm]
  | tl, (h, t) :: rest, hint, c => by
    simp only [Term.substLoanArms, runArm, runT_substSame hF tl t, runArm_substSame hF tl rest]

theorem runArgs_substSame (hF : FillOK K ρ ψ l w) (stmt : Bool) (fT : TyM) :
    ∀ (args : List Term) (earlier : List Sem),
    runArgs K ρ ψ stmt fT earlier (Term.substLoanList l w args) = runArgs K ρ ψ stmt fT earlier args
  | [], _ => by simp only [Term.substLoanList, runArgs]
  | a :: as, earlier => by
    simp only [Term.substLoanList, runArgs, runT_substSame hF false a, runArgs_substSame hF stmt fT as, hF.dec.2.1,
      argHinted_substLoan]

theorem runFields_substSame (hF : FillOK K ρ ψ l w) (stmt : Bool) (d : IndDecl) (c : Nat) :
    ∀ (args : List Term) (i : Nat) (rh : Option Rec) (sol : List (Option Sem)) (earlier : List Sem),
    runFields K ρ ψ stmt d c i rh sol earlier (Term.substLoanList l w args) = runFields K ρ ψ stmt d c i rh sol earlier args
  | [], _, _, _, _ => by simp only [Term.substLoanList, runFields]
  | a :: as, i, rh, sol, earlier => by
    rw [runFields.eq_def, runFields.eq_def]
    simp only [Term.substLoanList, runT_substSame hF false a, runFields_substSame hF stmt d c as, hF.dec.2.1,
      argHinted_substLoan]

theorem runParams_substSame (hF : FillOK K ρ ψ l w) (d : IndDecl) :
    ∀ (args : List Term) (i : Nat) (earlier : List Sem),
    runParams K ρ ψ d i earlier (Term.substLoanList l w args) = runParams K ρ ψ d i earlier args
  | [], _, _ => by simp only [Term.substLoanList, runParams]
  | a :: as, i, earlier => by
    simp only [Term.substLoanList, runParams, runT_substSame hF false a, runParams_substSame hF d as]

theorem runBinds_substSame (hF : FillOK K ρ ψ l w) : ∀ (ds : List Term) (s : SState) (dcs : List DeclInfo)
    (pre : List PBind) (rs : List Bool), runBinds K ρ ψ s dcs pre rs (Term.substLoanList l w ds) = runBinds K ρ ψ s dcs pre rs ds
  | [], _, _, _, _ => by simp only [Term.substLoanList, runBinds]
  | d :: ds, s, dcs, pre, rs => by
    have hd := runT_substSame hF false d
    have hds := fun pre' rs' => runBinds_substSame hF ds s dcs pre' rs'
    cases d with
    | ref A =>
      have hA := runT_substSame hF false A
      simp only [Term.substLoanList, Term.substLoan, runBinds, hA, hds]
    | _ => simp only [Term.substLoanList] at hd ⊢; simp only [Term.substLoan] at hd ⊢; simp only [runBinds, hd, hds]

theorem capsVals_substSame (hF : FillOK K ρ ψ l w) : ∀ (vs : List Value),
    capsVals K ρ ψ (Value.substLoanList l w vs) = capsVals K ρ ψ vs
  | [] => by simp only [Value.substLoanList, capsVals]
  | v :: vs => by simp only [Value.substLoanList, capsVals, meanV_substSame hF v, capsVals_substSame hF vs]

theorem capsTys_substSame (hF : FillOK K ρ ψ l w) : ∀ (rd : List (DeclInfo × Value)),
    capsTys K ρ ψ (Value.substLoanRd l w rd) = capsTys K ρ ψ rd
  | [] => by simp only [Value.substLoanRd, capsTys]
  | (d, T) :: rest => by
    simp only [Value.substLoanRd, capsTys, meanV_substSame hF T, capsTys_substSame hF rest]

theorem meanFields_substSame (hF : FillOK K ρ ψ l w) (d : IndDecl) (r : Rec) (c : Nat) :
    ∀ (vs : List Value) (i : Nat) (earlier : List Sem),
    meanFields K ρ ψ d r c i earlier (Value.substLoanList l w vs) = meanFields K ρ ψ d r c i earlier vs
  | [], _, _ => by simp only [Value.substLoanList, meanFields]
  | v :: vs, i, earlier => by
    simp only [Value.substLoanList, meanFields, meanV_substSame hF v, meanFields_substSame hF d r c vs]

theorem meanParams_substSame (hF : FillOK K ρ ψ l w) (d : IndDecl) :
    ∀ (vs : List Value) (i : Nat) (earlier : List Sem),
    meanParams K ρ ψ d i earlier (Value.substLoanList l w vs) = meanParams K ρ ψ d i earlier vs
  | [], _, _ => by simp only [Value.substLoanList, meanParams]
  | v :: vs, i, earlier => by
    simp only [Value.substLoanList, meanParams, meanV_substSame hF v, meanParams_substSame hF d vs]

end

/-- `runT_substSame` at a position that is not a tail. -/
theorem run_substSame (hF : FillOK K ρ ψ l w) (t : Term) (hint : TyS) :
    run K ρ ψ hint (Term.substLoan l w t) = run K ρ ψ hint t :=
  runT_substSame K ρ ψ l w hF false t hint

end SubstMut

/-! ## After filling `ℓ` with a value free of `ℓ`, no `loan ℓ` is left -/

section NoLoan
variable (l : Nat) (w : Value)

mutual
theorem noLoan_substLoanV (hw : w.anyAtom (· == .loan l) = false) : ∀ v : Value,
    (Value.substLoan l w v).anyAtom (· == .loan l) = false
  | .loan l' => by
    by_cases e : l' = l
    · subst e; simp only [Value.substLoan, if_true]; exact hw
    · simp only [Value.substLoan, e, if_false]
      show (Value.beq (.loan l') (.loan l) || false) = false
      simp [Value.beq, e]
  | .succ u => by
    show (_ || (Value.substLoan l w u).anyAtom (· == .loan l)) = false
    rw [noLoan_substLoanV hw u]; rfl
  | .tRef u => by
    show (_ || (Value.substLoan l w u).anyAtom (· == .loan l)) = false
    rw [noLoan_substLoanV hw u]; rfl
  | .borrow m u => by
    show (_ || (Value.substLoan l w u).anyAtom (· == .loan l)) = false
    rw [noLoan_substLoanV hw u]; rfl
  | .gloan m u => by
    show (_ || (Value.substLoan l w u).anyAtom (· == .loan l)) = false
    rw [noLoan_substLoanV hw u]; rfl
  | .tEq A a b => by
    show (_ || ((Value.substLoan l w A).anyAtom (· == .loan l) || (Value.substLoan l w a).anyAtom (· == .loan l)
      || (Value.substLoan l w b).anyAtom (· == .loan l))) = false
    rw [noLoan_substLoanV hw A, noLoan_substLoanV hw a, noLoan_substLoanV hw b]; rfl
  | .clo cs t rd => by
    show (_ || (Value.anyAtomList (· == .loan l) (Value.substLoanList l w cs)
      || (Term.substLoan l w t).anyAtom (· == .loan l) || Value.anyAtomRd (· == .loan l) (Value.substLoanRd l w rd))) = false
    rw [noLoan_substLoanVL hw cs, noLoan_substLoanT hw t, noLoan_substLoanRd hw rd]; rfl
  | .tPi cs t rd => by
    show (_ || (Value.anyAtomList (· == .loan l) (Value.substLoanList l w cs)
      || (Term.substLoan l w t).anyAtom (· == .loan l) || Value.anyAtomRd (· == .loan l) (Value.substLoanRd l w rd))) = false
    rw [noLoan_substLoanVL hw cs, noLoan_substLoanT hw t, noLoan_substLoanRd hw rd]; rfl
  | .sealed t => by
    show (_ || (Term.substLoan l w t).anyAtom (· == .loan l)) = false
    rw [noLoan_substLoanT hw t]; rfl
  | .ind ty c h ps fs => by
    show (_ || (Value.anyAtomList (· == .loan l) (Value.substLoanList l w ps)
      || Value.anyAtomList (· == .loan l) (Value.substLoanList l w fs))) = false
    rw [noLoan_substLoanVL hw ps, noLoan_substLoanVL hw fs]; rfl
  | .tInd n fs => by
    show (_ || Value.anyAtomList (· == .loan l) (Value.substLoanList l w fs)) = false
    rw [noLoan_substLoanVL hw fs]; rfl
  | .zero => rfl
  | .unit => rfl
  | .gfn _ => rfl
  | .bot => rfl
  | .abs _ => rfl
  | .proof => rfl
  | .tNat => rfl
  | .tUnit => rfl
  | .sort _ => rfl

theorem noLoan_substLoanVL (hw : w.anyAtom (· == .loan l) = false) : ∀ vs : List Value,
    Value.anyAtomList (· == .loan l) (Value.substLoanList l w vs) = false
  | [] => rfl
  | v :: vs => by
    show ((Value.substLoan l w v).anyAtom (· == .loan l) || Value.anyAtomList (· == .loan l) (Value.substLoanList l w vs)) = false
    rw [noLoan_substLoanV hw v, noLoan_substLoanVL hw vs]; rfl

theorem noLoan_substLoanRd (hw : w.anyAtom (· == .loan l) = false) : ∀ rd : List (DeclInfo × Value),
    Value.anyAtomRd (· == .loan l) (Value.substLoanRd l w rd) = false
  | [] => rfl
  | (d, v) :: rd => by
    show ((Value.substLoan l w v).anyAtom (· == .loan l) || Value.anyAtomRd (· == .loan l) (Value.substLoanRd l w rd)) = false
    rw [noLoan_substLoanV hw v, noLoan_substLoanRd hw rd]; rfl

theorem noLoan_substLoanT (hw : w.anyAtom (· == .loan l) = false) : ∀ t : Term,
    (Term.substLoan l w t).anyAtom (· == .loan l) = false
  | .val v => noLoan_substLoanV hw v
  | .assign p u => noLoan_substLoanT hw u
  | .succ u => noLoan_substLoanT hw u
  | .ref u => noLoan_substLoanT hw u
  | .letIn h a b => by
    show ((Term.substLoan l w a).anyAtom _ || (Term.substLoan l w b).anyAtom _) = false
    rw [noLoan_substLoanT hw a, noLoan_substLoanT hw b]; rfl
  | .seq a b => by
    show ((Term.substLoan l w a).anyAtom _ || (Term.substLoan l w b).anyAtom _) = false
    rw [noLoan_substLoanT hw a, noLoan_substLoanT hw b]; rfl
  | .cong a b => by
    show ((Term.substLoan l w a).anyAtom _ || (Term.substLoan l w b).anyAtom _) = false
    rw [noLoan_substLoanT hw a, noLoan_substLoanT hw b]; rfl
  | .ascribe a b => by
    show ((Term.substLoan l w a).anyAtom _ || (Term.substLoan l w b).anyAtom _) = false
    rw [noLoan_substLoanT hw a, noLoan_substLoanT hw b]; rfl
  | .matchNat p a b => by
    show ((Term.substLoan l w a).anyAtom _ || (Term.substLoan l w b).anyAtom _) = false
    rw [noLoan_substLoanT hw a, noLoan_substLoanT hw b]; rfl
  | .pi hs ds c => by
    show (Term.anyAtomList _ (Term.substLoanList l w ds) || (Term.substLoan l w c).anyAtom _) = false
    rw [noLoan_substLoanTL hw ds, noLoan_substLoanT hw c]; rfl
  | .fix f hs ds c d b => by
    show (Term.anyAtomList _ (Term.substLoanList l w ds) || (Term.substLoan l w c).anyAtom _
      || (Term.substLoan l w b).anyAtom _) = false
    rw [noLoan_substLoanTL hw ds, noLoan_substLoanT hw c, noLoan_substLoanT hw b]; rfl
  | .call f as h => by
    show ((Term.substLoan l w f).anyAtom _ || Term.anyAtomList _ (Term.substLoanList l w as)) = false
    rw [noLoan_substLoanT hw f, noLoan_substLoanTL hw as]; rfl
  | .eq a b c => by
    show ((Term.substLoan l w a).anyAtom _ || (Term.substLoan l w b).anyAtom _
      || (Term.substLoan l w c).anyAtom _) = false
    rw [noLoan_substLoanT hw a, noLoan_substLoanT hw b, noLoan_substLoanT hw c]; rfl
  | .id a b c => by
    show ((Term.substLoan l w a).anyAtom _ || (Term.substLoan l w b).anyAtom _
      || (Term.substLoan l w c).anyAtom _) = false
    rw [noLoan_substLoanT hw a, noLoan_substLoanT hw b, noLoan_substLoanT hw c]; rfl
  | .ctor ty k h ps as => by
    show (Term.anyAtomList _ (Term.substLoanList l w ps) || Term.anyAtomList _ (Term.substLoanList l w as)) = false
    rw [noLoan_substLoanTL hw ps, noLoan_substLoanTL hw as]; rfl
  | .prim n as => noLoan_substLoanTL hw as
  | .tind n as => noLoan_substLoanTL hw as
  | .matchInd p ty as => noLoan_substLoanArms hw as
  | .place _ => rfl
  | .borrow _ => rfl
  | .const _ => rfl
  | .sort _ => rfl
  | .nat => rfl
  | .unit => rfl
  | .zero => rfl
  | .tt => rfl

theorem noLoan_substLoanTL (hw : w.anyAtom (· == .loan l) = false) : ∀ ts : List Term,
    Term.anyAtomList (· == .loan l) (Term.substLoanList l w ts) = false
  | [] => rfl
  | t :: ts => by
    show ((Term.substLoan l w t).anyAtom _ || Term.anyAtomList _ (Term.substLoanList l w ts)) = false
    rw [noLoan_substLoanT hw t, noLoan_substLoanTL hw ts]; rfl

theorem noLoan_substLoanArms (hw : w.anyAtom (· == .loan l) = false) : ∀ ts : List (Hint × Term),
    Term.anyAtomArms (· == .loan l) (Term.substLoanArms l w ts) = false
  | [] => rfl
  | (h, t) :: ts => by
    show ((Term.substLoan l w t).anyAtom _ || Term.anyAtomArms _ (Term.substLoanArms l w ts)) = false
    rw [noLoan_substLoanT hw t, noLoan_substLoanArms hw ts]; rfl
end

end NoLoan

end Ochr.Meaning
