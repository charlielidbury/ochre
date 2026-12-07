import Ochr.Meaning.Steps.MasterPlace
import Ochr.Meaning.Steps.MasterCtor
import Ochr.Meaning.Steps.ColumnBorrow
import Ochr.Meaning.Steps.Invalidate

/-!
# The master induction's borrow `&p`, decomposed (lead83, 2026-12-07; RULING-83-1, -2)

`evalCore`'s `.borrow p` clause, at a direct place (no positional projection), cut at the seams its code has
(measured on the whole check: `lake exe sweep --evalat --private`, rows A00 to A05; 6,638 covered borrows, 6,417 at a
direct place; the seams re-run from the entry reproduce every one, A01):
1. the type part: `placeType` (typed), `placeType?` (wanted), D66's two tests, [Repack] whole: `placeTyPart`, the
   place's own (the tests keep the state; [Repack]'s `what` reaches only its messages);
2. the access of `p`: `accessPath; accessInside` (the shared core, `AccessG`, ends a borrow at 40 covered runs);
3. the lend, `borrowPlace` after its access: the content (not `⊥`, no borrow, nothing moved out of it), a fresh label,
   `loan_l` written at the place; then the borrow pushed as a temporary;
4. D112's invalidation, `openWrite` (writes at 17 covered runs): the loop over the decision `invalidatedM`'s answer
   (`OpenWriteFoldG`), against the reference's `invalidate` with its tests `InvalidateOk` and `lentOk`;
5. the pop.

The reference (`runT`'s `.borrow` clause, `ColumnBorrow.runT_borrow`): `strictS` (the content a member) of the guarded
`borrowPlace` (its access, the content whole, a fresh label, the lender written, the borrow parked, the label's records),
then `invalidate`, then `InvalidateOk ∧ lentOk` (at a field path `lentOk` is `StateOk`).

The bundle, one fact per seam: `BorrowInvD` (CHECKER: the inversion), `PlaceTypeG` and `AccessG` (MIXED, the read's),
`BorrowLendG` (MIXED: the lend), `OpenWriteFoldG` (CHECKER, `Steps/Invalidate.lean`) and `OpenStepG` (MIXED: the open,
one fact for its three callers, the borrow, the write, [Entry]'s `&` capture), `LentOkG` (MIXED: the reference's test
after a borrow at a field path).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-- **`evalCore` of a borrow of a direct place, inverted** (a fact about the checker alone; STATED, to prove by
unfolding; rows A01, BC01): no projection to run as a match, the type part (as the read's, `placeTyPart`: D66's tests keep the
state, [Repack]'s `what` reaches only its messages), the access, the content (not `⊥`, no borrow, nothing moved out),
`loan_l` written at the place at the counter `l`, the borrow `borrow_l w` pushed (its type unread), `openWrite`, and the
pop of that same borrow: the value is `borrow_l w` at the place's type made a borrow type. From a state whose labels
are below the counter (`Inv`'s (WF6)): as first written, from ANY state, it was false in a private copy (where ending a
borrow held by a value in flight is allowed, D106) at a state already holding `loan_l` in an invalidated leaf: `openWrite`
would end the pushed borrow and the pop would not return it (read, lead83). -/
def BorrowInvD : Prop :=
  ∀ (m : Nat) (typed : Bool) (p : Place) (hint : Option Value) {given : Option Value} (st st' : MState) (bh : Nat)
    (v : Value) (T? : Option Value),
    p.Direct → (∀ l, st.Occurs l → l < st.nextLoan) → Runs (Ochr.evalCore (m + 1) typed (.borrow p) hint given) st bh (v, T?) st' →
    ∃ (n : Nat) (T : Option Value) (st₁ stA stB stO : MState) (pos : Pos) (w E : Value) (b₁ b₂ b₃ : Nat),
      m = n + 1 ∧ Runs (placeTyPart m typed st.wantHere p) st b₁ T st₁ ∧
      Runs (do Ochr.accessPath n p; Ochr.accessInside n p) st₁ b₂ () stA ∧
      ckVarPos st₁.env p.steps.1 = some pos ∧ ckVarPos stA.env p.steps.1 = some pos ∧
      (valAt stA.env pos).follow p.steps.2 = some w ∧
      w ≠ .bot ∧ (∀ l c, w ≠ .borrow l c) ∧ w.hasHole = false ∧
      (valAt stA.env pos).updAt (fun _ => .loan stA.nextLoan) p.steps.2 = some E ∧
      Kern { stA with env := Env.setAtE stA.env pos E, nextLoan := stA.nextLoan + 1 } stB ∧ stB.typing = stA.typing ∧
      Kept stA (stB.withTempT (.borrow stA.nextLoan w) (T.map .tRef)) ∧
      Runs (Ochr.openWrite m p) (stB.withTempT (.borrow stA.nextLoan w) (T.map .tRef)) b₃ () stO ∧
      v = .borrow stA.nextLoan w ∧ T? = T.map .tRef ∧ Kern (st'.withTempT v T?) stO ∧ Kept stO st' ∧ TablesGrow stA st'

/-- **The lend** (mixed; STATED; row BL01): at the checker's state after the access, related to the reference's
state after its own access of `p` (`AccessG`'s conclusion), where the content `w` is whole by the checker's tests, the
reference's strict `borrowPlace` (its content a member of its type: `strictS`) succeeds in a typed run (in an untyped one
it is an entry condition), its result is what `borrow_l w` means, carrying `l` renamed, and the states after are related
with the borrow in flight: the lender holding `loan_l` against the reference's lender reading `l`'s final content, the
label `l` lent at the place alone (one site), its records the content's type and the content. The reference's state after
is structurally good (`SStruct`: the strict test is later, `LentOkG`). -/
def BorrowLendG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (stA stB : MState) (s : SState) (p : Place) (pos : Pos)
    (w E : Value),
    0 < stA.env.size → resolve s p = some (pos, p.steps.2) → Strict.SGood K.dm K.Γ φ s →
    AccessOk K φ s pos (dataHit p.steps.2) →
    Pre K ρ stA → Rel K ρ φ π stA (s.access pos (dataHit p.steps.2)) →
    ckVarPos stA.env p.steps.1 = some pos → (valAt stA.env pos).follow p.steps.2 = some w →
    w ≠ .bot → (∀ l c, w ≠ .borrow l c) → w.hasHole = false →
    (valAt stA.env pos).updAt (fun _ => .loan stA.nextLoan) p.steps.2 = some E →
    Kern { stA with env := Env.setAtE stA.env pos E, nextLoan := stA.nextLoan + 1 } stB →
    (stA.typing = false → (SM.strictS K.dm.read (borrowPlace K φ p) s).isSome) →
    ∃ (π' : Nat → Nat) (r : Res) (s₁ : SState), SM.strictS K.dm.read (borrowPlace K φ p) s = some (r, s₁) ∧
      (∀ l, l < stA.nextLoan → π' l = π l) ∧
      meanV K ρ (fun l => φ (π' l)) r.2 (.borrow stA.nextLoan w) = r.1 ∧ r.2.label = some (π' stA.nextLoan) ∧
      Pre K ρ (stB.withTempT (.borrow stA.nextLoan w) none) ∧
      Rel K ρ φ π' (stB.withTempT (.borrow stA.nextLoan w) none) s₁ ∧ Strict.SStruct K.dm s₁

/-- **D112's open, one step for its three callers** (mixed; STATED; rows I01 to I03 for its checker half
`OpenWriteFoldG`, BO01 to BO03 for the rest): from related states, `openWrite` of `p` against the reference's
`invalidate` of `p` (each place the table's `invalidated` gives accessed, path and content, and moved where it exists):
the strict ends of those accesses pass (`InvalidateOk`: concluded in a typed run, an entry condition in an untyped one)
and the states after are related, under an extension. What the reference does and the checker does not: it accesses
every invalidated place, path and content, where the checker accesses only a leaf's content; so the fact leans on (not
in its hypotheses): no live loan on the path of an invalidated place (the caller's access of `p` ended those on its
prefix's path, and the caller's write or lend put none there; row O01), and a proof field's content holding no loan and
no mark (row BO02); with the table's `invalidated` being the decision's answer (`DecTab.invalidated`) and `openWrite`
being the loop over it (`OpenWriteFoldG`). -/
def OpenStepG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st st' : MState) (s : SState) (p : Place) (n b : Nat),
    ModeR st → 0 < st.env.size → Pre K ρ st → Rel K ρ φ π st s → Strict.SStruct K.dm s → DecTab K.D st' →
    (st.typing = false → InvalidateOk K φ p s) →
    Runs (Ochr.openWrite (n + 1) p) st b () st' →
    InvalidateOk K φ p s ∧
    ∃ (ρ' : Assignment) (Δ' : Nat → TyS) (π' : Nat → Nat),
      Ext K ρ π st st' ρ' Δ' π' ∧ Kept st st' ∧ st'.typing = st.typing ∧ st'.goal = st.goal ∧
      Pre { K with Δ := Δ' } ρ' st' ∧ Rel { K with Δ := Δ' } ρ' φ π' st' (invalidate K φ p s)

/-- **The reference's test after a borrow** (mixed: the data model and the table; STATED): from a good state, after the
strict `borrowPlace` of `p` and the invalidation the table gives (the checker's, `DecTab` at a related checker state), the
lender stays an open member of its type at every typed future (`lentOk`: at a field path `StateOk`). Leans on (not in
its hypotheses): D112's coverage, that every field whose declared type reads the index field written through is
invalidated (`invalidatedM`) or is a tree, typed by its content (`readTy`'s by-content case); and that the data model
reads a field at its declared type (`DataFaithful`). -/
def LentOkG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st : MState) (s s₁ : SState) (p : Place) (r : Res),
    Strict.SGood K.dm K.Γ φ s → Pre K ρ st → Rel K ρ φ π st s → DecTab K.D st →
    SM.strictS K.dm.read (borrowPlace K φ p) s = some (r, s₁) → InvalidateOk K φ p s₁ →
    lentOk K φ p (invalidate K φ p s₁)

/-! ## The derivation (lead83, RULING-83-3) -/

section
variable {K : RunCtx} {φ : Future}

/-- A frame on top: the empty list of its last temporaries. -/
theorem topTempsAre_nil {st : MState} (h : 0 < st.env.size) : TopTempsAre st [] := by
  refine ⟨st.env[st.env.size - 1], ?_, Nat.zero_le _, by simp⟩
  exact Array.getElem?_eq_getElem (by omega)

/-- The value pushed as a temporary is a value of Ω. -/
theorem mem_values_withTempT {st : MState} (h : 0 < st.env.size) (v : Value) (T? : Option Value) :
    v ∈ Env.values (st.withTempT v T?).env :=
  mem_values_of_topTemps ((topTempsAre_nil h).withTempT v T?) (by simp)

/-- A borrow's type agrees where its content's type does (`⟦&A⟧ = ⟦A⟧`). -/
theorem strAgree_tRef {ρ : Assignment} {A : Value} {R : TyS} (h : StrAgree K ρ A R) : StrAgree K ρ (.tRef A) R := h

/-- `StrAgree` reads only the type's meaning. -/
theorem strAgree_of_m {ρ : Assignment} {A : Value} {R R' : TyS} (h : StrAgree K ρ A R) (e : R.m = R'.m) :
    StrAgree K ρ A R' := h.trans e

/-- **The reference's strict borrow gives its copying read** at the same state: both read `contentOf`, the content is
whole, and a member of its type passes `ReadGood`. -/
theorem readPlace_of_strictBorrow {p : Place} {s s₁ : SState} {r : Res}
    (h : SM.strictS K.dm.read (borrowPlace K φ p) s = some (r, s₁)) :
    ∃ s', readPlace K φ p true s = some ((r.1, { r.2 with label := none }), s') := by
  unfold SM.strictS at h
  split at h
  · rename_i r' s' hb
    split at h
    · rename_i hmem
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj (Option.some.inj h)
      unfold borrowPlace at hb
      rcases hc : contentOf K φ p s with _ | ⟨⟨v, T, pos, steps⟩, s₂⟩
      · simp [hc, bind, Option.bind] at hb
      · simp only [hc, bind, Option.bind] at hb
        by_cases hw : v.whole
        · rw [if_neg (fun hn => hn hw)] at hb
          obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj hb)
          refine ⟨s₂, ?_⟩
          unfold readPlace
          simp only [hc, bind, Option.bind]
          rw [if_neg (fun hn => hn hw), if_neg (fun hn => hn (Or.inl hmem)), if_pos trivial]
        · rw [if_pos hw] at hb; cases hb
    · cases h
  · cases h

theorem strictS_congr {R : DataRead} {x y : SM (Sem × TyS)} {s : SState} (h : x s = y s) :
    SM.strictS R x s = SM.strictS R y s := by
  unfold SM.strictS; rw [h]

theorem strictS_inv {R : DataRead} {x : SM (Sem × TyS)} {s s₁ : SState} {r : Res} (h : SM.strictS R x s = some (r, s₁)) :
    x s = some (r, s₁) := by
  unfold SM.strictS at h
  split at h
  · rename_i r' s' hx; split at h
    · cases h; exact hx
    · cases h
  · cases h

/-- **The borrow of a direct place, at `evalCore`, in general** (typed or untyped, at every tail flag), where the table
reads the place as decided data, from the bundle: `BorrowInvD` (checker), `PlaceTypeG`, `AccessG`, `BorrowLendG`,
`OpenStepG`, `LentOkG` (mixed); with the globals label-free (`FundCtx`). -/
theorem borrow_coreT (hBI : BorrowInvD) (hPT : PlaceTypeG) (hA : AccessG) (hBL : BorrowLendG) (hOS : OpenStepG)
    (hLO : LentOkG) (hK : ∀ n, (K.C.global n).2.label = none)
    {ρ : Assignment} {m : Nat} {p : Place} (hdir : p.Direct) :
    CoreSimKT K ρ φ (m + 1) (.borrow p)
      (fun st => 0 < st.env.size ∧ K.D.flags (DecideScope.topReadings st) (.place p) = (false, false)) := by
  intro st st' typed hint v T? s π hue hP hty hm _ _ _ _ hp _ hr hS _ _ _ _ _ _ hfl hok hD _ _ bh h
  have hDst : DecTab K.D st := DecTab.back hD (Machine.grows_evalCore _ _ _ _ st bh _ st' h)
  obtain ⟨n, T, st₁, stA, stB, stO, pos, w, E, b₁, b₂, b₃, rfl, hT, hacc, hpos₁, hposA, hfol, hnb, hnbr, hhole, hE,
    hkB, htyB, hKP, hopen, rfl, rfl, hkO, hKO, hgA⟩ := hBI m typed p hint st st' bh v T? hdir hp.labels h
  have hflP : K.D.flags (scopeOf s) (.place p) = (false, false) := by rw [scopeOf_rel hr]; exact hP.2
  obtain ⟨hTs, ρ₁, Δ₁, π₁, he₁, hK₁, hty₁, hg₁, hp₁, hr₁, hb₁, hag₁, -⟩ :=
    hPT K ρ φ π st st₁ s p (n + 1) b₁ typed st.wantHere T hflP hm hP.1 hp hr hS hT
  have hres : resolve s p = some (pos, p.steps.2) :=
    rel_resolve_ck { K with Δ := Δ₁ } ρ₁ φ st₁ s π₁ p pos hr₁ hpos₁
  have hx := runT_borrow (K := K) (ρ := ρ) (φ := φ) st.curTail (hintM K ρ hint) p s hfl
  -- where untyped, the reference's success: its strict guarded borrow and its two tests
  have hokU : typed = false → ∃ r s₁, SM.strictS K.dm.read (SM.guarded (ContentOk K φ p) (borrowPlace K φ p)) s =
      some (r, s₁) ∧ InvalidateOk K φ p s₁ ∧ lentOk K φ p (invalidate K φ p s₁) := by
    intro e
    have hs := hok e
    rw [hx] at hs
    split at hs
    · rename_i r s₁ hb
      split at hs
      · rename_i hc; exact ⟨r, s₁, hb, hc⟩
      · simp at hs
    · simp at hs
  have hokA : st₁.typing = false → AccessOk K φ s pos (dataHit p.steps.2) := fun e => by
    obtain ⟨r, s₁, hs, -⟩ := hokU (by rw [← hty, ← hty₁]; exact e)
    have hg := (SM.guarded_some (strictS_inv hs)).1
    unfold ContentOk at hg; rw [hres] at hg; exact hg
  have hDA : DecTab K.D stA := DecTab.back hD hgA
  obtain ⟨hAok, ρ₂, Δ₂, π₂, he₂, hK₂, hty₂, hp₂, hr₂, hg₂⟩ :=
    hA { K with Δ := Δ₁ } ρ₁ φ π₁ st₁ stA s p pos n b₂ (hm.of_modeEq hK₁.mode) (by rw [hK₁.size]; exact hP.1)
      hp₁ hr₁ hS hres hokA hDA hacc
  have hguard : SM.guarded (ContentOk K φ p) (borrowPlace K φ p) s = borrowPlace K φ p s :=
    SM.guarded_of (by unfold ContentOk; rw [hres]; exact hAok)
  have hsA : 0 < stA.env.size := by rw [hK₂.size, hK₁.size]; exact hP.1
  obtain ⟨πL, r, s₁, hbor, hπL, hmeanL, hlabL, hpL, hrL, hstruct⟩ :=
    hBL { K with Δ := Δ₂ } ρ₂ φ π₂ stA stB s p pos w E hsA hres hS hAok hp₂ hr₂ hposA hfol hnb hnbr hhole hE hkB
      (fun e => by
        obtain ⟨r, s₁, hs, -⟩ := hokU (by rw [← hty, ← hty₁, ← hty₂]; exact e)
        show (SM.strictS K.dm.read (borrowPlace K φ p) s).isSome
        rw [← strictS_congr hguard, hs]; rfl)
  sorry

end

end Ochr.Meaning.Steps.Form.Master
