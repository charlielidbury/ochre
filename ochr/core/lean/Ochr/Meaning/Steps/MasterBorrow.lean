import Ochr.Meaning.Steps.MasterPlace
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
      ckVarPos stA.env p.steps.1 = some pos ∧ (valAt stA.env pos).follow p.steps.2 = some w ∧
      w ≠ .bot ∧ (∀ l c, w ≠ .borrow l c) ∧ w.hasHole = false ∧
      (valAt stA.env pos).updAt (fun _ => .loan stA.nextLoan) p.steps.2 = some E ∧
      Kern { stA with env := Env.setAtE stA.env pos E, nextLoan := stA.nextLoan + 1 } stB ∧
      Runs (Ochr.openWrite m p) (stB.withTempT (.borrow stA.nextLoan w) (T.map .tRef)) b₃ () stO ∧
      v = .borrow stA.nextLoan w ∧ T? = T.map .tRef ∧ Kern (st'.withTempT v T?) stO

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

end Ochr.Meaning.Steps.Form.Master
