import Ochr.Meaning.Steps.MasterPlace
import Ochr.Meaning.Steps.Machine.Temps.Quiet.Discharge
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
4. D112's invalidation, `openWrite` (writes at 17 covered runs): the loop over the decision `invalidated`'s answer
   (`openWriteFoldG`, PROVED), against the reference's `invalidate` with its tests `InvalidateOk` and `lentOk`;
5. the pop.

The reference (`runT`'s `.borrow` clause, `ColumnBorrow.runT_borrow`): `strictS` (the content a member) of the guarded
`borrowPlace` (its access, the content whole, a fresh label, the lender written, the borrow parked, the label's records),
then `invalidate`, then `InvalidateOk ∧ lentOk` (at a field path `lentOk` is `StateOk`).

The bundle, one fact per seam: `BorrowInvD` (CHECKER: the inversion), `PlaceTypeG` and `AccessG` (MIXED, the read's),
`BorrowLendG` (MIXED: the lend), `openWriteFoldG` (PROVED, `Steps/Invalidate.lean`) and `OpenStepG` (MIXED: the open,
one fact for its three callers, the borrow, the write, [Entry]'s `&` capture), `LentOkG` (MIXED: the reference's test
after a borrow at a field path).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-- **`evalCore` of a borrow of a direct place, inverted** (a fact about the checker alone; STATED, to prove by
unfolding; rows A01, BC01): no projection to run as a match, the type part (as the read's, `placeTyPart`: D66's tests keep the
state, [Repack]'s `what` reaches only its messages), the access, the content (not `⊥`, no borrow, nothing moved out),
`loan_l` written at the place at the counter `l`, the borrow `borrow_l w` pushed (its type unread), `openWrite`, and the
pop of that same borrow: the value is `borrow_l w` at the place's type made a borrow type by `refTy` (main's D166, so the
place's type is no borrow type at its top: for free from a successful run). From a state whose labels
are below the counter (`Inv`'s (WF6)): as first written, from ANY state, it was false in a private copy (where ending a
borrow held by a value in flight is allowed, D106) at a state already holding `loan_l` in an invalidated leaf: `openWrite`
would end the pushed borrow and the pop would not return it (read, lead83).
lead141 (19 December): the content borrowed holds NO LOAN AND NO MARK anywhere (`hasLoanOrMark = false`) and NO BORROW
(`hasBorrow = false`): what the borrow pushed into a temporary may hold (`TempOk.borrow`) and what makes its soundness
future-free (`Strict.vok_close_noLoan`). NOT by unfolding (unlike the rest): the access ends every loan lent from the
place (`accessInside`, as for the read, `ReadOutC`), and no borrow inside data (D48) with the top tested (`∀ l c`) leaves
none. OWED: its own gating row in the test tool (the orchestrator adds it with the next sweep).
RESTATED (lead145, 19 December; `OPEN.md` row 162, lead144's attack: FALSE from a state outside the invariant, where those
new conjuncts fail: no state invariant was a premise): it takes the mode and the checker's invariant, `ModeR st` and
`Inv D Γ st.norm`, as the read's checker fact `ReadOutC` does; `borrow_coreT` holds both (`hm`, `hp.inv`). -/
def BorrowInvD : Prop :=
  ∀ (D : Decisions) (Γ : List IndDecl) (m : Nat) (typed : Bool) (p : Place) (hint : Option Value) {given : Option Value}
    (st st' : MState) (bh : Nat) (v : Value) (T? : Option Value),
    p.Direct → ModeR st → Inv D Γ st.norm → (∀ l, st.Occurs l → l < st.nextLoan) → Runs (Ochr.evalCore (m + 1) typed (.borrow p) hint given) st bh (v, T?) st' →
    ∃ (n : Nat) (T : Option Value) (st₁ stA stB stO : MState) (pos : Pos) (w E : Value) (b₁ b₂ b₃ : Nat),
      m = n + 1 ∧ Runs (placeTyPart m typed st.wantHere p) st b₁ T st₁ ∧
      Runs (do Ochr.accessPath n p; Ochr.accessInside n p) st₁ b₂ () stA ∧
      ckVarPos st₁.env p.steps.1 = some pos ∧ ckVarPos stA.env p.steps.1 = some pos ∧
      (valAt stA.env pos).follow p.steps.2 = some w ∧
      w ≠ .bot ∧ (∀ l c, w ≠ .borrow l c) ∧ w.hasHole = false ∧
      w.hasLoanOrMark = false ∧ w.hasBorrow = false ∧
      (valAt stA.env pos).updAt (fun _ => .loan stA.nextLoan) p.steps.2 = some E ∧
      Kern { stA with env := Env.setAtE stA.env pos E, nextLoan := stA.nextLoan + 1 } stB ∧ stB.typing = stA.typing ∧
      Kept stA (stB.withTempT (.borrow stA.nextLoan w) (T.map .tRef)) ∧
      Runs (Ochr.openWrite m p) (stB.withTempT (.borrow stA.nextLoan w) (T.map .tRef)) b₃ () stO ∧
      v = .borrow stA.nextLoan w ∧ T? = T.map .tRef ∧ Kern (st'.withTempT v T?) stO ∧ Kept stO st' ∧ TablesGrow stA st' ∧
      (∀ A, T = some A → ∀ B, A ≠ .tRef B)

/-- **The lend** (mixed; STATED; row BL01): at the checker's state after the access, related to the reference's
state after its own access of `p` (`AccessG`'s conclusion), where the content `w` is whole by the checker's tests, the
reference's strict `borrowPlace` (its content a member of its type: `strictS`) succeeds in a typed run (in an untyped one
it is an entry condition), its result is what `borrow_l w` means, carrying `l` renamed, and the states after are related
with the borrow in flight: the lender holding `loan_l` against the reference's lender reading `l`'s final content, the
label `l` lent at the place alone (one site), its records the content's type and the content. The reference's state after
is structurally good (`SStruct`: the strict test is later, `LentOkG`). lead117 added a conjunct `AgreeOwed K w` (the
content lent owed the type agreement) to carry the borrow step's share of lead115's state for `PlaceTypeG` (an untyped
borrow, in an unchecked run, of a binding of the unchecked suffix holding `⋆` at a data reading: the borrow's guard read
the borrow, never the token); FALSE AS STATED there. REMOVED (lead118): `AgreeOwed` now sees through the borrow
(`agreeOwed_borrow`), so the borrow step's own guard is the content's and supplies `PlaceOwed` directly. RESTATED (lead136, 19 December): FALSE
AS STATED at a typed borrow of a binding holding an open value (lead135, OPEN.md row 163); it now takes, in a typed
run, what its strict test asks: the content the reference finds is a member of its type, supplied by `borrow_coreT`
from [Repack] "borrowed whole" (`RepackC` on the type part `BorrowInvD` hands over, `RepackSoundM` and `SealedReadG`
at the access, `AccessWhole`) and `BorrowZeroG` (the `err` corner of `ReadGood`). In an untyped run the premise before
it (the reference's own success) gives it.
lead141 (19 December): the relation's two new clauses at the pushed temporary `borrow_l w`. `Rel.tempBorrow`
(`TempOk`, `TempOk.borrow`): GIVEN by `w ≠ ⊥` and the premises `w.hasLoanOrMark = false`, `w.hasBorrow = false` (NEW:
`BorrowInvD`'s new conjuncts, which `borrow_coreT` holds). `Rel.vok` at the CLOSED reading (`VOk true (borrow_l w)` is
`VOk true w`): `w` is open-sound at every future of the old family (`Rel.vok` at the binding, `Strict.vok_follow`);
it holds no loan (`vok_of_noLoan`); the reference's strict test makes its meaning a MEMBER (typed: the premise;
untyped: `strictS` succeeds), so `MeanClosed` (`meanClosed_of_mem`); then `Strict.vok_close_noLoan` (PROVED) gives
closed soundness at every future. lead142 (19 December): the premise lead141's bridge needed (`CloseOk`: written
parameters well-typed, no `Prop`-sorted constructor value) is GONE: the readings were redefined (the open reading
keeps the parameters' typing, `Strict.PsOk`; a `Prop`-sorted constructor value's fields are read open and its `IndOk`
asked at every reading), so the closed soundness of the pushed temporary is GIVEN from this fact's own premises (OPEN.md
row 163). The lender's new content `loan_l` is sound (a loan: nothing asked) and the rest of the place is kept by
`vok_updAt` (PROVED). -/
def BorrowLendG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (stA stB : MState) (s : SState) (p : Place) (pos : Pos)
    (w E : Value),
    0 < stA.env.size → resolve s p = some (pos, p.steps.2) → Strict.SGood K.dm K.Γ φ s →
    AccessOk K φ s pos (dataHit p.steps.2) →
    Pre K ρ stA → Rel K ρ φ π stA (s.access pos (dataHit p.steps.2)) →
    ckVarPos stA.env p.steps.1 = some pos → (valAt stA.env pos).follow p.steps.2 = some w →
    w ≠ .bot → (∀ l c, w ≠ .borrow l c) → w.hasHole = false →
    w.hasLoanOrMark = false → w.hasBorrow = false →
    (valAt stA.env pos).updAt (fun _ => .loan stA.nextLoan) p.steps.2 = some E →
    Kern { stA with env := Env.setAtE stA.env pos E, nextLoan := stA.nextLoan + 1 } stB →
    (stA.typing = false → (SM.strictS K.dm.read (borrowPlace K φ p) s).isSome) →
    (stA.typing = true → ∀ x s', contentOf K φ p s = some (x, s') → x.1 ∈ₛ[K.dm.read] x.2.1.m) →
    ∃ (π' : Nat → Nat) (r : Res) (s₁ : SState), SM.strictS K.dm.read (borrowPlace K φ p) s = some (r, s₁) ∧
      (∀ l, l < stA.nextLoan → π' l = π l) ∧
      meanV K ρ (fun l => φ (π' l)) r.2 (.borrow stA.nextLoan w) = r.1 ∧ r.2.label = some (π' stA.nextLoan) ∧
      Pre K ρ (stB.withTempT (.borrow stA.nextLoan w) none) ∧
      Rel K ρ φ π' (stB.withTempT (.borrow stA.nextLoan w) none) s₁ ∧ Strict.SStruct K.dm s₁

/-- **A typed borrow's content is no type value or `⋆` at `err`** (lead136; MIXED; unproved: OPEN.md row 280): at a
TYPED run of the borrow of `p` (`evalCore` of `.borrow p`, which passed D66's test `isBorrowable`: the place's type is
in `Type₀`) from related states, a content the reference finds at `p` that is good to read (`ReadGood`: what
[Repack]'s model half gives) is a MEMBER of its type (what the strict `borrowPlace` asks). The two differ at one
corner only: `ReadGood`'s second disjunct, a type value or `⋆` at a type meaning `err` (`Type₁` as a value, its type
`Type₂`; a proof at a proposition whose meaning is `err`). Argued: the checker types the place in `Type₀` (D66: never
a proposition, `Prop`, a universe); its content means the reference's (the relation); a type value's or `⋆`'s
checker type is a universe or a proposition, never in `Type₀`. Not tested. Its checker half: D66 passed, which
`BorrowInvD` drops (its type part is the read's `placeTyPart`); so it takes the borrow's whole run. -/
def BorrowZeroG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st st' : MState) (s : SState) (p : Place)
    (m bh : Nat) (hint given : Option Value) (v : Value) (T? : Option Value),
    ModeR st → Pre K ρ st → Rel K ρ φ π st s → Strict.SGood K.dm K.Γ φ s →
    Runs (Ochr.evalCore (m + 1) true (.borrow p) hint given) st bh (v, T?) st' →
    ∀ x s', contentOf K φ p s = some (x, s') → ReadGood K.dm.read x.2.1.m x.1 → x.1 ∈ₛ[K.dm.read] x.2.1.m

/-- **The reference's state right after its own access of `p` and the lend or the write there** (lead145; the premise of
`OpenStepG`, `OPEN.md` row 164): the result of `borrowPlace` of `p` (its access, path and content, then the lend) or of
`assignAt` at `p` (its access, then the write), from some state. What it gives the open: no live label lent at a prefix
of `p` (argued: the access ended each label its path reaches; the lend or the write puts one at `p` only). -/
def AccessedAt (K : RunCtx) (φ : Future) (p : Place) (s : SState) : Prop :=
  (∃ (s₀ : SState) (r : Res), borrowPlace K φ p s₀ = some (r, s)) ∨
    ∃ (s₀ : SState) (w : Sem) (L : Option Nat) (x : Res), assignAt K φ p w L s₀ = some (x, s)

/-- **D112's open, one step for its three callers** (mixed; STATED; rows I01 to I03 for its checker half
`openWriteFoldG` (PROVED), BO01 to BO03 for the rest): from related states, `openWrite` of `p` against the reference's
`invalidate` of `p` (each place the table's `invalidated` gives accessed, path and content, and moved where it exists):
the strict ends of those accesses pass (`InvalidateOk`: concluded in a typed run, an entry condition in an untyped one)
and the states after are related, under an extension. What the reference does and the checker does not: it accesses
every invalidated place, path and content, where the checker accesses only a leaf's content; so the fact leans on (not
in its hypotheses): no live loan on the path of an invalidated place (the caller's access of `p` ended those on its
prefix's path, and the caller's write or lend put none there; row O01), and a proof field's content holding no loan and
no mark (row BO02); with the table's `invalidated` being the decision's answer (`DecTab.invalidated`) and `openWrite`
being the loop over it (`openWriteFoldG`, PROVED). RESTATED (lead145, 19 December; `OPEN.md` row 164, lead144's attack:
FALSE from a related state where a live borrow is lent at a prefix of `p`, `w` lent whole by `r = &w` and the open of
`w.0`: the reference's `invalidate` accesses the invalidated `w.1`'s path and ends `r`'s label, the checker's `openWrite`
skips `w.1`, its content behind the loan): the fact takes the premise that the reference's state is the one its OWN
access of `p` and the write or lend at `p` left (`AccessedAt`), which each caller holds verbatim (the borrow: `hbor`,
`borrowPlace`'s run; the write: `hat`, `assignAt`'s run); what it gives is that no live label is lent at a prefix of `p`
(the access ended every label on `p`'s path; the write or the lend puts a label at `p` itself only), so the related
checker state has no loan there either (`Rel`). -/
def OpenStepG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st st' : MState) (s : SState) (p : Place) (n b : Nat),
    ModeR st → 0 < st.env.size → Pre K ρ st → Rel K ρ φ π st s → Strict.SStruct K.dm s → DecTab K.D st' →
    AccessedAt K φ p s →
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
invalidated (`invalidated`) or is a tree, typed by its content (`readTy`'s by-content case); and that the data model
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

theorem borrowPlace_withΔ (Δ : Nat → TyS) (p : Place) : borrowPlace { K with Δ := Δ } φ p = borrowPlace K φ p := rfl
theorem invalidate_withΔ (Δ : Nat → TyS) (p : Place) : invalidate { K with Δ := Δ } φ p = invalidate K φ p := rfl
theorem invalidateOk_withΔ (Δ : Nat → TyS) (p : Place) (s : SState) :
    InvalidateOk { K with Δ := Δ } φ p s = InvalidateOk K φ p s := rfl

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
    (hLO : LentOkG) (hQO : QuietOpenWriteG) (hK : ∀ n, (K.C.global n).2.label = none)
    -- lead136: [Repack] "borrowed whole" in the model, as the read takes it, and D66's `err` corner
    (hRC : RepackC) (hRS : RepackSoundM) (hSR : SealedReadG) (hBZ : BorrowZeroG)
    {ρ : Assignment} {m : Nat} {p : Place} (hdir : p.Direct) (hih : IH K φ (m + 1)) :
    CoreSimKT K ρ φ (m + 1) (.borrow p)
      (fun st => 0 < st.env.size ∧ K.D.flags (DecideScope.topReadings st) (.place p) = (false, false)) := by
  intro st st' typed hint v T? s π hue hP hty hm _ _ _ _ hp _ hr hS _ _ _ _ _ hec _ hfl hok hD _ _ bh h
  have hDst : DecTab K.D st := DecTab.back hD (Machine.grows_evalCore _ _ _ _ st bh _ st' h)
  obtain ⟨n, T, st₁, stA, stB, stO, pos, w, E, b₁, b₂, b₃, rfl, hT, hacc, hpos₁, hposA, hfol, hnb, hnbr, hhole, hlm, hhb, hE,
    hkB, htyB, hKP, hopen, rfl, rfl, hkO, hKO, hgA, -⟩ := hBI K.D K.Γ m typed p hint st st' bh v T? hdir hm hp.inv hp.labels h
  have hflP : K.D.flags (scopeOf s) (.place p) = (false, false) := by rw [scopeOf_rel hr]; exact hP.2
  obtain ⟨hTs, ρ₁, Δ₁, π₁, he₁, hK₁, hty₁, hg₁, hp₁, hr₁, hb₁, hag₁, -, hTP⟩ :=
    hPT K ρ φ π st st₁ s p (n + 1) b₁ typed st.wantHere T (fun m' hm' => hih m' (Nat.lt_succ_of_lt hm')) hflP hm hP.1 hp hr
      hS hT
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
  obtain ⟨hAok, ρ₂, Δ₂, π₂, he₂, hK₂, hty₂, hp₂, hr₂, hg₂, hTA⟩ :=
    hA { K with Δ := Δ₁ } ρ₁ φ π₁ st₁ stA s p pos n b₂ (fun m' hm' Δ' ρ' => hih m' (by omega) Δ' ρ')
      (hm.of_modeEq hK₁.mode) (by rw [hK₁.size]; exact hP.1) hp₁ hr₁ hS hres hokA hDA hacc
  have hguard : SM.guarded (ContentOk K φ p) (borrowPlace K φ p) s = borrowPlace K φ p s :=
    SM.guarded_of (by unfold ContentOk; rw [hres]; exact hAok)
  have hsA : 0 < stA.env.size := by rw [hK₂.size, hK₁.size]; exact hP.1
  obtain ⟨πL, r, s₁, hbor, hπL, hmeanL, hlabL, hpL, hrL, hstruct⟩ :=
    hBL { K with Δ := Δ₂ } ρ₂ φ π₂ stA stB s p pos w E hsA hres hS hAok hp₂ hr₂ hposA hfol hnb hnbr hhole hlm hhb hE hkB
      (fun e => by
        obtain ⟨r, s₁, hs, -⟩ := hokU (by rw [← hty, ← hty₁, ← hty₂]; exact e)
        show (SM.strictS K.dm.read (borrowPlace K φ p) s).isSome
        rw [← strictS_congr hguard, hs]; rfl)
      -- lead136: typed, [Repack] "borrowed whole" passed: the content is good to read (`RepackSoundM` at the access),
      -- and a member (`BorrowZeroG`)
      (fun e x s' hx => by
        have e₁ : st₁.typing = true := by rw [← hty₂]; exact e
        have ht : typed = true := by rw [← hty, ← hty₁]; exact e₁
        subst ht
        obtain ⟨T', -, hold⟩ := hRC (n + 1) st.wantHere p st st₁ b₁ T hm hT
        have haw : AccessWhole p st₁ w := ⟨n, b₂, stA, pos, hacc, hpos₁, hfol, hnb, dataHole_false_of_hasHole hhole⟩
        have hco : ContentOk { K with Δ := Δ₁ } φ p s := by unfold ContentOk; rw [hres]; exact hAok
        exact hBZ K ρ φ π st st' s p (n + 1) bh hint _ _ _ hm hp hr hS h x s' hx
          (hRS { K with Δ := Δ₁ } ρ₁ φ π₁ st₁ s p (n + 1) T' w (hm.of_modeEq hK₁.mode) (by rw [hK₁.size]; exact hP.1)
            hp₁ hr₁ hS e₁ hco hflP hold haw x s' hx
            (hSR { K with Δ := Δ₁ } ρ₁ φ π₁ st₁ s p w (hm.of_modeEq hK₁.mode) hp₁ hr₁ e₁ haw x s' hx)))
  rw [borrowPlace_withΔ] at hbor
  -- the open
  have hkP : Kern (stB.withTempT (.borrow stA.nextLoan w) none) (stB.withTempT (.borrow stA.nextLoan w) (T.map .tRef)) :=
    kern_withTempT_none _ _ _
  have hDO : DecTab K.D stO := DecTab.of_kern hkO (DecTab.back hD (Machine.tablesGrow_of_eq rfl rfl rfl rfl rfl))
  have hstrS : SM.strictS K.dm.read (SM.guarded (ContentOk K φ p) (borrowPlace K φ p)) s = some (r, s₁) := by
    rw [strictS_congr hguard]; exact hbor
  have hIOu : (stB.withTempT (.borrow stA.nextLoan w) (T.map .tRef)).typing = false →
      InvalidateOk { K with Δ := Δ₂ } φ p s₁ := fun e => by
    obtain ⟨r', s₁', hs, hio, -⟩ := hokU (by rw [← hty, ← hty₁, ← hty₂, ← htyB]; exact e)
    rw [hstrS] at hs; cases hs; exact hio
  have hKPs : Kept st (stB.withTempT (.borrow stA.nextLoan w) (T.map .tRef)) := (hK₁.trans hK₂).trans hKP
  obtain ⟨hIO, ρ₄, Δ₄, π₄, he₄, hK₄, hty₄, hg₄, hp₄, hr₄⟩ :=
    hOS { K with Δ := Δ₂ } ρ₂ φ πL (stB.withTempT (.borrow stA.nextLoan w) (T.map .tRef)) stO s₁ p n b₃
      (hm.of_modeEq hKPs.mode) (by rw [hKPs.size]; exact hP.1)
      (Pre.of_kern hkP hpL) (Rel.of_kern hkP hrL) hstruct hDO (.inl ⟨s, r, strictS_inv hbor⟩) hIOu hopen
  rw [invalidateOk_withΔ] at hIO
  rw [invalidate_withΔ] at hr₄
  have hlent : lentOk K φ p (invalidate K φ p s₁) := hLO K ρ φ π st s s₁ p r hS hp hr hDst hbor hIO
  -- the extension
  have heL : Ext { K with Δ := Δ₂ } ρ₂ π₂ stA (stB.withTempT (.borrow stA.nextLoan w) (T.map .tRef)) ρ₂ Δ₂ πL :=
    ⟨by show stA.absTy.size ≤ stB.absTy.size; rw [← hkB.absTy]; exact Nat.le_refl _,
     by show stA.nextLoan ≤ stB.nextLoan; rw [← hkB.nextLoan]; exact Nat.le_succ _,
     fun _ _ => ⟨rfl, rfl⟩, hπL⟩
  have heT : Ext K ρ π st stO ρ₄ Δ₄ π₄ := ((he₁.trans he₂).trans heL).trans he₄
  have heT' : Ext K ρ π st st' ρ₄ Δ₄ π₄ := heT.congr rfl rfl hkO.absTy.symm hkO.nextLoan.symm
  -- the value's bounds, for its meaning across the open's extension
  have hszB : 0 < stB.env.size := by
    have := hKP.size; rw [size_withTempT] at this; rw [this, hK₂.size, hK₁.size]; exact hP.1
  obtain ⟨hbσ, hbl, -⟩ := bounds_of_values hpL (mem_values_withTempT hszB (.borrow stA.nextLoan w) none)
  refine ⟨⟨ρ₄, Δ₄, π₄, r, invalidate K φ p s₁, heT', ?_, ?_, ?_, ?_, Pre.of_kern hkO.symm hp₄,
    Rel.of_kern hkO.symm hr₄, ?_⟩, ?_, ?_⟩
  · rw [hx, hstrS]; exact if_pos ⟨hIO, hlent⟩
  · rw [meanV_of_ext (K := { K with Δ := Δ₂ }) he₄ hK (fun σ h => hbσ σ h) (fun l h => hbl l h) r.2]; exact hmeanL
  · intro T' hT' hown
    cases T with
    | none => cases hT'
    | some T₀ =>
      cases hT'
      obtain ⟨s'', hrp⟩ := readPlace_of_strictBorrow hbor
      have h₁ := hag₁ T₀ rfl true _ _ hrp
        (hown.elim Or.inl fun e => Or.inr (Or.inr ⟨n, b₂, stA, pos, w, hacc, hposA, hfol, e⟩))
      have heA : Ext { K with Δ := Δ₁ } ρ₁ π₁ st₁ stO ρ₄ Δ₄ π₄ := (he₂.trans heL).trans he₄
      exact strAgree_tRef (strAgree_of_m (strAgree_congrA (K := { K with Δ := Δ₁ }) (n := st₁.absTy.size)
        (fun T e => by cases e; exact hb₁ T₀ rfl) heA.agree h₁) rfl)
  · rw [hlabL]; show some (πL stA.nextLoan) = some (π₄ stA.nextLoan)
    rw [he₄.ren stA.nextLoan (by show stA.nextLoan < stB.nextLoan; rw [← hkB.nextLoan]; exact Nat.lt_succ_self _)]
  · refine ⟨goal_kept hp heT' ?_,
      ?_⟩
    rotate_left
    · -- the twelfth change: the type part's clause, the access's (per-fact), the lend (a binding written, the label
      -- counter bumped: no temporary moves, (α) across the label's renaming), the borrow pushed, the open (a quiet
      -- operation, `KeptOrEnded`), the value popped (the profile kept: the third fact)
      have hRL : Machine.RefsLF st := refsLF_of_clean hec.clean
      have hRL₁ : Machine.RefsLF st₁ := (Machine.TKeeps.keepsTemps (tkeeps_placeTyPart _ _ _ _) _ _ _ _ hRL hT).2
      have hRLA : Machine.RefsLF stA := (Machine.TKeeps.keepsTemps (fun s₀ F P => Machine.tin_bind
        ((Machine.machineTemps n).accessPath p s₀ F P) fun _ => (Machine.machineTemps n).accessInside p _ s₀ F P)
        _ _ _ _ hRL₁ hacc).2
      have hRLO : Machine.RefsLF (stB.withTempT (.borrow stA.nextLoan w) (T.map .tRef)) :=
        fun q hq => hRLA q (by
          have hq' : q ∈ stB.refs := hq
          rw [← hkB.refs] at hq'; exact hq')
      obtain ⟨f₀, j₀, rfl⟩ := ckVarPos_bind hpos₁
      have hL : TempsMean { K with Δ := Δ₂ } ρ₂ φ π₂ stA (stB.withTempT (.borrow stA.nextLoan w) (T.map .tRef))
          ρ₂ Δ₂ πL :=
        TempsMean.of_same hK heL (fun f i w' hw => by
          refine tempAtM_withTempT ?_
          rw [← tempAtM_of_kern hkB]
          exact (tempAtM_setAtE_bind stA f₀ j₀ E f i).trans hw) (tempBounds_of_pre hp₂)
      exact ((((hTP.trans' hTA).trans' hL).trans'
        (tempsMeanBelow_of_quiet (hQO (n + 1) p) hK he₄ (tempBounds_of_pre (Pre.of_kern hkP hpL)) hRLO hopen)).trans'
        (TempsMean.of_kern (Kern.rfl' _) hkO.symm (TempsMean.refl _ _ _ _ _))).pop
        (profM_le_of_evalCore hRL h)
    exact hkO.goal.trans (hg₄.trans (hkB.goal.symm.trans (hg₂.trans hg₁)))
  · exact hKPs.trans (hK₄.trans hKO)
  · intro T' hT' l c _; cases T <;> cases hT'; exact ⟨_, rfl⟩

/-- **The step for a borrow of a direct place, typed or untyped, at every tail flag, where the table reads the borrow
as no proof and the place as decided data** (lead83), with what the run keeps, the returned value's kind and the reading
handed down (`EvalSimK`'s entry conditions). ASSUMES 7 named facts: `EvalInvDT` (checker; PROVED,
`Machine.evalInvDT`), `BorrowInvD` (checker; its prefix PROVED), `PlaceTypeG`, `AccessG`, `BorrowLendG`, `OpenStepG`
(with `openWriteFoldG`, PROVED, beneath it), `LentOkG` (mixed); and the globals label-free (`FundCtx`); since lead136
(19 December) also [Repack] "borrowed whole" as the place step takes "read whole": `RepackC` (checker), `RepackSoundM`
(mixed), `SealedReadG` (entry), and `BorrowZeroG` (mixed: D66's `err` corner). It uses no induction hypothesis (a
borrow has no sub-run). -/
theorem stepBorrow_direct (hET : EvalInvDT) (hBI : BorrowInvD) (hPT : PlaceTypeG) (hA : AccessG) (hBL : BorrowLendG)
    (hOS : OpenStepG) (hLO : LentOkG) (hK : ∀ n, (K.C.global n).2.label = none)
    (hRC : RepackC) (hRS : RepackSoundM) (hSR : SealedReadG) (hBZ : BorrowZeroG) :
    ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (p : Place), p.Direct →
      EvalSimK { K with Δ := Δ } ρ φ n (.borrow p)
        (fun st => 0 < st.env.size ∧ K.D.flags (DecideScope.topReadings st) (.place p) = (false, false) ∧
          K.D.declOf (DecideScope.topReadings st) (.borrow p) ≠ .any ∧
          (K.D.declOf (DecideScope.topReadings st) (.borrow p)).isProof = false) := by
  intro n hih Δ ρ p hdir
  by_cases hn : n < 3
  · intro st st' typed hint v T? s π hue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ given _ bh h
    exact absurd h (Machine.evalLow n typed _ hint st st' bh _ hn (fun w e => by cases e))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 2 := ⟨n - 3, by omega⟩
  exact eval_of_coreKT (K := { K with Δ := Δ }) hET
    (fun a b hk ha => ⟨by rw [← ColumnC.size_of_erase hk.env]; exact ha.1,
      by rw [← ColumnC.topReadings_kern hk]; exact ha.2.1, by rw [← ColumnC.topReadings_kern hk]; exact ha.2.2⟩)
    (fun w e => by cases e) (fun f as h e => by cases e) (fun st hst => hst.2.2)
    (fun st st' typed hint v T? s π hue hP => borrow_coreT (K := { K with Δ := Δ }) hBI hPT hA hBL hOS hLO quietOpenWriteG hK hRC hRS hSR hBZ
      hdir
      (fun m' hm' => hih m' (by omega)) st st' typed hint v T? s π hue ⟨hP.1, hP.2.1⟩)

end

end Ochr.Meaning.Steps.Form.Master
