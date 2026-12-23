import Ochr.Meaning.Steps.MasterSeq
import Ochr.Meaning.Steps.Machine.Temps.Quiet.Discharge
import Ochr.Meaning.Steps.HintSites

/-!
# The master induction's UNTYPED `;` and `let`, in general, at every tail flag (lead25, lead26, 2026-11-22; docs/31 D176, D180)

An untyped run (a callee's body at a call, `runBody`; a type's computation) of `u; w` or `let x = u; w`. The checker's
untyped `evalCore` runs the first term with no hint, as the typed one does, and since main's D124 (merged by
machine9) hands the tail the hint in tail position only, as the reference does (`tailHint`, D156). The inversions
`SeqInvDU`, `LetInvDUn`, `LetCallInvU` were restated at the merge to run the tail at `if st.curTail then hint else none`,
so D124's facts at these sites (`HintSites.UntypedSeqTailNoHint`, `UntypedLetTailNoHint`, proved) are carried by the
inversions and no step uses them. In tail position the tail runs at the hint on both sides after the first sub-run's
extension of the assignment, and is moved back by `runT_congrA` with `hintM_congrA` (the hint's meaning is kept, since
`EvalAt` assumes its unknowns below the counter, `HintBelow`, D179).

* `seqInvDU` (a fact about the checker alone, PROVED here: `seqInvD`'s proof at an untyped run);
* `seq_coreU` / `stepSeq_untyped`, at every tail flag: ASSUMES the typed step's three (`SeqTailDecl`, `DropValueG`,
  `ValsCongrA`) and `FundCtx`;
* `letInvDUn` (PROVED: `letInvD`'s proof at an untyped run, the right-hand side not a call);
* `letIn_coreU` / `stepLetIn_untyped`, at every tail flag, the right-hand side not a call: ASSUMES the typed step's
  four (`DeclOfScopeG`, `LetPushG`, `LetDropG`, `ValsCongrA`) and `FundCtx`;
* `stepSeq_unerased`, `stepLetIn_unerased`: typed or untyped, the same facts;
* a call's right-hand side may have its type deferred (`lazyTy`, D82): its inversion `LetCallInvU` (checker) is PROVED
  (`letCallInvU`, restated at D183 to say the record the binding reads is the one the call's run ends with);
  `LetLazyPushG` as lead25 stated it was FALSE (D180), restated with the link `paramTy … = ru.2`, which the call's own
  `EvalAt` now concludes (`OutL`'s `LaterOk`, the lead's ruling, D183); `letCall_coreU` / `stepLetIn_untypedCall`
  PROVED from them (5 facts); `stepLetIn_unerasedAll`: every `let`, typed or untyped (5 facts).
* main's D159 (merged by lead72, docs/31 D382): the unchecked `let` tests its value's ROOT against the binding's reading
  (`readingAgrees` at `typed = false`, `Machine.fitsWhy`); `LetInvDUn` and `LetCallInvU` expose the test's run, and
  `runs_readingAgrees_root` / `rootFit_of_root` (PROVED) turn it into `RootFit` (handoff 71's `BindFitsRootG`, now a
  theorem about the checker). Nothing consumes it yet (the deep fit's derivation will).
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.DecideScope Ochr.Meaning.Steps.Slice
open Ochr.Meaning.Steps.Form

/-- D124 (main, merged by machine9): the untyped run's tail hint, `if typed || !tail then none else hint` at an
untyped run, is the hint in tail position and none out of it. -/
theorem untypedTailHint_eq (c : Bool) (hint : Option Value) :
    (if (false || !c) = true then none else hint) = (if c = true then hint else none) := by
  cases c <;> rfl

/-- **`evalCore` of an UNTYPED `u; w`, the discard exposed**: as `SeqInvD`, the tail run at the hint. -/
def SeqInvDU : Prop :=
  ∀ (n : Nat) (u w : Term) (hint : Option Value) {given : Option Value} (st st' : MState) (bh : Nat) (v : Value)
    (T? : Option Value) (D : Decisions),
    DecTab D st' →
    Runs (Ochr.evalCore (n + 1) false (.seq u w) hint given) st bh (v, T?) st' →
    ∃ (st₁ s₄ stW : MState) (v₀ : Value) (T₀ : Option Value) (bh₁ bh₃ bh₂ : Nat),
      Runs (Ochr.eval n false u none) st bh₁ (v₀, T₀) st₁ ∧ DecTab D st₁ ∧
      Runs (Ochr.dropValue n v₀ T₀) st₁ bh₃ () s₄ ∧ DecTab D s₄ ∧
      Form.Kern s₄ stW ∧ Form.ModeEq s₄ stW ∧ stW.tailDecl = st.curDecl ∧ stW.tailNext = st.curTail ∧
      Runs (Ochr.eval n false w (if st.curTail then hint else none)) stW bh₂ (v, T?) st'

/-- **`SeqInvDU`, PROVED** (`seqInvD`'s proof). -/
theorem seqInvDU : SeqInvDU := by
  intro n u w hint given st st' bh v T? D hD h
  unfold Ochr.evalCore at h
  obtain ⟨b₁, h⟩ := Runs.tick_bind h
  obtain ⟨want, s₁, b₂, hw, h⟩ := Runs.bind_inv (runs_get_bind.mp h)
  obtain ⟨hw1, hw2⟩ := runs_wanted_inv hw
  subst hw1 hw2
  simp only [Term.placeOperand?] at h
  rw [runs_get_bind] at h
  obtain ⟨⟨v₀, T₀⟩, s₃, b₃, hu, h₁⟩ := Runs.bind_inv h
  clear h
  obtain ⟨_, s₄, b₄, hdv, h₂⟩ := Runs.bind_inv h₁
  clear h₁
  unfold demand at h₂
  peel h₂
  -- D124: the tail's hint is the sequence's only in tail position
  rw [untypedTailHint_eq] at h₂
  simp only at hdv
  have hD₄ : DecTab D s₄ := DecTab.back hD ((TablesGrow.of_fields (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)).trans
    (Runs.grows (grows_eval _ _ _ _) h₂))
  refine ⟨s₃, s₄, { s₄ with tailDecl := s₁.curDecl, tailNext := s₁.curTail, wantTy := s₁.wantHere }, v₀, T₀, _, _, b₄,
    hu, ?_, hdv, hD₄,
    ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩, ⟨rfl, rfl, rfl, rfl⟩, rfl, rfl, h₂⟩
  exact DecTab.back hD₄ (Runs.grows (grows_dropValue _ _ _) hdv)

/-- **Main's D159 root test, as a proposition about a value at a reading** (`BindFitsRootG` of handoff 71, its clauses
word for word: `Machine.fitsWhy`): the value's root fits the binding's declared reading (`fitsWhy d v = none`: through a
mark; nothing at `any` or `conflict`; (F1) the token only at a reading of a proof; (F2) at a reading of a proof the
token, an unknown, or a sealed program (main's D162 deleted D159's exemption of a global function at a reading of a proof
function: a recursive lemma's own-name slot holds the token now); (F3) at `ind n` `⊥`, an
unknown, a sealed program, a loan or a constructor value of `n`; (F4) at `alt ds` the same with `()` where `Unit` is
among `ds` and a constructor value of an inductive among `ds`), or the one failure the checker does not report: (F3)'s,
at an inductive not declared in the state (`fitsReport`). -/
def RootFit (s : MState) (d : DeclInfo) (v : Value) : Prop :=
  Ochr.fitsWhy d v = none ∨
    ∃ (r nm : String), Ochr.fitsWhy d v = some (r, some nm) ∧ s.inds.any (·.name == nm) = false

/-- `fitsWhy` tests nothing at an unknown reading or a conflict, through any marks (by the value's size, `k` a bound). -/
theorem fitsWhy_any_conflict {d : DeclInfo} (hd : d = .any ∨ d = .conflict) :
    ∀ (k : Nat) (v : Value), sizeOf v < k → Ochr.fitsWhy d v = none
  | 0, _, h => absurd h (Nat.not_lt_zero _)
  | k + 1, v, h => by
    unfold Ochr.fitsWhy
    split
    · exact fitsWhy_any_conflict hd k _ (by simp at h; omega)
    · rcases hd with rfl | rfl <;> simp

/-- **`BindFitsRootG` PROVED, a fact about the checker** (main's D159, merged by lead72): where an untyped run's
binding test (`readingAgrees` at `typed = false`: the unchecked `let`'s and the parameters of a body run in place)
succeeds, the value's root fits the reading (`RootFit`), in the state the test ran in (the test keeps the state). -/
theorem runs_readingAgrees_root {n : Nat} {h : Hint} {T? : Option Value} {d : DeclInfo} {v : Value}
    {s s' : MState} {b : Nat} (hr : Runs (Ochr.readingAgrees n false h T? d v) s b () s') : RootFit s d v := by
  have hk := runs_keep (keep_readingAgrees _ _ _ _ _ _) hr
  subst hk
  cases n with
  | zero => unfold Ochr.readingAgrees at hr; dsimp only at hr; exact (runs_exhausted_iff.mp hr).elim
  | succ n =>
    unfold Ochr.readingAgrees at hr
    simp only [Bool.false_eq_true, if_false] at hr
    by_cases hdc : d = .any ∨ d = .conflict
    · exact .inl (fitsWhy_any_conflict hdc _ v (Nat.lt_succ_self _))
    · rw [if_neg (by rcases d <;> simp_all)] at hr
      cases hf : Ochr.fitsWhy d v with
      | none => exact .inl hf
      | some r =>
        rw [hf] at hr
        obtain ⟨r1, r2⟩ := r
        unfold Ochr.fitsReport at hr
        cases r2 with
        | none => simp only at hr; exact (runs_err_false hr).elim
        | some nm =>
          simp only at hr
          rw [runs_get_bind] at hr
          split at hr
          · exact (runs_err_false hr).elim
          · rename_i hc
            exact .inr ⟨r1, nm, hf, by simpa using hc⟩

/-- The root test as the unchecked `let`'s inversions expose it (`LetInvDUn`, `LetCallInvU`: a run of the test at a state
with the right-hand side's end state's kernel) gives `RootFit` at that end state. -/
theorem rootFit_of_root {st₁ : MState} {n : Nat} {h : Hint} {T₀ : Option Value} {du : DeclInfo} {v₀ : Value}
    (hr : ∃ (s : MState) (b : Nat), Kern st₁ s ∧ Runs (Ochr.readingAgrees n false h T₀ du v₀) s b () s) :
    RootFit st₁ du v₀ := by
  obtain ⟨s, b, hk, hr⟩ := hr
  have := runs_readingAgrees_root hr
  unfold RootFit at *
  rw [hk.inds]
  exact this

/-- **`evalCore` of an UNTYPED `let` whose right-hand side is not a call**: as `LetInvD`, `u` run untyped with no
hint, the tail at the hint. (A call's right-hand side may have its type deferred, `lazyTy`: `LetCallInvU`.) -/
def LetInvDUn : Prop :=
  ∀ (n : Nat) (h : Hint) (u w : Term) (hint : Option Value) {given : Option Value} (st st' : MState) (bh : Nat)
    (v : Value) (T? : Option Value) (D : Decisions),
    (∀ f as hd, u ≠ .call f as hd) →
    st.tailNext = false → st.tailDecl = none → DecTab D st' →
    Runs (Ochr.evalCore (n + 1) false (.letIn h u w) hint given) st bh (v, T?) st' →
    ∃ (du : DeclInfo) (st₀ st₁ stB st₂ st₃ : MState) (v₀ r : Value) (T₀ : Option Value) (p : Bool)
      (bh₁ bh₂ bh₃ : Nat),
      Kern st st₀ ∧ Form.ModeEq st st₀ ∧ st₀.tailNext = false ∧ st₀.tailDecl = none ∧ stB.tailDecl = st.curDecl ∧
      Runs (Ochr.eval n false u none) st₀ bh₁ (v₀, T₀) st₁ ∧
      D.declOf (DecideScope.topReadings st) u = du ∧
      Kern { st₁ with env := Env.pushBindE st₁.env h T₀ v₀ p du } stB ∧ Form.ModeEq st₁ stB ∧
      stB.tailNext = st.curTail ∧
      Runs (Ochr.eval n false w (if st.curTail then hint else none)) stB bh₂ (r, T?) st₂ ∧
      Runs (Ochr.dropTopBind n) (st₂.withTempT r T?) bh₃ () st₃ ∧
      Kern st₃ (st'.withTempT v T?) ∧ Form.ModeEq st₃ st' ∧
      DecTab D st₁ ∧ DecTab D st₂ ∧ st₀.wantTy = true ∧ st₀.deferCallTy = st.deferCallTy ∧ T₀.isSome = true ∧
      -- main's D159: the root test at the binding passed (`readingAgrees` at an untyped run: `fitsWhy`)
      (∃ (s : MState) (b : Nat), Kern st₁ s ∧ Runs (Ochr.readingAgrees n false h T₀ du v₀) s b () s)

/-- A term that is not a call does not match `.call`. -/
theorem isCall_false {u : Term} (hnc : ∀ f as hd, u ≠ .call f as hd) :
    (match u with | .call _ _ _ => true | _ => false) = false := by
  cases u with
  | call f as hd => exact absurd rfl (hnc f as hd)
  | _ => rfl

set_option maxHeartbeats 4000000 in
/-- **`LetInvDUn`, PROVED** (`letInvD`'s proof; the right-hand side not a call, so no type is deferred). -/
theorem letInvDUn : LetInvDUn := by
  intro n x u w hint given st st' bh v T? D hnc htn htd hD h
  have hDst : DecTab D st := DecTab.back hD (Runs.grows (grows_evalCore _ _ _ _) h)
  unfold Ochr.evalCore at h
  obtain ⟨b₁, h⟩ := Runs.tick_bind h
  obtain ⟨want, s₁, b₂, hw, h⟩ := Runs.bind_inv (runs_get_bind.mp h)
  obtain ⟨hw1, hw2⟩ := runs_wanted_inv hw
  subst hw1 hw2
  simp only [Term.placeOperand?] at h
  rw [runs_get_bind] at h
  obtain ⟨du, s₂, b₃, hdu, h₁⟩ := Runs.bind_inv h
  clear h
  have hs2 := runs_keep (keep_withLive _ ((decideKeep n).2.2.2.2.2.2.2.2.1 _ _ _ _)) hdu
  subst hs2
  have hncall := isCall_false hnc
  unfold demand at h₁
  rw [runs_modify_bind] at h₁
  simp only [Bool.not_false, Bool.true_and] at h₁
  -- D132: the right-hand side is not an untyped call, so the pre-pass is not asked (`erasedU := false`)
  rw [if_pos (by simp [hncall])] at h₁
  peel h₁
  rw [if_neg (by simp [hncall])] at h₁
  peel h₁
  obtain ⟨⟨v₀, T₀⟩, s₃, b₄, hu, h₂⟩ := Runs.bind_inv h₁
  clear h₁
  peel h₂
  obtain ⟨du', s₄, b₅, hrd, h₃⟩ := Runs.bind_inv h₂
  clear h₂
  obtain ⟨rfl, rfl⟩ := runs_refineDecl_inv hrd
  obtain ⟨fl, s₅, b₆, hgf, h₄⟩ := Runs.bind_inv h₃
  clear h₃
  obtain ⟨rfl, rfl⟩ := runs_getFlags_inv hgf
  -- D158: the `let` binds at a type (the right-hand side is not a call, so nothing is deferred)
  obtain ⟨hdoor, h₄⟩ := runs_door_inv h₄
  have hT₀s : T₀.isSome = true := by
    cases T₀ with
    | none => exact (hdoor (by simp)).elim
    | some _ => rfl
  -- main's D159: the root test (`readingAgrees` at an untyped run), a test that keeps the state
  obtain ⟨_, s₆', b₆', hra, h₄⟩ := Runs.bind_inv h₄
  have hra_eq := runs_keep (keep_readingAgrees _ _ _ _ _ _) hra
  subst hra_eq
  have hraK : ∃ (s : MState) (b : Nat), Kern s₃ s ∧ Runs (Ochr.readingAgrees n false x T₀ du' v₀) s b () s := by
    refine ⟨_, _, ?_, hra⟩; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  obtain ⟨_, s₆, b₇, hpb, h₅⟩ := Runs.bind_inv h₄
  clear h₄
  have hs6 := runs_pushBind_inv hpb
  subst hs6
  simp only [Bool.false_eq_true, if_false, Bool.false_and] at h₅
  rw [if_pos (by simp [BEq.beq, DeclInfo.beq_refl])] at h₅
  peel h₅
  try simp only [if_true, ite_true, Bool.false_eq_true, if_false] at h₅
  -- D124: the tail's hint is the `let`'s only in tail position
  rw [untypedTailHint_eq] at h₅
  obtain ⟨⟨r, R⟩, s₇, b₈, hw', h₆⟩ := Runs.bind_inv h₅
  clear h₅
  obtain ⟨fl, s₈, b₉, hgf, h₇⟩ := Runs.bind_inv h₆
  clear h₆
  obtain ⟨rfl, rfl⟩ := runs_getFlags_inv hgf
  obtain ⟨_, s₉, b₁₀, hpt, h₈⟩ := Runs.bind_inv h₇
  clear h₇
  have hs9 := runs_pushTemp_inv hpt
  subst hs9
  obtain ⟨⟨⟩, s₁₀, b₁₁, hdr, h₉⟩ := Runs.bind_inv h₈
  clear h₈
  unfold setFlags at h₉
  rw [runs_modify_bind] at h₉
  obtain ⟨pv, s₁₁, b₁₂, hpop, h₁₀⟩ := Runs.bind_inv h₉
  clear h₉
  obtain ⟨hvt, rfl⟩ := runs_pure_inv h₁₀
  simp only [Prod.mk.injEq] at hvt
  obtain ⟨rfl, rfl⟩ := hvt
  obtain ⟨hback, rfl⟩ := runs_popTemp_inv hpop
  have hg₂ := (TablesGrow.withTempT _ _ _).trans (Runs.grows (grows_dropTopBind _) hdr)
  have hk3 := kern_popTemp_withTempT _ _ T? hback
  refine ⟨du', { s₂ with wantTy := true }, s₃,
    { s₃ with env := Env.pushBindE s₃.env x T₀ v₀ (s₃.lastProof || du'.isProof) du', callTyLater := none, tailDecl := s₂.curDecl, wantTy := s₂.wantHere, tailNext := s₂.curTail },
    s₈, s₁₀, v₀, r, T₀, s₃.lastProof || du'.isProof, b₃, b₇, b₁₀, ?_, ?_, htn, htd, rfl, hu, ?_, ?_, ?_, rfl, hw',
    hdr, ?_, ?_, ?_, ?_, rfl, rfl, hT₀s, hraK⟩
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact decTab_declOf_at hDst hdu
  · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact Kern.trans (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hk3
  · exact ⟨rfl, rfl, rfl, rfl⟩
  · exact DecTab.back hD (TablesGrow.trans (TablesGrow.of_fields (by rfl) (by rfl) (by rfl) (by rfl) (by rfl))
      ((Runs.grows (grows_eval _ _ _ _) hw').trans (hg₂.trans
        (TablesGrow.of_fields (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)))))
  · exact DecTab.back hD (hg₂.trans (TablesGrow.of_fields (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)))

/-- **An untyped deferred call that returns no type records a Π written as one** (checker, NEW, lead28, docs/31 D188,
D190; UNREAD): the gap under `LetCallInvU` (machine11's (a) and (b) together). From a state meeting the invariant, an
untyped run of a call with its type wanted and the deferral flag set (how an untyped `let` of a call starts it) that
returns no type ends with a record `(P, ws)`, `P` a Π-type written as one. (Restated at main's D130 by machine12: the
premise "the record clear" is gone; `evalAt` clears the record when the evaluation starts.) (a) `callFn` sets the record
on every path that returns no type (machine11, read TRUE); (b) the record is `funType fv fT` for the head's value and
the type its wanted run returned: a function value's by (K) at a stored type and by the deferred type's evaluation
otherwise (`EvalAt`'s kind conjunct, R3, D412), a global's own by (K)'s part on globals, a closure's own `.tPi`; a neutral head (an unknown, a
sealed program) at a type not written as a Π is the one case (K) does not reach, which the typed check never calls
(`callType`) and no accepted program's run records (`lake exe sweep`: 70,742 states with a record, every one a Π). -/
def LaterPiG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (n : Nat) (f : Term) (as : List Term) (hd : Bool) (st₀ st₁ : MState) (bh : Nat)
    (v : Value),
    Pre K ρ st₀ → st₀.wantTy = true → st₀.deferCallTy = true →
    Runs (Ochr.eval n false (.call f as hd) none) st₀ bh (v, none) st₁ →
    ∃ caps hs ds cod rd ws, st₁.callTyLater = some (.tPi caps (.pi hs ds cod) rd, ws)

/-- The top frame's last binding with its type deferred, as the checker's untyped `let` records a call's type
(`lazyTy := (P, ws, |ds|)`, D82); `none` leaves the environment. -/
def _root_.Ochr.Env.setLazyTop (E : Env) : Option (Value × List Value × Nat) → Env
  | none => E
  | some z => E.modify (E.size - 1) fun fr =>
      { fr with binds := fr.binds.modify (fr.binds.size - 1) fun b => { b with lazyTy := some z } }

/-- A deferred record set on the top binding leaves the temporaries. -/
theorem tempAtM_setLazyTop (s : MState) (E : Env) (lz : Option (Value × List Value × Nat)) (f i : Nat) :
    Form.Master.tempAtM { s with env := E.setLazyTop lz } f i = Form.Master.tempAtM { s with env := E } f i := by
  cases lz with
  | none => rfl
  | some z =>
    unfold Form.Master.tempAtM
    simp only [Env.setLazyTop, Array.getElem?_modify]
    split
    · cases E[f]? <;> rfl
    · rfl

/-- **`evalCore` of an UNTYPED `let` whose right-hand side is a call** (a fact about the checker alone; PROVED,
`letCallInvU`): as `LetInvDUn`, except that, where the pre-pass does not erase the call, `u` runs
with the deferral flag set (`deferCallTy`, outside the kernel) and, where its
type comes back unknown, the new binding takes its type from the pair the call recorded (`lazyTy`, `setLazyTop`):
exactly where the record holds a Π-type (restated, lead26, D183: the record is read only right after the call, from
the state its run ends in, as the checker reads it). Restated at main's D130 and D132 (machine12): the `let` no longer
clears the record before the call (`evalAt` does, when the call's evaluation starts), so "the record clear at the
call's entry" is gone; and a call the pre-pass erases (one returning a type or a proof) is not deferred: it runs with
the flag as the `let` found it, and the binding takes the type the call returned (the second disjunct). -/
def LetCallInvU : Prop :=
  ∀ (n : Nat) (h : Hint) (f : Term) (as : List Term) (hd : Bool) (w : Term) (hint : Option Value) {given : Option Value}
    (st st' : MState) (bh : Nat) (v : Value) (T? : Option Value) (D : Decisions),
    st.tailNext = false → st.tailDecl = none → DecTab D st' →
    Runs (Ochr.evalCore (n + 1) false (.letIn h (.call f as hd) w) hint given) st bh (v, T?) st' →
    ∃ (du : DeclInfo) (st₀ st₁ stB st₂ st₃ : MState) (v₀ r : Value) (T₀ : Option Value) (p : Bool)
      (lz : Option (Value × List Value × Nat)) (bh₁ bh₂ bh₃ : Nat),
      Kern st st₀ ∧ Form.ModeEq st st₀ ∧ st₀.tailNext = false ∧ st₀.tailDecl = none ∧ stB.tailDecl = st.curDecl ∧
      Runs (Ochr.eval n false (.call f as hd) none) st₀ bh₁ (v₀, T₀) st₁ ∧
      D.declOf (DecideScope.topReadings st) (.call f as hd) = du ∧
      ((st₀.deferCallTy = true ∧
        ((lz = none ∧ ∀ caps hs ds cod rd ws, T₀ = none → st₁.callTyLater ≠ some (.tPi caps (.pi hs ds cod) rd, ws)) ∨
          ∃ caps hs ds cod rd ws, T₀ = none ∧ st₁.callTyLater = some (.tPi caps (.pi hs ds cod) rd, ws) ∧
          lz = some (.tPi caps (.pi hs ds cod) rd, ws, ds.length))) ∨
        (st₀.deferCallTy = st.deferCallTy ∧ lz = none ∧ T₀.isSome = true)) ∧
      Kern { st₁ with env := (Env.pushBindE st₁.env h T₀ v₀ p du).setLazyTop lz } stB ∧ Form.ModeEq st₁ stB ∧
      stB.tailNext = st.curTail ∧
      Runs (Ochr.eval n false w (if st.curTail then hint else none)) stB bh₂ (r, T?) st₂ ∧
      Runs (Ochr.dropTopBind n) (st₂.withTempT r T?) bh₃ () st₃ ∧
      Kern st₃ (st'.withTempT v T?) ∧ Form.ModeEq st₃ st' ∧
      DecTab D st₁ ∧ DecTab D st₂ ∧ st₀.wantTy = true ∧
      -- main's D159: the root test at the binding passed (`readingAgrees` at an untyped run: `fitsWhy`)
      (∃ (s : MState) (b : Nat), Kern st₁ s ∧ Runs (Ochr.readingAgrees n false h T₀ du v₀) s b () s)

/-- The record the `let` reads is the call's. -/
theorem later_eq {α : Type} {T : Option Value} {a : Option α} {y : α}
    (h : (if T.isNone = true then a else none) = some y) : a = some y := by
  cases T with
  | none => exact h
  | some _ => simp at h

/-- A deferred type is recorded only where the call's value came back with no type. -/
theorem none_of_later {α : Type} {T : Option Value} {a : Option α} {y : α}
    (h : (if T.isNone = true then a else none) = some y) : T = none := by
  cases T with
  | none => rfl
  | some _ => simp at h

set_option maxHeartbeats 4000000 in
/-- **`LetCallInvU`, PROVED** (lead26; `letInvDUn`'s proof with the deferral: the flag set before the call, the type
recorded where the call's value came back with none and the recorded head is a Π-type, `setLazyTop`). -/
theorem letCallInvU : LetCallInvU := by
  intro n x f as hd w hint given st st' bh v T? D htn htd hD h
  have hDst : DecTab D st := DecTab.back hD (Runs.grows (grows_evalCore _ _ _ _) h)
  unfold Ochr.evalCore at h
  obtain ⟨b₁, h⟩ := Runs.tick_bind h
  obtain ⟨want, s₁, b₂, hw, h⟩ := Runs.bind_inv (runs_get_bind.mp h)
  obtain ⟨hw1, hw2⟩ := runs_wanted_inv hw
  subst hw1 hw2
  simp only [Term.placeOperand?] at h
  rw [runs_get_bind] at h
  obtain ⟨du, s₂, b₃, hdu, h₁⟩ := Runs.bind_inv h
  clear h
  have hs2 := runs_keep (keep_withLive _ ((decideKeep n).2.2.2.2.2.2.2.2.1 _ _ _ _)) hdu
  subst hs2
  unfold demand at h₁
  rw [runs_modify_bind] at h₁
  simp only [Bool.not_false, Bool.true_and] at h₁
  -- D132: whether the pre-pass erases the call (`erasedU`): asked only where the reading is not a conflict, and asking
  -- leaves the state as it was. Not erased (by the conflict or by the pre-pass): the deferred path below, the same in
  -- both; erased: not deferred, no record read, the binding at the type the call returned
  by_cases hcf : du = .conflict
  case' pos =>
    rw [if_pos (by simp [hcf])] at h₁
    peel h₁
  case' neg =>
    rw [if_neg (by clear h₁ hdu; cases du <;> first | exact absurd rfl hcf | simp)] at h₁
    obtain ⟨pf, s', b', hpf, h₁'⟩ := Runs.bind_inv h₁
    have := runs_keep (keep_preFlags _ _) hpf
    subst this
    clear h₁ hpf
    peel h₁'
    generalize (Option.map (fun x => x.fst) pf).getD false = eU at h₁'
    have h₁ := h₁'
    clear h₁'
    cases eU
    case true =>
      -- the pre-pass erases the call: not deferred (`isCall` false), no record read, the binding at the type returned
      rw [if_neg (by simp)] at h₁
      peel h₁
      obtain ⟨⟨v₀, T₀⟩, s₃, b₄, hu, h₂⟩ := Runs.bind_inv h₁
      clear h₁
      rw [runs_get_bind] at h₂
      rw [runs_modify_bind] at h₂
      obtain ⟨du', s₄, b₅, hrd, h₃⟩ := Runs.bind_inv h₂
      clear h₂
      obtain ⟨rfl, rfl⟩ := runs_refineDecl_inv hrd
      obtain ⟨fl, s₅, b₆, hgf, h₄⟩ := Runs.bind_inv h₃
      clear h₃
      obtain ⟨rfl, rfl⟩ := runs_getFlags_inv hgf
      -- D158: not deferred, so the `let` binds at the type the call returned
      obtain ⟨hdoor, h₄⟩ := runs_door_inv h₄
      have hT₀s : T₀.isSome = true := by
        cases T₀ with
        | none => exact (hdoor (by simp)).elim
        | some _ => rfl
      -- main's D159: the root test (`readingAgrees` at an untyped run), a test that keeps the state
      obtain ⟨_, s₆', b₆', hra, h₄⟩ := Runs.bind_inv h₄
      have hra_eq := runs_keep (keep_readingAgrees _ _ _ _ _ _) hra
      subst hra_eq
      have hraK : ∃ (s : MState) (b : Nat), Kern s₃ s ∧ Runs (Ochr.readingAgrees n false x T₀ du' v₀) s b () s := by
        refine ⟨_, _, ?_, hra⟩; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      obtain ⟨_, s₆, b₇, hpb, h₅⟩ := Runs.bind_inv h₄
      clear h₄
      have hs6 := runs_pushBind_inv hpb
      subst hs6
      simp only [Bool.not_true, Bool.and_false, Bool.false_and, Bool.false_eq_true, if_false, ite_false] at h₅
      peel h₅
      rw [if_pos (by simp [BEq.beq, DeclInfo.beq_refl])] at h₅
      peel h₅
      try simp only [if_true, ite_true, Bool.false_eq_true, if_false] at h₅
      rw [untypedTailHint_eq] at h₅
      obtain ⟨⟨r, R⟩, s₇, b₈, hw', h₆⟩ := Runs.bind_inv h₅
      clear h₅
      obtain ⟨fl, s₈, b₉, hgf, h₇⟩ := Runs.bind_inv h₆
      clear h₆
      obtain ⟨rfl, rfl⟩ := runs_getFlags_inv hgf
      obtain ⟨_, s₉, b₁₀, hpt, h₈⟩ := Runs.bind_inv h₇
      clear h₇
      have hs9 := runs_pushTemp_inv hpt
      subst hs9
      obtain ⟨⟨⟩, s₁₀, b₁₁, hdr, h₉⟩ := Runs.bind_inv h₈
      clear h₈
      unfold setFlags at h₉
      rw [runs_modify_bind] at h₉
      obtain ⟨pv, s₁₁, b₁₂, hpop, h₁₀⟩ := Runs.bind_inv h₉
      clear h₉
      obtain ⟨hvt, rfl⟩ := runs_pure_inv h₁₀
      simp only [Prod.mk.injEq] at hvt
      obtain ⟨rfl, rfl⟩ := hvt
      obtain ⟨hback, rfl⟩ := runs_popTemp_inv hpop
      have hg₂ := (TablesGrow.withTempT _ _ _).trans (Runs.grows (grows_dropTopBind _) hdr)
      have hk3 := kern_popTemp_withTempT _ _ T? hback
      refine ⟨du', { s₂ with wantTy := true }, s₃,
        { s₃ with env := (Env.pushBindE s₃.env x T₀ v₀ (s₃.lastProof || du'.isProof) du').setLazyTop none, callTyLater := none, tailDecl := s₂.curDecl, wantTy := s₂.wantHere, tailNext := s₂.curTail },
        s₈, s₁₀, v₀, r, T₀, s₃.lastProof || du'.isProof, none, _, b₇, b₁₀, ?_, ?_, htn, htd, rfl, hu, ?_, (.inr ⟨rfl, rfl, hT₀s⟩), ?_, ?_,
        rfl, hw', hdr, ?_, ?_, ?_, ?_, rfl, hraK⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · exact decTab_declOf_at hDst hdu
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · exact Kern.trans (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hk3
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · exact DecTab.back hD (TablesGrow.trans (TablesGrow.of_fields (by rfl) (by rfl) (by rfl) (by rfl) (by rfl))
          ((Runs.grows (grows_eval _ _ _ _) hw').trans (hg₂.trans
            (TablesGrow.of_fields (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)))))
      · exact DecTab.back hD (hg₂.trans (TablesGrow.of_fields (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)))
  all_goals (
    rw [if_pos (by simp)] at h₁
    rw [runs_modify_bind] at h₁
    obtain ⟨⟨v₀, T₀⟩, s₃, b₄, hu, h₂⟩ := Runs.bind_inv h₁
    clear h₁
    rw [runs_get_bind] at h₂
    rw [runs_modify_bind] at h₂
    obtain ⟨du', s₄, b₅, hrd, h₃⟩ := Runs.bind_inv h₂
    clear h₂
    obtain ⟨rfl, rfl⟩ := runs_refineDecl_inv hrd
    obtain ⟨fl, s₅, b₆, hgf, h₄⟩ := Runs.bind_inv h₃
    clear h₃
    obtain ⟨rfl, rfl⟩ := runs_getFlags_inv hgf
    obtain ⟨-, h₄⟩ := runs_door_inv h₄     -- D158
    -- main's D159: the root test (`readingAgrees` at an untyped run), a test that keeps the state
    obtain ⟨_, s₆', b₆', hra, h₄⟩ := Runs.bind_inv h₄
    have hra_eq := runs_keep (keep_readingAgrees _ _ _ _ _ _) hra
    subst hra_eq
    have hraK : ∃ (s : MState) (b : Nat), Kern s₃ s ∧ Runs (Ochr.readingAgrees n false x T₀ du' v₀) s b () s := by
      refine ⟨_, _, ?_, hra⟩; exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    obtain ⟨_, s₆, b₇, hpb, h₅⟩ := Runs.bind_inv h₄
    clear h₄
    have hs6 := runs_pushBind_inv hpb
    subst hs6
    simp only [Bool.not_false, Bool.true_and] at h₅
    generalize hL : (if (v₀, T₀).snd.isNone = true then s₃.callTyLater else none) = later at h₅
    rcases later with _ | ⟨P, ws⟩
    · simp only at h₅
      rw [if_pos (by simp [BEq.beq, DeclInfo.beq_refl])] at h₅
      peel h₅
      try simp only [if_true, ite_true, Bool.false_eq_true, if_false] at h₅
      rw [untypedTailHint_eq] at h₅
      obtain ⟨⟨r, R⟩, s₇, b₈, hw', h₆⟩ := Runs.bind_inv h₅
      clear h₅
      obtain ⟨fl, s₈, b₉, hgf, h₇⟩ := Runs.bind_inv h₆
      clear h₆
      obtain ⟨rfl, rfl⟩ := runs_getFlags_inv hgf
      obtain ⟨_, s₉, b₁₀, hpt, h₈⟩ := Runs.bind_inv h₇
      clear h₇
      have hs9 := runs_pushTemp_inv hpt
      subst hs9
      obtain ⟨⟨⟩, s₁₀, b₁₁, hdr, h₉⟩ := Runs.bind_inv h₈
      clear h₈
      unfold setFlags at h₉
      rw [runs_modify_bind] at h₉
      obtain ⟨pv, s₁₁, b₁₂, hpop, h₁₀⟩ := Runs.bind_inv h₉
      clear h₉
      obtain ⟨hvt, rfl⟩ := runs_pure_inv h₁₀
      simp only [Prod.mk.injEq] at hvt
      obtain ⟨rfl, rfl⟩ := hvt
      obtain ⟨hback, rfl⟩ := runs_popTemp_inv hpop
      have hg₂ := (TablesGrow.withTempT _ _ _).trans (Runs.grows (grows_dropTopBind _) hdr)
      have hk3 := kern_popTemp_withTempT _ _ T? hback
      refine ⟨du', { s₂ with wantTy := true, deferCallTy := true }, s₃,
        { s₃ with env := (Env.pushBindE s₃.env x T₀ v₀ (s₃.lastProof || du'.isProof) du').setLazyTop none, callTyLater := none, tailDecl := s₂.curDecl, wantTy := s₂.wantHere, tailNext := s₂.curTail },
        s₈, s₁₀, v₀, r, T₀, s₃.lastProof || du'.isProof, none, _, b₇, b₁₀, ?_, ?_, htn, htd, rfl, hu, ?_, (.inl ⟨rfl, .inl ⟨rfl, fun caps hs ds cod rd ws hT e => by subst hT; simp at hL; rw [hL] at e; cases e⟩⟩), ?_, ?_,
        rfl, hw', hdr, ?_, ?_, ?_, ?_, rfl, hraK⟩
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · exact decTab_declOf_at hDst hdu
      · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · exact Kern.trans (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hk3
      · exact ⟨rfl, rfl, rfl, rfl⟩
      · exact DecTab.back hD (TablesGrow.trans (TablesGrow.of_fields (by rfl) (by rfl) (by rfl) (by rfl) (by rfl))
          ((Runs.grows (grows_eval _ _ _ _) hw').trans (hg₂.trans
            (TablesGrow.of_fields (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)))))
      · exact DecTab.back hD (hg₂.trans (TablesGrow.of_fields (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)))
    · have hT : T₀ = none := none_of_later hL
      simp only at h₅
      split at h₅
      · rename_i caps hs ds cod rd
        simp only [topIdx, modifyFrame, bind_assoc] at h₅
        peel h₅
        rw [if_pos (by simp [BEq.beq, DeclInfo.beq_refl])] at h₅
        peel h₅
        try simp only [if_true, ite_true, Bool.false_eq_true, if_false] at h₅
        rw [untypedTailHint_eq] at h₅
        obtain ⟨⟨r, R⟩, s₇, b₈, hw', h₆⟩ := Runs.bind_inv h₅
        clear h₅
        obtain ⟨fl, s₈, b₉, hgf, h₇⟩ := Runs.bind_inv h₆
        clear h₆
        obtain ⟨rfl, rfl⟩ := runs_getFlags_inv hgf
        obtain ⟨_, s₉, b₁₀, hpt, h₈⟩ := Runs.bind_inv h₇
        clear h₇
        have hs9 := runs_pushTemp_inv hpt
        subst hs9
        obtain ⟨⟨⟩, s₁₀, b₁₁, hdr, h₉⟩ := Runs.bind_inv h₈
        clear h₈
        unfold setFlags at h₉
        rw [runs_modify_bind] at h₉
        obtain ⟨pv, s₁₁, b₁₂, hpop, h₁₀⟩ := Runs.bind_inv h₉
        clear h₉
        obtain ⟨hvt, rfl⟩ := runs_pure_inv h₁₀
        simp only [Prod.mk.injEq] at hvt
        obtain ⟨rfl, rfl⟩ := hvt
        obtain ⟨hback, rfl⟩ := runs_popTemp_inv hpop
        have hg₂ := (TablesGrow.withTempT _ _ _).trans (Runs.grows (grows_dropTopBind _) hdr)
        have hk3 := kern_popTemp_withTempT _ _ T? hback
        refine ⟨du', { s₂ with wantTy := true, deferCallTy := true }, s₃,
          { s₃ with env := (Env.pushBindE s₃.env x T₀ v₀ (s₃.lastProof || du'.isProof) du').setLazyTop (some (Value.tPi caps (.pi hs ds cod) rd, ws, ds.length)), callTyLater := none, tailDecl := s₂.curDecl, wantTy := s₂.wantHere, tailNext := s₂.curTail },
          s₈, s₁₀, v₀, r, T₀, s₃.lastProof || du'.isProof, some (Value.tPi caps (.pi hs ds cod) rd, ws, ds.length), _, b₇, b₁₀, ?_, ?_, htn, htd, rfl, hu, ?_, (.inl ⟨rfl, .inr ⟨caps, hs, ds, cod, rd, ws, hT, later_eq hL, rfl⟩⟩), ?_, ?_,
          rfl, hw', hdr, ?_, ?_, ?_, ?_, rfl, hraK⟩
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl, rfl⟩
        · exact decTab_declOf_at hDst hdu
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl, rfl⟩
        · exact Kern.trans (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hk3
        · exact ⟨rfl, rfl, rfl, rfl⟩
        · exact DecTab.back hD (TablesGrow.trans (TablesGrow.of_fields (by rfl) (by rfl) (by rfl) (by rfl) (by rfl))
            ((Runs.grows (grows_eval _ _ _ _) hw').trans (hg₂.trans
              (TablesGrow.of_fields (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)))))
        · exact DecTab.back hD (hg₂.trans (TablesGrow.of_fields (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)))
      · rename_i hnotPi
        rw [if_pos (by simp [BEq.beq, DeclInfo.beq_refl])] at h₅
        peel h₅
        try simp only [if_true, ite_true, Bool.false_eq_true, if_false] at h₅
        rw [untypedTailHint_eq] at h₅
        obtain ⟨⟨r, R⟩, s₇, b₈, hw', h₆⟩ := Runs.bind_inv h₅
        clear h₅
        obtain ⟨fl, s₈, b₉, hgf, h₇⟩ := Runs.bind_inv h₆
        clear h₆
        obtain ⟨rfl, rfl⟩ := runs_getFlags_inv hgf
        obtain ⟨_, s₉, b₁₀, hpt, h₈⟩ := Runs.bind_inv h₇
        clear h₇
        have hs9 := runs_pushTemp_inv hpt
        subst hs9
        obtain ⟨⟨⟩, s₁₀, b₁₁, hdr, h₉⟩ := Runs.bind_inv h₈
        clear h₈
        unfold setFlags at h₉
        rw [runs_modify_bind] at h₉
        obtain ⟨pv, s₁₁, b₁₂, hpop, h₁₀⟩ := Runs.bind_inv h₉
        clear h₉
        obtain ⟨hvt, rfl⟩ := runs_pure_inv h₁₀
        simp only [Prod.mk.injEq] at hvt
        obtain ⟨rfl, rfl⟩ := hvt
        obtain ⟨hback, rfl⟩ := runs_popTemp_inv hpop
        have hg₂ := (TablesGrow.withTempT _ _ _).trans (Runs.grows (grows_dropTopBind _) hdr)
        have hk3 := kern_popTemp_withTempT _ _ T? hback
        refine ⟨du', { s₂ with wantTy := true, deferCallTy := true }, s₃,
          { s₃ with env := (Env.pushBindE s₃.env x T₀ v₀ (s₃.lastProof || du'.isProof) du').setLazyTop none, callTyLater := none, tailDecl := s₂.curDecl, wantTy := s₂.wantHere, tailNext := s₂.curTail },
          s₈, s₁₀, v₀, r, T₀, s₃.lastProof || du'.isProof, none, _, b₇, b₁₀, ?_, ?_, htn, htd, rfl, hu, ?_, (.inl ⟨rfl, .inl ⟨rfl, fun caps hs ds cod rd ws hT e => by
            subst hT; simp at hL; rw [hL] at e; cases e
            first | exact hnotPi _ _ _ _ _ rfl | exact (hnotPi _ _ _ _ _ rfl).elim | simp_all⟩⟩), ?_, ?_,
          rfl, hw', hdr, ?_, ?_, ?_, ?_, rfl, hraK⟩
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl, rfl⟩
        · exact decTab_declOf_at hDst hdu
        · exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
        · exact ⟨rfl, rfl, rfl, rfl⟩
        · exact Kern.trans (by exact ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩) hk3
        · exact ⟨rfl, rfl, rfl, rfl⟩
        · exact DecTab.back hD (TablesGrow.trans (TablesGrow.of_fields (by rfl) (by rfl) (by rfl) (by rfl) (by rfl))
            ((Runs.grows (grows_eval _ _ _ _) hw').trans (hg₂.trans
              (TablesGrow.of_fields (by rfl) (by rfl) (by rfl) (by rfl) (by rfl)))))
        · exact DecTab.back hD (hg₂.trans (TablesGrow.of_fields (by rfl) (by rfl) (by rfl) (by rfl) (by rfl))))

end Ochr.Meaning.Steps.Machine

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-! ## The deep fit DERIVED (lead78, docs/31 D397): `FitsAt` at a binding an unchecked run pushes -/

/-! ### The root test's clauses (PROVED, from `Machine.fitsWhy`) -/

/-- At a reading of an inductive `n`, a passed root test makes the value fit `n`. -/
theorem fitsInd_of_fitsWhy_ind {n : String} {args : List DeclInfo} (v : Value)
    (h : Ochr.fitsWhy (.ind n args) v = none) : v.fitsInd n = true := by
  cases v with
  | gloan l w =>
    unfold Ochr.fitsWhy at h
    simp only [Value.fitsInd]
    exact fitsInd_of_fitsWhy_ind w h
  | _ => simp_all [Ochr.fitsWhy, Value.fitsInd, DeclInfo.isProof]
termination_by v

/-- At a reading of an inductive `n`, the one failure the test does not report names `n`. -/
theorem fitsWhy_ind_name {n : String} {args : List DeclInfo} {r nm : String} (v : Value)
    (h : Ochr.fitsWhy (.ind n args) v = some (r, some nm)) : nm = n := by
  cases v with
  | gloan l w =>
    unfold Ochr.fitsWhy at h
    exact fitsWhy_ind_name w h
  | ind m c hd ps fs =>
    simp only [Ochr.fitsWhy, DeclInfo.isProof] at h
    split at h <;> simp_all
  | _ => simp [Ochr.fitsWhy, DeclInfo.isProof] at h <;> simp_all
termination_by v

/-- The token passes the test only at a reading of a proof, an unknown reading or a conflict, and never fails
unreported. -/
theorem fitsWhy_proof {d : DeclInfo} :
    (Ochr.fitsWhy d .proof = none → d.isProof = true ∨ d = .any ∨ d = .conflict) ∧
    ∀ r nm, Ochr.fitsWhy d .proof ≠ some (r, some nm) := by
  constructor
  · intro h
    unfold Ochr.fitsWhy at h
    by_cases hd : d = .any ∨ d = .conflict
    · exact .inr hd
    · rcases d <;> simp_all
  · intro r nm h
    unfold Ochr.fitsWhy at h
    rcases d <;> simp_all <;> (try split at h) <;> simp_all

/-- A value holding no borrow holds none at any path. -/
theorem hasBorrow_follow {v w : Value} {ss : List Step} (hv : v.hasBorrow = false) (h : v.follow ss = some w) :
    w.hasBorrow = false := by
  cases hw : w.hasBorrow
  · rfl
  · have := anyAtom_of_follow ss v w h hw
    unfold Value.hasBorrow at hv
    rw [hv] at this
    cases this

theorem hasBorrow_of_isBorrow {w : Value} (h : w.isBorrow = true) : w.hasBorrow = true := by
  cases w <;> simp_all [Value.isBorrow, Value.hasBorrow, Value.anyAtom]

/-- **Below the root a value WF1 allows holds no borrow** (PROVED): a borrow's content holds none, any other value none at
all (`WF1` at the value's position). -/
theorem notBorrow_below {v₀ : Value} (hb1 : ∀ l c, v₀ = .borrow l c → c.hasBorrow = false)
    (hb2 : v₀.isBorrow = false → v₀.hasBorrow = false) (x : Step) (rest : List Step) (w : Value)
    (hw : v₀.follow (x :: rest) = some w) : w.isBorrow = false := by
  cases hwb : w.isBorrow
  · rfl
  · exfalso
    have hw' : w.hasBorrow = false := by
      cases hv : v₀ with
      | borrow l c =>
        subst hv
        simp only [Value.follow] at hw
        cases x <;> simp [stepV] at hw
        exact hasBorrow_follow (hb1 l c rfl) hw
      | _ => subst hv; exact hasBorrow_follow (hb2 rfl) hw
    rw [hasBorrow_of_isBorrow hwb] at hw'
    cases hw'

/-- **WF1 at the value in flight** (PROVED from the invariant): the pushed value, if a borrow, has a content holding no
borrow, and otherwise holds none. -/
theorem wf1_inFlight {D : Decisions} {Γ : List IndDecl} {st : MState} {v : Value} {T? : Option Value}
    (hne : 0 < st.env.size) (hI : Inv D Γ (st.withTempT v T?).norm) :
    (∀ l c, v = .borrow l c → c.hasBorrow = false) ∧ (v.isBorrow = false → v.hasBorrow = false) := by
  have h1 := hI.1.1
  rw [Machine.norm_withTempT] at h1
  have hne' : 0 < st.norm.env.size := by
    show 0 < st.env.erase.size
    rw [Env.erase_size]; exact hne
  obtain ⟨fr, hfr⟩ : ∃ fr, st.norm.env[st.norm.env.size - 1]? = some fr :=
    ⟨_, Array.getElem?_eq_getElem (by omega : st.norm.env.size - 1 < st.norm.env.size)⟩
  have hmem : Pos.temp (st.norm.env.size - 1) fr.temps.size ∈ allPos (Env.pushTempE st.norm.env v) := by
    rw [allPos_pushTempE _ _ fr hfr hne']; simp
  have h := h1 _ hmem
  rw [valAt_pushTempE_new _ _ fr hfr] at h
  constructor
  · intro l c hv; subst hv; simpa using h
  · intro hb
    cases v <;> simp_all [Value.isBorrow]

/-! ### The named facts the deep fit rests on -/

/-- (T1) **The table reads a scope's first binding's root place as that binding's reading** (a fact about the TABLE;
the checker's `placeDecl` at `.var 0`). -/
def PlaceDeclRootG (D : Decisions) : Prop :=
  ∀ (du : DeclInfo) (sc : List DeclInfo) (p : Place), p.steps = (0, []) → D.placeDecl (du :: sc) p = du

/-- **`PlaceDeclRootG` at the decision procedure's tables** (the named fact; lead79, RULING-79-B1, docs/31 D404): stated at every
`D`, `PlaceDeclRootG` was false at an arbitrary table, while the top asked the steps at every context; its consumers take it at
`K.D`, which the top's premise `ProgTable K` makes one of these (`OfTables.at`). -/
def PlaceDeclRootTablesG : Prop := OfTables PlaceDeclRootG

/-- (T2) **A reading of a proof is a copy** (a fact about the TABLE; D100; the checker's `declCopy` returns `true` at
`isProof` first). -/
def CopyProofG (D : Decisions) : Prop := ∀ d : DeclInfo, d.isProof = true → D.copy d = true

/-- (M) **A good value's sub-values below the root have their types' shape** (MODEL; handoffs 71/72's L1, L2, L3
together, BELOW THE ROOT; replaces `MemShapeL2`, restricted as machine12 asked to sub-values that are not borrows):
where the meaning of `v` at `R` is good, every sub-value `w` that is not a borrow at a path below the root has a
reference counterpart (the meaning followed along the path, `Sem.follow`) which `w` means (L1), and `w` fits the
inductive whose data code that counterpart's type is (L3; L2, membership along the path, is
`ReadMember.follow_good`). -/
def MemShapeBelowG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (ψ : Future) (R : TyS) (v : Value),
    Strict.GoodRes K.dm.read (meanV K ρ ψ R v, R) →
    ∀ (x : Step) (rest : List Step) (w : Value), v.follow (x :: rest) = some w → w.isBorrow = false →
      ∃ s' T', Sem.follow K.dm K.Γ R (meanV K ρ ψ R v) (x :: rest) = some (s', T') ∧ meanV K ρ ψ T' w = s' ∧
        ∀ n r, T'.m.dataRec? = some (n, r) → w.fitsInd n = true

/-- (L4) **The table is sound against the reference BELOW THE ROOT** (MIXED; handoff 71's L4 below the root, D379;
replaces `TableSoundL1`, whose root part is now the checker's own root test, `RootFit`): where the reference's run of
`u` from `s` succeeds with `ru`, at every place `p` strictly below the new binding, if the table reads `p` as an
inductive `n` of `Γ` then the reference's type there is `n`'s data code; and at the join's grain, where the reference's
meaning there is the token, the table reads a copy. Swept: `lake exe sweep --fields` (the checker's field types at the
recorded parameters and earlier fields standing for the reference's). -/
def TableSoundBelowG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (u : Term) (s s₁ : SState) (ru : Res),
    runT K ρ φ false (.plain TyM.err) u s = some (ru, s₁) →
    ∀ p : Place, p.steps.1 = 0 → p.steps.2 ≠ [] → ∀ s' T', Sem.follow K.dm K.Γ ru.2 ru.1 p.steps.2 = some (s', T') →
      (∀ n args, K.D.placeDecl (K.D.declOf (scopeOf s) u :: scopeOf s) p = .ind n args →
        (K.Γ.find? (·.name == n)).isSome → (T'.m.dataRec?).map Prod.fst = some n) ∧
      (GrainOk K.D K.Γ (K.D.declOf (scopeOf s) u :: scopeOf s) p → s' = .proof →
        K.D.copy (K.D.placeDecl (K.D.declOf (scopeOf s) u :: scopeOf s) p) = true)

/-- (L4-C) **The table reads a field as the checker's own field type at the recorded parameters** (CHECKER and TABLE;
lead122, 18 December, STATEMENT ONLY, `OPEN.md` row 250; the checker half of splitting (L4) `TableSoundBelowG`): at the
procedure's table at a state `st`, where the table reads a parent place `q` as `.ind t args`, with `args` the readings
(`closedTypeDecl`) of the parameters `ps` a constructor value of `t` records, and reads the place `p` one field below
(`.proj i q` at constructor 0, or `.field g q` at field `i` of constructor `c` of `t`) as an inductive `n` the state
declares, the checker's own type for that field at those parameters and fields (`fieldTypesOf d ps c fs`, field `i`) is
an instance of `n`. What `lake exe sweep --fields` counts (its `L4i` rows, at each binding's scope `[b.decl]` of every
recorded state). Stated PER STEP of the path, the parent's reading a premise: worded for the whole path at any value it
is false (a value of another type than its binding's reading). Not yet consumed: `TableSoundBelowG` is not derived from it
(see row 250 for what the derivation needs). -/
def TableFieldCkG : Prop :=
  ∀ (fuel : Nat) (st : MState) (sc : List DeclInfo) (q p : Place) (t : String) (c i : Nat) (args : List DeclInfo)
    (n : String) (nargs : List DeclInfo) (d : IndDecl) (ps fs : List Value) (stA st' : MState) (F FA bA b : Nat)
    (tys : List (String × Value)) (T : Value),
    (p = .proj i q ∧ c = 0 ∨ ∃ g : FieldRef, p = .field g q ∧ g.ty = t ∧ g.ctor = c ∧ g.idx = i) →
    (chainDecisions fuel st).placeDecl sc q = .ind t args → (chainDecisions fuel st).placeDecl sc p = .ind n nargs →
    st.inds.find? (·.name == t) = some d → (st.inds.find? (·.name == n)).isSome →
    Runs (ps.mapM (Ochr.closedTypeDecl FA)) st bA args stA →
    Runs (Ochr.fieldTypesOf F d ps c fs) st b tys st' → tys[i]?.map (·.2) = some T →
    ∃ qs, T = .tInd n qs

/-- (L4-M) **The checker's field type at the recorded parameters means the reference's field type at the place**
(MODEL; lead125, 18 December, STATEMENT ONLY, `OPEN.md` row 22: the model half of splitting (L4) `TableSoundBelowG`,
beside its checker half `TableFieldCkG`, row 250), at the grain the table compares, an inductive's NAME, PER STEP as
`TableFieldCkG` is: at a state `st` the relation ties to the reference (`Rel`), for a constructor value `.ind t c h ps fs`
of a data declaration `d` (sort not `0`: a proposition's value means the token, whose field steps to the error type) that
the program and the state both declare, whose record its parameters give (`ps` non-empty or `d` has none: `meanV` reads
the record off `ps`, `recOf d (meanParams ps)`, not off the hint), and whose meaning at `R` is good, where the checker's
own type for field `i` at those parameters and fields (`fieldTypesOf d ps c fs`, field `i`) is an instance `.tInd n qs`
of an inductive `n` of the program, the reference's type at that field (`Sem.stepField` from the value's meaning: the
type `Sem.follow` steps to, `readTy` at the value's own record and its earlier fields' meanings) is `n`'s data code. The
name, not the whole type: the table compares names, and the name needs no extension for the unknowns the field types'
private runs may make. Known risks (row 250's note (4)): an earlier field holding a borrow or a loan (the checker resolves
the current content, `meanFields` reads the future); a parameter that means `err` (`paramsOk` false) at a field whose
type is that parameter. With `TableFieldCkG` it gives (L4)'s clause (a) for one step; NOT consumed: what deriving
`TableSoundBelowG` needs beyond the two is in `OPEN.md` row 22. -/
def TableFieldMG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (ψ : Future) (π : Nat → Nat) (st : MState) (s : SState) (R : TyS) (t : String)
    (c i : Nat) (h : Hint) (ps fs : List Value) (d : IndDecl) (F b : Nat) (st' : MState) (tys : List (String × Value))
    (n : String) (qs : List Value) (s' : Sem) (T' : TyS),
    Rel K ρ ψ π st s →
    K.Γ.find? (·.name == t) = some d → st.inds.find? (·.name == t) = some d → d.sort ≠ 0 → (ps ≠ [] ∨ d.params = []) →
    Strict.GoodRes K.dm.read (meanV K ρ ψ R (.ind t c h ps fs), R) →
    Runs (Ochr.fieldTypesOf F d ps c fs) st b tys st' → tys[i]?.map (·.2) = some (.tInd n qs) →
    (K.Γ.find? (·.name == n)).isSome →
    Sem.stepField K.dm K.Γ R c i (meanV K ρ ψ R (.ind t c h ps fs)) = some (s', T') →
    (T'.m.dataRec?).map Prod.fst = some n

/-- (R) **An unchecked `let`'s root reading names only the state's inductives, and never reads the token as unknown or
conflicting** (a fact about the CHECKER and the TABLE, at the class an untyped `let` runs its right-hand side at): the
reading the table gives the right-hand side names an inductive of the program only if the state declares it (the one
failure `fitsReport` does not report is at an undeclared name), and a right-hand side whose value is `⋆` is not read
`any` or `conflict` (a `⋆` has a `Prop`-sorted type, read as a proof by its declared sort; `any` arises at an unknown
constant, a hole, or a type function's recursive call at its own type arguments, whose codomain is `Type`, and there is
no cumulativity; `conflict` is an error in checked code). -/
def UncheckedRootReadG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (n : Nat) (u : Term) (st₀ st₁ : MState) (bh : Nat) (v₀ : Value) (T₀ : Option Value),
    ProgTable K → Pre K ρ st₀ → Runs (Ochr.eval n false u none) st₀ bh (v₀, T₀) st₁ →
    (∀ m args, K.D.declOf (DecideScope.topReadings st₀) u = .ind m args → (K.Γ.find? (·.name == m)).isSome →
      st₁.inds.any (·.name == m) = true) ∧
    (v₀ = .proof → K.D.declOf (DecideScope.topReadings st₀) u ≠ .any ∧ K.D.declOf (DecideScope.topReadings st₀) u ≠ .conflict)

/-! ### The derivation -/

/-- **`FitsAt` at a binding an unchecked run pushes, DERIVED** (from (T1), (T2), (M) and the local facts the consumer
supplies: the root test `RootFit` (PROVED), (R)'s two clauses at the push, WF1 at the value's position, the
reference's good result the value means, and (L4) at the binding's reading). -/
theorem fitsAt_of_links {K : RunCtx} {ρ : Assignment} {ψ : Future} {sc : List DeclInfo} {du : DeclInfo} {v₀ : Value}
    {st₁ : MState} {ru : Res} (hT1 : PlaceDeclRootG K.D) (hT2 : CopyProofG K.D) (hM : MemShapeBelowG)
    (hroot : Machine.RootFit st₁ du v₀)
    (hind : ∀ n args, du = .ind n args → (K.Γ.find? (·.name == n)).isSome → st₁.inds.any (·.name == n) = true)
    (hpf : v₀ = .proof → du ≠ .any ∧ du ≠ .conflict)
    (hb1 : ∀ l c, v₀ = .borrow l c → c.hasBorrow = false) (hb2 : v₀.isBorrow = false → v₀.hasBorrow = false)
    (hgood : Strict.GoodRes K.dm.read ru) (hmean : meanV K ρ ψ ru.2 v₀ = ru.1)
    (hL4 : ∀ p : Place, p.steps.1 = 0 → p.steps.2 ≠ [] → ∀ s' T',
      Sem.follow K.dm K.Γ ru.2 ru.1 p.steps.2 = some (s', T') →
      (∀ n args, K.D.placeDecl (du :: sc) p = .ind n args → (K.Γ.find? (·.name == n)).isSome →
        (T'.m.dataRec?).map Prod.fst = some n) ∧
      (GrainOk K.D K.Γ (du :: sc) p → s' = .proof → K.D.copy (K.D.placeDecl (du :: sc) p) = true)) :
    FitsAt K.D K.Γ sc du v₀ := by
  intro p hp0
  rcases hpath : p.steps.2 with _ | ⟨x, rest⟩
  · -- the root: the checker's own root test
    have hpd := hT1 du sc p (Prod.ext hp0 hpath)
    refine ⟨fun w n args hw hd hΓ => ?_, fun _ hw => ?_⟩
    · obtain rfl : v₀ = w := by simpa [Value.follow] using hw
      rw [hpd] at hd
      subst hd
      rcases hroot with h | ⟨r, nm, h, hn⟩
      · exact fitsInd_of_fitsWhy_ind _ h
      · have := fitsWhy_ind_name _ h
        subst this
        rw [hind _ _ rfl hΓ] at hn
        cases hn
    · have hw' : v₀ = .proof := by simpa [Value.follow] using hw
      rw [hpd]
      rcases hroot with h | ⟨r, nm, h, -⟩
      · rw [hw'] at h
        rcases fitsWhy_proof.1 h with h1 | h1 | h1
        · exact hT2 _ h1
        · exact absurd h1 (hpf hw').1
        · exact absurd h1 (hpf hw').2
      · rw [hw'] at h
        exact absurd h (fitsWhy_proof.2 r nm)
  · -- below the root: the reference's result, its shape and the table's soundness there
    have hne : p.steps.2 ≠ [] := by rw [hpath]; simp
    have hgood' : Strict.GoodRes K.dm.read (meanV K ρ ψ ru.2 v₀, ru.2) := by rw [hmean]; exact hgood
    refine ⟨fun w n args hw hd hΓ => ?_, fun hg hw => ?_⟩
    · obtain ⟨s', T', hf, -, hfit⟩ := hM K ρ ψ ru.2 v₀ hgood' x rest w hw (notBorrow_below hb1 hb2 x rest w hw)
      rw [hmean, ← hpath] at hf
      have h4 := (hL4 p hp0 hne s' T' hf).1 n args hd hΓ
      cases hdr : T'.m.dataRec? with
      | none => rw [hdr] at h4; cases h4
      | some nr =>
        obtain ⟨n', r⟩ := nr
        rw [hdr] at h4
        simp only [Option.map_some, Option.some.injEq] at h4
        subst h4
        exact hfit _ r hdr
    · obtain ⟨s', T', hf, hm', -⟩ := hM K ρ ψ ru.2 v₀ hgood' x rest .proof hw rfl
      rw [hmean, ← hpath] at hf
      have hs' : s' = .proof := by rw [← hm']; simp [meanV]
      exact (hL4 p hp0 hne s' T' hf).2 hg hs'

/-- **The deep fit's named facts** (replacing `EvalFitsU`, `TableSoundL1`, `MemShapeL2`; docs/31 D397): two about the
table, one about the model, one mixed, one about the checker and the table. -/
structure DeepFitG (K : RunCtx) : Prop where
  rootDecl : PlaceDeclRootG K.D
  proofCopy : CopyProofG K.D
  memShape : MemShapeBelowG
  tableBelow : TableSoundBelowG
  rootRead : UncheckedRootReadG
  /-- the context's table is the decision procedure's (lead79, RULING-79-B1: `UncheckedRootReadG` reads `K.D`) -/
  table : ProgTable K

/-- **`FitsAt` at the binding an unchecked `let` pushes, DERIVED from `DeepFitG`** (and what the `let`'s step already
holds: the right-hand side's inversion with its root test, the induction hypothesis's result at it, the fundamental
lemma's goodness, the invariant at the state with the value in flight). -/
theorem fitsAt_unchecked {K : RunCtx} {ρ ρ₁ : Assignment} {φ : Future} {Δ₁ : Nat → TyS} {π₁ : Nat → Nat}
    (hDF : DeepFitG K) {n : Nat} {u : Term} {st st₀ st₁ : MState} {bh : Nat} {v₀ : Value} {T₀ : Option Value}
    {s s₁ : SState} {ru : Res} {du : DeclInfo}
    (hp₀ : Pre K ρ st₀) (hru : Runs (Ochr.eval n false u none) st₀ bh (v₀, T₀) st₁) (hk₀ : Kern st st₀)
    (htop₁ : DecideScope.topReadings st₁ = DecideScope.topReadings st₀)
    (hdu : K.D.declOf (DecideScope.topReadings st) u = du) (hsc : scopeOf s = DecideScope.topReadings st)
    (hxu : runT K ρ φ false (.plain TyM.err) u s = some (ru, s₁)) (hgu : Strict.GoodRes K.dm.read ru)
    (hmu : meanV { K with Δ := Δ₁ } ρ₁ (fun l => φ (π₁ l)) ru.2 v₀ = ru.1) (hne : 0 < st₁.env.size)
    (hp₁ : Pre { K with Δ := Δ₁ } ρ₁ (st₁.withTempT v₀ T₀)) (hroot : Machine.RootFit st₁ du v₀) :
    FitsAt K.D K.Γ (DecideScope.topReadings st₁) du v₀ := by
  have hk := ColumnC.topReadings_kern hk₀
  have hdu₀ : K.D.declOf (DecideScope.topReadings st₀) u = du := by rw [← hk]; exact hdu
  obtain ⟨hind, hpf⟩ := hDF.rootRead K ρ n u st₀ st₁ bh v₀ T₀ hDF.table hp₀ hru
  rw [hdu₀] at hind hpf
  obtain ⟨hb1, hb2⟩ := wf1_inFlight hne hp₁.inv
  have hL4 := hDF.tableBelow K ρ φ u s s₁ ru hxu
  rw [hsc, hdu] at hL4
  rw [htop₁, ← hk]
  exact fitsAt_of_links (K := { K with Δ := Δ₁ }) (ρ := ρ₁) (ψ := fun l => φ (π₁ l)) (st₁ := st₁)
    hDF.rootDecl hDF.proofCopy hDF.memShape hroot hind hpf hb1 hb2 hgu hmu hL4


theorem DeepFitG.withΔ {K : RunCtx} (h : DeepFitG K) (Δ : Nat → TyS) : DeepFitG { K with Δ := Δ } :=
  ⟨h.rootDecl, h.proofCopy, h.memShape, h.tableBelow, h.rootRead, h.table⟩


/-- The tail's hint on both sides: the form's own in tail position, none out of it (the reference's `tailHint`,
D156; the checker's untyped run since main's D124). -/
theorem tailHint_hintM (K : RunCtx) (ρ : Assignment) (c : Bool) (hint : Option Value) :
    tailHint c (hintM K ρ hint) = hintM K ρ (if c then hint else none) := by
  cases c <;> rfl

theorem hintBelow_ite {hint : Option Value} {n : Nat} (c : Bool) (h : HintBelow hint n) :
    HintBelow (if c then hint else none) n := by
  cases c
  · exact hintBelow_none n
  · exact h

theorem optTyClean_ite {hint : Option Value} {n : Nat} (c : Bool) (h : OptTyClean n hint) :
    OptTyClean n (if c then hint else none) := by
  cases c
  · exact optTyClean_none n
  · exact h

/-- **Recording a deferred type on the top binding keeps the state clean** (PROVED; lead55, docs/31 D312, the
orchestrator's condition (3)): at a recorded pair of clean types. -/
theorem StClean.setLazyTop {st : MState} {lz : Option (Value × List Value × Nat)} (hs : StClean st)
    (hz : ∀ z, lz = some z → TyClean st.absTy.size z.1 ∧
      ∀ w ∈ z.2.1, ValClean st.absTy.size w ∧ w.borrowBelowRoot = false) :
    StClean { st with env := st.env.setLazyTop lz } := by
  cases lz with
  | none => exact hs
  | some z =>
    obtain ⟨P, ws, j⟩ := z
    obtain ⟨hP, hws⟩ := hz _ rfl
    refine hs.of_env fun fr hfr => ?_
    simp only [Env.setLazyTop, Array.toList_modify] at hfr
    rcases mem_modify_cases hfr with h₁ | ⟨fr₀, h₀, rfl⟩
    · exact .inl h₁
    · right
      have hc := hs.frame h₀
      refine ⟨hc.1, fun b hb => ?_⟩
      simp only [Array.toList_modify] at hb
      rcases mem_modify_cases hb with hb | ⟨b₀, hb₀, rfl⟩
      · exact hc.2 b hb
      · obtain ⟨h1, h2, -⟩ := hc.2 b₀ hb₀
        refine ⟨h1, h2, fun P' ws' j' e => ?_⟩
        cases e
        exact ⟨hP, hws⟩

-- `hintM_of_none`, `hintM_of_some`, `hintM_congrA`: moved to `Master.lean` (lead48: the goal clause rests on them).

/-- **The push of a binding whose type is deferred** (mixed; STATED, not proved; with `LetCallInvU`, what the
untyped `let` of a call needs beyond `LetPushG`): as `LetPushG`, the value's type unknown (`T₀ = none`) and the new
binding recording the call's type (`lazyTy`), which the relation reads through `CodeMeaning.paramTy` (`Env.hintAt`).
RESTATED (lead26, docs/31 D180): as lead25 stated it, with no link between the recorded type `z` and the reference's
result type `ru.2`, it was FALSE (a recorded `P` that is not a Π-type reads `paramTy = err`, while `ru.2` is the
call's type; `Rel.skel` compares the binding's type code). The link `hz` is what the call's step must hand on (the
ruling asked in D180). RESTATED again (lead27, docs/31 D185): the value fits its reading at the new binding
(`FitsAt`), the hypothesis `LetPushG` lacked too. RESTATED again (lead55, docs/31 D312), as `LetPushG`: the recorded pair
is CLEAN (the Π-type a clean type, the arguments clean VALUES: mc6, RULING-mc6-1 (a), as the state's clause since D328),
what the invariant asks of a deferred type and nothing else here gives;
the step supplies it from `MachineClean.eval` at the call's run, whose postcondition covers the record `callTyLater`. -/
def LetLazyPushG : Prop :=
  ∀ (K : RunCtx) (ρ : Assignment) (φ : Future) (π : Nat → Nat) (st₁ stB : MState) (v₀ : Value)
    (x : Hint) (p : Bool) (du : DeclInfo) (z : Value × List Value × Nat) (ru : Res) (s₁ : SState),
    K.M.paramTy ρ z.1 z.2.1 z.2.2 = ru.2 →
    0 < st₁.env.size →
    Pre K ρ (st₁.withTempT v₀ none) → Rel K ρ φ π (st₁.withTempT v₀ none) s₁ → Strict.SGood K.dm K.Γ φ s₁ →
    meanV K ρ (fun l => φ (π l)) ru.2 v₀ = ru.1 → ru.2.label = (Value.heldLabel v₀).map π →
    Strict.GoodRes K.dm.read ru → Strict.LabOk K.dm s₁ ru → LoU s₁ ru.2.label →
    FitsAt K.D K.Γ (DecideScope.topReadings st₁) du v₀ →
    TyClean st₁.absTy.size z.1 → (∀ w ∈ z.2.1, ValClean st₁.absTy.size w) →
    Kern { st₁ with env := (Env.pushBindE st₁.env x none v₀ p du).setLazyTop (some z) } stB →
    Pre K ρ stB ∧ Rel K ρ φ π stB (pushBindShaped s₁ { ty := ru.2, val := fun _ => ru.1, decl := du })

section
variable {K : RunCtx} {φ : Future}

/-- **An untyped, unerased `u; w`, at `evalCore`, in general, at every tail flag** (docs/31 D180). The inversion
(`Machine.seqInvDU`, restated at the merge of main's D124) runs the tail at the hint in tail position and at none out
of it, which is the reference's `tailHint`; in tail position the tail's run is moved back across the first sub-run's
extension by `runT_congrA` and `hintM_congrA` (the hint's unknowns are below the counter, `HintBelow`). -/
theorem seq_coreU (hST : SeqTailDecl K.D) (hDV : DropValueG) (hTK : TypedKeptG)
    (hVC : ValsCongrA) (hcl : MachineClean) (hQ : QuietDropValueG) (hc : Strict.FundCtx K) {ρ : Assignment} {m : Nat} {u w : Term} (ih : IH K φ (m + 3)) :
    CoreSimK K ρ φ (m + 1) (.seq u w) (fun st => 0 < st.env.size) (· = false) := by
  intro st st' typed hint v T? s π hue hne hty hm _ htn htd hcd hp hrt hr hS hv hab het hcho hhb hec hnh hfl hok hD given hgc bh h
  subst hty
  obtain ⟨st₁, s₄, stW, v₀, T₀, bh₁, bh₃, bh₂, hru, hD₁, hdv, -, hkW, hmeW, htdW, htnW, hrw⟩ :=
    Machine.seqInvDU m u w hint st st' bh v T? K.D hD h
  -- the tail's hint, on both sides: the sequence's in tail position, none out of it
  have hth := tailHint_hintM K ρ st.curTail hint
  have hHb := hintBelow_ite st.curTail hhb
  have habu : u.absBelow st.absTy.size := fun σ hσ => hab σ (by simp [Term.anyAtom, hσ])
  have habw : w.absBelow st.absTy.size := fun σ hσ => hab σ (by simp [Term.anyAtom, hσ])
  have hnhu : u.hasHolePrim = false := by simp [Term.hasHolePrim] at hnh; exact hnh.1
  have hnhw : w.hasHolePrim = false := by simp [Term.hasHolePrim] at hnh; exact hnh.2
  -- the reference's run of the sequence succeeds (the untyped entry condition)
  have hok' := hok rfl
  rw [runT_seq _ _ u w s hfl] at hok'
  have hoku : (runT K ρ φ false (.plain TyM.err) u s).isSome := by
    revert hok'; simp only [bind, Option.bind]; cases runT K ρ φ false (.plain TyM.err) u s <;> simp
  -- the step for `u`, from the entry state itself
  have hOu := (ih m (by omega) K.Δ ρ).1 K.uc u st st₁ false none v₀ T₀ s π hue hm (fun e => by cases e) hne (.inl htd) hp hrt hr hS
    hv.1 habu (het.sub (fun σ hσ => by simp [Term.anyAtom, hσ])) (hcho.of_imp (fun _ h => by simp_all [Ochr.Term.headOnlyN])) (hintBelow_none _) ⟨hec.clean, hec.vals.1, HintClean.none _⟩ hnhu (fun _ => by rw [htn]; exact hoku) hD₁ none (optTyClean_none _) bh₁ hru
  -- `u` returns a clean value and type, and the discard keeps the state clean (`MachineClean`, lead55, docs/31 D312)
  obtain ⟨hcl₁, hcv₀, hcT₀, -⟩ := eval_clean hcl hec.clean ⟨habu, hec.refOk.1, embOk_bbr hec.vals.1⟩ (optTyClean_none _) hru
  have hcl₄ : StClean s₄ := ((hcl.dropValue m v₀ T₀ st₁ hcv₀ hcT₀).run hcl₁ hdv).1.clean
  replace hOu := outGK_of_outLK hOu
  rw [htn] at hOu
  obtain ⟨⟨ρ₁, Δ₁, π₁, ru, s₁, he₁, hxu, hmu, hau, hlu, hp₁, hr₁, hglu, hTu⟩, hK₁, hkind₁⟩ := hOu
  have hxu' : runT K ρ φ false (.plain TyM.err) u s = some (ru, s₁) := hxu
  obtain ⟨-, -, -, hS₁⟩ := Strict.fund_all hc u (valsP_of_E hv.1) false (.plain TyM.err) s s₁ ru hS hxu'
  -- the discard, on both sides, under an extension (lead122, `OPEN.md` row 10: an end may re-run sealed programs, whose
  -- new unknowns stay in the state), with the induction hypothesis below the discard's fuel
  obtain ⟨hdok, ρ₄, Δ₄, π₄, he₄, hP₄, hR₄, hK₄, hg₄⟩ := hDV { K with Δ := Δ₁ } ρ₁ φ π₁ st₁ s₄ v₀ T₀ ru s₁ m bh₃
    (fun k hk => ih k (by omega)) (by rw [hK₁.size]; exact hne) hp₁ hr₁ hS₁ hmu hlu hdv
  have hga := he₄.abs
  have hgl := he₄.lab
  have he₁₄ : Ext K ρ π st s₄ ρ₄ Δ₄ π₄ := he₁.trans he₄
  have hS₂ : Strict.SGood K.dm K.Γ φ (discardEnd ru.2 s₁) := by
    unfold discardEnd; unfold DiscardOk at hdok; split
    · rename_i l hl; rw [hl] at hdok; exact Strict.endLabel_sgood hS₁ _ hdok
    · exact hS₁
  -- the hint the tail is handed means the same at the extended context
  have hHM : hintM { K with Δ := Δ₄ } ρ₄ (if st.curTail then hint else none) =
      hintM K ρ (if st.curTail then hint else none) := hintM_congrA hHb he₁₄.agree
  -- the reference's tail succeeds
  have hokw : (runT K ρ φ st.curTail (hintM K ρ (if st.curTail then hint else none)) w (discardEnd ru.2 s₁)).isSome := by
    revert hok'; simp only [bind, Option.bind]; rw [hxu']; simp only
    rw [SM.guardMod_of (show DiscardOk K φ ru.2 s₁ from hdok)]; simp only
    rw [hth]; exact id
  -- the step for `w`, at the extended context
  have hKW : Kept st stW := (hK₁.trans hK₄).trans (Kept.of_kern hkW hmeW)
  have htdW' : stW.tailDecl = none ∨ 
      (stW.tailDecl = some (K.D.declOf (DecideScope.topReadings stW) w) ∧ ReadsAt stW w) :=
    .inr ⟨by rw [htdW, hcd.1, hKW.top, hST],
      -- (S), as at the typed `;`
      ReadsAt.grow ((hru.grows (grows_eval _ _ _ _)).trans ((hdv.grows (Machine.grows_dropValue _ _ _)).trans
        (Machine.TablesGrow.of_kern hkW))) hKW.top hcd.2.seq⟩
  have habW : st.absTy.size ≤ stW.absTy.size := by
    rw [← hkW.absTy]; exact Nat.le_trans he₁.abs hga
  have hagree : ∀ σ, w.anyAtom (· == .abs σ) = true → AgreeA K Δ₄ ρ ρ₄ σ := fun σ hσ => by
    obtain ⟨a, d⟩ := he₁₄.agree σ (habw σ hσ)
    exact ⟨a.symm, d.symm⟩
  have hOw := (ih m (by omega) Δ₄ ρ₄).1 K.uc w stW st' false _ v T? (discardEnd ru.2 s₁) π₄
    (hue.mono (by simp [hKW.size])) (hm.of_kept hKW) (fun e => by cases e) (by rw [hKW.size]; exact hne) htdW'
    (hP₄.of_kern hkW) (hrt.move hKW.stack habW fun σ hσ => (he₁₄.agree σ hσ).1) (hR₄.of_kern hkW) hS₂
    (hVC K Δ₄ ρ ρ₄ φ w hagree hv.2) (absBelow_mono habw habW)
    ((hTK.2.1 m v₀ T₀ { K with Δ := Δ₁ } ρ₁ π₁ st₁ s₄ bh₃ () ρ₄ Δ₄ π₄ w (some (v₀, T₀)) none hp₁ hdv
      he₄ hP₄
      (hTK.1 _ _ _ _ _ { K with Δ := K.Δ } ρ π st st₁ bh₁ (v₀, T₀) ρ₁ Δ₁ π₁ w none (some (v₀, T₀)) hp hru he₁ hp₁
        (het.sub (fun σ hσ => by simp [Term.anyAtom, hσ])))).of_absTy (show stW.absTy = s₄.absTy from hkW.absTy.symm))
    (hcho.of_imp (fun _ h => by simp_all [Ochr.Term.headOnlyN])) (hHb.mono habW)
    ⟨hcl₄.of_kern hkW, hec.vals.2, (HintClean.ite st.curTail hec.hintC).mono habW⟩ hnhw
    (fun _ => by rw [htnW, hHM, ← runT_congrA K Δ₄ ρ ρ₄ φ _ w _ _ hagree]; exact hokw) hD none (optTyClean_none _) bh₂ hrw
  replace hOw := outGK_of_outLK hOw
  rw [htnW, hHM] at hOw
  obtain ⟨⟨ρ₂, Δ₂, π₂, rw', s₃, he₂, hxw, hmw, haw, hlw, hp₂, hr₂, hglw, hTw⟩, hK₂, hkind₂⟩ := hOw
  have hxw' : runT K ρ φ st.curTail (hintM K ρ (if st.curTail then hint else none)) w (discardEnd ru.2 s₁) =
      some (rw', s₃) := by
    rw [runT_congrA K Δ₄ ρ ρ₄ φ _ w _ _ hagree]; exact hxw
  have hext : Ext K ρ π st st' ρ₂ Δ₂ π₂ :=
    (he₁₄.congr rfl rfl hkW.absTy hkW.nextLoan).trans he₂
  have hgoal : hintM { K with Δ := Δ₂ } ρ₂ st'.goal = hintM K ρ st.goal := by
    rw [hglw, ← hkW.goal, hg₄]
    exact (hintM_congrA (K := { K with Δ := Δ₁ }) hp₁.goalBelow he₄.agree).trans hglu
  refine ⟨⟨ρ₂, Δ₂, π₂, rw', s₃, hext, ?_, hmw, haw, hlw, hp₂, hr₂, hgoal,
    -- the twelfth change: `u`'s clause, the discard's (a quiet operation, `KeptOrEnded`), `w`'s
    hTu.trans' ((TempsMean.of_kern (Kern.rfl' _) hkW
      (tempsMeanBelow_of_quiet (hQ m v₀ T₀) hp₁.ctx.noLabel he₄ (tempBounds_of_pre_withTempT hp₁) (refsLF_of_clean hcl₁) hdv)).trans' hTw)⟩,
    hKW.trans hK₂, hkind₂⟩
  -- the reference's sequence: its tail runs at the tail's hint
  rw [runT_seq _ _ u w s hfl]
  simp only [bind, Option.bind]
  rw [hxu']
  simp only
  rw [SM.guardMod_of (show DiscardOk K φ ru.2 s₁ from hdok)]
  simp only
  rw [hth]; exact hxw'

/-- **The step for an untyped `;`, the table reading it as decided data, in general, at every tail flag**, with
what the run keeps (docs/31 D180). ASSUMES 3 facts: `SeqTailDecl` (table), `DropValueG` (part checker, part model),
`ValsCongrA` (model); and `Strict.FundCtx K`; and `MachineClean` (lead55, docs/31 D312: at the sub-runs, so each sub-term starts clean). The inversion (`Machine.seqInvDU`) is proved; D124's fact at this site
(`HintSites.UntypedSeqTailNoHint`, proved) is no longer used: the restated inversion carries it. -/
theorem stepSeq_untyped (hST : SeqTailDecl K.D) (hDV : DropValueG) (hTK : TypedKeptG)
    (hVC : ValsCongrA) (hcl : MachineClean) (hQ : QuietDropValueG) (hc : Strict.FundCtx K) :
    ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (u w : Term),
      EvalSimK { K with Δ := Δ } ρ φ n (.seq u w)
        (fun st => 0 < st.env.size ∧ K.D.declOf (DecideScope.topReadings st) (.seq u w) ≠ .any ∧
          (K.D.declOf (DecideScope.topReadings st) (.seq u w)).isProof = false) (· = false) := by
  intro n ih Δ ρ u w
  by_cases hn : n < 3
  · intro st st' typed hint v T? s π hue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ given _ bh h
    exact absurd h (Machine.evalLow n typed _ hint st st' bh _ hn (fun w e => by cases e))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 2 := ⟨n - 3, by omega⟩
  have hc' : CoreSimK { K with Δ := Δ } ρ φ (m + 1) (.seq u w)
      (fun st => 0 < st.env.size ∧ K.D.declOf (DecideScope.topReadings st) (.seq u w) ≠ .any ∧
        (K.D.declOf (DecideScope.topReadings st) (.seq u w)).isProof = false) (· = false) :=
    fun st st' typed hint v T? s π hue hP => seq_coreU (K := { K with Δ := Δ }) hST hDV hTK hVC hcl hQ ⟨hc.globals, hc.sorts⟩ ih
      st st' typed hint v T? s π hue hP.1
  exact eval_of_coreK (K := { K with Δ := Δ }) Machine.evalInvD
    (fun a b hk _ ha => ⟨by rw [← ColumnC.size_of_erase hk.env]; exact ha.1,
      by rw [← ColumnC.topReadings_kern hk]; exact ha.2⟩)
    (fun w e => by cases e) (fun f as h e => by cases e) (fun st hst => hst.2) hc'

/-- **An untyped, unerased `let` whose right-hand side is not a call, at `evalCore`, in general, at every tail
flag** (docs/31 D180; as `seq_coreU`). -/
theorem letIn_coreU (hDS : DeclOfScopeG) (hPu : LetPushG) (hDr : LetDropG) (hTK : TypedKeptG)
    (hVC : ValsCongrA) (hDF : DeepFitG K) (hcl : MachineClean) (hQB : QuietDropTopBindG) (hc : Strict.FundCtx K) {ρ : Assignment} {m : Nat} {x : Hint} {u w : Term}
    (hnc : ∀ f as hd, u ≠ .call f as hd) (ih : IH K φ (m + 3)) :
    CoreSimK K ρ φ (m + 1) (.letIn x u w) (fun st => 0 < st.env.size ∧ st.deferCallTy = false) (· = false) := by
  intro st st' typed hint v T? s π hue ⟨hne, hflag⟩ hty hm _ htn htd hcd hp hrt hr hS hv hab het hcho hhb hec hnh hfl hok hD given hgc bh h
  subst hty
  obtain ⟨du, st₀, st₁, stB, st₂, st₃, v₀, r, T₀, p, bh₁, bh₂, bh₃, hk₀, hm₀, htn₀, htd₀, htdB, hru, hdu,
    hkB, hmeB, htnB, hrw, hrd, hk₃, hme₃', hD₁, hD₂, hwtA, hdcA, hTs, hroot⟩ := Machine.letInvDUn m x u w hint st st' bh v T? K.D hnc htn htd hD h
  -- the tail's hint, on both sides: the `let`'s in tail position, none out of it
  have hth := tailHint_hintM K ρ st.curTail hint
  have hHb := hintBelow_ite st.curTail hhb
  obtain ⟨habu, habw⟩ := absBelow_letIn hab
  have hnhu : u.hasHolePrim = false := by simp [Term.hasHolePrim] at hnh; exact hnh.1
  have hnhw : w.hasHolePrim = false := by simp [Term.hasHolePrim] at hnh; exact hnh.2
  have hsz₀ : st₀.env.size = st.env.size := (ColumnC.size_of_erase hk₀.env).symm
  -- the reference's run of the `let` succeeds (the untyped entry condition)
  have hok' := hok rfl
  rw [runT_letIn _ _ x u w s hfl] at hok'
  have hoku : (runT K ρ φ false (.plain TyM.err) u s).isSome := by
    revert hok'; simp only [bind, Option.bind]; cases runT K ρ φ false (.plain TyM.err) u s <;> simp
  -- the right-hand side starts clean, and returns a clean value and type (`MachineClean.eval` at its run)
  have hec₀ := hec.of_kern hk₀
  have habu₀ : u.absBelow st₀.absTy.size := by rw [← hk₀.absTy]; exact habu
  obtain ⟨hcl₁, hcv₀, hcT₀, -, hvr₀⟩ := eval_clean hcl hec₀.clean ⟨habu₀, hec.refOk.1, embOk_bbr hec.vals.1⟩ (optTyClean_none _) hru
  -- the step for `u`
  have hOu := (ih m (by omega) K.Δ ρ).1 K.uc u st₀ st₁ false none v₀ T₀ s π (hue.mono (by omega)) (hm.of_kern hk₀ hm₀) (fun e => by cases e)
    (by omega) (.inl htd₀) (hp.of_kern hk₀) (hrt.of_kern hk₀) (hr.of_kern hk₀) hS hv.1 habu₀
    ((het.sub (fun σ hσ => by rw [Term.anyAtom, hσ, Bool.true_or])).of_absTy hk₀.absTy.symm) (hcho.of_imp (fun _ h => by simp_all [Ochr.Term.headOnlyN])) (hintBelow_none _)
    ⟨hec₀.clean, hec.vals.1, HintClean.none _⟩ hnhu
    (fun _ => by rw [htn₀]; exact hoku) hD₁ none (optTyClean_none _) bh₁ hru
  rw [htn₀] at hOu
  obtain ⟨⟨ρ₁, Δ₁, π₁, ru, s₁, he₁, hxu, hmu, hau, hlu, hp₁, hr₁, -, hglu, hTu⟩, hK₁, hkind₁⟩ := hOu
  have hxu' : runT K ρ φ false (.plain TyM.err) u s = some (ru, s₁) := hxu
  obtain ⟨hgu, hlabu, hlouu, hS₁⟩ := Strict.fund_all hc u (valsP_of_E hv.1) false (.plain TyM.err) s s₁ ru hS hxu'
  have hm₁ : ModeR st₁ := (hm.of_kern hk₀ hm₀).of_kept hK₁
  have hsz₁ := hK₁.size
  have htop₁ := hK₁.top
  have hne₁ : 0 < st₁.env.size := by omega
  -- the value fits its reading at the new binding: the deep fit, DERIVED (docs/31 D397)
  have hfit : FitsAt K.D K.Γ (DecideScope.topReadings st₁) du v₀ :=
    fitsAt_unchecked hDF (hp.of_kern hk₀) hru hk₀ htop₁ hdu (scopeOf_rel hr) hxu' hgu hmu hne₁ hp₁
      (Machine.rootFit_of_root hroot)
  -- the push, on both sides
  obtain ⟨hpB, hrB⟩ := hPu { K with Δ := Δ₁ } ρ₁ φ π₁ st₁ stB v₀ T₀ x p du ru s₁ hne₁ (hue.below.mono (by omega)) hp₁ hr₁ hS₁ hmu hau (fun hn => absurd hTs (by rw [hn]; decide)) hlu
    hgu hlabu hlouu hfit hkind₁ hcT₀ hkB
  -- the pushed state is clean (the push lemma, PROVED)
  have hclB : StClean stB := (hcl₁.pushBindE hcv₀ hcT₀ hvr₀).of_kern hkB
  have hSB : Strict.SGood K.dm K.Γ φ (pushBindShaped s₁ { ty := ru.2, val := fun _ => ru.1, decl := du }) := by
    by_cases hs₁ : s₁.env = []
    · rw [Strict.pushBindShaped_nil _ _ hs₁]; exact hS₁
    · exact Strict.sgood_pushBindShaped hS₁ _ rfl hgu hlabu hlouu hs₁
  have hpb : pushBindShaped s₁ { ty := ru.2, val := fun _ => ru.1, decl := K.D.declOf (scopeOf s) u } =
      pushBindShaped s₁ { ty := ru.2, val := fun _ => ru.1, decl := du } := by
    rw [scopeOf_rel hr, hdu]
  -- the reference's tail succeeds
  have hokw : (runT K ρ φ st.curTail (hintM K ρ (if st.curTail then hint else none)) w
      (pushBindShaped s₁ { ty := ru.2, val := fun _ => ru.1, decl := du })).isSome := by
    revert hok'; simp only [bind, Option.bind]; rw [hxu']; simp only; rw [hpb, hth]
    cases runT K ρ φ st.curTail (hintM K ρ (if st.curTail then hint else none)) w (pushBindShaped s₁ { ty := ru.2, val := fun _ => ru.1, decl := du })
      <;> simp
  -- the hint the tail is handed means the same at the extended context
  have hHM : hintM { K with Δ := Δ₁ } ρ₁ (if st.curTail then hint else none) =
      hintM K ρ (if st.curTail then hint else none) :=
    hintM_congrA (n := st₀.absTy.size) (by rw [← hk₀.absTy]; exact hHb) he₁.agree
  -- the step for `w`, at the extended context
  have hszB : stB.env.size = st₁.env.size := by
    rw [← ColumnC.size_of_erase hkB.env]; exact size_pushBindE _ _ _ _ _ _
  obtain ⟨fr₁, hfr₁⟩ : ∃ fr₁, st₁.env[st₁.env.size - 1]? = some fr₁ :=
    ⟨_, Array.getElem?_eq_getElem (by omega : st₁.env.size - 1 < st₁.env.size)⟩
  have htopB : DecideScope.topReadings stB = du :: DecideScope.topReadings st := by
    rw [← ColumnC.topReadings_kern hkB, ColumnC.topReadings_pushBindE hfr₁, htop₁, ColumnC.topReadings_kern hk₀.symm]
  have hDst : DecTab K.D st := DecTab.of_kern hk₀.symm (hD₁.back (hru.grows (grows_eval _ _ _ _)))
  have hgB : TablesGrow st stB := (Machine.TablesGrow.of_kern hk₀).trans ((hru.grows (grows_eval _ _ _ _)).trans
    (TablesGrow.of_kern_env hkB))
  have htdB' : stB.tailDecl = none ∨
      (stB.tailDecl = some (K.D.declOf (DecideScope.topReadings stB) w) ∧ ReadsAt stB w) :=
    -- RULING-82-READS, as at the typed `let`
    .inr ⟨by
        rw [htdB, hcd.1, htopB, letTailDeclStart_of hDS K.D st _ x _ w hDst
          (let ⟨f, b, d, s', hr⟩ := hcd.2; ⟨f, d, b, s', hr⟩), hdu],
      readsAt_letBody hDS hDst hcd.2 hgB (by rw [htopB, hdu])⟩
  have habB : st.absTy.size ≤ stB.absTy.size := by
    have := he₁.abs; rw [← hkB.absTy]; rw [← hk₀.absTy] at this; exact this
  have hagree : ∀ σ, w.anyAtom (· == .abs σ) = true → AgreeA K Δ₁ ρ ρ₁ σ := fun σ hσ => by
    have hσ' : σ < st₀.absTy.size := by rw [← hk₀.absTy]; exact habw σ hσ
    obtain ⟨a, d⟩ := he₁.agree σ hσ'
    exact ⟨a.symm, d.symm⟩
  have hOw := (ih m (by omega) Δ₁ ρ₁).1 K.uc w stB st₂ false _ r T? _ π₁ (hue.mono (by omega)) (hm₁.of_modeEq hmeB hkB.liveScope)
    (fun e => by cases e) (by omega) htdB'
    hpB ((hrt.of_kern hk₀).move (by rw [← hkB.recStack]; exact hK₁.stack) (by rw [← hkB.absTy]; exact he₁.abs)
      fun σ hσ => (he₁.agree σ hσ).1) hrB hSB (hVC K Δ₁ ρ ρ₁ φ w hagree hv.2) (absBelow_mono habw habB)
    ((hTK.1 _ _ _ _ _ { K with Δ := K.Δ } ρ π st₀ st₁ bh₁ (v₀, T₀) ρ₁ Δ₁ π₁ w none (some (v₀, T₀)) (hp.of_kern hk₀) hru he₁ hp₁
      ((het.sub (fun σ hσ => by simp [Term.anyAtom, hσ])).of_absTy hk₀.absTy.symm)).of_absTy
      (show stB.absTy = st₁.absTy from hkB.absTy.symm)) (hcho.of_imp (fun _ h => by simp_all [Ochr.Term.headOnlyN])) (hHb.mono habB)
    ⟨hclB, hec.vals.2, (HintClean.ite st.curTail hec.hintC).mono habB⟩ hnhw
    (fun _ => by rw [htnB, hHM, ← runT_congrA K Δ₁ ρ ρ₁ φ _ w _ _ hagree]; exact hokw) hD₂ none (optTyClean_none _) bh₂ hrw
  replace hOw := outGK_of_outLK hOw
  rw [htnB, hHM] at hOw
  obtain ⟨⟨ρ₂, Δ₂, π₂, rw', s₂, he₂, hxw, hmw, haw, hlw, hp₂, hr₂, hglw, hTw⟩, hK₂, hkind₂⟩ := hOw
  -- the records stay loan-free across `w`'s run (the third fact), so the drop's run starts at its anchor
  have hRL₂ : Machine.RefsLF (st₂.withTempT r T?) :=
    (Machine.keepsTemps_eval Machine.machineTemps _ _ _ _ _ _ _ _ _ (refsLF_of_clean hclB) hrw).2
  have hxw' : runT K ρ φ st.curTail (hintM K ρ (if st.curTail then hint else none)) w
      (pushBindShaped s₁ { ty := ru.2, val := fun _ => ru.1, decl := du }) = some (rw', s₂) := by
    rw [runT_congrA K Δ₁ ρ ρ₁ φ _ w _ _ hagree]; exact hxw
  obtain ⟨-, -, -, hS₂⟩ := Strict.fund_all hc w (valsP_of_E hv.2) st.curTail _ _ s₂ rw' hSB hxw'
  have hsz₂ := hK₂.size
  have hne₂ : 0 < st₂.env.size := by omega
  -- the drop
  obtain ⟨s₃, hLD, htt, ⟨hga, hgl⟩, hP₃, hR₃, hme₃, hsz₃, htop₃, hrs₃, hgs₃, hls₃⟩ := hDr { K with Δ := Δ₂ } ρ₂ φ π₂ (st₂.withTempT r T?) st₃ s₂ m bh₃
    (fun k hk => ih k (by omega)) -- lead170 (ruling (3)): the induction hypothesis at the drop's fuel
    (by rw [size_withTempT]; exact hne₂) hp₂ hr₂ hS₂
    -- lead154 (row 9): untyped, the reference's drop is an entry condition: its run of the whole `let` succeeds
    (fun _ hl => by
      have hok'' := hok rfl
      rw [runT_letIn _ _ x u w s hfl, hxu'] at hok''
      simp only [bind, Option.bind] at hok''
      rw [hpb, hth, hxw'] at hok''
      exact letDrop_of_isSome (x := rw') hok'' hl) hrd
  obtain rfl : v = r := popped_of_topTemps hne₂ htt hk₃
  have hext : Ext K ρ π st st' ρ₂ Δ₂ π₂ :=
    (he₁.congr hk₀.absTy hk₀.nextLoan hkB.absTy hkB.nextLoan).trans
      ((he₂.grow hga hgl).congr rfl rfl (by rw [hk₃.absTy]; rfl) (by rw [hk₃.nextLoan]; rfl))
  have hW : ModeEq st₂ (st₂.withTempT v T?) := ⟨rfl, rfl, rfl, rfl⟩
  have hkept : Kept st st' := by
    refine ⟨hm₀.trans (hK₁.mode.trans (hmeB.trans (hK₂.mode.trans
      (hW.trans (hme₃.trans hme₃'))))), ?_, ?_, ?_, ?_⟩
    · have e1 := ColumnC.size_of_erase hk₃.env
      rw [size_withTempT] at e1 hsz₃
      omega
    · rw [← topReadings_withTempT st' v T?, ← ColumnC.topReadings_kern hk₃, htop₃, topReadings_withTempT,
        hK₂.top, htopB]
      rfl
    · show (st'.withTempT v T?).recStack = st.recStack
      rw [← hk₃.recStack, hrs₃]; show st₂.recStack = st.recStack
      rw [hK₂.stack, ← hkB.recStack]; show st₁.recStack = st.recStack
      rw [hK₁.stack, ← hk₀.recStack]
    · show (st'.withTempT v T?).liveScope = st.liveScope
      rw [← hk₃.liveScope, hls₃]; show st₂.liveScope = st.liveScope
      rw [hK₂.live, ← hkB.liveScope]; show st₁.liveScope = st.liveScope
      rw [hK₁.live, ← hk₀.liveScope]
  -- the goal's meaning: kept by the drop and the push (equal goals), carried by the two sub-runs' clauses
  have hgoal : hintM { K with Δ := Δ₂ } ρ₂ st'.goal = hintM K ρ st.goal := by
    have e1 : st'.goal = st₂.goal := by
      show (st'.withTempT v T?).goal = (st₂.withTempT v T?).goal
      rw [← hk₃.goal, hgs₃]
    rw [e1, hglw, ← hkB.goal]
    show hintM { K with Δ := Δ₁ } ρ₁ st₁.goal = _
    rw [hglu, ← hk₀.goal]
  refine ⟨⟨ρ₂, Δ₂, π₂, rw', s₃, hext, ?_, hmw, haw, hlw, hP₃.of_kern hk₃, hR₃.of_kern hk₃, hgoal,
    -- the twelfth change: `u`'s clause; the binding pushed and the result held; `w`'s clause; the drop (a quiet
    -- operation, `KeptOrEnded`); the result popped (the profile kept: the third fact)
    (((TempsMean.of_kern (Kern.rfl' _) hk₀ (TempsMean.refl K ρ φ π st)).trans' (hTu.trans'
      ((TempsMean.of_kern (Kern.rfl' _) hkB TempsMean.pushBind).trans' (hTw.trans'
      (TempsMean.withTempT.trans' (TempsMean.of_kern (Kern.rfl' _) hk₃
        (tempsMean_of_quiet_same (hQB m) hRL₂ hrd))))))).pop
      (profM_le_of_evalCore (refsLF_of_clean hec.clean) h))⟩, hkept, hkind₂⟩
  -- the reference's `let`: its tail runs at the tail's hint
  rw [runT_letIn _ _ x u w s hfl, hxu']
  simp only [bind, Option.bind]
  rw [hpb, hth, hxw']
  exact letDrop_eval hLD rw'

/-- Setting the top binding's deferred type keeps the frames. -/
theorem size_setLazyTop (E : Env) (lz : Option (Value × List Value × Nat)) : (E.setLazyTop lz).size = E.size := by
  cases lz <;> simp [Env.setLazyTop]

/-- Setting the top binding's deferred type keeps the top readings. -/
theorem topReadings_setLazyTop (st : MState) (E : Env) (lz : Option (Value × List Value × Nat)) :
    DecideScope.topReadings { st with env := E.setLazyTop lz } = DecideScope.topReadings { st with env := E } := by
  cases lz with
  | none => rfl
  | some z =>
    simp only [DecideScope.topReadings, Env.setLazyTop, Array.back?_eq_getElem?, Array.size_modify]
    rw [Array.getElem?_modify]
    split
    · congr 1
      cases E[E.size - 1]? with
      | none => rfl
      | some fr =>
        simp only [Option.map_some]
        congr 1
        refine congrArg some ?_
        apply List.ext_getElem
        · simp
        · intro i h₁ h₂
          simp only [List.getElem_map, Array.getElem_toList, Array.getElem_modify]
          split <;> rfl
    · simp

/-- **An untyped, unerased `let` whose right-hand side is a CALL, at `evalCore`, in general, at every tail flag**
(lead26, docs/31 D183): `letIn_coreU` with the deferral; the binding is pushed at the call's type (`LetPushG`) or,
where the call came back with none, at the pair it recorded (`LetLazyPushG`), whose meaning is the reference's result
type by the call's own conclusion (`OutL`'s `LaterOk`, the lead's ruling on D180). -/
theorem letCall_coreU (hDS : DeclOfScopeG) (hPu : LetPushG) (hLP : Machine.LaterPiG) (hPL : LetLazyPushG) (hDr : LetDropG) (hTK : TypedKeptG)
    (hVC : ValsCongrA) (hDF : DeepFitG K) (hcl : MachineClean) (hQB : QuietDropTopBindG) (hc : Strict.FundCtx K) {ρ : Assignment} {m : Nat} {x : Hint} {f : Term} {as : List Term}
    {hd : Bool} {w : Term} (ih : IH K φ (m + 3)) :
    CoreSimK K ρ φ (m + 1) (.letIn x (.call f as hd) w) (fun st => 0 < st.env.size ∧ st.deferCallTy = false) (· = false) := by
  intro st st' typed hint v T? s π hue ⟨hne, hdfz⟩ hty hm _ htn htd hcd hp hrt hr hS hv hab het hcho hhb hec hnh hfl hok hD given hgc bh h
  subst hty
  obtain ⟨du, st₀, st₁, stB, st₂, st₃, v₀, r, T₀, p, lz, bh₁, bh₂, bh₃, hk₀, hm₀, htn₀, htd₀, htdB, hru, hdu,
    hlz, hkB, hmeB, htnB, hrw, hrd, hk₃, hme₃', hD₁, hD₂, hwt₀, hroot⟩ :=
    Machine.letCallInvU m x f as hd w hint st st' bh v T? K.D htn htd hD h
  -- the tail's hint, on both sides: the `let`'s in tail position, none out of it
  have hth := tailHint_hintM K ρ st.curTail hint
  have hHb := hintBelow_ite st.curTail hhb
  obtain ⟨habu, habw⟩ := absBelow_letIn hab
  have hnhu : (Term.call f as hd).hasHolePrim = false := by
    have e := hnh; simp only [Term.hasHolePrim, Bool.or_eq_false_iff] at e ⊢; exact e.1
  have hnhw : w.hasHolePrim = false := by simp [Term.hasHolePrim] at hnh; exact hnh.2
  have hsz₀ : st₀.env.size = st.env.size := (ColumnC.size_of_erase hk₀.env).symm
  -- the reference's run of the `let` succeeds (the untyped entry condition)
  have hok' := hok rfl
  rw [runT_letIn _ _ x _ w s hfl] at hok'
  have hoku : (runT K ρ φ false (.plain TyM.err) (.call f as hd) s).isSome := by
    revert hok'; simp only [bind, Option.bind]; cases runT K ρ φ false (.plain TyM.err) (.call f as hd) s <;> simp
  -- the call starts clean, and returns a clean value and type and a clean deferred record (`MachineClean.eval` at its
  -- run)
  have hec₀ := hec.of_kern hk₀
  have habu₀ : (Term.call f as hd).absBelow st₀.absTy.size := by rw [← hk₀.absTy]; exact habu
  obtain ⟨hcl₁, hcv₀, hcT₀, hcz, hvr₀⟩ := eval_clean hcl hec₀.clean ⟨habu₀, hec.refOk.1, embOk_bbr hec.vals.1⟩ (optTyClean_none _) hru
  -- the step for `u`
  have hOu := (ih m (by omega) K.Δ ρ).1 K.uc (.call f as hd) st₀ st₁ false none v₀ T₀ s π (hue.mono (by omega)) (hm.of_kern hk₀ hm₀) (fun e => by cases e)
    (by omega) (.inl htd₀) (hp.of_kern hk₀) (hrt.of_kern hk₀) (hr.of_kern hk₀) hS hv.1 habu₀
    ((het.sub (fun σ hσ => by rw [Term.anyAtom, hσ, Bool.true_or])).of_absTy hk₀.absTy.symm) (hcho.of_imp (fun _ h => by simp_all [Ochr.Term.headOnlyN])) (hintBelow_none _)
    ⟨hec₀.clean, hec.vals.1, HintClean.none _⟩ hnhu
    (fun _ => by rw [htn₀]; exact hoku) hD₁ none (optTyClean_none _) bh₁ hru
  rw [htn₀] at hOu
  obtain ⟨⟨ρ₁, Δ₁, π₁, ru, s₁, he₁, hxu, hmu, hau, hlu, hp₁, hr₁, hlat, hglu, hTu⟩, hK₁, hkind₁⟩ := hOu
  have hxu' : runT K ρ φ false (.plain TyM.err) (.call f as hd) s = some (ru, s₁) := hxu
  obtain ⟨hgu, hlabu, hlouu, hS₁⟩ := Strict.fund_all hc _ (valsP_of_E hv.1) false (.plain TyM.err) s s₁ ru hS hxu'
  have hm₁ : ModeR st₁ := (hm.of_kern hk₀ hm₀).of_kept hK₁
  have hsz₁ := hK₁.size
  have htop₁ := hK₁.top
  have hne₁ : 0 < st₁.env.size := by omega
  -- the value fits its reading at the new binding: the deep fit, DERIVED (docs/31 D397)
  have hfit : FitsAt K.D K.Γ (DecideScope.topReadings st₁) du v₀ :=
    fitsAt_unchecked hDF (hp.of_kern hk₀) hru hk₀ htop₁ hdu (scopeOf_rel hr) hxu' hgu hmu hne₁ hp₁
      (Machine.rootFit_of_root hroot)
  -- the push, on both sides: at the call's type, or at the type the call recorded for later, which means the
  -- reference's result type (the call's `LaterOk`, read where the checker reads the record)
  obtain ⟨hpB, hrB⟩ : Pre { K with Δ := Δ₁ } ρ₁ stB ∧
      Rel { K with Δ := Δ₁ } ρ₁ φ π₁ stB (pushBindShaped s₁ { ty := ru.2, val := fun _ => ru.1, decl := du }) := by
    rcases hlz with ⟨hdf₀, ⟨rfl, hnr⟩ | ⟨caps, hs, ds, cod, rd, ws, rfl, hrec, rfl⟩⟩ | ⟨hdf₀, rfl, hT₀s⟩
    · -- no type came back only where the record is a Π-type (`LaterPiG`), which the `let` would have deferred
      have hT : T₀ = none → ru.2.m = TyM.err := fun e => by
        subst e
        obtain ⟨caps, hs, ds, cod, rd, ws, hrec⟩ := hLP K ρ m f as hd st₀ st₁ bh₁ v₀ (hp.of_kern hk₀) hwt₀ hdf₀ hru
        exact absurd hrec (hnr caps hs ds cod rd ws rfl)
      exact hPu { K with Δ := Δ₁ } ρ₁ φ π₁ st₁ stB v₀ T₀ x p du ru s₁ hne₁ (hue.below.mono (by omega)) hp₁ hr₁ hS₁ hmu hau hT hlu
        hgu hlabu hlouu hfit hkind₁ hcT₀ hkB
    · have hz := hlat ⟨f, as, hd, rfl⟩ hdf₀ caps hs ds cod rd ws hrec
      exact hPL { K with Δ := Δ₁ } ρ₁ φ π₁ st₁ stB v₀ x p du _ ru s₁ hz hne₁ hp₁ hr₁ hS₁ hmu hlu
        hgu hlabu hlouu hfit (hcz _ _ hrec).1 (fun w hw => ((hcz _ _ hrec).2 w hw).1) hkB
    · -- main's D132: a call the pre-pass erases is not deferred; it runs wanted with the flag clear, so a missing type
      -- reads as the reference's `err` (the call's own `OutL`). Since D158 no type missing: the `let` binds at a type
      exact hPu { K with Δ := Δ₁ } ρ₁ φ π₁ st₁ stB v₀ T₀ x p du ru s₁ hne₁ (hue.below.mono (by omega)) hp₁ hr₁ hS₁ hmu hau
        (fun hn => absurd hT₀s (by rw [hn]; decide)) hlu
        hgu hlabu hlouu hfit hkind₁ hcT₀ hkB
  -- the pushed state is clean: the push lemma, then the deferred record's lemma (both PROVED), the record clean by
  -- `MachineClean.eval` at the call's run
  have hclB : StClean stB := by
    refine StClean.of_kern hkB ?_
    refine StClean.setLazyTop (st := { st₁ with env := Env.pushBindE st₁.env x T₀ v₀ p du })
      (hcl₁.pushBindE hcv₀ hcT₀ hvr₀) fun z hz => ?_
    rcases hlz with ⟨-, ⟨rfl, -⟩ | ⟨caps, hs, ds, cod, rd, ws, -, hrec, rfl⟩⟩ | ⟨-, rfl, -⟩
    · cases hz
    · cases hz; exact hcz _ _ hrec
    · cases hz
  have hSB : Strict.SGood K.dm K.Γ φ (pushBindShaped s₁ { ty := ru.2, val := fun _ => ru.1, decl := du }) := by
    by_cases hs₁ : s₁.env = []
    · rw [Strict.pushBindShaped_nil _ _ hs₁]; exact hS₁
    · exact Strict.sgood_pushBindShaped hS₁ _ rfl hgu hlabu hlouu hs₁
  have hpb : pushBindShaped s₁ { ty := ru.2, val := fun _ => ru.1, decl := K.D.declOf (scopeOf s) (.call f as hd) } =
      pushBindShaped s₁ { ty := ru.2, val := fun _ => ru.1, decl := du } := by
    rw [scopeOf_rel hr, hdu]
  -- the reference's tail succeeds
  have hokw : (runT K ρ φ st.curTail (hintM K ρ (if st.curTail then hint else none)) w
      (pushBindShaped s₁ { ty := ru.2, val := fun _ => ru.1, decl := du })).isSome := by
    revert hok'; simp only [bind, Option.bind]; rw [hxu']; simp only; rw [hpb, hth]
    cases runT K ρ φ st.curTail (hintM K ρ (if st.curTail then hint else none)) w (pushBindShaped s₁ { ty := ru.2, val := fun _ => ru.1, decl := du })
      <;> simp
  -- the hint the tail is handed means the same at the extended context
  have hHM : hintM { K with Δ := Δ₁ } ρ₁ (if st.curTail then hint else none) =
      hintM K ρ (if st.curTail then hint else none) :=
    hintM_congrA (n := st₀.absTy.size) (by rw [← hk₀.absTy]; exact hHb) he₁.agree
  -- the step for `w`, at the extended context
  have hszB : stB.env.size = st₁.env.size := by
    rw [← ColumnC.size_of_erase hkB.env]; show (Env.setLazyTop _ lz).size = _
    rw [size_setLazyTop]; exact size_pushBindE _ _ _ _ _ _
  obtain ⟨fr₁, hfr₁⟩ : ∃ fr₁, st₁.env[st₁.env.size - 1]? = some fr₁ :=
    ⟨_, Array.getElem?_eq_getElem (by omega : st₁.env.size - 1 < st₁.env.size)⟩
  have htopB : DecideScope.topReadings stB = du :: DecideScope.topReadings st := by
    rw [← ColumnC.topReadings_kern hkB, topReadings_setLazyTop, ColumnC.topReadings_pushBindE hfr₁, htop₁, ColumnC.topReadings_kern hk₀.symm]
  have hDst : DecTab K.D st := DecTab.of_kern hk₀.symm (hD₁.back (hru.grows (grows_eval _ _ _ _)))
  have hgB : TablesGrow st stB := (Machine.TablesGrow.of_kern hk₀).trans ((hru.grows (grows_eval _ _ _ _)).trans
    (TablesGrow.of_kern_env hkB))
  have htdB' : stB.tailDecl = none ∨
      (stB.tailDecl = some (K.D.declOf (DecideScope.topReadings stB) w) ∧ ReadsAt stB w) :=
    -- RULING-82-READS, as at the typed `let`
    .inr ⟨by
        rw [htdB, hcd.1, htopB, letTailDeclStart_of hDS K.D st _ x _ w hDst
          (let ⟨f, b, d, s', hr⟩ := hcd.2; ⟨f, d, b, s', hr⟩), hdu],
      readsAt_letBody hDS hDst hcd.2 hgB (by rw [htopB, hdu])⟩
  have habB : st.absTy.size ≤ stB.absTy.size := by
    have := he₁.abs; rw [← hkB.absTy]; rw [← hk₀.absTy] at this; exact this
  have hagree : ∀ σ, w.anyAtom (· == .abs σ) = true → AgreeA K Δ₁ ρ ρ₁ σ := fun σ hσ => by
    have hσ' : σ < st₀.absTy.size := by rw [← hk₀.absTy]; exact habw σ hσ
    obtain ⟨a, d⟩ := he₁.agree σ hσ'
    exact ⟨a.symm, d.symm⟩
  have hOw := (ih m (by omega) Δ₁ ρ₁).1 K.uc w stB st₂ false _ r T? _ π₁ (hue.mono (by omega)) (hm₁.of_modeEq hmeB hkB.liveScope)
    (fun e => by cases e) (by omega) htdB'
    hpB ((hrt.of_kern hk₀).move (by rw [← hkB.recStack]; exact hK₁.stack) (by rw [← hkB.absTy]; exact he₁.abs)
      fun σ hσ => (he₁.agree σ hσ).1) hrB hSB (hVC K Δ₁ ρ ρ₁ φ w hagree hv.2) (absBelow_mono habw habB)
    ((hTK.1 _ _ _ _ _ { K with Δ := K.Δ } ρ π st₀ st₁ bh₁ (v₀, T₀) ρ₁ Δ₁ π₁ w none (some (v₀, T₀)) (hp.of_kern hk₀) hru he₁ hp₁
      ((het.sub (fun σ hσ => by simp [Term.anyAtom, hσ])).of_absTy hk₀.absTy.symm)).of_absTy
      (show stB.absTy = st₁.absTy from hkB.absTy.symm)) (hcho.of_imp (fun _ h => by simp_all [Ochr.Term.headOnlyN])) (hHb.mono habB)
    ⟨hclB, hec.vals.2, (HintClean.ite st.curTail hec.hintC).mono habB⟩ hnhw
    (fun _ => by rw [htnB, hHM, ← runT_congrA K Δ₁ ρ ρ₁ φ _ w _ _ hagree]; exact hokw) hD₂ none (optTyClean_none _) bh₂ hrw
  replace hOw := outGK_of_outLK hOw
  rw [htnB, hHM] at hOw
  obtain ⟨⟨ρ₂, Δ₂, π₂, rw', s₂, he₂, hxw, hmw, haw, hlw, hp₂, hr₂, hglw, hTw⟩, hK₂, hkind₂⟩ := hOw
  -- the records stay loan-free across `w`'s run (the third fact), so the drop's run starts at its anchor
  have hRL₂ : Machine.RefsLF (st₂.withTempT r T?) :=
    (Machine.keepsTemps_eval Machine.machineTemps _ _ _ _ _ _ _ _ _ (refsLF_of_clean hclB) hrw).2
  have hxw' : runT K ρ φ st.curTail (hintM K ρ (if st.curTail then hint else none)) w
      (pushBindShaped s₁ { ty := ru.2, val := fun _ => ru.1, decl := du }) = some (rw', s₂) := by
    rw [runT_congrA K Δ₁ ρ ρ₁ φ _ w _ _ hagree]; exact hxw
  obtain ⟨-, -, -, hS₂⟩ := Strict.fund_all hc w (valsP_of_E hv.2) st.curTail _ _ s₂ rw' hSB hxw'
  have hsz₂ := hK₂.size
  have hne₂ : 0 < st₂.env.size := by omega
  -- the drop
  obtain ⟨s₃, hLD, htt, ⟨hga, hgl⟩, hP₃, hR₃, hme₃, hsz₃, htop₃, hrs₃, hgs₃, hls₃⟩ := hDr { K with Δ := Δ₂ } ρ₂ φ π₂ (st₂.withTempT r T?) st₃ s₂ m bh₃
    (fun k hk => ih k (by omega)) -- lead170 (ruling (3)): the induction hypothesis at the drop's fuel
    (by rw [size_withTempT]; exact hne₂) hp₂ hr₂ hS₂
    -- lead154 (row 9): untyped, the reference's drop is an entry condition: its run of the whole `let` succeeds
    (fun _ hl => by
      have hok'' := hok rfl
      rw [runT_letIn _ _ x _ w s hfl, hxu'] at hok''
      simp only [bind, Option.bind] at hok''
      rw [hpb, hth, hxw'] at hok''
      exact letDrop_of_isSome (x := rw') hok'' hl) hrd
  obtain rfl : v = r := popped_of_topTemps hne₂ htt hk₃
  have hext : Ext K ρ π st st' ρ₂ Δ₂ π₂ :=
    (he₁.congr hk₀.absTy hk₀.nextLoan hkB.absTy hkB.nextLoan).trans
      ((he₂.grow hga hgl).congr rfl rfl (by rw [hk₃.absTy]; rfl) (by rw [hk₃.nextLoan]; rfl))
  have hW : ModeEq st₂ (st₂.withTempT v T?) := ⟨rfl, rfl, rfl, rfl⟩
  have hkept : Kept st st' := by
    refine ⟨hm₀.trans (hK₁.mode.trans (hmeB.trans (hK₂.mode.trans
      (hW.trans (hme₃.trans hme₃'))))), ?_, ?_, ?_, ?_⟩
    · have e1 := ColumnC.size_of_erase hk₃.env
      rw [size_withTempT] at e1 hsz₃
      omega
    · rw [← topReadings_withTempT st' v T?, ← ColumnC.topReadings_kern hk₃, htop₃, topReadings_withTempT,
        hK₂.top, htopB]
      rfl
    · show (st'.withTempT v T?).recStack = st.recStack
      rw [← hk₃.recStack, hrs₃]; show st₂.recStack = st.recStack
      rw [hK₂.stack, ← hkB.recStack]; show st₁.recStack = st.recStack
      rw [hK₁.stack, ← hk₀.recStack]
    · show (st'.withTempT v T?).liveScope = st.liveScope
      rw [← hk₃.liveScope, hls₃]; show st₂.liveScope = st.liveScope
      rw [hK₂.live, ← hkB.liveScope]; show st₁.liveScope = st.liveScope
      rw [hK₁.live, ← hk₀.liveScope]
  -- the goal's meaning: kept by the drop and the push (equal goals), carried by the two sub-runs' clauses
  have hgoal : hintM { K with Δ := Δ₂ } ρ₂ st'.goal = hintM K ρ st.goal := by
    have e1 : st'.goal = st₂.goal := by
      show (st'.withTempT v T?).goal = (st₂.withTempT v T?).goal
      rw [← hk₃.goal, hgs₃]
    rw [e1, hglw, ← hkB.goal]
    show hintM { K with Δ := Δ₁ } ρ₁ st₁.goal = _
    rw [hglu, ← hk₀.goal]
  refine ⟨⟨ρ₂, Δ₂, π₂, rw', s₃, hext, ?_, hmw, haw, hlw, hP₃.of_kern hk₃, hR₃.of_kern hk₃, hgoal,
    -- the twelfth change, as at `letIn_coreU`; the binding pushed with its deferred record (no temporary moved)
    (((TempsMean.of_kern (Kern.rfl' _) hk₀ (TempsMean.refl K ρ φ π st)).trans' (hTu.trans'
      ((TempsMean.of_kern (Kern.rfl' _) hkB (TempsMean.of_tempAt fun f i w hw => by
          rw [Machine.tempAtM_setLazyTop]; exact tempAtM_pushBindE hw)).trans' (hTw.trans'
      (TempsMean.withTempT.trans' (TempsMean.of_kern (Kern.rfl' _) hk₃
        (tempsMean_of_quiet_same (hQB m) hRL₂ hrd))))))).pop
      (profM_le_of_evalCore (refsLF_of_clean hec.clean) h))⟩, hkept, hkind₂⟩
  -- the reference's `let`: its tail runs at the tail's hint
  rw [runT_letIn _ _ x _ w s hfl, hxu']
  simp only [bind, Option.bind]
  rw [hpb, hth, hxw']
  exact letDrop_eval hLD rw'

/-- **The step for an untyped `let` whose right-hand side is not a call, the table reading it as decided data, in
general, at every tail flag**, with what the run keeps (docs/31 D180). ASSUMES 4 facts: `DeclOfScopeG` (the decision procedure; until lead82 `LetTailDecl`, DELETED),
`LetPushG`, `LetDropG` (each part checker, part model), `ValsCongrA` (model); and `Strict.FundCtx K`; and `MachineClean` (lead55, docs/31 D312: at the sub-runs, so each sub-term starts clean). The inversion
(`Machine.letInvDUn`) is proved; D124's fact at this site (`HintSites.UntypedLetTailNoHint`, proved) is no longer
used: the restated inversion carries it. -/
theorem stepLetIn_untyped (hDS : DeclOfScopeG) (hPu : LetPushG)
    (hDr : LetDropG) (hTK : TypedKeptG) (hVC : ValsCongrA) (hDF : DeepFitG K) (hcl : MachineClean) (hQB : QuietDropTopBindG) (hc : Strict.FundCtx K) :
    ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (x : Hint) (u w : Term), (∀ f as hd, u ≠ .call f as hd) →
      EvalSimK { K with Δ := Δ } ρ φ n (.letIn x u w)
        (fun st => (0 < st.env.size ∧ st.deferCallTy = false) ∧ K.D.declOf (DecideScope.topReadings st) (.letIn x u w) ≠ .any ∧
          (K.D.declOf (DecideScope.topReadings st) (.letIn x u w)).isProof = false)
        (· = false) := by
  intro n ih Δ ρ x u w hnc
  by_cases hn : n < 3
  · intro st st' typed hint v T? s π hue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ given _ bh h
    exact absurd h (Machine.evalLow n typed _ hint st st' bh _ hn (fun w e => by cases e))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 2 := ⟨n - 3, by omega⟩
  have hc' : CoreSimK { K with Δ := Δ } ρ φ (m + 1) (.letIn x u w)
      (fun st => (0 < st.env.size ∧ st.deferCallTy = false) ∧ K.D.declOf (DecideScope.topReadings st) (.letIn x u w) ≠ .any ∧
        (K.D.declOf (DecideScope.topReadings st) (.letIn x u w)).isProof = false) (· = false) :=
    fun st st' typed hint v T? s π hue hP => letIn_coreU (K := { K with Δ := Δ }) hDS hPu hDr hTK hVC (hDF.withΔ Δ) hcl hQB ⟨hc.globals, hc.sorts⟩
      hnc ih st st' typed hint v T? s π hue hP.1
  exact eval_of_coreK (K := { K with Δ := Δ }) Machine.evalInvD
    (fun a b hk hf ha => ⟨⟨by rw [← ColumnC.size_of_erase hk.env]; exact ha.1.1, hf⟩,
      by rw [← ColumnC.topReadings_kern hk]; exact ha.2⟩)
    (fun w e => by cases e) (fun f as h e => by cases e) (fun st hst => hst.2) hc'

/-- A step proved for typed runs and for untyped runs on one class of states is the step for both. -/
theorem evalSimK_of_typed_untyped {K : RunCtx} {ρ : Assignment} {φ : Future} {n : Nat} {t : Term} {P : MState → Prop}
    (h₁ : EvalSimK K ρ φ n t P (· = true)) (h₂ : EvalSimK K ρ φ n t P (· = false)) : EvalSimK K ρ φ n t P := by
  intro st st' typed hint v T? s π hue hP _
  cases typed
  · exact h₂ st st' false hint v T? s π hue hP rfl
  · exact h₁ st st' true hint v T? s π hue hP rfl

/-- **The step for `u; w`, typed or untyped, at every tail flag, where the table reads it as decided data**
(docs/31 D180): `stepSeq_typed` with `stepSeq_untyped`. ASSUMES 3 facts: `SeqTailDecl` (table), `DropValueG`
(mixed), `ValsCongrA` (model); and `Strict.FundCtx K`; and `MachineClean` (lead55, docs/31 D312: at the sub-runs, so each sub-term starts clean). What `StepSeq` lacks beyond it is the erased wrapper (a
sequence the table reads as `.any`, a proof, or erased; D158). -/
theorem stepSeq_unerased (hST : SeqTailDecl K.D) (hDV : DropValueG) (hTK : TypedKeptG) (hVC : ValsCongrA) (hcl : MachineClean)
    (hc : Strict.FundCtx K) :
    ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (u w : Term),
      EvalSimK { K with Δ := Δ } ρ φ n (.seq u w)
        (fun st => 0 < st.env.size ∧ K.D.declOf (DecideScope.topReadings st) (.seq u w) ≠ .any ∧
          (K.D.declOf (DecideScope.topReadings st) (.seq u w)).isProof = false) :=
  -- lead90: the quiet discard is the other lane's theorem (`quietDropValueG`, PROVED), no longer a hypothesis
  fun n ih Δ ρ u w => evalSimK_of_typed_untyped (stepSeq_typed hST hDV hTK hVC hcl quietDropValueG hc n ih Δ ρ u w)
    (stepSeq_untyped hST hDV hTK hVC hcl quietDropValueG hc n ih Δ ρ u w)

/-- **The step for `let x = u; w`, typed, or untyped with `u` not a call, at every tail flag, where the table reads
it as decided data** (docs/31 D180): `stepLetIn_typed` with `stepLetIn_untyped`. ASSUMES 4 facts: `DeclOfScopeG`
(table), `LetPushG`, `LetDropG` (mixed), `ValsCongrA` (model); and `Strict.FundCtx K`; and `MachineClean` (lead55, docs/31 D312: at the sub-runs, so each sub-term starts clean). What `StepLetIn` lacks beyond
it: the untyped `let` of a call (its deferred type, D180) and the erased wrapper (D158). -/
theorem stepLetIn_unerased (hDS : DeclOfScopeG) (hPu : LetPushG) (hDr : LetDropG) (hTK : TypedKeptG) (hVC : ValsCongrA)
    (hFT : EvalFitsT) (hDF : DeepFitG K) (hcl : MachineClean) (hQB : QuietDropTopBindG) (hc : Strict.FundCtx K) :
    ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (x : Hint) (u w : Term), (∀ f as hd, u ≠ .call f as hd) →
      EvalSimK { K with Δ := Δ } ρ φ n (.letIn x u w)
        (fun st => (0 < st.env.size ∧ st.deferCallTy = false) ∧ K.D.declOf (DecideScope.topReadings st) (.letIn x u w) ≠ .any ∧
          (K.D.declOf (DecideScope.topReadings st) (.letIn x u w)).isProof = false) :=
  fun n ih Δ ρ x u w hnc => evalSimK_of_typed_untyped (stepLetIn_typed hDS hPu hDr hTK hVC hFT hcl hQB hc n ih Δ ρ x u w)
    (stepLetIn_untyped hDS hPu hDr hTK hVC hDF hcl hQB hc n ih Δ ρ x u w hnc)

/-- **The step for an untyped `let` whose right-hand side is a call, in general, at every tail flag** (docs/31 D183).
ASSUMES 5 facts: `DeclOfScopeG` (the decision procedure; until lead82 `LetTailDecl`, DELETED), `LetPushG`, `LetLazyPushG`, `LetDropG` (mixed), `ValsCongrA` (model); and
`Strict.FundCtx K`; and `MachineClean` (lead55, docs/31 D312: at the sub-runs, so each sub-term starts clean). The inversion (`Machine.letCallInvU`) is proved; the deferred type's meaning is the call's own
conclusion (`OutL`). -/
theorem stepLetIn_untypedCall (hDS : DeclOfScopeG) (hPu : LetPushG) (hLP : Machine.LaterPiG) (hPL : LetLazyPushG) (hDr : LetDropG) (hTK : TypedKeptG)
    (hVC : ValsCongrA) (hDF : DeepFitG K) (hcl : MachineClean) (hQB : QuietDropTopBindG) (hc : Strict.FundCtx K) :
    ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (x : Hint) (f : Term) (as : List Term) (hd : Bool) (w : Term),
      EvalSimK { K with Δ := Δ } ρ φ n (.letIn x (.call f as hd) w)
        (fun st => (0 < st.env.size ∧ st.deferCallTy = false) ∧ K.D.declOf (DecideScope.topReadings st) (.letIn x (.call f as hd) w) ≠ .any ∧
          (K.D.declOf (DecideScope.topReadings st) (.letIn x (.call f as hd) w)).isProof = false)
        (· = false) := by
  intro n ih Δ ρ x f as hd w
  by_cases hn : n < 3
  · intro st st' typed hint v T? s π hue _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ given _ bh h
    exact absurd h (Machine.evalLow n typed _ hint st st' bh _ hn (fun w e => by cases e))
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 + 2 := ⟨n - 3, by omega⟩
  have hc' : CoreSimK { K with Δ := Δ } ρ φ (m + 1) (.letIn x (.call f as hd) w)
      (fun st => (0 < st.env.size ∧ st.deferCallTy = false) ∧ K.D.declOf (DecideScope.topReadings st) (.letIn x (.call f as hd) w) ≠ .any ∧
        (K.D.declOf (DecideScope.topReadings st) (.letIn x (.call f as hd) w)).isProof = false) (· = false) :=
    fun st st' typed hint v T? s π hue hP => letCall_coreU (K := { K with Δ := Δ }) hDS hPu hLP hPL hDr hTK hVC (hDF.withΔ Δ)
      hcl hQB ⟨hc.globals, hc.sorts⟩ ih st st' typed hint v T? s π hue hP.1
  exact eval_of_coreK (K := { K with Δ := Δ }) Machine.evalInvD
    (fun a b hk hf ha => ⟨⟨by rw [← ColumnC.size_of_erase hk.env]; exact ha.1.1, hf⟩,
      by rw [← ColumnC.topReadings_kern hk]; exact ha.2⟩)
    (fun w e => by cases e) (fun f as h e => by cases e) (fun st hst => hst.2) hc'

/-- **The step for every `let x = u; w`, typed or untyped, at every tail flag, where the table reads it as decided
data** (docs/31 D183): `stepLetIn_typed`, `stepLetIn_untyped` and `stepLetIn_untypedCall`. ASSUMES 7 facts (lead27,
D185, added the two fits): `DeclOfScopeG` (the decision procedure; until lead82 `LetTailDecl`, DELETED), `LetPushG`, `LetLazyPushG`, `LetDropG` (mixed), `ValsCongrA`
(model), `EvalFitsT` (checker), `DeepFitG` (the deep fit's five named facts, docs/31 D397; it replaced `EvalFitsU`); and `Strict.FundCtx K`; and `MachineClean` (lead55, docs/31 D312: at the sub-runs, so each sub-term starts clean).
What `StepLetIn` lacks beyond it is the erased wrapper (D158). -/
theorem stepLetIn_unerasedAll (hDS : DeclOfScopeG) (hPu : LetPushG) (hLP : Machine.LaterPiG) (hPL : LetLazyPushG) (hDr : LetDropG) (hTK : TypedKeptG)
    (hVC : ValsCongrA) (hFT : EvalFitsT) (hDF : DeepFitG K) (hcl : MachineClean) (hc : Strict.FundCtx K) :
    ∀ n, IH K φ n → ∀ (Δ : Nat → TyS) (ρ : Assignment) (x : Hint) (u w : Term),
      EvalSimK { K with Δ := Δ } ρ φ n (.letIn x u w)
        (fun st => (0 < st.env.size ∧ st.deferCallTy = false) ∧ K.D.declOf (DecideScope.topReadings st) (.letIn x u w) ≠ .any ∧
          (K.D.declOf (DecideScope.topReadings st) (.letIn x u w)).isProof = false) := by
  -- lead90: the quiet drop is the other lane's theorem (`quietDropTopBindG`, PROVED), no longer a hypothesis
  have hQB : QuietDropTopBindG := quietDropTopBindG
  intro n ih Δ ρ x u w
  by_cases hcall : ∃ f as hd, u = .call f as hd
  · obtain ⟨f, as, hd, rfl⟩ := hcall
    exact evalSimK_of_typed_untyped (stepLetIn_typed hDS hPu hDr hTK hVC hFT hcl hQB hc n ih Δ ρ x _ w)
      (stepLetIn_untypedCall hDS hPu hLP hPL hDr hTK hVC hDF hcl hQB hc n ih Δ ρ x f as hd w)
  · exact stepLetIn_unerased hDS hPu hDr hTK hVC hFT hDF hcl hQB hc n ih Δ ρ x u w (fun f as hd e => hcall ⟨f, as, hd, e⟩)

end

end Ochr.Meaning.Steps.Form.Master
