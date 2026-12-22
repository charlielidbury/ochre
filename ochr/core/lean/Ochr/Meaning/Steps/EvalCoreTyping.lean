import Ochr.Meaning.Steps.MasterDepth

/-!
# `eval` around `evalCore`, handing the core the typing flag (lead154)

`eval_of_coreK` (Master.lean) closes a core in the `CoreSimK` form into the step's `EvalSimK`; its entry predicate is
moved from the evaluation's entry to the core's by `Kern` (and the cleared deferral flag), which does not carry the
`typing` flag, since the wrapper itself sets it between the two (`evalAt`: `typing := typed`). `eval_of_coreK_typing`
is `eval_of_coreK` whose transport of the entry predicate is also handed `st₀.typing = typed` (`evalInvD_typing`:
`Machine.evalInvD`'s proof keeping the conjunct `evalAt_invF` already proves), so a core can state, in its own entry
predicate, that the flag is the run's (the `let`'s core: `LetDropG`'s entry condition, `OPEN.md` row 9).
-/

namespace Ochr.Meaning.Steps.Machine

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.DecideScope Ochr.Meaning.Steps.Slice
open Ochr.Meaning.Steps.Form Ochr.Meaning.Steps.Form.Master

/-- **`EvalInvD` with the typing flag at `evalCore`'s entry** (PROVED: `evalInvD`'s proof, keeping `evalAt_invF`'s
conjunct `st₀.typing = typed`). -/
theorem evalInvD_typing (n : Nat) (typed : Bool) (t : Term) (hint : Option Value) {given : Option Value}
    (st st' : MState) (bh : Nat) (v : Value) (T? : Option Value) (D : Decisions)
    (hm : ModeR st) (hD : DecTab D st') (hv : ∀ w, t ≠ .val w) (hc : ∀ f as h, t ≠ .call f as h)
    (hany : D.declOf (DecideScope.topReadings st) t ≠ .any) (hpr : (D.declOf (DecideScope.topReadings st) t).isProof = false)
    (htd : st.tailDecl = none ∨ st.tailDecl = some (D.declOf (DecideScope.topReadings st) t))
    (h : Runs (Ochr.eval (n + 2) typed t hint given) st bh (v, T?) st') :
    ∃ (st₀ st₁ : MState) (bh' : Nat), Kern st st₀ ∧ Form.ModeEq st st₀ ∧ st₀.curTail = st.tailNext ∧
      st₀.tailNext = false ∧ st₀.tailDecl = none ∧ st₀.curDecl = some (D.declOf (DecideScope.topReadings st₀) t) ∧
      Runs (Ochr.evalCore n typed t hint given) st₀ bh' (v, T?) st₁ ∧ Kern st₁ st' ∧ Form.ModeEq st₁ st' ∧
      st₀.deferCallTy = false ∧ st₀.typing = typed := by
  have hDst : DecTab D st := DecTab.back hD (Runs.grows (grows_eval _ _ _ _) h)
  rw [Ochr.eval.eq_1] at h
  obtain ⟨sa, ba, sb, hla, hna, hlb⟩ := Runs.located_inv h
  obtain ⟨ba', hat⟩ := Runs.noteValue_inv hna
  have hka := hla.kern
  obtain ⟨hhe, htde, htne⟩ := hla.tail
  obtain ⟨st₀, st₁, bh', hk₀, hme₀, hct, htn, htd₀, hcd, hcore, hk₁, hme₁, -, hty, -, hdf₀, -, -, -⟩ :=
    evalAt_invF (dd := D.declOf (DecideScope.topReadings st) t) (hhe ▸ hm.headEval) hv hc (htde ▸ htd)
      (fun s b d s' hks hr => by
        have := decTab_declOf_at (DecTab.of_kern (hka.trans hks) hDst) hr
        rw [← this, ColumnC.topReadings_kern (hka.trans hks)]) hany hpr hat
  have hk0 : Kern st st₀ := hka.trans hk₀
  have hsa : Form.ModeEq st { sa with headEval := false } :=
    ⟨hm.headEval, hla.modeEq.copying, hla.modeEq.inPlace, hla.modeEq.erased⟩
  refine ⟨st₀, st₁, bh', hk0, hsa.trans (modeEq_form hme₀).symm, by rw [hct, ← htne], htn, htd₀, ?_, hcore,
    hk₁.trans hlb.kern, (modeEq_form hme₁).trans (modeEq_form hlb.modeEq), hdf₀, hty⟩
  rw [hcd, ColumnC.topReadings_kern hk0]

/-- **`eval` around `evalCore`, the core handed the typing flag** (PROVED): `eval_of_coreK` whose transport of the
entry predicate (`Pe` at the evaluation's entry to `Pc` at the core's) is also given that the core starts with the
run's flag. -/
theorem eval_of_coreK_typing {K : RunCtx} {ρ : Assignment} {φ : Future} {n : Nat} {t : Term}
    {Pe Pc : MState → Prop} {TY : Bool → Prop}
    (hP : ∀ a b typed, TY typed → Kern a b → b.deferCallTy = false → b.typing = typed → Pe a → Pc b)
    (ht : ∀ w, t ≠ .val w) (hcall : ∀ f as h, t ≠ .call f as h)
    (hany : ∀ st, Pe st → K.D.declOf (DecideScope.topReadings st) t ≠ .any ∧
      (K.D.declOf (DecideScope.topReadings st) t).isProof = false) (hc : CoreSimK K ρ φ n t Pc TY) :
    EvalSimK K ρ φ (n + 2) t Pe TY := by
  intro st st' typed hint v T? s π hue hPs hty hm htl htd hp hrt hr hS hv hab het hcho hhb hec hnh hfl hok hD given hgc bh h
  obtain ⟨st₀, st₁, bh', hk₀, hm₀, hct, htn, htd₀, hcd₀, h₀, hk₁, hm₁, hdf₀, hty₀⟩ :=
    evalInvD_typing n typed t hint st st' bh v T? K.D hm hD ht hcall (hany st hPs).1 (hany st hPs).2
      (htd.imp id And.left) h
  have hrd : ReadsAt st₀ t := ReadsAt.of_kern hk₀ (by
    rcases htd with h' | h'
    · exact readsAt_of_eval hm.headEval ht h' h
    · exact h'.2)
  obtain ⟨hc', hkp, hkind⟩ := hc st₀ st₁ typed hint v T? s π (hue.mono (Nat.le_of_eq (ColumnC.size_of_erase hk₀.env)))
    (hP st st₀ typed hty hk₀ hdf₀ hty₀ hPs) hty (hm.of_kern hk₀ hm₀) (fun e => hct.trans (htl e)) htn htd₀ ⟨hcd₀, hrd⟩
    (hp.of_kern hk₀) (hrt.of_kern hk₀) (hr.of_kern hk₀) hS hv
    (by rw [← hk₀.absTy]; exact hab) (het.of_absTy hk₀.absTy.symm) hcho (by rw [← hk₀.absTy]; exact hhb) (hec.of_kern hk₀)
    hnh hfl (by rw [hct]; exact hok) (DecTab.of_kern hk₁.symm hD) given (by rw [← hk₀.absTy]; exact hgc) bh' h₀
  rw [hct] at hc'
  exact ⟨OutG.of_kern hk₀ hk₁ hc', ((Kept.of_kern hk₀ hm₀).trans hkp).trans (Kept.of_kern hk₁ hm₁), hkind⟩

end Ochr.Meaning.Steps.Machine
