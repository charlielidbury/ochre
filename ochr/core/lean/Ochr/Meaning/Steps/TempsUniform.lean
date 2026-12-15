import Ochr.Meaning.Steps.Master
import Ochr.Meaning.Steps.Machine.Temps.All
import Ochr.Meaning.Steps.Machine.Temps.LoanFree
import Ochr.Meaning.Steps.Machine.Temps.Moves

/-!
# The twelfth change by the uniform route (lead88's experiment, RULING-88-4; lead89, the split route)

The clause (`TempsMean`, `TempsMeanBelow F`) across a function of the checker, from the third whole-checker fact
(`Machine.machineTemps`: every function of the machine's mutual block rewrites the temporaries below its role's floor
only by the five named rewrites, `Machine.TSteps`) and a model fact about those rewrites at a waiting temporary. One
lemma per role: the uniform role (`TKeeps`, the whole profile), the call family's `subTop (n+1)` (`callFn`,
`closeCall`, `endBorrowArgs`; `runBody` at `ws.size + 1`), `popFrame`'s `dropLast`, `assignPlace`'s `subTop 1`.
Chaining needs no profile bookkeeping (`TempsMean.trans'`).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-- A position of a state lies within its profile. -/
theorem lt_profM_of_tempAtM {s : MState} {f i : Nat} {w : Value} (h : tempAtM s f i = some w) :
    i < (profM s).getD f 0 := by
  unfold tempAtM at h
  cases hf : s.env[f]? with
  | none => rw [hf] at h; cases h
  | some fr =>
    rw [hf] at h
    have hi := (Array.getElem?_eq_some_iff.1 h).1
    simp [profM, List.getD_eq_getElem?_getD, Array.getElem?_toList, hf, hi]

/-- **Chaining needs no profile bookkeeping** (lead88's finding (1)): the first segment puts each temporary of the entry
at a position of the middle state, which lies within that state's profile. -/
theorem TempsMean.trans' {K : RunCtx} {ρ ρ₁ ρ₂ : Assignment} {φ : Future} {π π₁ π₂ : Nat → Nat} {st st₁ st₂ : MState}
    {Δ₁ Δ₂ : Nat → TyS} (h₁ : TempsMean K ρ φ π st st₁ ρ₁ Δ₁ π₁)
    (h₂ : TempsMean { K with Δ := Δ₁ } ρ₁ φ π₁ st₁ st₂ ρ₂ Δ₂ π₂) : TempsMean K ρ φ π st st₂ ρ₂ Δ₂ π₂ :=
  fun f i w hi hw ho => by
    obtain ⟨w₁, hw₁, hk₁⟩ := h₁ f i w hi hw ho
    obtain ⟨w₂, hw₂, hk₂⟩ := h₂ f i w₁ (lt_profM_of_tempAtM hw₁) hw₁ hk₁.waitOk
    exact ⟨w₂, hw₂, hk₁.trans hk₂⟩

/-- A floored segment followed by a whole one: the floored segment's temporaries are at positions of the middle state. -/
theorem TempsMeanBelow.trans_mean {F : List Nat} {K : RunCtx} {ρ ρ₁ ρ₂ : Assignment} {φ : Future}
    {π π₁ π₂ : Nat → Nat} {st st₁ st₂ : MState} {Δ₁ Δ₂ : Nat → TyS} (h₁ : TempsMeanBelow F K ρ φ π st st₁ ρ₁ Δ₁ π₁)
    (h₂ : TempsMean { K with Δ := Δ₁ } ρ₁ φ π₁ st₁ st₂ ρ₂ Δ₂ π₂) : TempsMeanBelow F K ρ φ π st st₂ ρ₂ Δ₂ π₂ :=
  fun f i w hi hw ho => by
    obtain ⟨w₁, hw₁, hk₁⟩ := h₁ f i w hi hw ho
    obtain ⟨w₂, hw₂, hk₂⟩ := h₂ f i w₁ (lt_profM_of_tempAtM hw₁) hw₁ hk₁.waitOk
    exact ⟨w₂, hw₂, hk₁.trans hk₂⟩

/-- A whole segment followed by a floored one whose floor covers the entry's positions it is asked at. -/
theorem TempsMean.trans_below {F : List Nat} {K : RunCtx} {ρ ρ₁ ρ₂ : Assignment} {φ : Future}
    {π π₁ π₂ : Nat → Nat} {st st₁ st₂ : MState} {Δ₁ Δ₂ : Nat → TyS} (hF : ∀ f, (profM st).getD f 0 ≤ F.getD f 0)
    (h₁ : TempsMean K ρ φ π st st₁ ρ₁ Δ₁ π₁)
    (h₂ : TempsMeanBelow F { K with Δ := Δ₁ } ρ₁ φ π₁ st₁ st₂ ρ₂ Δ₂ π₂) : TempsMean K ρ φ π st st₂ ρ₂ Δ₂ π₂ :=
  fun f i w hi hw ho => by
    obtain ⟨w₁, hw₁, hk₁⟩ := h₁ f i w hi hw ho
    obtain ⟨w₂, hw₂, hk₂⟩ := h₂ f i w₁ (Nat.lt_of_lt_of_le hi (hF f)) hw₁ hk₁.waitOk
    exact ⟨w₂, hw₂, hk₁.trans hk₂⟩

/-! ## The clause across a function, by its role (the positions and rewrites from `machineTemps`) -/

/-- `tempAt` and `tempAtM` are one reading. -/
theorem tempAtM_eq (s : MState) (f i : Nat) : tempAtM s f i = Machine.tempAt s f i := rfl

theorem profM_eq (s : MState) : profM s = Machine.prof s := rfl

/-- **The clause below a floor across a function with a role from that floor** (any role: the anchor `(st, F, prof st)`
is met at the entry; the role's conclusion `RelBelow F` gives the positions and the rewrites). -/
theorem tempsMeanBelow_of_tin {α : Type} {x : M α} {F P' : List Nat} {K : RunCtx} {ρ ρ' : Assignment}
    {φ : Future} {π π' : Nat → Nat} {Δ' : Nat → TyS} {st st' : MState} {b : Nat} {a : α}
    (hk : Machine.TIn st F (Machine.prof st) F P' x) (hF : Machine.PLe F (Machine.prof st))
    (hRL : Machine.RefsLF st) (hr : Runs x st b a st')
    (hTS : ∀ f i w w', tempAtM st f i = some w → WaitOk w → Machine.TSteps w w' → TempKept K ρ φ π ρ' Δ' π' w w') :
    TempsMeanBelow F K ρ φ π st st' ρ' Δ' π' := fun f i w hi hw ho => by
  obtain ⟨f₀, l₀, f₁, l₁, e⟩ := Machine.runAll_of_runs hr
  obtain ⟨-, -, hrel, -⟩ := hk st f₀ l₀ a st' f₁ l₁ ⟨rfl, hF, Machine.RelBelow.refl _ _, hRL⟩ e
  obtain ⟨w', hw', hts⟩ := hrel f i w hi hw
  exact ⟨w', hw', hTS f i w w' hw ho hts⟩

/-- **The uniform role** (lead88): the whole profile. -/
theorem tempsMean_of_keeps {α : Type} {x : M α} (hk : Machine.TKeeps x) {K : RunCtx} {ρ ρ' : Assignment}
    {φ : Future} {π π' : Nat → Nat} {Δ' : Nat → TyS} {st st' : MState} {b : Nat} {a : α}
    (hRL : Machine.RefsLF st) (hr : Runs x st b a st')
    (hTS : ∀ f i w w', tempAtM st f i = some w → WaitOk w → Machine.TSteps w w' → TempKept K ρ φ π ρ' Δ' π' w w') :
    TempsMean K ρ φ π st st' ρ' Δ' π' :=
  tempsMeanBelow_of_tin (hk st _ _) (Machine.PLe.refl _) hRL hr hTS

theorem ple_subTop (k : Nat) (P : List Nat) : Machine.PLe (Machine.subTop k P) P := by
  have := Machine.PLe.subTop_le 0 k (F := Machine.subTop k P) (P := P) (by simpa using Machine.PLe.refl _)
  simpa using this

theorem ple_dropLast (P : List Nat) : Machine.PLe P.dropLast P := by
  refine ⟨by simp, fun f => ?_⟩
  simp only [List.getD_eq_getElem?_getD, List.getElem?_dropLast]
  split <;> simp

/-- **The call family's role** (`callFn`, `closeCall`, `endBorrowArgs` at `n + 1`; `runBody`, `runBodyCore` at
`ws.size + 1`): the head and the arguments are taken off the top frame ABOVE the floor `subTop k` of the entry's
profile, so the clause holds below it. -/
theorem tempsMean_subTop {α : Type} {x : M α} {k : Nat}
    (hk : ∀ s₀ F₀ P₀, Machine.PLe F₀ (Machine.subTop k P₀) → Machine.TIn s₀ F₀ P₀ F₀ (Machine.subTop k P₀) x)
    {K : RunCtx} {ρ ρ' : Assignment} {φ : Future} {π π' : Nat → Nat} {Δ' : Nat → TyS} {st st' : MState} {b : Nat}
    {a : α} (hRL : Machine.RefsLF st) (hr : Runs x st b a st')
    (hTS : ∀ f i w w', tempAtM st f i = some w → WaitOk w → Machine.TSteps w w' → TempKept K ρ φ π ρ' Δ' π' w w') :
    TempsMeanBelow (Machine.subTop k (profM st)) K ρ φ π st st' ρ' Δ' π' :=
  tempsMeanBelow_of_tin (hk st _ _ (Machine.PLe.refl _)) (ple_subTop k _) hRL hr hTS

/-- **`popFrame`'s role** (and `popBody`'s, its `start` at the same anchor): the top frame goes; below it, the clause. -/
theorem tempsMean_dropLast {α : Type} {x : M α}
    (hk : ∀ s₀ F₀ P₀, Machine.PLe F₀ P₀.dropLast → Machine.TIn s₀ F₀ P₀ F₀ P₀.dropLast x)
    {K : RunCtx} {ρ ρ' : Assignment} {φ : Future} {π π' : Nat → Nat} {Δ' : Nat → TyS} {st st' : MState} {b : Nat}
    {a : α} (hRL : Machine.RefsLF st) (hr : Runs x st b a st')
    (hTS : ∀ f i w w', tempAtM st f i = some w → WaitOk w → Machine.TSteps w w' → TempKept K ρ φ π ρ' Δ' π' w w') :
    TempsMeanBelow (profM st).dropLast K ρ φ π st st' ρ' Δ' π' :=
  tempsMeanBelow_of_tin (hk st _ _ (Machine.PLe.refl _)) (ple_dropLast _) hRL hr hTS

/-! ## The quiet operations (lead89, RULING-89-1): the checker-alone hypotheses the uniform half rests on

The third whole-checker fact says a waiting temporary is rewritten by SOME chain of the five named rewrites, never which;
so a model fact about some of them has nothing to stand on (lead89's finding). Instead, ONE checker-alone form per QUIET
operation (one that, outside a private copy, ends, fills and lends but refines, generalises and re-runs nothing on a
waiting value): the value is the SAME, or it held a label and is `⊥`. Its premises are per temporary: the parent vouches
for the temporaries it names (no loan, no mark, no borrow below the root); nothing is claimed of the others (the
discarded value `dropValue` pushes is one). The model clause for these operations is then PROVED from it (unchanged:
case (a) by stability; `⊥`: case (b)). Each is the other lane's to prove (from the proved fact and which rewrites fire
outside a private copy); rows KO01 to KO10. -/

/-- **A quiet operation keeps or ends a waiting temporary** (lead89, RULING-89-1; checker-alone): from a state whose
records hold no loan and no mark, every temporary below the floor `F st` holding no loan, no mark and no borrow below its
root is, after a successful run of `x`, at the same frame and index, and is the SAME value, or held a label and is `⊥`. -/
def KeptOrEnded {α : Type} (x : M α) (F : MState → List Nat) : Prop :=
  ∀ (st : MState) (b : Nat) (a : α) (st' : MState), Machine.RefsLF st → Runs x st b a st' →
    ∀ (f i : Nat) (w : Value), i < (F st).getD f 0 → Machine.tempAt st f i = some w → Machine.LF w →
      w.borrowBelowRoot = false →
      ∃ w', Machine.tempAt st' f i = some w' ∧ (w' = w ∨ ((Value.heldLabel w).isSome ∧ w' = .bot))

/-- The seq's discard, at the whole profile (row KO01). -/
def QuietDropValueG : Prop := ∀ nf v T, KeptOrEnded (Ochr.dropValue nf v T) Machine.prof
/-- The `let`'s drop, at the whole profile (row KO03). -/
def QuietDropTopBindG : Prop := ∀ nf, KeptOrEnded (Ochr.dropTopBind nf) Machine.prof
/-- Ending the borrowers of the top binding's loans, at the whole profile (row KO04). -/
def QuietEndLoansOfTopBindG : Prop := ∀ nf f, KeptOrEnded (Ochr.endLoansOfTopBind nf f) Machine.prof
/-- Ending the borrowers of the top temporary's loans, at the whole profile (row KO02). -/
def QuietEndLoansOfTopTempG : Prop := ∀ nf, KeptOrEnded (Ochr.endLoansOfTopTemp nf) Machine.prof
/-- The borrow's lend, at the whole profile (row KO05). -/
def QuietBorrowPlaceG : Prop := ∀ nf p, KeptOrEnded (Ochr.borrowPlace nf p) Machine.prof
/-- The open after a borrow or a write, at the whole profile (row KO06). -/
def QuietOpenWriteG : Prop := ∀ nf p, KeptOrEnded (Ochr.openWrite nf p) Machine.prof
/-- A join's drop of one moved place, at the whole profile (row KO07). -/
def QuietDropAtJoinG : Prop := ∀ nf q, KeptOrEnded (Ochr.dropAtJoin nf q) Machine.prof
/-- The frame's pop, below the popped frame (`dropLast`; row KO08). -/
def QuietPopFrameG : Prop := ∀ nf, KeptOrEnded (Ochr.popFrame nf) fun s => (Machine.prof s).dropLast
/-- The write, below the value assigned (`subTop 1`; row KO09). -/
def QuietAssignPlaceG : Prop := ∀ nf p, KeptOrEnded (Ochr.assignPlace nf p) fun s => Machine.subTop 1 (Machine.prof s)
/-- The end of a call's arguments' borrows, below the head and the arguments (`subTop (n+1)`; row KO10). -/
def QuietEndBorrowArgsG : Prop :=
  ∀ nf n, KeptOrEnded (Ochr.endBorrowArgs nf n) fun s => Machine.subTop (n + 1) (Machine.prof s)

/-- **The value a successful evaluation returns holds no loan, no mark and no borrow below its root** (lead89,
RULING-89-1; checker-alone; row EV01): where a parent gets the premises of the clause for a value it pushes (a field,
an argument, a head, an arm's value: each an evaluation's returned value). From a clean start, as `EvalErasedFree`
(`MachineClean.lean`, the other lane's, proved so far only under a raised erased flag), at every flag. -/
def EvalRetLFG : Prop :=
  ∀ (n : Nat) (typed : Bool) (t : Term) (hint given : Option Value) (s : MState) (b : Nat) (r : Value × Option Value)
    (s' : MState), StClean s → TermClean s.absTy.size t → HintClean s.absTy.size hint → OptTyClean s.absTy.size given →
      Runs (Ochr.eval n typed t hint given) s b r s' → Machine.LF r.1 ∧ r.1.borrowBelowRoot = false

/-! ## The quiet operations' clause, PROVED from `KeptOrEnded` (no model fact about rewrites) -/

/-- **The clause across a quiet operation** (lead89, RULING-89-1, PROVED from `KeptOrEnded`): a vouched-for temporary
below the floor is the same value (case (a): its meanings by stability (α), `meanV_ext_stable`, its unknowns below the
entry's counter `hb`), or held a label and is `⊥` (case (b)). -/
theorem tempsMeanBelow_of_quiet {α : Type} {x : M α} {Fn : MState → List Nat} (hq : KeptOrEnded x Fn)
    {K : RunCtx} {ρ ρ' : Assignment} {φ : Future} {π π' : Nat → Nat} {Δ' : Nat → TyS} {st st' : MState} {b : Nat}
    {a : α} (hK : ∀ n, (K.C.global n).2.label = none) (he : Ext K ρ π st st' ρ' Δ' π')
    (hb : ∀ f i w, tempAtM st f i = some w →
      (∀ σ, w.anyAtom (· == .abs σ) = true → σ < st.absTy.size) ∧ (∀ l, w.hasLoanM l → l < st.nextLoan))
    (hRL : Machine.RefsLF st) (hr : Runs x st b a st') : TempsMeanBelow (Fn st) K ρ φ π st st' ρ' Δ' π' :=
  fun f i w hi hw ho => by
    obtain ⟨w', hw', h⟩ := hq st b a st' hRL hr f i w hi hw ho.1 ho.2
    rcases h with rfl | ⟨hs, rfl⟩
    · exact ⟨w', hw', .inl ⟨rfl, id, ho, fun r _ hm => by
        rw [meanV_ext_stable φ hK he r.2 w' (hb f i w' hw).1 (hb f i w' hw).2]; exact hm⟩⟩
    · exact ⟨.bot, hw', .inr ⟨hs, rfl⟩⟩

/-- The same, the bounds and the globals from `Pre` at the operation's entry. -/
theorem tempsMeanBelow_of_quiet_pre {α : Type} {x : M α} {Fn : MState → List Nat} (hq : KeptOrEnded x Fn)
    {K : RunCtx} {ρ ρ' : Assignment} {φ : Future} {π π' : Nat → Nat} {Δ' : Nat → TyS} {st st' : MState} {b : Nat}
    {a : α} (hp : Pre K ρ st) (he : Ext K ρ π st st' ρ' Δ' π') (hRL : Machine.RefsLF st) (hr : Runs x st b a st') :
    TempsMeanBelow (Fn st) K ρ φ π st st' ρ' Δ' π' :=
  tempsMeanBelow_of_quiet hq hp.ctx.noLabel he (tempBounds_of_pre hp) hRL hr

/-- A value an evaluation returned from a clean start is vouched for (`EvalRetLFG`, at `eval_clean`'s premises). -/
theorem eval_waitOk (hRet : EvalRetLFG) {m : Nat} {typed : Bool} {u : Term} {hint : Option Value} {st₀ st₁ : MState}
    {b : Nat} {v₀ : Value} {T₀ : Option Value} (hs : StClean st₀) (hu : TermClean st₀.absTy.size u)
    (hh : OptTyClean st₀.absTy.size hint) (hr : Runs (Ochr.eval m typed u hint) st₀ b (v₀, T₀) st₁) : WaitOk v₀ :=
  hRet m typed u hint none st₀ b (v₀, T₀) st₁ hs hu (.of_optTyClean hh) (optTyClean_none _) hr

/-! ## Helpers for the chains -/

/-- A temporary of `st` is one of `st.withTempT v T` at the same frame and index. -/
theorem tempAtM_withTempT {st : MState} {v : Value} {T : Option Value} {f i : Nat} {w : Value}
    (h : tempAtM st f i = some w) : tempAtM (st.withTempT v T) f i = some w := by
  unfold tempAtM at h ⊢
  cases hf : st.env[f]? with
  | none => rw [hf] at h; cases h
  | some fr =>
    rw [hf] at h
    simp only [Option.bind_some] at h
    have hi : i < fr.temps.size := (Array.getElem?_eq_some_iff.1 h).1
    simp only [MState.withTempT, Array.getElem?_modify, hf]
    split
    · simp only [Option.map_some, Option.bind_some]; rw [Array.getElem?_push_lt hi, ← Array.getElem?_eq_getElem hi]; exact h
    · simpa using h

/-- The bounds of a state's temporaries, from `Pre` at the state with a value in flight. -/
theorem tempBounds_of_pre_withTempT {K : RunCtx} {ρ : Assignment} {st : MState} {v : Value} {T : Option Value}
    (hp : Pre K ρ (st.withTempT v T)) (f i : Nat) (w : Value) (hw : tempAtM st f i = some w) :
    (∀ σ, w.anyAtom (· == .abs σ) = true → σ < st.absTy.size) ∧ (∀ l, w.hasLoanM l → l < st.nextLoan) :=
  tempBounds_of_pre hp f i w (tempAtM_withTempT hw)

/-- The records of a clean state hold no loan and no mark. -/
theorem refsLF_of_clean {st : MState} (h : StClean st) : Machine.RefsLF st :=
  fun p hp => (h.2.2.2.1 p.1 p.2 hp).2.2.2

/-- **A quiet operation at the same assignment** (no unknown made, no label renamed: the counters only grow), from a
clean entry whose temporaries `Pre` bounds with a value in flight. -/
theorem tempsMean_quiet {α : Type} {x : M α} (hq : KeptOrEnded x Machine.prof) {K : RunCtx} {ρ : Assignment}
    {φ : Future} {π : Nat → Nat} {st st' : MState} {v : Value} {T : Option Value} {b : Nat} {a : α}
    (hp : Pre K ρ (st.withTempT v T)) (hcl : StClean st) (hga : st.absTy.size ≤ st'.absTy.size)
    (hgl : st.nextLoan ≤ st'.nextLoan) (hr : Runs x st b a st') : TempsMean K ρ φ π st st' ρ K.Δ π :=
  tempsMeanBelow_of_quiet hq hp.ctx.noLabel ⟨hga, hgl, fun _ _ => ⟨rfl, rfl⟩, fun _ _ => rfl⟩
    (tempBounds_of_pre_withTempT hp) (refsLF_of_clean hcl) hr

/-- **A quiet operation at the same assignment** (no bounds needed: case (a) is the same value at the same meaning). -/
theorem tempsMeanBelow_of_quiet_same {α : Type} {x : M α} {Fn : MState → List Nat} (hq : KeptOrEnded x Fn)
    {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st st' : MState} {b : Nat} {a : α}
    (hRL : Machine.RefsLF st) (hr : Runs x st b a st') : TempsMeanBelow (Fn st) K ρ φ π st st' ρ K.Δ π :=
  fun f i w hi hw ho => by
    obtain ⟨w', hw', h⟩ := hq st b a st' hRL hr f i w hi hw ho.1 ho.2
    rcases h with rfl | ⟨hs, rfl⟩
    · exact ⟨w', hw', TempKept.refl K ρ φ π ho⟩
    · exact ⟨.bot, hw', .inr ⟨hs, rfl⟩⟩

theorem tempsMean_of_quiet_same {α : Type} {x : M α} (hq : KeptOrEnded x Machine.prof)
    {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st st' : MState} {b : Nat} {a : α}
    (hRL : Machine.RefsLF st) (hr : Runs x st b a st') : TempsMean K ρ φ π st st' ρ K.Δ π :=
  tempsMeanBelow_of_quiet_same hq hRL hr

/-- **A run that leaves every temporary where it was** (a push of a binding, of a value in flight): the clause at the
same assignment. -/
theorem TempsMean.of_tempAt {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st st' : MState}
    (h : ∀ f i w, tempAtM st f i = some w → tempAtM st' f i = some w) : TempsMean K ρ φ π st st' ρ K.Δ π :=
  fun f i w _ hw ho => ⟨w, h f i w hw, TempKept.refl K ρ φ π ho⟩

/-- A value pushed in flight leaves the temporaries below it. -/
theorem TempsMean.withTempT {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st : MState} {v : Value}
    {T : Option Value} : TempsMean K ρ φ π st (st.withTempT v T) ρ K.Δ π :=
  TempsMean.of_tempAt fun _ _ _ => tempAtM_withTempT

/-- A binding pushed leaves the temporaries. -/
theorem tempAtM_pushBindE {st : MState} {h : Hint} {T : Option Value} {v : Value} {p : Bool} {d : DeclInfo}
    {f i : Nat} {w : Value} (hw : tempAtM st f i = some w) :
    tempAtM { st with env := Env.pushBindE st.env h T v p d } f i = some w := by
  unfold tempAtM at hw ⊢
  simp only [Env.pushBindE, Array.getElem?_modify]
  cases hf : st.env[f]? with
  | none => rw [hf] at hw; cases hw
  | some fr => rw [hf] at hw; split <;> simpa using hw

theorem TempsMean.pushBind {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {st : MState} {h : Hint}
    {T : Option Value} {v : Value} {p : Bool} {d : DeclInfo} :
    TempsMean K ρ φ π st { st with env := Env.pushBindE st.env h T v p d } ρ K.Δ π :=
  TempsMean.of_tempAt fun _ _ _ hw => tempAtM_pushBindE hw

/-- The value in flight popped: a temporary of `st'.withTempT v T` below `st'`'s profile is one of `st'`. -/
theorem tempAtM_of_withTempT {st : MState} {v : Value} {T : Option Value} {f i : Nat} {w : Value}
    (h : tempAtM (st.withTempT v T) f i = some w) (hi : i < (profM st).getD f 0) : tempAtM st f i = some w := by
  unfold tempAtM at h ⊢
  simp only [MState.withTempT, Array.getElem?_modify] at h
  cases hf : st.env[f]? with
  | none => rw [hf] at h; simp at h
  | some fr =>
    rw [hf] at h
    have hi' : i < fr.temps.size := by
      simpa [profM, List.getD_eq_getElem?_getD, Array.getElem?_toList, hf] using hi
    simp only [Option.bind_some]
    split at h
    · simp only [Option.map_some, Option.bind_some] at h
      rw [Array.getElem?_push_lt hi'] at h; rw [Array.getElem?_eq_getElem hi']; exact h
    · simpa using h

/-- **The value in flight popped at the end** (each step's run ends with its value popped off the state its facts speak
of): where the profile reaches the entry's (the third fact: an evaluation keeps the profile). -/
theorem TempsMean.pop {K : RunCtx} {ρ ρ' : Assignment} {φ : Future} {π π' : Nat → Nat} {Δ' : Nat → TyS}
    {st st' : MState} {v : Value} {T : Option Value} (h : TempsMean K ρ φ π st (st'.withTempT v T) ρ' Δ' π')
    (hP : ∀ f, (profM st).getD f 0 ≤ (profM st').getD f 0) : TempsMean K ρ φ π st st' ρ' Δ' π' :=
  fun f i w hi hw ho => by
    obtain ⟨w', hw', hk⟩ := h f i w hi hw ho
    exact ⟨w', tempAtM_of_withTempT hw' (Nat.lt_of_lt_of_le hi (hP f)), hk⟩

/-- An evaluation keeps the profile (the third whole-checker fact, `machineTemps`, PROVED). -/
theorem profM_le_of_evalCore {n : Nat} {typed : Bool} {t : Term} {hint given : Option Value} {st st' : MState}
    {b : Nat} {r : Value × Option Value} (hRL : Machine.RefsLF st)
    (h : Runs (Ochr.evalCore n typed t hint given) st b r st') : ∀ f, (profM st).getD f 0 ≤ (profM st').getD f 0 :=
  fun f => by
    have e := (Machine.keepsTemps_evalCore Machine.machineTemps n typed t hint given st b r st' hRL h).1.1
    rw [profM_eq, profM_eq, e]; exact Nat.le_refl _

/-- States with the same Ω up to the temporaries' stored types hold the same temporaries (a quiet step, a kernel). -/
theorem tempAtM_of_eraseEq {a b : MState} (h : a.env.erase = b.env.erase) (f i : Nat) :
    tempAtM a f i = tempAtM b f i := by
  have h' := congrArg (fun e : Env => (e[f]?).bind fun fr => fr.temps[i]?) h
  simp only [Env.erase_get?] at h'
  cases ha : a.env[f]? <;> cases hb : b.env[f]? <;> simp_all [tempAtM]

theorem profM_of_eraseEq {a b : MState} (h : a.env.erase = b.env.erase) : profM a = profM b := by
  have := congrArg (fun e : Env => e.toList.map (·.temps.size)) h
  simpa [profM, Env.erase, Frame.erase, Function.comp_def] using this

/-- A quiet stretch (Ω as it was, up to the stored types) leaves every temporary: the clause at the same assignment. -/
theorem TempsMean.of_eraseEq {K : RunCtx} {ρ : Assignment} {φ : Future} {π : Nat → Nat} {a b : MState}
    (h : a.env.erase = b.env.erase) : TempsMean K ρ φ π a b ρ K.Δ π :=
  TempsMean.of_tempAt fun f i w hw => by rw [← tempAtM_of_eraseEq h]; exact hw

/-- The records stay loan-free across a function with a role (its anchor carries them). -/
theorem refsLF_after {α : Type} {x : M α} {F P' : List Nat} {st st' : MState} {b : Nat} {a : α}
    (hk : Machine.TIn st F (Machine.prof st) F P' x) (hF : Machine.PLe F (Machine.prof st))
    (hRL : Machine.RefsLF st) (hr : Runs x st b a st') : Machine.RefsLF st' := by
  obtain ⟨f₀, l₀, f₁, l₁, e⟩ := Machine.runAll_of_runs hr
  exact (hk st f₀ l₀ a st' f₁ l₁ ⟨rfl, hF, Machine.RelBelow.refl _ _, hRL⟩ e).2.2.2

/-- The value pushed is the one `subTop 1` leaves above the floor. -/
theorem subTop_one_profM_withTempT (st : MState) (v : Value) (T : Option Value) :
    Machine.subTop 1 (profM (st.withTempT v T)) = profM st := by
  apply List.ext_getElem?
  intro f
  simp only [Machine.subTop, Machine.subAt, Machine.topOf, profM, MState.withTempT, List.getElem?_modify,
    List.getElem?_map, Array.getElem?_toList, Array.getElem?_modify, List.length_map, Array.length_toList,
    Array.size_modify]
  split <;> (cases st.env[f]? <;> simp_all)

/-! ## The call family's clause (lead90, RULING-90-1): `CallTempsG` DELETED

The clause across a call is DERIVED through `CallFnG`'s derivation (`CallConcl` below the exit's profile): the two
closed-off facts conclude it in CHECKER form (`TempsSame`: closing off is a quiet operation, the attack `CallAttacks90`
and rows KO11/KO12), the model clause PROVED from it by stability (`TempsMeanBelow.of_same`); the in-place path from the
front (`CallEntry.temps`, checker form), the body (the induction hypothesis) and `CallExitG`. The call's tail renames the
result's label into the reserved one, so the checker form takes the rename's premise (`LabelsOwned`), which the step
supplies from `Pre` (`labelsOwned_of_pre`). -/

/-- **The same value, or ended** (lead90, RULING-90-1; checker-alone): every vouched temporary of `st` below the floor
`F` is at `st'` at the same frame and index, and is the SAME value, or held a label and is `⊥` (`KeptOrEnded`'s
conclusion at one run). -/
def TempsSame (F : List Nat) (st st' : MState) : Prop :=
  ∀ (f i : Nat) (w : Value), i < F.getD f 0 → tempAtM st f i = some w → WaitOk w →
    ∃ w', tempAtM st' f i = some w' ∧ (w' = w ∨ ((Value.heldLabel w).isSome ∧ w' = .bot))

/-- A smaller floor. -/
theorem TempsSame.mono {F F' : List Nat} {st st' : MState} (hF : ∀ f, F'.getD f 0 ≤ F.getD f 0)
    (h : TempsSame F st st') : TempsSame F' st st' :=
  fun f i w hi => h f i w (Nat.lt_of_lt_of_le hi (hF f))

/-- **The model clause from the checker's** (lead90, PROVED; as `tempsMeanBelow_of_quiet`): the same value is case (a)
by stability (α) under the run's own extension, its unknowns and labels bounded by `Pre` at the entry; `⊥` is case (b). -/
theorem TempsMeanBelow.of_same {K : RunCtx} {ρ ρ' : Assignment} {φ : Future} {π π' : Nat → Nat} {Δ' : Nat → TyS}
    {F : List Nat} {st st' : MState} (hp : Pre K ρ st) (he : Ext K ρ π st st' ρ' Δ' π') (h : TempsSame F st st') :
    TempsMeanBelow F K ρ φ π st st' ρ' Δ' π' :=
  fun f i w hi hw ho => by
    obtain ⟨w', hw', hs⟩ := h f i w hi hw ho
    rcases hs with rfl | ⟨hs, rfl⟩
    · exact ⟨w', hw', .inl ⟨rfl, id, ho, fun r _ hm => by
        rw [meanV_ext_stable φ hp.ctx.noLabel he r.2 w' (tempBounds_of_pre hp f i w' hw).1
          (tempBounds_of_pre hp f i w' hw).2]; exact hm⟩⟩
    · exact ⟨.bot, hw', .inr ⟨hs, rfl⟩⟩

/-- **The rename's premise** (lead90, RULING-90-1 (2); on the checker's state): every vouched temporary of `st` below `F`
that holds a label holds one below the counter and is that label's ONE holder in Ω. The call's tail renames the result's
label `k` into the reserved one (`lendEnv (.into k g)`, `callFn` and `renameInto`), which rewrites a value holding `k`;
`k` is a moved argument's (held above the floor) or fresh (at or above the counter), so a waiting value meeting this holds
no `k`. The step supplies it from `Pre` (`labelsOwned_of_pre`: (WF1) and the counter's bound); rows KO11/KO12 test the
clause where it holds and report where it fails. -/
def LabelsOwned (F : List Nat) (st : MState) : Prop :=
  ∀ (f i : Nat) (w : Value) (l : Nat), i < F.getD f 0 → tempAtM st f i = some w → WaitOk w →
    Value.heldLabel w = some l → l < st.nextLoan ∧ ∀ p ∈ allPos st.env, Env.shape st.env p = some l → p = .temp f i

/-- **The rename's premise from `Pre`** (PROVED): (WF1), one holder per label, and the counter above every label. -/
theorem labelsOwned_of_pre {K : RunCtx} {ρ : Assignment} {st : MState} (hp : Pre K ρ st) (F : List Nat) :
    LabelsOwned F st := by
  intro f i w l _ hw _ hl
  obtain ⟨fr, hfr, hi⟩ : ∃ fr, st.env[f]? = some fr ∧ fr.temps[i]? = some w := by
    unfold tempAtM at hw
    cases h : st.env[f]? with
    | none => rw [h] at hw; cases hw
    | some fr => rw [h] at hw; exact ⟨fr, rfl, hw⟩
  have hpos : Pos.temp f i ∈ allPos st.env := temp_mem_allPos _ _ _ fr w hfr hi
  have hval : valAt st.env (.temp f i) = w := by rw [valAt_temp_eq, hfr]; simp [hi]
  obtain ⟨u, rfl⟩ : ∃ u, w = .borrow l u := by
    cases w with
    | borrow l' u => simp only [Value.heldLabel, Option.some.injEq] at hl; exact ⟨u, by rw [hl]⟩
    | _ => simp [Value.heldLabel] at hl
  refine ⟨hp.labels l ⟨.borrow l u, List.mem_map.mpr ⟨.temp f i, hpos, hval⟩, by simp [Value.anyAtom]⟩,
    fun p hp' hs => ?_⟩
  have hw1 := hp.inv.1.2
  rw [show st.norm.env = st.env.erase from rfl, allPos_erase, shape_erase] at hw1
  exact hw1 p hp' (.temp f i) hpos l hs (by rw [shape_eq_shapeOf, hval]; rfl)

/-- **`callFn`'s exit profile** (the third whole-checker fact, `machineTemps`, PROVED): the call point's, the head and
the `n` arguments taken off the top frame. -/
theorem profM_callFn {nf : Nat} {typed : Bool} {fT : Option Value} {n : Nat} {tys : Array (Option Value)} {hd : Bool}
    {cls? recUid? : Option Nat} {res : DeclInfo} {fills : Array Bool} {want defer : Bool} {resTy : Option Value}
    {st st' : MState} {b : Nat} {a : Value × Option Value} (hRL : Machine.RefsLF st)
    (h : Runs (Ochr.callFn nf typed fT n tys hd cls? recUid? res fills want defer resTy) st b a st') :  -- merge2 (D188): blockHint none
    profM st' = Machine.subTop (n + 1) (profM st) := by
  obtain ⟨f, l, f', l', e⟩ := Machine.runAll_of_runs h
  obtain ⟨h₁, -, -, -⟩ := (Machine.machineTemps nf).callFn typed fT n tys hd cls? recUid? res fills want defer resTy none none st
    (Machine.subTop (n + 1) (Machine.prof st)) (Machine.prof st) (Machine.PLe.refl _) st f l a st' f' l'
    ⟨rfl, ple_subTop _ _, Machine.RelBelow.refl _ _, hRL⟩ e
  rw [profM_eq, profM_eq, h₁]

/-- **[Close] is a quiet operation** (lead90, RULING-90-1 (1); CHECKER, the other lane's to prove): its writes are
`setAt` at the call's own arguments and `takeCallTemps` (above the floor), and `substEnv (.loan l)`, `lendEnv (.ended l [])`
at an argument's label, which leave a value holding no loan and no mark as it is (their `anyAtom` guard; a root borrow
keeps its label under `.ended`); `canonNeutral` only looks up. Row KO11 (forced at every call point, both kinds). -/
def QuietCloseCallG : Prop :=
  ∀ nf n kind res fills tys,
    KeptOrEnded (Ochr.closeCall nf n kind res fills tys) fun s => Machine.subTop (n + 1) (Machine.prof s)
/-- **[Lend]'s marks are quiet** (RULING-90-1 (1); CHECKER): `lendEnv (.mark l g)` at the whole profile (row KO13). -/
def QuietLendMarkG : Prop := ∀ nf l g, KeptOrEnded (Ochr.lendEnv nf (.mark l g)) Machine.prof
/-- **Ending a label's marks is quiet** (RULING-90-1 (1); CHECKER): `lendEnv (.ended l to)` at the whole profile (row
KO13). -/
def QuietLendEndedG : Prop := ∀ nf l to, KeptOrEnded (Ochr.lendEnv nf (.ended l to)) Machine.prof

end Ochr.Meaning.Steps.Form.Master
