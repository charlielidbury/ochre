import Ochr.Meaning.Steps.Machine.Clean.WalkLemmas2

/-!
# Loops that carry a fact about their accumulator (mc4, 2026-12-06; RULING-mc4-3)

`cleanInA_forIn_list_inv`: a loop over a list whose accumulator keeps a monotone invariant `I` (true of the initial
accumulator at the anchor; kept by every iteration, from any state above the anchor) ends with `I` of its result. The
body is asked at every anchor above (the walk's form for brackets). First use: `evalParams` (its parameters clean and
none a borrow type: D163's test in the loop's body).
-/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

theorem cleanInA_forIn_list_inv {γ β : Type} {I : β → MState → Prop} (hI : CMono I) :
    ∀ (xs : List γ) (b : β) {body : γ → β → M (ForInStep β)} (A : MState), I b A →
    (∀ a ∈ xs, ∀ acc (B : MState), A.absTy.size ≤ B.absTy.size → I acc B →
      CleanInA B (body a acc) (fun r s => I r.value s)) →
    CleanInA A (forIn xs b body) I
  | [], b, _, A, hb, _ => by
    rw [List.forIn_nil]; exact cleanInA_pure _ fun s hs => hI _ _ _ hs.le hb
  | a :: as, b, body, A, hb, hbody => by
    rw [List.forIn_cons]
    refine cleanInA_bind (hbody a (List.mem_cons_self ..) b A (Nat.le_refl _) hb) fun r s₁ hs₁ hr => ?_
    cases r with
    | done b' => exact cleanInA_pure _ fun s hs => hI _ _ _ hs.le hr
    | yield b' =>
      exact cleanInA_forIn_list_inv hI as b' s₁ hr fun x hx acc B hB hacc =>
        hbody x (List.mem_cons_of_mem _ hx) acc B (Nat.le_trans hs₁.le hB) hacc

/-- `evalParams`' field at fuel `n`: at clean parameter terms, the parameters it returns are clean, none a borrow type
(D163), and their types are clean. -/
def FEvalParams (n : Nat) : Prop :=
  ∀ (nm : String) (as : List Term) (typed : Bool) (A : MState), (∀ a ∈ as, TermClean A.absTy.size a) →
    CleanInA A (Ochr.evalParams n nm as typed) (fun r s =>
      (∀ v ∈ r.1.toList, ValClean s.absTy.size v ∧ v.isRefV = false ∧ NoLoan v) ∧ ∀ T ∈ r.2.toList, OptTyClean s.absTy.size T)

/-- **`evalParams`' step**, from `eval`'s field alone: the loop's invariant is the field's postcondition. Each parameter is
evaluated in a statement position (`inStatement`: the erased flag raised), so `eval`'s second clause makes it loan-free
(mc5, job 2). -/
theorem evalParams_step {n : Nat} (hev : FEval n) : FEvalParams (n + 1) := by
  intro nm as typed A has
  unfold Ochr.evalParams
  simp only
  refine cleanInA_bind (cleanInA_forIn_list_inv (I := fun (r : Array Value × Array (Option Value)) s =>
      (∀ v ∈ r.1.toList, ValClean s.absTy.size v ∧ v.isRefV = false ∧ NoLoan v) ∧ ∀ T ∈ r.2.toList, OptTyClean s.absTy.size T)
      ?mono as _ A ?init ?body) fun r s₁ hs₁ hr => cleanInA_pure _ fun s hs =>
        ⟨fun v hv => ⟨(hr.1 v hv).1.mono hs.le, (hr.1 v hv).2⟩, fun T hT => (hr.2 T hT).mono hs.le⟩
  case mono =>
    intro r s s' h hq
    exact ⟨fun v hv => ⟨(hq.1 v hv).1.mono h, (hq.1 v hv).2⟩, fun T hT => (hq.2 T hT).mono h⟩
  case init => simp
  case body =>
    intro a ha acc B hB hacc
    refine cleanInA_bind (cleanInA_inStatement'
      (Q := fun (p : Value × Option Value) s => ValClean s.absTy.size p.1 ∧ OptTyClean s.absTy.size p.2 ∧ NoLoan p.1)
      (fun _ _ _ h hq => ⟨hq.1.mono h, hq.2.1.mono h, hq.2.2⟩)
      fun B' hB' he => (hev typed a none none B' ((has a ha).mono (Nat.le_trans hB hB')) (optTyClean_none _)
        (optTyClean_none _)).post' fun r s h => ⟨h.1, h.2.1, h.2.2.2 he⟩) fun p s₂ hs₂ hp => ?_
    have hacc2 : (∀ v ∈ acc.1.toList, ValClean s₂.absTy.size v ∧ v.isRefV = false ∧ NoLoan v) ∧
        ∀ T ∈ acc.2.toList, OptTyClean s₂.absTy.size T :=
      ⟨fun v hv => ⟨(hacc.1 v hv).1.mono hs₂.le, (hacc.1 v hv).2⟩, fun T hT => (hacc.2 T hT).mono hs₂.le⟩
    repeat' first
      | exact cleanInA_bind (P := fun _ _ => False) (cleanInA_err _) fun _ _ _ h => h.elim
      | (refine cleanInA_pure _ fun s hs => ⟨fun v hv => ?_, fun T hT => ?_⟩
         · simp only [ForInStep.value, Array.toList_push, List.mem_append, List.mem_singleton] at hv
           rcases hv with hv | rfl
           · exact ⟨(hacc2.1 v hv).1.mono hs.le, (hacc2.1 v hv).2⟩
           · refine ⟨hp.1.mono hs.le, ?_, hp.2.2⟩
             generalize (‹Value × Option Value›).fst = w at *
             cases w <;> simp_all [Value.isRefV]
         · simp only [ForInStep.value, Array.toList_push, List.mem_append, List.mem_singleton] at hT
           rcases hT with hT | rfl
           · exact (hacc2.2 T hT).mono hs.le
           · exact hp.2.1.mono hs.le)
      | split

/-- `Type`/`Prop`/a universe: a clean TYPE. -/
theorem tyClean_sort (n l : Nat) : TyClean n (.sort l) :=
  ⟨⟨fun σ h => by simp [Value.hasAbs, Value.anyAtom, BEq.beq, Value.beq] at h,
    ⟨by simp [Value.refMisplaced, Value.anyAtom],
      by simp [Value.loanMisplaced, Value.sensAny, Value.rdAny, Value.closAny, Value.anyAtom]⟩⟩,
    fun l => by simp [Value.hasLoan, Value.anyAtom]⟩

/-- **`evalTInd`'s step** (mc5, job 2): `D(ps)`, its parameters from `evalParams`: clean, no borrow type (D163's test),
no loan (evaluated in a statement position: `eval`'s second clause), so each `SensOk`; its type a universe. From the
parameters' field (`FEvalParams`) and `checkParams`' field (a checked run's test of the parameters, clean values in). -/
theorem evalTInd_step {nf : Nat} (hP : FEvalParams nf)
    (hC : ∀ (d : IndDecl) (n : String) (vs : Array Value) (tys : Array (Option Value)), ∀ S₀ : MState,
      (∀ w ∈ vs.toList, ValClean S₀.absTy.size w) → CleanInA S₀ (Ochr.checkParams nf d n vs tys)) :
    ∀ (typed : Bool) (n : String) (as : List Term), ∀ S₀ : MState, (∀ a ∈ as, TermClean S₀.absTy.size a) →
      CleanInA S₀ (Ochr.evalTInd (nf + 1) typed n as)
        (fun r s' => ValClean s'.absTy.size r.1 ∧ OptTyClean s'.absTy.size r.2) := by
  intro typed n as A has
  unfold Ochr.evalTInd
  simp only
  refine cleanInA_bind (cleanInA_lookupInd n) fun d s₁ hs₁ _ => ?_
  split
  · exact cleanInA_bind (P := fun _ _ => False) (cleanInA_err _) fun _ _ _ h => h.elim
  refine cleanInA_bind (hP n as typed s₁ fun a ha => (has a ha).mono hs₁.le) fun r s₂ hs₂ hr => ?_
  obtain ⟨vs, tys⟩ := r
  have hfin : ∀ s : MState, s₂.absTy.size ≤ s.absTy.size →
      ValClean s.absTy.size (Value.tInd n vs.toList) ∧ OptTyClean s.absTy.size (some (Value.sort d.sort)) := fun s hs =>
    ⟨valClean_tInd.2 fun p hp => ⟨(hr.1 p hp).1.mono hs, (hr.1 p hp).2.1, (hr.1 p hp).2.2⟩,
      fun T hT => by cases hT; exact tyClean_sort _ _⟩
  dsimp only
  split
  · exact cleanInA_bind (hC d n vs tys s₂ fun w hw => (hr.1 w hw).1) fun _ s₃ hs₃ _ =>
      cleanInA_pure _ fun s hs => hfin s (Nat.le_trans hs₃.le hs.le)
  · exact cleanInA_pure _ fun s hs => hfin s hs.le

end Ochr.Meaning.Steps.Form.Master

/-! ## Decomposition: a part of a clean term is clean -/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

/-- A term whose every atom is an atom of a clean term is clean (a sub-term). -/
theorem TermClean.of_sub {n : Nat} {t u : Term} (h : TermClean n t)
    (hs : ∀ P, u.anyAtom P = true → t.anyAtom P = true) : TermClean n u := by
  rw [termClean_iff] at h ⊢
  have k : ∀ P, t.anyAtom P = false → u.anyAtom P = false := fun P ht => by
    cases e : u.anyAtom P
    · rfl
    · rw [hs P e] at ht; cases ht
  exact ⟨fun σ hσ => k _ (h.1 σ hσ), k _ h.2.1, k _ h.2.2.1, k _ h.2.2.2.1, k _ h.2.2.2.2⟩

end Ochr.Meaning.Steps.Form.Master

/-! ## A global read from a clean state -/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

attribute [cleanA] cleanInA_map

theorem GDefClean.mono' {n n' : Nat} {g : GDef} (h : GDefClean n g) (hn : n ≤ n') : GDefClean n' g :=
  ⟨h.1.mono hn, h.2.1.mono hn, fun σ T hm => ⟨Nat.lt_of_lt_of_le (h.2.2 σ T hm).1 hn, (h.2.2 σ T hm).2.mono hn⟩⟩

/-- A global read from a clean state is clean (its type a clean type: what `GDefClean` says). -/
@[cleanA] theorem cleanInA_lookupGlobal {A : MState} (n : String) :
    CleanInA A (lookupGlobal n) (fun g s => TyClean s.absTy.size g.ty ∧ GDefClean s.absTy.size g) := by
  unfold lookupGlobal
  refine cleanInA_get_bind fun s hs => ?_
  split
  · rename_i g hg
    have hgc : GDefClean s.absTy.size g := hs.clean.2.2.2.2.2.2.1 g (List.mem_of_find?_eq_some hg)
    exact cleanInA_pure _ fun s' hs' => ⟨(hgc.mono' hs'.le).1, hgc.mono' hs'.le⟩
  · exact cleanInA_err _

end Ochr.Meaning.Steps.Form.Master

/-! ## The location wrappers (the editor's notes: the log and the location fields, which "clean" does not read) -/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

@[cleanA] theorem cleanInA_noteLoc {A : MState} (l : Option Loc) (n : Note) : CleanInA A (noteLoc l n) := by
  unfold noteLoc; clean_walk

@[cleanA] theorem cleanInA_noteValue {A : MState} (t : Term) {x : M (Value × Option Value)}
    {Q : Value × Option Value → MState → Prop} (hQ : CMono Q)
    (hx : ∀ B, A.absTy.size ≤ B.absTy.size → CleanInA B x Q) : CleanInA A (noteValue t x) Q := by
  unfold noteValue
  refine cleanInA_bind (hx A (Nat.le_refl _)) fun r s₁ hs₁ hr => ?_
  clean_walk

end Ochr.Meaning.Steps.Form.Master

/-! ## A write along a place's path keeps a clean value clean (`setPlace`)

A place's path goes through a borrow's content, a successor, a constructor value's fields and marks: never a
`&`-sensitive position (a parameter, `Eq`, under `&`), so a clean value written there leaves the whole clean. -/

namespace Ochr.Meaning.Steps.Form.Master

open Ochr Ochr.Meaning Ochr.Meaning.Steps Ochr.Meaning.Steps.Form

theorem ValClean.updUnderGloans {n : Nat} {k : Value → Option Value}
    (hk : ∀ w w', ValClean n w → k w = some w' → ValClean n w') {v v' : Value} (hv : ValClean n v)
    (h : Value.updUnderGloans k v = some v') : ValClean n v' := by
  revert v'
  fun_induction Value.updUnderGloans k v <;> intro v' h
  · rename_i ih
    obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 h
    exact valClean_gloan.2 (ih (valClean_gloan.1 hv) hx)
  · exact hk _ _ hv h

theorem ValClean.fields_set {n : Nat} {fs : List Value} {i : Nat} {w : Value} (hfs : ∀ f ∈ fs, ValClean n f)
    (hw : ValClean n w) : ∀ f ∈ fs.set i w, ValClean n f := fun f hf => by
  rcases List.mem_or_eq_of_mem_set hf with hf | rfl
  · exact hfs f hf
  · exact hw

theorem ValClean.updAt {n : Nat} {f : Value → Value} (hf : ∀ w, ValClean n w → ValClean n (f w)) :
    ∀ (ss : List Step) {v v' : Value}, ValClean n v → v.updAt f ss = some v' → ValClean n v'
  | [], v, v', hv, h => by
    simp only [Value.updAt, Option.some.injEq] at h; subst h; exact hf v hv
  | s :: ss, v, v', hv, h => by
    simp only [Value.updAt] at h
    refine ValClean.updUnderGloans (fun w w' hw hw' => ?_) hv h
    split at hw'
    · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hw'
      exact valClean_borrow.2 (ValClean.updAt hf ss (valClean_borrow.1 hw) hx)
    · obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hw'
      exact valClean_succ.2 (ValClean.updAt hf ss (valClean_succ.1 hw) hx)
    · split at hw'
      · rename_i v0 hv0
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hw'
        have h2 := valClean_ind.1 hw
        exact valClean_ind.2 ⟨h2.1, ValClean.fields_set h2.2
          (ValClean.updAt hf ss (h2.2 v0 (List.mem_of_getElem? hv0)) hx)⟩
      · cases hw'
    · split at hw'
      · rename_i v0 hv0
        obtain ⟨x, hx, rfl⟩ := Option.map_eq_some_iff.1 hw'
        have h2 := valClean_ind.1 hw
        have hv0c : ValClean n v0 := by
          split at hv0
          · exact h2.2 _ (List.mem_of_getElem? hv0)
          · cases hv0
        exact valClean_ind.2 ⟨h2.1, ValClean.fields_set h2.2 (ValClean.updAt hf ss hv0c hx)⟩
      · cases hw'
    · cases hw'

@[cleanA] theorem cleanInA_setPlace {A : MState} (p : Place) (new : Value) (hn : ValClean A.absTy.size new) :
    CleanInA A (setPlace p new) := by
  unfold setPlace
  refine cleanInA_bind (cleanInA_leaf_varPos _) fun pos s₁ hs₁ _ => ?_
  refine cleanInA_bind (cleanInA_getAt pos) fun v s₂ hs₂ hv => ?_
  split
  · rename_i v' hv'
    exact cleanInA_setAt pos (ValClean.updAt (fun _ _ => hn.mono (by clean_facts; omega)) _ hv hv')
  · exact cleanInA_bind_err

/-! ## The type of a value (mc5: `valType?`'s postcondition, a clean TYPE) -/

theorem tyClean_tUnit' {n : Nat} : TyClean n .tUnit :=
  tyClean_iff.2 ⟨valClean_iff.2 (by simp [Value.anyAtom, refAtom, sensLoanAtom, rdAtom, closAtom, BEq.beq, Value.beq]),
    by simp [NoLoan, Value.anyAtom, loanAtom]⟩

/-- A clean closure's type is a clean TYPE (F8's clause: its captures and code hold no loan). -/
theorem tyClean_cloType {n : Nat} {cs : List Value} {f : Hint} {hs : List Hint} {ds : List Term} {c : Term}
    {d : Option Nat} {b : Term} {rd : List (DeclInfo × Value)} (h : ValClean n (.clo cs (.fix f hs ds c d b) rd)) :
    TyClean n (.tPi cs (.pi hs ds c) rd) := by
  obtain ⟨hcs, ht, hrd, hrdl, hcsl, htl⟩ := valClean_clo.1 h
  have hsub : ∀ P, (Term.pi hs ds c).anyAtom P = true → (Term.fix f hs ds c d b).anyAtom P = true := by
    intro P hP; simp only [Term.anyAtom, Bool.or_eq_true_iff] at hP ⊢; rcases hP with hP | hP <;> simp [hP]
  have hpl : (Term.pi hs ds c).anyAtom loanAtom = false := by
    cases e : (Term.pi hs ds c).anyAtom loanAtom
    · rfl
    · rw [hsub _ e] at htl; cases htl
  exact tyClean_iff.2 ⟨valClean_tPi.2 ⟨hcs, ht.of_sub hsub, hrd, hrdl, hcsl, hpl⟩, noLoan_tPi.2 ⟨hcsl, hpl, hrdl⟩⟩

/-- A clean constructor value recording its parameters has a clean TYPE. -/
theorem tyClean_indType {n : Nat} {t : String} {c : Nat} {h : Hint} {ps fs : List Value}
    (hv : ValClean n (.ind t c h ps fs)) : TyClean n (.tInd t ps) := by
  have hps := (valClean_ind.1 hv).1
  exact tyClean_iff.2 ⟨valClean_tInd.2 hps, noLoan_tInd.2 fun p hp => (hps p hp).2.2⟩

set_option maxHeartbeats 1000000 in
/-- **`valType?`'s step** (mc5, job 1): the type of a clean value is a clean TYPE. -/
theorem valTypeQ_step {nf : Nat}
    (hV : ∀ (v : Value), ∀ S₀ : MState, ValClean S₀.absTy.size v →
      CleanInA S₀ (Ochr.valType? nf v) (fun r s' => OptTyClean s'.absTy.size r))
    (hI : ∀ (t : String) (c : Nat) (fs : List Value), ∀ S₀ : MState, (∀ w ∈ fs, ValClean S₀.absTy.size w) →
      CleanInA S₀ (Ochr.indValType? nf t c fs) (fun r s' => OptTyClean s'.absTy.size r))
    (hS : ∀ (t : Term), ∀ S₀ : MState, TermClean S₀.absTy.size t →
      CleanInA S₀ (Ochr.sealedType? nf t) (fun r s' => OptTyClean s'.absTy.size r)) :
    ∀ (v : Value), ∀ S₀ : MState, ValClean S₀.absTy.size v →
      CleanInA S₀ (Ochr.valType? (nf + 1) v) (fun r s' => OptTyClean s'.absTy.size r) := by
  intro v A hv
  have hmono : CMono (fun (r : Option Value) (s' : MState) => OptTyClean s'.absTy.size r) :=
    fun _ _ _ h hq => hq.mono h
  unfold Ochr.valType?
  simp only
  split
  all_goals first
    | -- a borrow: the content's type, through the tested constructor (D166)
      (refine cleanInA_bind (hV _ _ (valClean_borrow.1 hv)) fun T? s₁ hs₁ hT => ?_
       split
       · exact cleanInA_map _ hmono ((cleanInA_refTy (hT _ rfl)).post' fun R s h => OptTyClean.some' h)
       · exact cleanInA_pure _ fun _ _ => optTyClean_none _)
    | -- a global: its declared type, clean by the state's own clause
      (exact cleanInA_bind (cleanInA_lookupGlobal _) fun g s₁ hs₁ hg =>
        cleanInA_pure _ fun s hs => OptTyClean.some' (hg.1.mono hs.le))
    | -- a live loan: its borrow's content, a part of a clean state's value
      (refine cleanInA_get_bind fun s0 hs0 => ?_
       try dsimp only
       split
       · rename_i c rest heq
         obtain ⟨p, -, hb⟩ := Option.bind_eq_some_iff.1 heq
         exact hV _ _ (valClean_takeBorrow (hs0.clean.valAt_clean p) hb).1
       · exact cleanInA_pure _ fun _ _ => optTyClean_none _)
    | (clean_walk
       all_goals first
         | exact OptTyClean.some' tyClean_tNat'
         | exact OptTyClean.some' tyClean_tUnit'
         | exact cleanInA_map _ hmono ((cleanInA_absType _).post' fun T s h => OptTyClean.some' h)
         | exact cleanInA_of_keep ((Slice.decideKeep nf).2.2.2.2.2.2.1 _) fun a s _ => tyClean_sort _ _
         | exact hS _ _ (valClean_sealed.1 hv)
         | exact hI _ _ _ _ (valClean_ind.1 hv).2
         | exact hV _ _ (valClean_gloan.1 hv)
         | exact OptTyClean.some' (tyClean_cloType (hv.mono (‹OnAnchorC _ _›).le))
         | exact OptTyClean.some' (tyClean_indType (hv.mono (‹OnAnchorC _ _›).le))
       done)

end Ochr.Meaning.Steps.Form.Master
