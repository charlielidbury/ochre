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
      (∀ v ∈ r.1.toList, ValClean s.absTy.size v ∧ v.isRefV = false) ∧ ∀ T ∈ r.2.toList, OptTyClean s.absTy.size T)

/-- **`evalParams`' step**, from `eval`'s field alone: the loop's invariant is the field's postcondition. -/
theorem evalParams_step {n : Nat} (hev : FEval n) : FEvalParams (n + 1) := by
  intro nm as typed A has
  unfold Ochr.evalParams
  simp only
  refine cleanInA_bind (cleanInA_forIn_list_inv (I := fun (r : Array Value × Array (Option Value)) s =>
      (∀ v ∈ r.1.toList, ValClean s.absTy.size v ∧ v.isRefV = false) ∧ ∀ T ∈ r.2.toList, OptTyClean s.absTy.size T)
      ?mono as _ A ?init ?body) fun r s₁ hs₁ hr => cleanInA_pure _ fun s hs =>
        ⟨fun v hv => ⟨(hr.1 v hv).1.mono hs.le, (hr.1 v hv).2⟩, fun T hT => (hr.2 T hT).mono hs.le⟩
  case mono =>
    intro r s s' h hq
    exact ⟨fun v hv => ⟨(hq.1 v hv).1.mono h, (hq.1 v hv).2⟩, fun T hT => (hq.2 T hT).mono h⟩
  case init => simp
  case body =>
    intro a ha acc B hB hacc
    refine cleanInA_bind (cleanInA_inStatement
      (Q := fun (p : Value × Option Value) s => ValClean s.absTy.size p.1 ∧ OptTyClean s.absTy.size p.2)
      (fun _ _ _ h hq => ⟨hq.1.mono h, hq.2.mono h⟩)
      fun B' hB' => (hev typed a none none B' ((has a ha).mono (Nat.le_trans hB hB')) (optTyClean_none _)
        (optTyClean_none _)).post' fun r s h => ⟨h.1, h.2.1⟩) fun p s₂ hs₂ hp => ?_
    have hacc2 : (∀ v ∈ acc.1.toList, ValClean s₂.absTy.size v ∧ v.isRefV = false) ∧
        ∀ T ∈ acc.2.toList, OptTyClean s₂.absTy.size T :=
      ⟨fun v hv => ⟨(hacc.1 v hv).1.mono hs₂.le, (hacc.1 v hv).2⟩, fun T hT => (hacc.2 T hT).mono hs₂.le⟩
    repeat' first
      | exact cleanInA_bind (P := fun _ _ => False) (cleanInA_err _) fun _ _ _ h => h.elim
      | (refine cleanInA_pure _ fun s hs => ⟨fun v hv => ?_, fun T hT => ?_⟩
         · simp only [ForInStep.value, Array.toList_push, List.mem_append, List.mem_singleton] at hv
           rcases hv with hv | rfl
           · exact ⟨(hacc2.1 v hv).1.mono hs.le, (hacc2.1 v hv).2⟩
           · refine ⟨hp.1.mono hs.le, ?_⟩
             generalize (‹Value × Option Value›).fst = w at *
             cases w <;> simp_all [Value.isRefV]
         · simp only [ForInStep.value, Array.toList_push, List.mem_append, List.mem_singleton] at hT
           rcases hT with hT | rfl
           · exact (hacc2.2 T hT).mono hs.le
           · exact hp.2.mono hs.le)
      | split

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
  exact ⟨fun σ hσ => k _ (h.1 σ hσ), k _ h.2.1, k _ h.2.2.1, k _ h.2.2.2⟩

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
